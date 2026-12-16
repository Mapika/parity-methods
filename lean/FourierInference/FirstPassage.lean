module

public import FourierInference.Wiener

/-!
# A first-passage inequality for a geometric series

Let a be dominated by h + h * a coefficientwise, with h supported in
degrees ≥ p and of mass at most δ < 1. When a convolution first reaches
degree k it has already paid at least one factor δ and max(k,p) powers
of q. The geometric penalty then concerns the cost of a whole new
convolution, even at q = 1. All estimates are on finite sums.
-/

open Finset

@[expose] public section

noncomputable section
namespace FourierInference

/-- Discounted mass in the half-open interval of degrees [k,N). -/
def window (a : ℕ → ℝ) (q : ℝ) (k N : ℕ) : ℝ :=
  ∑ n ∈ range N, if k ≤ n then q ^ n * a n else 0

variable {a h : ℕ → ℝ} {q δ : ℝ} {k N p : ℕ}

theorem window_step (hq : 0 ≤ q)
    (ha : ∀ n, a n ≤ h n + ∑ i ∈ range (n + 1), h i * a (n - i)) :
    window a q k N ≤ ∑ i ∈ range N, h i * (q ^ i *
      ((if k ≤ i then 1 else 0) + window a q (k - i) (N - i))) := by
  let f (i j : ℕ) := if k ≤ i + j then q ^ (i + j) * (h i * a j) else 0
  calc
    _ ≤ window h q k N +
        ∑ n ∈ range N, ∑ i ∈ range (n+1), f i (n-i) := by
      unfold window
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro n _
      have he : (∑ i ∈ range (n+1), f i (n-i)) =
          if k ≤ n then q ^ n * ∑ i ∈ range (n+1), h i * a (n-i) else 0 := by
        by_cases hkn : k ≤ n
        · rw [ite_eq_left hkn, mul_sum]
          apply sum_congr rfl
          intro i hi
          have hin := Nat.le_of_lt_succ (mem_range.mp hi)
          simp [f, Nat.add_sub_of_le hin, hkn]
        · rw [ite_eq_right hkn]
          apply sum_eq_zero
          intro i hi
          have hin := Nat.le_of_lt_succ (mem_range.mp hi)
          simp [f, Nat.add_sub_of_le hin, hkn]
      rw [he]
      split
      · rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ha n) (pow_nonneg hq _)
      · simp
    _ = _ := by
      rw [sum_range_diag_flip N f, window, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_add, mul_add, window, mul_sum, mul_sum]
      congr 1
      · split <;> ring
      · apply sum_congr rfl
        intro j _
        have he : k ≤ i + j ↔ k - i ≤ j := by omega
        unfold f
        simp only [he, pow_add]
        split <;> ring

/-- A geometric series paid for once at first passage, then per renewal. -/
theorem first_passage (ha : ∀ n, a n ≤ h n + ∑ i ∈ range (n+1), h i * a (n-i))
    (hh : ∀ n, 0 ≤ h n) (hp : 0 < p) (hz : ∀ i < p, h i = 0)
    (hd : ∀ m, ∑ i ∈ range m, h i ≤ δ) (hd₁ : δ < 1)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (k N : ℕ) :
    window a q k N ≤ δ * q ^ max k p / (1 - δ * q ^ p) := by
  have hd₀ : 0 ≤ δ := by simpa using hd 0
  let D := 1 - δ * q ^ p
  have hD : 0 < D := sub_pos.mpr
    ((mul_le_of_le_one_right hd₀ (pow_le_one₀ hq hq₁)).trans_lt hd₁)
  induction N using Nat.strong_induction_on generalizing k with
  | h N ih =>
    refine (window_step hq ha).trans ?_
    let c := q ^ max k p / D
    calc
      _ ≤ ∑ i ∈ range N, h i * c := by
        apply sum_le_sum
        intro i hi
        by_cases hip : i < p
        · rw [hz i hip, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hh i)
        have hiN : i < N := mem_range.mp hi
        have hI := ih (N-i) (by omega) (k-i)
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hI)
          (pow_nonneg hq i)) ?_
        by_cases hki : k ≤ i
        · rw [ite_eq_left hki, Nat.sub_eq_zero_of_le hki, max_eq_right (Nat.zero_le p)]
          have he : (1 : ℝ) + δ * q ^ p / D = 1 / D := by
            field_simp
            unfold D
            ring
          change q ^ i * (1 + δ * q ^ p / D) ≤ c
          rw [he, mul_one_div]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_of_le_one hq hq₁ (by omega : max k p ≤ i)) hD.le
        · rw [ite_eq_right hki, zero_add]
          unfold c
          rw [← mul_div_assoc, mul_left_comm, ← pow_add]
          refine div_le_div_of_nonneg_right ?_ hD.le
          exact (mul_le_of_le_one_left (pow_nonneg hq _) hd₁.le).trans
            (pow_le_pow_of_le_one hq hq₁ (by omega))
      _ ≤ δ * c := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hd _) (div_nonneg (pow_nonneg hq _) hD.le)
      _ = _ := by unfold c D; rw [mul_div_assoc]


open Filter
open scoped Topology

/-- A geometric quotient with a delayed first nonzero coefficient. -/
theorem series_passage {f U : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hU : AnalyticAt ℂ U 0)
    (he : f =ᶠ[𝓝 0] fun t => U t - U t * f t) (hb : ∀ K, mass K U ≤ δ)
    (hd₁ : δ < 1) (hp : 0 < p) (hz : ∀ n < p, coeff f n = 0)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1) (k N : ℕ) :
    window (fun n => ‖coeff f n‖) q k N ≤ δ * q ^ max k p / (1 - δ * q ^ p) := by
  have hc (n : ℕ) : coeff f n = coeff U n -
      ∑ i ∈ range (n+1), coeff U i * coeff f (n-i) := by
    rw [← coeff_product hU hf n]
    unfold coeff
    rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_sub hU.contDiffAt
      (hU.fun_mul hf).contDiffAt, sub_div]
  refine first_passage (h := fun n => ‖coeff U n‖) ?_ (fun _ => norm_nonneg _)
    hp ?_ ?_ hd₁ hq hq₁ k N
  · intro n
    rw [hc n]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_mul _ _).le)
  · intro n hn
    have hh := hc n
    rw [hz n hn, sum_eq_zero (fun i _ => by rw [hz (n-i) (by omega), mul_zero]),
      sub_zero] at hh
    rw [← hh, norm_zero]
  · rintro (_|m)
    · simpa using (mass_nonneg 0 U).trans (hb 0)
    · exact hb m

end FourierInference
