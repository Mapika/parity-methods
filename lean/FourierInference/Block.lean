module

public import FourierInference.Boundary

/-!
# Grouping a series into blocks that cross the cutoff

If f = U(1-f), truncate f below l to a polynomial P. The correction
G = U(1-P) - P starts in degree l and f-P = G(1-f).
Writing C for the absolute coefficient sum of P and δ for the bound on U,
the mass D of G satisfies C + D ≤ δ(1+C). For δ ≤ 1/2 this implies
D(1+C) ≤ δ. Each new block now costs at least l degrees.
-/

open Filter Finset Real
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

variable {f g U : ℂ → ℂ} {K L : ℕ} {q δ : ℝ}

/-- Discounted absolute sum through degree K. -/
def discounted (q : ℝ) (K : ℕ) (f : ℂ → ℂ) :=
  ∑ n ∈ range (K+1), q^n * ‖coeff f n‖

theorem discounted_nonneg (hq : 0 ≤ q) (K : ℕ) (f : ℂ → ℂ) :
    0 ≤ discounted q K f :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hq _) (norm_nonneg _)

theorem discounted_le (hq : 0 ≤ q) (hq' : q ≤ 1) (K : ℕ) (f : ℂ → ℂ) :
    discounted q K f ≤ mass K f :=
  sum_le_sum fun _ _ => mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq hq')

theorem discounted_mul (hq : 0 ≤ q) (K : ℕ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    discounted q K (fun t => f t * g t) ≤ discounted q K f * discounted q K g := by
  let a (i : ℕ) := q ^ i * ‖coeff f i‖
  let b (i : ℕ) := q ^ i * ‖coeff g i‖
  calc
    _ ≤ ∑ n ∈ range (K+1), ∑ i ∈ range (n+1), a i * b (n-i) := by
      apply sum_le_sum
      intro n _
      rw [coeff_product hf hg]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hq n)).trans_eq ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hh := pow_add q i (n-i)
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hh
      unfold a b
      rw [norm_mul, hh]
      ring
    _ = ∑ i ∈ range (K+1), ∑ j ∈ range (K+1-i), a i * b j :=
      sum_range_diag_flip _ (fun i j => a i * b j)
    _ ≤ _ := by
      rw [discounted, discounted, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
        (fun _ _ _ => by positivity)

theorem coeff_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coeff (fun t => f t - g t) n = coeff f n - coeff g n := by
  unfold coeff
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analytic_truncation (f : ℂ → ℂ) (L : ℕ) :
    AnalyticAt ℂ (truncation f L) 0 :=
  analyticAt_fun_sum _ fun _ _ => analyticAt_const.fun_mul (analyticAt_id.pow _)

theorem coeff_truncation (f : ℂ → ℂ) (L n : ℕ) :
    coeff (truncation f L) n = if n ≤ L then coeff f n else 0 := by
  have hp (i : ℕ) : AnalyticAt ℂ (fun t => coeff f i * t^i) 0 :=
    analyticAt_const.fun_mul (analyticAt_id.pow _)
  have he (i : ℕ) : coeff (fun t => coeff f i * t^i) n =
      if n = i then coeff f i else 0 := by
    unfold coeff
    rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · subst i
      exact mul_div_cancel_right₀ _ (by exact_mod_cast n.factorial_ne_zero)
    · simp
  unfold truncation
  rw [coeff, iteratedDeriv_fun_sum (fun i _ => (hp i).contDiffAt), sum_div]
  change (∑ i ∈ range (L+1), coeff (fun t => coeff f i * t^i) n) = _
  simp [he]


/-- A prefix P can be shared by two series. Removing it separates their
absolute masses exactly, with or without the discount. -/
theorem discounted_split (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ n, coeff g n = if n ≤ L then coeff f n else 0) (q : ℝ) (K : ℕ) :
    discounted q K f = discounted q K g + discounted q K (fun t => f t - g t) := by
  unfold discounted
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [coeff_sub hf hg, h]
  split <;> simp

theorem mass_split (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ n, coeff g n = if n ≤ L then coeff f n else 0) (K : ℕ) :
    mass K f = mass K g + mass K (fun t => f t - g t) := by
  simpa only [discounted, one_pow, one_mul, mass] using discounted_split hf hg h 1 K

theorem discounted_delayed (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : ∀ i ≤ L, coeff f i = 0)
    (K : ℕ) : discounted q K f ≤ q^(L+1) * mass K f := by
  rw [mass, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ L
  · simp [hz i hi]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hq hq' (by omega)) (norm_nonneg _)

theorem discounted_one_sub (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) (q : ℝ) (K : ℕ) :
    discounted q K (fun t => 1 - f t) = 1 + discounted q K f := by
  rw [discounted, discounted, sum_range_succ', sum_range_succ' (f := fun n =>
    q ^ n * ‖coeff f n‖)]
  simp only [pow_zero, one_mul, show coeff f 0 = 0 by simp [coeff, h₀],
    show coeff (fun t => 1 - f t) 0 = 1 by simp [coeff, h₀], norm_one, norm_zero, add_zero]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [coeff_sub analyticAt_const hf]
  simp [coeff, iteratedDeriv_const]

theorem shared_prefix (hf : AnalyticAt ℂ f 0) (hU : AnalyticAt ℂ U 0)
    (he : f =ᶠ[𝓝 0] fun t => U t - U t * f t) (L n : ℕ) :
    coeff (truncation f L) n =
      if n ≤ L then coeff (fun t => U t - U t * truncation f L t) n else 0 := by
  rw [coeff_truncation]
  split
  next hn =>
    have hh : coeff f n = coeff (fun t => U t - U t * f t) n := by
      unfold coeff
      rw [he.iteratedDeriv_eq n]
    rw [hh, coeff_sub hU (hU.fun_mul hf),
      coeff_sub hU (hU.fun_mul (analytic_truncation _ _)), coeff_product hU hf,
      coeff_product hU (analytic_truncation _ _)]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_truncation, ite_eq_left (by omega)]
  · rfl


theorem block_algebra {C D T x : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : C + D ≤ δ * (1+C)) (ht : T ≤ x * D * (1 + (C + T))) :
    T ≤ δ * x / (1 - δ * x) := by
  have hd₁ : 0 < 1 - δ * x := by nlinarith
  have hD' : D ≤ δ := by nlinarith
  have hdc : D * (1+C) ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right hD' hC]
  rw [le_div_iff₀ hd₁]
  linarith [mul_le_mul_of_nonneg_left hdc hx,
    mul_le_mul_of_nonneg_right hD' (mul_nonneg hx hT)]

/-- A new geometric denominator depending on the requested cutoff.
The estimate is optimal for U supported at exactly that degree. -/
theorem block_window (hf : AnalyticAt ℂ f 0) (hU : AnalyticAt ℂ U 0)
    (he : f =ᶠ[𝓝 0] fun t => U t - U t * f t) (h₀ : f 0 = 0)
    (hb : ∀ K, mass K U ≤ δ) (hd : δ ≤ 1/2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (L K : ℕ) :
    window (fun n => ‖coeff f n‖) q (L+1) (K+1) ≤
      δ * q^(L+1) / (1 - δ * q^(L+1)) := by
  let P := truncation f L
  let Q (t : ℂ) := U t - U t * P t
  let G (t : ℂ) := Q t - P t
  let V (t : ℂ) := f t - P t
  have hP : AnalyticAt ℂ P 0 := analytic_truncation _ _
  have hQ : AnalyticAt ℂ Q 0 := hU.fun_sub (hU.fun_mul hP)
  have hG : AnalyticAt ℂ G 0 := hQ.fun_sub hP
  have hV : V =ᶠ[𝓝 0] fun t => G t * (1 - f t) := by
    filter_upwards [he] with t ht
    unfold V G Q
    linear_combination (1 - P t) * ht
  have hg (i : ℕ) (hi : i ≤ L) : coeff G i = 0 := by
    rw [show G = (fun t => Q t - P t) from rfl, coeff_sub hQ hP,
      shared_prefix hf hU he L i, ite_eq_left hi]
    exact sub_self _
  have hc : mass K P + mass K G ≤ δ * (1 + mass K P) := by
    rw [← mass_split hQ hP (shared_prefix hf hU he L)]
    refine (mass_sub K hU (hU.fun_mul hP)).trans ?_
    rw [mul_add, mul_one]
    exact add_le_add (hb K) ((mass_mul K hU hP).trans
      (mul_le_mul_of_nonneg_right (hb K) (mass_nonneg _ _)))
  have ht : discounted q K V ≤ q^(L+1) * mass K G * (1 + (mass K P + discounted q K V)) := by
    calc
      _ = discounted q K (fun t => G t * (1 - f t)) := by
        unfold discounted
        refine sum_congr rfl fun n _ => ?_
        rw [coeff, coeff, hV.iteratedDeriv_eq n]
      _ ≤ _ := by
        refine (discounted_mul hq K hG (analyticAt_const.fun_sub hf)).trans ?_
        rw [discounted_one_sub hf h₀, discounted_split hf hP (coeff_truncation _ _) q K]
        exact mul_le_mul (discounted_delayed hq hq' hg K)
          (add_le_add le_rfl (add_le_add (discounted_le hq hq' K _) le_rfl))
          (by have := discounted_nonneg hq K P; have := discounted_nonneg hq K V; positivity)
          (mul_nonneg (pow_nonneg hq _) (mass_nonneg _ _))
  refine le_trans (b := discounted q K V) ?_
    (block_algebra ((mass_nonneg K U).trans (hb K)) hd (mass_nonneg _ _)
      (discounted_nonneg hq _ _) (pow_nonneg hq _) (pow_le_one₀ hq hq') hc ht)
  unfold window discounted V
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [coeff_sub hf hP, coeff_truncation]
  split_ifs <;> first | omega | simp

end FourierInference
