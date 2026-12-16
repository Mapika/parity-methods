module

public import FourierInference.TreeZeros

/-!
# Tuning a common imaginary activity to exponential precision

A uniform number of multiplicative adjustments at each of d scales gives
an error of order (t⁴)^d. A separate pair of backbone sites preserves
the requested sign while amplifying the modulus.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

variable {q t r B h V : ℝ} {K : ℕ}

def upgrade (q r : ℝ) (d : ℕ) := (1 + q^d) / (1 - r * q^d)

/-- An ordinary arm next to a path of length 4d+1. -/
theorem upgrade_identity (t : ℝ) (d : ℕ) :
    t * upgrade (t^4) (t^2) d = (t + t^(4*d+1)) / (1 - t * t^(4*d+1)) := by
  rw [upgrade, ← pow_mul, pow_succ, ← mul_div_assoc]
  congr 1 <;> ring

lemma upgrade_sizes (hq : 0 < q) (hq' : q < 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hB : 2 / (1-r) ≤ B) (d : ℕ) :
    1 + q^d ≤ upgrade q r d ∧ upgrade q r d ≤ 1 + B * q^d := by
  have hp := pow_pos hq d
  have hu : q^d ≤ 1 := pow_le_one₀ hq.le hq'.le
  have hd : 1-r ≤ 1-r*q^d := by nlinarith
  have hd' : 0 < 1-r*q^d := by linarith
  constructor
  · rw [upgrade, le_div_iff₀ hd']
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  · have hh : (1+r)/(1-r*q^d) ≤ B :=
      (div_le_div₀ (by norm_num) (by linarith) (by linarith) hd).trans hB
    rw [upgrade, div_le_iff₀ hd']
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd').mp hh) hp.le]

lemma bracket_power (hV : 1 < V) (hh : 1 ≤ h) :
    ∃ n : ℕ, V^n ≤ h ∧ h < V^(n+1) := by
  have ex := pow_unbounded_of_one_lt h hV
  have he := Nat.find_spec ex
  have hn : Nat.find ex ≠ 0 := by
    intro hx
    rw [hx, pow_zero] at he
    linarith
  refine ⟨Nat.find ex - 1, not_lt.mp (Nat.find_min ex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

variable {c : ℝ} {a : ℕ → ℝ}

lemma upgrade_step (hq : 0 < q) (hc : 0 < c)
    (ha : ∀ i, 1 + c * q^i ≤ a i ∧ a i ≤ 1 + B * q^i)
    (hK : B < K * c * q) (d : ℕ)
    (hh : 1 ≤ h) (hu : h ≤ 1 + B * q^d) :
    ∃ n < K, 1 ≤ h / (a (d+1))^n ∧
        h / (a (d+1))^n ≤ 1 + B * q^(d+1) := by
  obtain ⟨hl,hh'⟩ := ha (d+1)
  have hp := pow_pos hq d
  have hoc := mul_pos hc (pow_pos hq (d+1))
  have hk : h < (a (d+1))^K := by
    calc
      _ < 1 + K * (c * q^(d+1)) := by
        rw [pow_succ]
        nlinarith [mul_lt_mul_of_pos_right hK hp]
      _ ≤ (1 + c * q^(d+1))^K := one_add_mul_le_pow (by linarith) _
      _ ≤ (a (d+1))^K := pow_le_pow_left₀ (by positivity) hl _
  have hx : 1 < a (d+1) := by linarith
  obtain ⟨n,hs,hb⟩ := bracket_power hx hh
  have hn : n < K := by
    by_contra! h
    linarith [pow_le_pow_right₀ hx.le h]
  have hpn := pow_pos (by linarith : 0 < a (d+1)) n
  refine ⟨n, hn, (one_le_div hpn).mpr hs, le_trans ?_ hh'⟩
  rw [div_le_iff₀ hpn, mul_comm, ← pow_succ]
  exact hb.le

def factors (a : ℕ → ℝ) (ds : List ℕ) := (ds.map a).prod

/-- At most K*d replacements from the first d scales suffice, with
any K > B/(cq). In particular K is independent of the requested precision. -/
theorem geometric_tuning (hq : 0 < q) (hc : 0 < c)
    (ha : ∀ i, 1 + c * q^i ≤ a i ∧ a i ≤ 1 + B * q^i)
    (hK : B < K * c * q) (hh : 1 ≤ h)
    (hu : h ≤ 1 + B) (d : ℕ) :
    ∃ ds : List ℕ, ds.length ≤ K*d ∧ (∀ j ∈ ds, 1 ≤ j ∧ j ≤ d) ∧
      1 ≤ h / factors a ds ∧ h / factors a ds ≤ 1 + B * q^d := by
  induction d with
  | zero => exact ⟨[], by simp, by simp, by simpa [factors], by simpa [factors]⟩
  | succ d ih =>
    obtain ⟨ds,hl,hrng,hlo,hhi⟩ := ih
    obtain ⟨n, hn, ha, hb⟩ := upgrade_step hq hc ha hK d hlo hhi
    refine ⟨ds ++ List.replicate n (d+1), ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, Nat.mul_succ]
      omega
    · intro j hj
      rcases List.mem_append.mp hj with hd | hd
      · have := hrng j hd
        omega
      · rw [(List.mem_replicate.mp hd).2]
        omega
    · simp only [factors, List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate, div_mul_eq_div_div]
      exact ⟨ha,hb⟩

theorem tuning (hq : 0 < q) (hq' : q < 1) (hr : 0 ≤ r) (hr' : r < 1)
    (hB : 2 / (1-r) ≤ B) (hK : B < K * q) (hh : 1 ≤ h)
    (hu : h ≤ 1 + B) (d : ℕ) :
    ∃ ds : List ℕ, ds.length ≤ K*d ∧ (∀ j ∈ ds, 1 ≤ j ∧ j ≤ d) ∧
      1 ≤ h / factors (upgrade q r) ds ∧ h / factors (upgrade q r) ds ≤ 1 + B * q^d := by
  apply geometric_tuning hq zero_lt_one _ (by simpa) hh hu
  intro i
  simpa using upgrade_sizes hq hq' hr hr' hB i

end FourierInference.Transition
