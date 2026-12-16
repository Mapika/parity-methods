module

public import FourierInference.Angles

/-!
# An amplifier at every point beyond the sharp imaginary threshold

A rooted bit has one available parent check. Its conditional sums have
ratio I*x. A check with children at angles aᵢ returns I*tan(∑ aᵢ).
A bit with two such checks returns I*(-t*tan(a)*tan(b)). Only first
quadrant tangent additions and their reflections are used.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

variable {p r : ℕ} {t x : ℝ}

/-- Legal signed message values. The last constructor attaches two
homogeneous checks to a bit. Each has at most p children. -/
inductive Message (p : ℕ) (t : ℝ) : ℝ → Prop
  | leaf : Message p t t
  | fifth : Message p t (t ^ 5)
  | pair {x y : ℝ} {a b : ℕ} (X : Message p t x) (Y : Message p t y)
      (ha : 1 ≤ a) (hap : a ≤ p) (hb : 1 ≤ b) (hbp : b ≤ p)
      (ax : |a * arctan x| < π / 2) (by' : |b * arctan y| < π / 2) :
      Message p t (-t * tan (a * arctan x) * tan (b * arctan y))

/-- The nonzero denominator and rational form of one tangent addition. -/
lemma sum_step {a : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : a + arctan x < π / 2) :
    0 < 1 - tan a * x ∧ tan (a + arctan x) = (tan a + x) / (1 - tan a * x) := by
  have hh := arctan_nonneg.mpr hx
  have ca := cos_pos_of_mem_Ioo (x := a) ⟨by linarith [pi_pos], by linarith⟩
  have cx := cos_arctan_pos x
  have cp := cos_pos_of_mem_Ioo (x := a + arctan x) ⟨by linarith [pi_pos], h⟩
  have sa : sin a = tan a * cos a := by
    rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ ca.ne']
  have sx : sin (arctan x) = x * cos (arctan x) := by
    conv_rhs => lhs; rw [← tan_arctan x, tan_eq_sin_div_cos]
    rw [div_mul_cancel₀ _ cx.ne']
  have he : cos (a + arctan x) = cos a * cos (arctan x) * (1 - tan a * x) := by
    rw [cos_add, sa, sx]
    ring
  rw [he] at cp
  have hd := pos_of_mul_pos_right cp (mul_pos ca cx).le
  refine ⟨hd, ?_⟩
  rw [← arctan_tan (by linarith [pi_pos] : -(π / 2) < a) (by linarith : a < π / 2),
    arctan_add (sub_pos.mp hd), tan_arctan, tan_arctan]

lemma ratio_step (hx : 0 < x) (n : ℕ) (h : (n + 1 : ℝ) * arctan x < π/2) :
    0 < 1 - tan (n * arctan x) * x ∧
    tan ((n + 1 : ℝ) * arctan x) / x =
      (tan (n * arctan x) / x + 1) / (1 - tan (n * arctan x) * x) := by
  rw [add_mul, one_mul] at h ⊢
  obtain ⟨hd, he⟩ := sum_step (mul_nonneg (Nat.cast_nonneg n) (arctan_pos.mpr hx).le) hx.le h
  refine ⟨hd, ?_⟩
  rw [he, div_right_comm, add_div, div_self hx.ne']

/-- tan(n arctan(x))/x is increasing up to its first pole. -/
theorem ratio_mono (ht : 0 < t) (hx : t ≤ x) (n : ℕ)
    (h : n * arctan x < π / 2) :
    tan (n * arctan t) / t ≤ tan (n * arctan x) / x := by
  have hx' := ht.trans_le hx
  have pt := arctan_pos.mpr ht
  have px := arctan_pos.mpr hx'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have h₀ : (n + 1 : ℝ) * arctan t < π/2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (arctan_mono hx) (by positivity)) h
    obtain ⟨_, et⟩ := ratio_step ht n h₀
    obtain ⟨d, ex⟩ := ratio_step hx' n h
    rw [et, ex]
    have hn : n * arctan x < π / 2 := by linarith
    have ht' : n * arctan t ≤ n * arctan x :=
      mul_le_mul_of_nonneg_left (arctan_mono hx) (Nat.cast_nonneg n)
    have htan := strictMonoOn_tan.monotoneOn
      (show n * arctan t ∈ Set.Ioo (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos, mul_nonneg (Nat.cast_nonneg n) pt.le], ht'.trans_lt hn⟩)
      (show n * arctan x ∈ Set.Ioo (-(π / 2)) (π / 2) from
        ⟨by linarith [pi_pos, mul_nonneg (Nat.cast_nonneg n) px.le], hn⟩) ht'
    have hpos := tan_nonneg_of_nonneg_of_le_pi_div_two
      (mul_nonneg (Nat.cast_nonneg n) px.le) hn.le
    exact div_le_div₀ (by positivity) (add_le_add_left (ih hn) _) d
      (sub_le_sub_left (mul_le_mul htan hx ht.le hpos) _)

lemma first_crossing (ht : 0 < t) (ht' : t < 1) (h : π/4 < r * arctan t) :
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ r ∧ π/4 < p * arctan t ∧ p * arctan t < π/2 := by
  have hx : ∃ n : ℕ, π/4 < n * arctan t := ⟨_, h⟩
  have hp := Nat.find_spec hx
  have ha := arctan_pos.mpr ht
  have hb : arctan t < π/4 := by simpa [arctan_one] using arctan_strictMono ht'
  have hg : 2 ≤ Nat.find hx := by
    by_contra! hlt
    have hn : (Nat.find hx : ℝ) ≤ 1 := by exact_mod_cast (show Nat.find hx ≤ 1 by omega)
    nlinarith
  refine ⟨Nat.find hx, hg, Nat.find_min' hx h, hp, ?_⟩
  have hh := not_lt.mp (Nat.find_min hx (show Nat.find hx - 1 < Nat.find hx by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hh
  linarith

/-- A fixed negative input. The first pair makes -t U². Repeating it
just enough times gives an arm -I V with V ≥ 1 and no pole. -/
theorem negative_arm (ht : 0 < t) (hpr : p ≤ r) (hp : 2 ≤ p)
    (hu : π/4 < p * arctan t) (hd : p * arctan t < π/2) :
    ∃ (b : ℝ) (k : ℕ), Message r t (-b) ∧ 0 < b ∧ 1 ≤ k ∧ k ≤ p ∧
       π/4 ≤ k * arctan b ∧ k * arctan b < π/2 := by
  let u := tan (p * arctan t)
  have h1 : 1 < u := by
    simpa [tan_pi_div_four, u] using
      tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith [pi_pos]) hd hu
  let b := t * u * u
  have hb : t < b := by
    dsimp [b]
    exact (lt_mul_of_one_lt_right ht h1).trans
      (lt_mul_of_one_lt_right (by positivity) h1)
  have hpos := ht.trans hb
  have h₀ : |p * arctan t| < π / 2 := by
    rw [abs_of_pos (by linarith [pi_pos])]
    exact hd
  have hm : Message r t (-b) := by
    simpa only [neg_mul, b, u] using
      (Message.pair (.leaf : Message r t t) .leaf (by omega) hpr (by omega) hpr h₀ h₀)
  have step : π/4 ≤ p * arctan b :=
    hu.le.trans (mul_le_mul_of_nonneg_left (arctan_mono hb.le) (Nat.cast_nonneg p))
  have hs : ∃ k : ℕ, π/4 ≤ k * arctan b := ⟨_, step⟩
  have hk := Nat.find_spec hs
  have hkp : 1 ≤ Nat.find hs := by
    by_contra! h
    rw [show Nat.find hs = 0 by omega, Nat.cast_zero, zero_mul] at hk
    linarith [pi_pos]
  refine ⟨b, Nat.find hs, hm, hpos, hkp, Nat.find_min' hs step, hk, ?_⟩
  by_cases h : Nat.find hs = 1
  · rw [h, Nat.cast_one, one_mul]
    exact arctan_lt_pi_div_two b
  have hh := not_le.mp (Nat.find_min hs (show Nat.find hs - 1 < Nat.find hs by omega))
  have ha := not_le.mp (Nat.find_min hs (show 1 < Nat.find hs by omega))
  rw [Nat.cast_one, one_mul] at ha
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hh
  linarith

/-- Some legal positive message reaches the first pole in p copies.
The actual construction never takes a tangent across that pole. -/
theorem reach_pole (ht : 0 < t) (hpr : p ≤ r) (hp : 2 ≤ p)
    (hu : π/4 < p * arctan t) (hd : p * arctan t < π/2) :
    ∃ a : ℝ, Message r t a ∧ 0 < a ∧ π/2 ≤ p * arctan a := by
  obtain ⟨b,k,hm,hb,hk,hkp,hv,he⟩ := negative_arm ht hpr hp hu hd
  let u := tan (p * arctan t)
  let v := tan (k * arctan b)
  have hup : 1 < u := by
    simpa [u, tan_pi_div_four] using
      tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith [pi_pos]) hd hu
  have hvp : 1 ≤ v := by
    have := strictMonoOn_tan.monotoneOn
      (show π/4 ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
      (show k * arctan b ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],he⟩) hv
    simpa [v, tan_pi_div_four] using this
  have hb' : |k * arctan (-b)| < π/2 := by
    rw [arctan_neg, mul_neg, abs_neg, abs_of_pos (by linarith [pi_pos])]
    exact he
  by_contra! h
  have gen (n : ℕ) : ∃ x : ℝ, Message r t x ∧ t * u^n ≤ x := by
    induction n with
    | zero => exact ⟨t, .leaf, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      have lu := one_le_pow₀ (n := n) hup.le
      have hxt : t ≤ x := le_trans (le_mul_of_one_le_right ht.le lu) hx'
      have hxp := ht.trans_le hxt
      have hdx := h x hx hxp
      have px := mul_nonneg (Nat.cast_nonneg p) (arctan_pos.mpr hxp).le
      have hax : |p * arctan x| < π/2 := by rwa [abs_of_nonneg px]
      have hnext := Message.pair hx hm (by omega) hpr hk (by omega) hax hb'
      rw [arctan_neg, mul_neg, tan_neg, neg_mul, neg_mul_neg] at hnext
      refine ⟨_, hnext, ?_⟩
      have hs := (div_le_div_iff₀ ht hxp).mp (ratio_mono ht hxt p hdx)
      have ht₁ := tan_nonneg_of_nonneg_of_le_pi_div_two px hdx.le
      calc
        t * u^(n+1) = t * u^n * u := by rw [pow_succ, mul_assoc]
        _ ≤ x * u := mul_le_mul_of_nonneg_right hx' (by linarith)
        _ ≤ t * tan (p * arctan x) := by rw [mul_comm x u, mul_comm t]; exact hs
        _ ≤ t * tan (p * arctan x) * v :=
          le_mul_of_one_le_right (mul_nonneg ht.le ht₁) hvp
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / t) hup
  obtain ⟨x, hx, hx'⟩ := gen n
  have hx₀ : 1 < x := by
    rw [mul_comm] at hx'
    exact ((div_lt_iff₀ ht).mp hn).trans_le hx'
  have ha := arctan_strictMono hx₀
  rw [arctan_one] at ha
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [h x hx (by linarith), pi_pos]

def tilt (xs : List ℝ) : ℝ := (xs.map arctan).sum

lemma fill (ht : 0 < t) (ht' : t < 1) (n : ℕ) {y : ℝ}
    (hy : y < π/2) (hcap : π/2 < y + (n + 1 : ℝ) * arctan t) :
    ∃ xs : List ℝ, xs.length ≤ n ∧ (∀ x ∈ xs, Message r t x ∧ 0 < x) ∧
      π/2 - arctan t < y + tilt xs ∧ y + tilt xs < π/2 := by
  induction n generalizing y with
  | zero =>
    exact ⟨[], by simp, by simp, by simp [tilt]; linarith, by simpa [tilt]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hcap
    rcases lt_trichotomy (y + arctan t) (π/2) with h | h | h
    · obtain ⟨xs,hn,hxs,hl,hr⟩ := ih h (by linarith)
      refine ⟨t :: xs, by simpa, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨.leaf, ht⟩
        · exact hxs _ hm
      · simpa [tilt, add_assoc] using hl
      · simpa [tilt, add_assoc] using hr
    · have hp : 0 < t^5 := by positivity
      have hsm : t^5 < t := by
        rw [show (5 : ℕ) = 4+1 by rfl, pow_succ]
        exact mul_lt_of_lt_one_left ht (pow_lt_one₀ ht.le ht' (by norm_num))
      refine ⟨[t^5], by simp, ?_, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨.fifth, hp⟩
      · simp [tilt]
        linarith [arctan_pos.mpr hp]
      · simp [tilt]
        linarith [arctan_strictMono hsm]
    · exact ⟨[], by simp, by simp, by simp [tilt]; linarith, by simpa [tilt]⟩

/-- Fill the last arm. If k copies of an angle are strictly below the
pole and k+1 reach it, then (k+1)(p-k+1) ≥ 2p supplies enough free places. -/
theorem finish_arm (ht : 0 < t) (ht' : t < 1) (hpr : p ≤ r)
    (hu : π/4 < p * arctan t)
    {a : ℝ} (hm : Message r t a) (ha : 0 < a) (hd : π/2 ≤ p * arctan a) :
    ∃ xs : List ℝ, xs.length ≤ r ∧ (∀ x ∈ xs, Message r t x ∧ 0 < x) ∧
      π/2 - arctan t < tilt xs ∧ tilt xs < π/2 := by
  have he : ∃ n : ℕ, π/2 ≤ n * arctan a := ⟨p,hd⟩
  have hn := Nat.find_spec he
  have hn₂ : 2 ≤ Nat.find he := by
    by_contra! h
    have h1 : (Nat.find he : ℝ) ≤ 1 := by exact_mod_cast (show Nat.find he ≤ 1 by omega)
    nlinarith [arctan_lt_pi_div_two a, arctan_pos.mpr ha]
  let k := Nat.find he - 1
  have hk : 1 ≤ k := by unfold k; omega
  have hk' : k + 1 ≤ p := by
    have := Nat.find_min' he hd
    unfold k
    omega
  have h₀ : k * arctan a < π/2 :=
    not_le.mp (Nat.find_min he (show k < Nat.find he by unfold k; omega))
  have hs : (k + 1 : ℝ) * arctan a ≥ π/2 := by
    rw [← Nat.cast_one, ← Nat.cast_add, show k + 1 = Nat.find he by unfold k; omega]
    exact hn
  have hcap : π/2 < k * arctan a + ((p-k : ℕ) + 1 : ℝ) * arctan t := by
    have hkl : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkr : (k:ℝ) + 1 ≤ p := by exact_mod_cast hk'
    have hmul : 2 * (p:ℝ) ≤ (k + 1 : ℝ) * (p - k + 1 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkl) (sub_nonneg.mpr hkr)]
    rw [Nat.cast_sub (by omega : k ≤ p)]
    refine (mul_lt_mul_iff_right₀ (by positivity : 0 < (k + 1 : ℝ))).mp ?_
    linarith [mul_le_mul_of_nonneg_right hmul (arctan_pos.mpr ht).le,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)]
  obtain ⟨tail,hlen,hx,hl,hr⟩ := fill (r := r) ht ht' (p-k) h₀ hcap
  have htlt : tilt (List.replicate k a ++ tail) = k * arctan a + tilt tail := by
    simp [tilt, List.sum_replicate, nsmul_eq_mul]
  refine ⟨List.replicate k a ++ tail, ?_, ?_, htlt ▸ hl, htlt ▸ hr⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · intro x h
    rcases List.mem_append.mp h with h | h
    · rw [(List.mem_replicate.mp h).2]
      exact ⟨hm,ha⟩
    · exact hx _ h

/-- Every strictly supercritical t < 1 has a finite amplifier. The
root receives one check with at most r children. Every internal bit has
at most two child checks and one parent. -/
theorem amplifier (ht : 0 < t) (ht' : t < 1) (hc : π/4 < r * arctan t) :
    ∃ xs : List ℝ, xs.length ≤ r ∧ (∀ x ∈ xs, Message r t x ∧ 0 < x) ∧
      0 < tilt xs ∧ tilt xs < π/2 ∧ 1 < t * tan (tilt xs) := by
  obtain ⟨p,hp,hpr,hu,hd⟩ := first_crossing ht ht' hc
  obtain ⟨a,hm,ha,hs⟩ := reach_pole ht hpr hp hu hd
  obtain ⟨xs,hw,hx,hl,hr⟩ := finish_arm ht ht' hpr hu hm ha hs
  have hh := arctan_lt_pi_div_two t
  refine ⟨xs, hw, hx, by linarith, hr, ?_⟩
  have he := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) hr hl
  rw [tan_pi_div_two_sub, tan_arctan] at he
  simpa only [one_div, mul_inv_cancel₀ ht.ne'] using mul_lt_mul_of_pos_left he ht

end FourierInference.Transition
