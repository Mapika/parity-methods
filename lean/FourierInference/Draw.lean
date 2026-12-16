module

public import FourierInference.Lottery

/-!
# Sampling a feedback equation

The equation f = g + t z h - t z u f lowers degree at both occurrences
of t. At a fixed cutoff the skip and switch branches are recursive calls
at lower column count. The feedback branch allocates one shared degree
budget to two successive calls. No infinite tree is needed.
-/

open Filter Finset
open scoped Topology

@[expose] public section

noncomputable section
namespace FourierInference

/-- A coarse bound used only before averaging over the cutoff. -/
def workCap (m : ℕ) : ℝ := 2^(m+1) - 2

theorem workCap_nonneg (m : ℕ) : 0 ≤ workCap m := by
  unfold workCap
  rw [pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]

theorem workCap_step {d : ℝ} (hd : d ≤ 1/2) (m : ℕ) :
    1 + workCap m ≤ (1-d) * workCap (m+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left hd (1 : ℝ)) (workCap_nonneg _))
  unfold workCap
  rw [pow_succ _ (m+1)]
  linarith

/-- At each cutoff K a tree has worst case m(K+1) and expected work at
most E. The expected bound must be independent of K. -/
def DrawsWithin (m : ℕ) (c : ℝ) (f : ℂ → ℂ) (E : ℝ) : Prop :=
  ∀ K, ∃ x : Lottery, x.Generates K m c f ∧ x.work ≤ E

def Drawable (m : ℕ) (c : ℝ) (f : ℂ → ℂ) : Prop := DrawsWithin m c f (workCap m)

variable {m : ℕ} {a b c s u : ℝ} {f g h v : ℂ → ℂ} {z : ℂ}

theorem Drawable.zero (m : ℕ) (c : ℝ) : Drawable m c (fun _ => 0) := by
  intro K
  refine ⟨.zero, ⟨Nat.zero_le _, fun n _ => ?_⟩, workCap_nonneg _⟩
  simp [Lottery.signal, coeff]

theorem Drawable.one (m : ℕ) (he : f =ᶠ[𝓝 0] fun _ => 1) : Drawable m 1 f := by
  intro K
  refine ⟨.hit 0 1, ⟨⟨Nat.zero_le _, norm_one.le, Nat.zero_le _⟩, fun n _ => ?_⟩,
    workCap_nonneg _⟩
  unfold coeff
  rw [he.iteratedDeriv_eq n]
  by_cases hn : n = 0
  · simp [hn, Lottery.signal]
  · simp [Lottery.signal, iteratedDeriv_const, hn, Ne.symm hn]

theorem Drawable.weaken (h : Drawable m a f) (ha : 0 ≤ a) (hab : a ≤ b) :
    Drawable m b f := by
  by_cases hb : b = 0
  · rwa [← (show a = b by linarith)]
  have hb' : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  intro K
  obtain ⟨x, hx, hwx⟩ := h K
  have hw : ‖((a/b : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hb'.le)]
    exact (div_le_one hb').mpr hab
  refine ⟨x.shift 0 (a/b : ℝ), ⟨hx.safe.shift hw (by simp) (by simp), fun n hn => ?_⟩,
    by rwa [Lottery.work_shift]⟩
  rw [Lottery.signal_shift, ite_eq_left (Nat.zero_le _), Nat.sub_zero, ← mul_assoc,
    ← Complex.ofReal_mul, mul_div_cancel₀ _ hb, hx.exact_coeff n hn]

/-- Multiplication by the charged monomial shifts every coefficient once. -/
theorem coeff_charge (v : ℂ → ℂ) (hv : AnalyticAt ℂ v 0) (z : ℂ) (n : ℕ) :
    coeff (fun t => t * z * v t) (n+1) = z * coeff v n := by
  have he (k : ℕ) : coeff (fun t => t * z) k = if k = 1 then z else 0 := by
    rw [show (fun t : ℂ => t * z) = (fun t => z * t) from funext (fun _ => mul_comm _ _),
      coeff, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_id_zero]
    split <;> simp_all
  rw [coeff_product (f := fun t => t * z) (analyticAt_id.fun_mul analyticAt_const) hv,
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [he]
  · intro i _ hi
    simp [he, hi]

theorem feedback_coeff (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hv : AnalyticAt ℂ v 0) (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => g t + t * z * h t - t * z * v t * f t) (n : ℕ) :
    coeff f (n+1) = coeff g (n+1) + z * coeff h n - z * coeff (fun t => v t * f t) n := by
  have hz : AnalyticAt ℂ (fun t => t * z) 0 := analyticAt_id.fun_mul analyticAt_const
  have he' : f =ᶠ[𝓝 0] fun t => g t + t * z * h t - t * z * (v t * f t) := by
    filter_upwards [he] with t ht
    simpa only [mul_assoc] using ht
  rw [← coeff_charge h hh, ← coeff_charge _ (hv.fun_mul hf)]
  unfold coeff
  rw [he'.iteratedDeriv_eq (n+1),
    iteratedDeriv_fun_sub (hg.fun_add (hz.fun_mul hh)).contDiffAt
      (hz.fun_mul (hv.fun_mul hf)).contDiffAt,
    iteratedDeriv_fun_add hg.contDiffAt (hz.fun_mul hh).contDiffAt, sub_div, add_div]


/-- Normalize three weights, including the zero-cap case. -/
theorem feedback_probabilities (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hd : 0 < 1 - s * u) (h : a + s * b ≤ (1 - s * u) * c) :
    Probabilities (a/c) (s*b/c) (s*u) ∧ c * (a/c) = a ∧ c * (s*b/c) = s*b := by
  rcases hc.eq_or_lt with he|hc'
  · subst c
    rw [mul_zero] at h
    have := mul_nonneg hs hb
    simp only [div_zero, mul_zero]
    exact ⟨⟨le_rfl, le_rfl, mul_nonneg hs hu, by linarith⟩, by linarith, by linarith⟩
  refine ⟨⟨by positivity, by positivity, by positivity, ?_⟩,
    mul_div_cancel₀ _ hc'.ne', mul_div_cancel₀ _ hc'.ne'⟩
  rw [← add_div, ← le_sub_iff_add_le, div_le_iff₀ hc']
  exact h

theorem phase_exists (hz : ‖z‖ ≤ s) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧ (s : ℂ) * w = z := by
  rcases (norm_nonneg z).trans hz |>.eq_or_lt with he|hs
  · rw [← he] at hz
    exact ⟨0, by simp, by rw [mul_zero, (norm_le_zero_iff.mp hz)]⟩
  refine ⟨z / s, ?_, mul_div_cancel₀ _ (by exact_mod_cast hs.ne')⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_one hs]
  exact hz

/-- Draw g, h, v by separate lower-cost routines. Feedback calls f again
at a strictly smaller cutoff. Probabilities are a/c, sb/c and su. -/
theorem drawable_feedback (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (hv : AnalyticAt ℂ v 0) (hf : AnalyticAt ℂ f 0)
    (he : f =ᶠ[𝓝 0] fun t => g t + t * z * h t - t * z * v t * f t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (hz : ‖z‖ ≤ s) (hd : 0 < 1 - s * u) (hab : a + s * b ≤ (1 - s * u) * c)
    {E : ℝ} (hE : 1 + workCap m ≤ (1-s*u) * E)
    (dg : Drawable m a g) (dh : Drawable m b h) (dv : Drawable m u v) :
    DrawsWithin (m+1) c f E := by
  have hwc := workCap_nonneg m
  have hE' : 0 ≤ E := by nlinarith
  obtain ⟨hp, h₁, h₂⟩ := feedback_probabilities ha hb hu hc
    ((norm_nonneg _).trans hz) hd hab
  obtain ⟨w, hw, hwz⟩ := phase_exists hz
  have hc₀ : coeff f 0 = coeff g 0 := by
    simpa [coeff] using he.eq_of_nhds
  have h₀ (x y r : Lottery) (hx : a * Lottery.signal 0 x = coeff g 0)
      (hy : Lottery.signal 0 y = 0) (hr : Lottery.signal 0 r = 0) :
      c * Lottery.signal 0 (.mix hp x y r) = coeff f 0 := by
    rw [Lottery.signal, hy, hr, mul_zero, mul_zero, add_zero, add_zero, ← mul_assoc,
      ← Complex.ofReal_mul, h₁, hx, hc₀]
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    obtain ⟨x, hx, hwx⟩ := dg K
    cases K with
    | zero =>
      refine ⟨.mix hp x .zero .zero, ⟨⟨hx.safe.weaken, ?_, ?_⟩, ?_⟩,
        Lottery.work_mix hp hwc hE hwx hwc (add_nonneg hwc hE')⟩
      · simp [Lottery.Safe]
      · simp [Lottery.Safe]
      · rintro n hn
        obtain rfl := Nat.eq_zero_of_le_zero hn
        exact h₀ _ _ _ (hx.exact_coeff 0 le_rfl) rfl rfl
    | succ K =>
      obtain ⟨y, hy, hwy⟩ := dh K
      obtain ⟨r, hr, hwr⟩ := dv K
      have ex (i : ℕ) : ∃ t : Lottery, i ≤ K → t.Generates i (m+1) c f ∧ t.work ≤ E := by
        by_cases hi : i ≤ K
        · obtain ⟨t, ht⟩ := ih i (by omega)
          exact ⟨t, fun _ => ht⟩
        · exact ⟨.zero, fun hi' => False.elim (hi hi')⟩
      choose t ht using ex
      refine ⟨.mix hp x (y.shift 1 w) (r.fork K (-w) t),
        ⟨⟨hx.safe.weaken, ?_, hr.safe.fork (fun i hi => (ht i hi).1.safe) (by rwa [norm_neg])⟩,
          ?_⟩, Lottery.work_mix hp hwc hE hwx (by rwa [Lottery.work_shift])
            ((Lottery.work_fork hE' (fun i hi => (ht i hi).2) _ _).trans (add_le_add hwr le_rfl))⟩
      · exact hy.safe.weaken.shift hw (by omega) (by omega)
      · rintro (_|n) hn
        · exact h₀ _ _ _ (hx.exact_coeff 0 (Nat.zero_le _))
            (by simp [Lottery.signal_shift]) (Lottery.signal_fork_zero _ _ _ _)
        have hn' := Nat.le_of_succ_le_succ hn
        rw [Lottery.signal, Lottery.signal_shift, ite_eq_left (by omega : 1 ≤ n+1),
          Nat.add_sub_cancel, feedback_coeff hg hh hv hf he n, mul_add, mul_add,
          ← mul_assoc (c : ℂ), ← Complex.ofReal_mul, h₁, hx.exact_coeff _ hn,
          ← mul_assoc (c : ℂ), ← Complex.ofReal_mul, h₂, Complex.ofReal_mul,
          Complex.ofReal_mul, ← hy.exact_coeff _ hn']
        have hfork := hr.fork_coeff (fun i hi => (ht i hi).1) hv hf hn' (-w)
        rw [← hwz]
        linear_combination (s : ℂ) * hfork

end FourierInference
