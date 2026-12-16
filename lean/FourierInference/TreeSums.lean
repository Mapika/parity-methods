module

public import FourierInference.Amplifier

/-!
# From angle rules to even and odd subtree sums

A pair (E,O) stands for the conditional sums E and I*O. The recursion
uses polynomial operations, so it remains continuous through all zeros.
An angular bound at t also controls every smaller positive argument.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

abbrev Pair := ℝ × ℝ
abbrev Branch := ℝ → Pair

/-- XOR convolution, including the sign I² = -1. -/
def xorPair (a b : Pair) : Pair :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def joinPair (t : ℝ) (a b : Pair) : Pair := (a.1 * b.1, -t * a.2 * b.2)

def foldRow : List Branch → Branch
  | [] => fun _ => (1,0)
  | f :: fs => fun t => xorPair (f t) (foldRow fs t)

/-- Bit trees with no more than p children at either check. -/
inductive Tree (p : ℕ) : Branch → Prop
  | tip : Tree p (fun t => (1,t))
  | short : Tree p (fun t => (1,t^5))
  | node {f g : Branch} {m n : ℕ}
      (hf : Tree p f) (hg : Tree p g) (hm : 1 ≤ m) (hm' : m ≤ p) (hn : 1 ≤ n) (hn' : n ≤ p) :
      Tree p (fun t => joinPair t (foldRow (List.replicate m f) t)
        (foldRow (List.replicate n g) t))

def Polar (a : Pair) (x : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ a.1 = c * cos x ∧ a.2 = c * sin x

variable {a b : Pair} {x y t s : ℝ} {f g : Branch} {p : ℕ}

theorem Polar.xor (ha : Polar a x) (hb : Polar b y) :
    Polar (xorPair a b) (x+y) := by
  obtain ⟨u,hu,ua,ub⟩ := ha
  obtain ⟨v,hv,va,vb⟩ := hb
  refine ⟨u*v, by positivity, ?_, ?_⟩
  · simp only [xorPair, ua, ub, va, vb, cos_add]
    ring
  · simp only [xorPair, ua, ub, va, vb, sin_add]
    ring

theorem Polar.ratio (ha : Polar a x) (hx : |x| < π/2) :
    0 < a.1 ∧ a.2 = tan x * a.1 := by
  obtain ⟨c,hc,he,ho⟩ := ha
  have hp := cos_pos_of_mem_Ioo (abs_lt.mp hx)
  rw [he,ho, mul_left_comm (tan x), tan_mul_cos hp.ne']
  exact ⟨mul_pos hc hp, rfl⟩

theorem polar_from_ratio (he : 0 < a.1) (ho : a.2 = x * a.1) :
    Polar a (arctan x) := by
  have hc := cos_arctan_pos x
  refine ⟨a.1 / cos (arctan x), div_pos he hc,
    (div_mul_cancel₀ _ hc.ne').symm, ?_⟩
  rw [← tan_mul_cos hc.ne', tan_arctan, mul_left_comm, div_mul_cancel₀ _ hc.ne', ho]

theorem Polar.join (ha : Polar a x) (hb : Polar b y)
    (hx : |x| < π/2) (hy : |y| < π/2) (t : ℝ) :
    Polar (joinPair t a b) (arctan (-t * tan x * tan y)) := by
  obtain ⟨hp,he⟩ := ha.ratio hx
  obtain ⟨hq,hf⟩ := hb.ratio hy
  apply polar_from_ratio (mul_pos hp hq)
  simp only [joinPair, he, hf]
  ring

structure Cone (t : ℝ) (f : Branch) (x : ℝ) : Prop where
  cont : Continuous f
  tip : Polar (f t) x
  inside : ∀ s, 0 ≤ s → s ≤ t → ∃ y : ℝ, |y| ≤ |x| ∧ Polar (f s) y

lemma arctan_abs' (x : ℝ) : |arctan x| = arctan |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg (arctan_nonneg.mpr h), abs_of_nonneg h]
  · have hh : arctan x ≤ 0 := by simpa using arctan_mono h
    rw [abs_of_nonpos hh, abs_of_nonpos h, arctan_neg]

lemma tan_abs' {x : ℝ} (hx : |x| < π/2) : |tan x| = tan |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact abs_of_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two h hx.le)
  · rw [abs_of_nonpos h] at hx ⊢
    have := tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr h) hx.le
    rw [tan_neg] at this ⊢
    exact abs_of_nonpos (neg_nonneg.mp this)

lemma tan_bounded (hx : |x| ≤ |y|) (hy : |y| < π/2) : |tan x| ≤ |tan y| := by
  rw [tan_abs' (hx.trans_lt hy), tan_abs' hy]
  exact strictMonoOn_tan.monotoneOn
    ⟨by linarith [pi_pos, abs_nonneg x],hx.trans_lt hy⟩
    ⟨by linarith [pi_pos, abs_nonneg y],hy⟩ hx

theorem Cone.empty (t : ℝ) : Cone t (foldRow []) 0 := by
  have h : Polar (1,0) 0 := ⟨1,by norm_num, by simp⟩
  exact ⟨continuous_const,h, fun _ _ _ => ⟨0, le_rfl,h⟩⟩

theorem Cone.cons (hf : Cone t f x) {fs : List Branch} (hg : Cone t (foldRow fs) y)
    (hxy : |x| + |y| ≤ |x+y|) : Cone t (foldRow (f::fs)) (x+y) := by
  refine ⟨?_, hf.tip.xor hg.tip, ?_⟩
  · simp only [foldRow, xorPair]
    exact ((hf.cont.fst.mul hg.cont.fst).sub (hf.cont.snd.mul hg.cont.snd)).prodMk
      ((hf.cont.fst.mul hg.cont.snd).add (hf.cont.snd.mul hg.cont.fst))
  · intro s hs ht
    obtain ⟨u, hu, he⟩ := hf.inside s hs ht
    obtain ⟨v, hv, ho⟩ := hg.inside s hs ht
    exact ⟨u+v, (abs_add_le u v).trans ((add_le_add hu hv).trans hxy), he.xor ho⟩

theorem Cone.copies (hf : Cone t f x) (m : ℕ) :
    Cone t (foldRow (List.replicate m f)) (m * x) := by
  induction m with
  | zero => simpa using empty t
  | succ m ih =>
    rw [List.replicate_succ, Nat.cast_succ, add_mul, one_mul, add_comm]
    refine hf.cons ih ?_
    simp only [show x + m * x = (1 + m : ℝ) * x by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1+m:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact le_of_eq (by ring)

theorem Cone.pair (hf : Cone t f x) (hg : Cone t g y)
    (hx : |x| < π/2) (hy : |y| < π/2) :
    Cone t (fun s => joinPair s (f s) (g s)) (arctan (-t * tan x * tan y)) := by
  refine ⟨?_, hf.tip.join hg.tip hx hy _, ?_⟩
  · exact (hf.cont.fst.mul hg.cont.fst).prodMk
      ((continuous_id.neg.mul hf.cont.snd).mul hg.cont.snd)
  · intro s hs ht
    obtain ⟨u, hu, he⟩ := hf.inside s hs ht
    obtain ⟨v, hv, ho⟩ := hg.inside s hs ht
    refine ⟨_, ?_, he.join ho (hu.trans_lt hx) (hv.trans_lt hy) s⟩
    rw [arctan_abs', arctan_abs']
    apply arctan_mono
    simp only [abs_mul, abs_neg, abs_of_nonneg hs, abs_of_nonneg (hs.trans ht)]
    exact mul_le_mul (mul_le_mul ht (tan_bounded hu hx) (abs_nonneg _) (hs.trans ht))
      (tan_bounded hv hy) (abs_nonneg _) (mul_nonneg (hs.trans ht) (abs_nonneg _))

theorem one_power_cone (ht : 0 ≤ t) (n : ℕ) :
    Cone t (fun s => (1, s^n)) (arctan (t^n)) := by
  refine ⟨continuous_const.prodMk (continuous_id.pow n),
    polar_from_ratio (by norm_num) (by simp), ?_⟩
  intro s hs he
  refine ⟨arctan (s^n), ?_, polar_from_ratio (by norm_num) (by simp)⟩
  rw [arctan_abs', arctan_abs', abs_of_nonneg (by positivity : 0 ≤ s^n),
    abs_of_nonneg (by positivity : 0 ≤ t^n)]
  exact arctan_mono (pow_le_pow_left₀ hs he n)

theorem Message.realize (ht : 0 ≤ t) (hm : Message p t x) :
    ∃ f : Branch, Tree p f ∧ Cone t f (arctan x) := by
  induction hm with
  | leaf => exact ⟨_, .tip, by simpa using one_power_cone ht 1⟩
  | fifth => exact ⟨_, .short, one_power_cone ht 5⟩
  | pair _ _ ha hap hb hbp ax by' ih ik =>
    obtain ⟨_,hf,cf⟩ := ih
    obtain ⟨_,hg,cg⟩ := ik
    exact ⟨_, .node hf hg ha hap hb hbp, (cf.copies _).pair (cg.copies _) ax by'⟩

lemma tilt_nonneg {xs : List ℝ} (h : ∀ x ∈ xs, 0 < x) : 0 ≤ tilt xs := by
  induction xs with
  | nil => simp [tilt]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    exact add_nonneg (arctan_pos.mpr h.1).le (ih h.2)

theorem fold_realize (ht : 0 ≤ t) {xs : List ℝ} (h : ∀ x ∈ xs, Message p t x ∧ 0 < x) :
    ∃ fs : List Branch, fs.length = xs.length ∧ (∀ f ∈ fs, Tree p f) ∧
       Cone t (foldRow fs) (tilt xs) := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp, by simpa [tilt] using Cone.empty t⟩
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨f,hf,cf⟩ := h.1.1.realize ht
    obtain ⟨fs,hl,hfs,cfs⟩ := ih h.2
    have hx := (arctan_pos.mpr h.1.2).le
    have htlt := tilt_nonneg (fun a ha => (h.2 a ha).2)
    refine ⟨f::fs, by simp [hl], by simpa using And.intro hf hfs, ?_⟩
    change Cone _ _ (arctan x + tilt xs)
    apply cf.cons cfs
    rw [abs_of_nonneg (add_nonneg hx htlt), abs_of_nonneg hx, abs_of_nonneg htlt]

end FourierInference.Transition
