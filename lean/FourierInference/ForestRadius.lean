module

public import FourierInference.TreeZeros

/-!
# A sharp radius for forest recursions with unrestricted column degree

A supermultiplicative function B of the number of bits bounds a whole
check. We only need a local condition on the angle for a row of each
permitted arity. The estimates below also apply to unequal complex
activities.
-/

open Real

@[expose] public section

noncomputable section
namespace FourierInference.Transition

namespace Forest

variable {t x y C : ℝ}

/-- Concentrate the excess of two children into one. -/
theorem merge_angles (ht : 0 < t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h : t * (x*y) < 1) :
    arctan (t*x) + arctan (t*y) ≤ arctan t + arctan (t*(x*y)) := by
  have hp : 1 ≤ x*y := one_le_mul_of_one_le_of_one_le hx hy
  have ht1 : t < 1 := lt_of_le_of_lt (by nlinarith) h
  have he : t * (t*(x*y)) < 1 := by nlinarith
  have heq : t*x*(t*y) = t*(t*(x*y)) := by ring
  rw [arctan_add (heq.trans_lt he), arctan_add he, heq, arctan_le_arctan_iff]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr he.le)
  nlinarith [mul_nonneg ht.le (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

theorem concentrate (ht : 0 < t) (ys : List ℝ) (hy : ∀ a ∈ ys, 1 ≤ a)
    (h : t * ys.prod < 1) :
    (ys.map fun a => arctan (t*a)).sum + arctan t ≤
      ys.length * arctan t + arctan (t * ys.prod) := by
  induction ys with
  | nil => simp
  | cons x ys ih =>
    have hx := hy x (.head _)
    have hys : ∀ a ∈ ys, 1 ≤ a := fun a ha => hy a (.tail _ ha)
    have h1 := List.one_le_prod hys
    rw [List.prod_cons] at h
    have hl : t * ys.prod < 1 := by
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith) ht.le) h
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.prod_cons]
    linarith [ih hys hl, merge_angles ht hx h1 h]

theorem spread_angles (ht : 0 < t) (hc : 1 ≤ C) (hy : 1 ≤ y)
    (h : t * (C*y) < 1) :
    arctan C - arctan t ≤ arctan (C*y) - arctan (t*y) := by
  have ht1 : t < 1 := lt_of_le_of_lt
    (by nlinarith [one_le_mul_of_one_le_of_one_le hc hy]) h
  have hC : 0 < C := by linarith
  have hY : 0 < y := by linarith
  have h1 : C * (-t) < 1 := by nlinarith
  have h2 : C*y * (-(t*y)) < 1 := by
    have : 0 < C*y*(t*y) := by positivity
    linarith
  rw [sub_eq_add_neg, sub_eq_add_neg, ← arctan_neg, ← arctan_neg,
    arctan_add h1, arctan_add h2, arctan_le_arctan_iff,
    div_le_div_iff₀ (by linarith : 0 < 1-C*(-t)) (by linarith : 0 < 1-C*y*(-(t*y)))]
  have he := mul_nonneg (sub_nonneg.mpr (ht1.le.trans hc))
    (mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h.le))
  linarith

/-- A check on children whose allowed ratios are t times their budgets.
This implication includes the strict angle bound, even for an empty row. -/
theorem row_angle (ht : 0 < t) (hc : 1 ≤ C)
    (ys : List ℝ) (hy : ∀ a ∈ ys, 1 ≤ a)
    (h : t * (C*ys.prod) < 1) (ha : ys.length * arctan t ≤ arctan C) :
    (ys.map fun a => arctan (t*a)).sum ≤ arctan (C*ys.prod) := by
  have hp := List.one_le_prod hy
  have hh : t * ys.prod < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith) ht.le) h
  linarith [concentrate ht ys hy hh, spread_angles ht hc hp h]

/-- Conditional zero and one sums of a complex subtree. -/
abbrev Msg := ℂ × ℂ

def ang (u : Msg) : ℝ := arctan ‖u.2 / u.1‖

def xor (a b : Msg) : Msg := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def join (a b : Msg) : Msg := (a.1 * b.1, a.2 * b.2)

lemma prod_lt {x y : ℝ} (hy : 0 ≤ y)
    (h : arctan x + arctan y < π/2) : x*y < 1 := by
  rcases hy.eq_or_lt with he | hp
  · simp [← he]
  by_contra! hge
  have hh := arctan_mono ((inv_le_iff_one_le_mul₀ hp).mpr hge)
  rw [arctan_inv_of_pos hp] at hh
  linarith

theorem xor_bound {a b : Msg} (ha : a.1 ≠ 0) (hb : b.1 ≠ 0)
    (hu : ang a + ang b < π/2) :
    (xor a b).1 ≠ 0 ∧ ang (xor a b) ≤ ang a + ang b := by
  let x := a.2 / a.1
  let y := b.2 / b.1
  have hxy : ‖x‖ * ‖y‖ < 1 := prod_lt (norm_nonneg y) hu
  have he : 1 - ‖x‖ * ‖y‖ ≤ ‖1 + x*y‖ := by
    have := norm_le_add_norm_add (1:ℂ) (x*y)
    rw [norm_one, norm_mul] at this
    linarith
  have hh : 0 < 1 - ‖x‖ * ‖y‖ := by linarith
  have hne : 1 + x*y ≠ 0 := norm_ne_zero_iff.mp (hh.trans_le he).ne'
  have heq : (xor a b).1 = (a.1*b.1) * (1+x*y) := by
    dsimp [xor, x, y]
    field_simp
  have ho : (xor a b).2 = (a.1*b.1) * (x+y) := by
    dsimp [xor, x, y]
    field_simp
    ring
  refine ⟨heq ▸ ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero ha hb) hne
  · change arctan ‖(xor a b).2 / (xor a b).1‖ ≤ arctan ‖x‖ + arctan ‖y‖
    rw [arctan_add hxy, ho, heq, mul_div_mul_left _ _ (mul_ne_zero ha hb),
      arctan_le_arctan_iff, norm_div]
    exact div_le_div₀ (by positivity) (norm_add_le _ _) hh he

/-- Each child records its number of bits other than its root. -/
abbrev Child := ℕ × Msg

def row : List Child → Msg
  | [] => (1,0)
  | a :: xs => xor a.2 (row xs)

def angleSum (xs : List Child) : ℝ := (xs.map fun a => ang a.2).sum

theorem row_bound (xs : List Child) (hn : ∀ a ∈ xs, a.2.1 ≠ 0)
    (h : angleSum xs < π/2) :
    (row xs).1 ≠ 0 ∧ ang (row xs) ≤ angleSum xs := by
  induction xs with
  | nil => simp [row, ang, angleSum]
  | cons a xs ih =>
    have ha : 0 ≤ ang a.2 := arctan_nonneg.mpr (norm_nonneg _)
    change ang a.2 + angleSum xs < π/2 at h
    obtain ⟨he, hu⟩ := ih (fun q hq => hn q (.tail _ hq)) (by linarith)
    obtain ⟨hp, hb⟩ := xor_bound (hn a (.head _)) he (by linarith)
    exact ⟨hp, hb.trans (add_le_add_right hu _)⟩

structure Caps (t : ℝ) (P : ℕ) (B : ℕ → ℝ) : Prop where
  pos : 0 < t
  one : ∀ s, 1 ≤ B s
  join : ∀ s n, B s * B n ≤ B (s+n)
  use : ∀ q ≤ P, q * arctan t ≤ arctan (B q)

variable {P : ℕ} {B : ℕ → ℝ}

theorem Caps.nonneg (hc : Caps t P B) (s : ℕ) : 0 ≤ B s :=
  zero_le_one.trans (hc.one s)

theorem Caps.mono (hc : Caps t P B) : Monotone B := by
  intro i j h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (le_mul_of_one_le_right (hc.nonneg _) (hc.one k)).trans (hc.join _ _)

def size (xs : List Child) : ℕ := xs.length + (xs.map Prod.fst).sum

def weights (B : ℕ → ℝ) (xs : List Child) := xs.map fun a => B a.1

theorem Caps.product (hc : Caps t P B) (xs : List Child) :
    (weights B xs).prod ≤ B (xs.map Prod.fst).sum := by
  induction xs with
  | nil => simpa [weights] using hc.one 0
  | cons a xs ih =>
    simp only [weights, List.map_cons, List.prod_cons, List.sum_cons]
    exact (mul_le_mul_of_nonneg_left ih (hc.nonneg _)).trans (hc.join _ _)

theorem Caps.row (hc : Caps t P B) (xs : List Child) (hq : xs.length ≤ P)
    (ht : t * B (size xs) < 1)
    (ih : ∀ a ∈ xs, a.2.1 ≠ 0 ∧ ‖a.2.2/a.2.1‖ ≤ t*B a.1) :
    (Forest.row xs).1 ≠ 0 ∧ ‖(Forest.row xs).2/(Forest.row xs).1‖ ≤ B (size xs) := by
  have hw : ∀ a ∈ weights B xs, 1 ≤ a := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact hc.one _
  have hb : B xs.length * (weights B xs).prod ≤ B (size xs) :=
    (mul_le_mul_of_nonneg_left (hc.product xs) (hc.nonneg _)).trans (hc.join _ _)
  have he := row_angle hc.pos (hc.one xs.length) (weights B xs) hw
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hc.pos.le) ht)
    (by simpa [weights] using hc.use _ hq)
  have hu : angleSum xs ≤ arctan (B (size xs)) := by
    apply le_trans _ (he.trans (arctan_mono hb))
    simp only [angleSum, weights, List.map_map, Function.comp_def]
    exact List.sum_le_sum (fun a ha => arctan_mono (ih a ha).2)
  obtain ⟨hn,ha⟩ := row_bound xs (fun a h => (ih a h).1)
    (hu.trans_lt (arctan_lt_pi_div_two _))
  exact ⟨hn, arctan_le_arctan_iff.mp (ha.trans hu)⟩

/-- A bit, with arbitrarily many rows attached one at a time.
The natural number counts all the bits except the root itself. -/
inductive Tree (t : ℝ) (P : ℕ) : ℕ → Msg → Prop
  | tip (z : ℂ) (h : ‖z‖ ≤ t) : Tree t P 0 (1,z)
  | graft {u : Msg} {s : ℕ} (ht : Tree t P s u)
      (xs : List Child) (hq : xs.length ≤ P)
      (hk : ∀ a ∈ xs, Tree t P a.1 a.2) :
      Tree t P (s + size xs) (join u (row xs))

theorem Tree.bound {s : ℕ} {u : Msg} (hu : Tree t P s u)
    (hc : Caps t P B) (h : t * B s < 1) :
    u.1 ≠ 0 ∧ ‖u.2/u.1‖ ≤ t * B s := by
  induction hu with
  | tip z hz =>
    simp only [ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and]
    exact hz.trans (le_mul_of_one_le_right hc.pos.le (hc.one 0))
  | @graft v i _ xs hq _ ih ihs =>
    have hsub : ∀ j ≤ i + size xs, t * B j < 1 :=
      fun j hj => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hc.mono hj) hc.pos.le) h
    obtain ⟨he,hv⟩ := ih (hsub i (by omega))
    have hrow := hc.row xs hq (hsub _ (by omega)) (fun a ha =>
      ihs a ha (hsub _ (by
        have hle : a.1 ≤ (xs.map Prod.fst).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
        unfold size
        omega)))
    refine ⟨mul_ne_zero he hrow.1, ?_⟩
    simp only [Forest.join, mul_div_mul_comm, norm_mul]
    apply le_trans (mul_le_mul hv hrow.2 (norm_nonneg _)
      (mul_nonneg hc.pos.le (hc.nonneg i)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.join _ _) hc.pos.le

/-- Nonvanishing of the sum of the two conditional weights for a tree
with s + 1 bits, row width at most P + 1, and arbitrary column weights. -/
theorem Tree.nonzero {s : ℕ} {u : Msg} (hu : Tree t P s u)
    (hc : Caps t P B) (h : t * B s < 1) : u.1 + u.2 ≠ 0 := by
  obtain ⟨he,hr⟩ := hu.bound hc h
  intro hz
  have hh := hr.trans_lt h
  rw [show u.2 = -u.1 by linear_combination hz, neg_div, div_self he,
    norm_neg, norm_one] at hh
  exact lt_irrefl _ hh

open Complex (I)

def embed (a : Pair) : Msg := ((a.1 : ℂ), I * a.2)

lemma embed_xor (a b : Pair) : xor (embed a) (embed b) = embed (xorPair a b) := by
  ext1 <;> simp [xor, embed, xorPair]
  · linear_combination (a.2 : ℂ)*b.2 * Complex.I_sq
  · ring

def leaves (t : ℝ) (q : ℕ) : List Child := List.replicate q (0, (1,I*t))

theorem leaves_polar (t : ℝ) (q : ℕ) :
    ∃ a : Pair, row (leaves t q) = embed a ∧ Polar a (q * arctan t) := by
  induction q with
  | zero =>
    exact ⟨(1,0), by simp [row, leaves, embed], 1, by norm_num, by simp⟩
  | succ q ih =>
    obtain ⟨a,he,ha⟩ := ih
    refine ⟨xorPair (1,t) a, ?_, ?_⟩
    · change row (List.replicate (q+1) _) = _
      rw [List.replicate_succ, row]
      change xor (embed (1,t)) (row (leaves t q)) = _
      rw [he, embed_xor]
    · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (polar_from_ratio (a := (1,t)) (x := t) (by norm_num)
        (by simp)).xor ha

def gain (t : ℝ) (q : ℕ) := tan (q * arctan t)

theorem leaves_formula (ht : 0 ≤ t) (q : ℕ) (hq : q * arctan t < π/2) :
    (row (leaves t q)).2 = I * gain t q * (row (leaves t q)).1 := by
  obtain ⟨a,he,ha⟩ := leaves_polar t q
  rw [he]
  have hu : |(q:ℝ) * arctan t| < π/2 := by
    rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) (arctan_nonneg.mpr ht))]
  simp only [embed, gain, (ha.ratio hu).2, Complex.ofReal_mul, mul_assoc]

theorem leaves_size (t : ℝ) (q : ℕ) : size (leaves t q) = q := by
  simp [size, leaves, List.map_replicate]

theorem star (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ ≤ t) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q ≤ P ∧ q * arctan t < π/2) :
    ∃ u, Tree t P qs.sum u ∧
      u.2 = z * I^qs.length * ((qs.map (gain t)).prod : ℝ) * u.1 := by
  induction qs with
  | nil => exact ⟨_, .tip z hz, by simp⟩
  | cons q qs ih =>
    obtain ⟨v,hv,he⟩ := ih (fun n hn => hq n (.tail _ hn))
    have hr := hq q (.head _)
    refine ⟨join v (row (leaves t q)), ?_, ?_⟩
    · rw [show (q::qs).sum = qs.sum + size (leaves t q) by rw [leaves_size, List.sum_cons, Nat.add_comm]]
      apply Tree.graft hv
      · simpa [leaves] using hr.1
      · intro a ha
        obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
        exact .tip _ (by simp [Real.norm_eq_abs, abs_of_nonneg ht])
    · simp only [join, he, leaves_formula ht q hr.2, List.length_cons, pow_succ,
        List.map_cons, List.prod_cons, Complex.ofReal_mul]
      ring

/-- At the equality for a list of full or partial arms, a star attains
a zero. The phase of its central bit is chosen by the number of arms. -/
theorem star_zero (ht : 0 ≤ t) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q ≤ P ∧ q * arctan t < π/2)
    (h : t * (qs.map (gain t)).prod = 1) :
    ∃ u, Tree t P qs.sum u ∧ u.1 + u.2 = 0 := by
  let z := -(t : ℂ) / I^qs.length
  have hz : ‖z‖ ≤ t := by simp [z, norm_pow, Real.norm_eq_abs, abs_of_nonneg ht]
  obtain ⟨u,hu,he⟩ := star ht z hz qs hq
  have hh : (t : ℂ) * ((qs.map (gain t)).prod : ℝ) = 1 := by exact_mod_cast h
  refine ⟨u,hu,?_⟩
  rw [he, show z * I^qs.length = -(t:ℂ) from
    div_mul_cancel₀ _ (pow_ne_zero _ Complex.I_ne_zero), neg_mul, hh]
  ring

/-- Moving a unit of angle towards the larger group increases the
product of the two gains once both gains exceed one. -/
theorem gain_move {a b d e : ℝ} (hd : 0 ≤ d) (hda : d ≤ a) (hab : a ≤ b)
    (hbe : b ≤ e) (he : e < π/2) (hs : d+e = a+b)
    (ha : π/4 ≤ a) :
    tan a * tan b ≤ tan e * tan d := by
  have hp := Real.pi_pos
  have hd' := cos_pos_of_mem_Ioo (show d ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  have he' := cos_pos_of_mem_Ioo (show e ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith, he⟩)
  have ha' := cos_pos_of_mem_Ioo (show a ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  have hb' := cos_pos_of_mem_Ioo (show b ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith, by linarith⟩)
  have hc : cos (e+d) = cos (b+a) := by congr 1; linarith
  have hi : cos (e-d) ≤ cos (b-a) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hu : cos (b+a) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  simp only [tan_eq_sin_div_cos, div_mul_div_comm]
  rw [div_le_div_iff₀ (mul_pos ha' hb') (mul_pos he' hd')]
  have hj := mul_nonpos_of_nonpos_of_nonneg hu (sub_nonneg.mpr hi)
  rw [cos_add, cos_sub, cos_sub] at hj
  rw [cos_add, cos_add] at hc
  linear_combination hj / 2 + (cos b * cos a + sin b * sin a) * hc / 2

def clipped (t : ℝ) (q : ℕ) := max 1 (gain t q)

def budget (t : ℝ) (P n : ℕ) := clipped t P ^ (n / P) * clipped t (n % P)

lemma clipped_one (t : ℝ) (q : ℕ) : 1 ≤ clipped t q := le_max_left _ _

lemma gain_atan (ht : 0 < t) (hθ : P * arctan t < π/2) {k : ℕ} (hk : k ≤ P) :
    arctan (gain t k) = k * arctan t := by
  apply arctan_tan
  · have := mul_nonneg (Nat.cast_nonneg k) (arctan_pos.mpr ht).le
    linarith [Real.pi_pos]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
      (arctan_pos.mpr ht).le) hθ

lemma clipped_mono (ht : 0 < t) (hθ : P * arctan t < π/2)
    {k l : ℕ} (hk : k ≤ l) (hl : l ≤ P) : clipped t k ≤ clipped t l := by
  apply max_le_max le_rfl
  rw [← arctan_le_arctan_iff, gain_atan ht hθ (hk.trans hl), gain_atan ht hθ hl]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (arctan_pos.mpr ht).le

theorem clipped_pair (ht : 0 < t) (hθ : P * arctan t < π/2)
    {i j : ℕ} (hi : i < P) (hj : j < P) :
    clipped t i * clipped t j ≤ budget t P (i+j) := by
  wlog hij : i ≤ j generalizing i j
  · rw [mul_comm, Nat.add_comm]
    exact this hj hi (by omega)
  have hh : clipped t j ≤ budget t P (i+j) := by
    unfold budget
    by_cases h : i+j < P
    · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, pow_zero, one_mul]
      exact clipped_mono ht hθ (by omega) h.le
    · have hq : (i+j)/P = 1 ∧ (i+j)%P = i+j-P := by
        apply (Nat.div_mod_unique (by omega : 0 < P)).mpr
        rw [mul_one]
        omega
      rw [hq.1, pow_one]
      exact (clipped_mono ht hθ hj.le le_rfl).trans
        (le_mul_of_one_le_right (zero_le_one.trans (clipped_one _ _)) (clipped_one _ _))
  rcases le_or_gt (gain t i) 1 with h | h
  · rwa [clipped, max_eq_left h, one_mul]
  have h0 := arctan_pos.mpr ht
  have hp : π/4 < i * arctan t := by
    rw [← arctan_one, ← gain_atan ht hθ hi.le]
    exact arctan_strictMono h
  have hij' : i * arctan t ≤ j * arctan t :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) h0.le
  have hl : P ≤ i+j := by
    by_contra! hlt
    have := mul_le_mul_of_nonneg_right (show ((i+j:ℕ):ℝ) ≤ P by exact_mod_cast hlt.le) h0.le
    rw [Nat.cast_add, add_mul] at this
    linarith
  have hq : (i+j)/P = 1 ∧ (i+j)%P = i+j-P := by
    apply (Nat.div_mod_unique (by omega : 0 < P)).mpr
    rw [mul_one]
    omega
  have hk : gain t i ≤ gain t j := by
    rwa [← arctan_le_arctan_iff, gain_atan ht hθ hi.le, gain_atan ht hθ hj.le]
  rw [budget, hq.1, hq.2, pow_one, clipped, max_eq_right h.le,
    clipped, max_eq_right (h.le.trans hk)]
  apply le_trans _ (mul_le_mul (le_max_right _ _) (le_max_right _ _)
    (tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg (Nat.cast_nonneg _) h0.le)
      (le_trans (mul_le_mul_of_nonneg_right
        (show ((i+j-P:ℕ):ℝ) ≤ P by exact_mod_cast (show i+j-P ≤ P by omega)) h0.le) hθ.le))
    (zero_le_one.trans (clipped_one _ _)))
  apply gain_move (mul_nonneg (Nat.cast_nonneg _) h0.le) _ hij' _ hθ _ hp.le
  · exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i+j-P ≤ i by omega)) h0.le
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) h0.le
  · rw [Nat.cast_sub hl, Nat.cast_add]
    ring

theorem budget_caps (ht : 0 < t) (hP : 0 < P) (hθ : P * arctan t < π/2) :
    Caps t P (budget t P) where
  pos := ht
  one n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (clipped_one _ _)) (clipped_one _ _)
  join a b := by
    have h := clipped_pair ht hθ (Nat.mod_lt a hP) (Nat.mod_lt b hP)
    have hq : (a+b)/P = (a/P+b/P)+(a%P+b%P)/P := by
      conv_lhs => rw [Nat.add_div hP]
      conv_rhs => rw [Nat.add_div hP, Nat.mod_mod, Nat.mod_mod,
        Nat.div_eq_of_lt (Nat.mod_lt a hP), Nat.div_eq_of_lt (Nat.mod_lt b hP)]
      simp
    rw [budget, budget, budget, hq, Nat.add_mod, mul_mul_mul_comm,
      ← pow_add, pow_add (clipped t P) (a/P+b/P), mul_assoc]
    exact mul_le_mul_of_nonneg_left h (zero_le_one.trans (one_le_pow₀ (clipped_one _ _)))
  use q hq := by
    rw [← gain_atan ht hθ hq]
    apply arctan_mono
    apply le_trans (show gain t q ≤ clipped t q from le_max_right _ _)
    rcases hq.eq_or_lt with rfl | hl
    · simp [budget, Nat.div_self hP, clipped, gain]
    · rw [budget, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, pow_zero, one_mul]

/-- The closed-form bound on the number, sizes and weights of the checks
in a forest. No hypothesis on the number of checks per bit is needed. -/
theorem forest_radius {n s : ℕ} {u : Msg} (hu : Tree t P s u)
    (ht : 0 < t) (hP : 0 < P) (hθ : P * arctan t < π/2)
    (hn : s ≤ n) (h : t * budget t P n < 1) : u.1 + u.2 ≠ 0 := by
  have hc := budget_caps ht hP hθ
  exact hu.nonzero hc ((mul_le_mul_of_nonneg_left (hc.mono hn) ht.le).trans_lt h)

/-- The upper bound from the optimal grouping is attained. Omit a
leftover group if its gain is too small. -/
theorem forest_sharp {n : ℕ} (ht : 0 < t) (hP : 0 < P)
    (hθ : P * arctan t < π/2) (hfull : 1 ≤ gain t P)
    (h : t * budget t P n = 1) :
    ∃ s ≤ n, ∃ u, Tree t P s u ∧ u.1 + u.2 = 0 := by
  have hm := Nat.mod_lt n hP
  let qs := List.replicate (n/P) P
  have hs : qs.sum = P * (n/P) := by simp [qs, List.sum_replicate, Nat.mul_comm]
  have hg : (qs.map (gain t)).prod = clipped t P ^ (n/P) := by
    simp [qs, List.map_replicate, List.prod_replicate, clipped, max_eq_right hfull]
  have hq : ∀ q ∈ qs, q ≤ P ∧ q * arctan t < π/2 := by
    intro q hq
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hq
    exact ⟨le_rfl,hθ⟩
  rcases le_total (gain t (n%P)) 1 with hleft | hleft
  · refine ⟨qs.sum, ?_, star_zero ht.le qs hq ?_⟩
    · rw [hs, Nat.mul_comm]
      exact Nat.div_mul_le_self n P
    · rw [hg]
      rw [budget, show clipped t (n%P) = 1 from max_eq_left hleft, mul_one] at h
      exact h
  · have hh : (n%P : ℕ) * arctan t < π/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le) (arctan_pos.mpr ht).le).trans_lt hθ
    refine ⟨(n%P :: qs).sum, ?_, star_zero ht.le (n%P :: qs) ?_ ?_⟩
    · rw [List.sum_cons, hs, Nat.mod_add_div]
    · intro q hqq
      rcases List.mem_cons.mp hqq with he | hm'
      · subst q
        exact ⟨hm.le, hh⟩
      · exact hq _ hm'
    · rw [List.map_cons, List.prod_cons, hg, mul_comm (gain t _),
        ← max_eq_right hleft]
      exact h

end Forest

end FourierInference.Transition
