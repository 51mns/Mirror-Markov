import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The squared-entry half-plane lemma used for the proposed proofs of
Mirror Markov §6.1 (corrected sign) and §6.2. No positivity of mirror
coefficients is claimed in this file. The tree computes squared-entry
values at a fixed complex input, not polynomial lifts.
-/
namespace MirrorMarkov.HalfPlane

def shift (x p : ℂ) : ℂ := 3 * (x + 1) * p - x
def err (x : ℂ) : ℂ := -x * (x + 2)
def threshold (x : ℂ) : ℂ := 2 - x ^ 2
def mutate (x a c b : ℂ) : ℂ := 3 * (x + 1) * a * c - x * (a + c) - b

theorem shifted_mutation (x a c b : ℂ) :
    shift x (mutate x a c b) = shift x a * shift x c - shift x b + err x := by
  unfold shift mutate err
  ring

def good (x a b c : ℂ) : Prop :=
    3 ≤ ‖shift x a‖ ∧ 3 ≤ ‖shift x b‖ ∧
    ‖shift x a‖ < ‖shift x c‖ ∧ ‖shift x b‖ < ‖shift x c‖ ∧
    ‖err x‖ < ‖shift x c‖ ∧ ‖x‖ < ‖shift x c‖ ∧
    ‖threshold x‖ < ‖shift x c‖

private theorem base (x : ℂ) (hx : 0 ≤ x.re) : good x 1 1 (x + 2) := by
  have s1 : ‖shift x 1‖ ^ 2 = 4 * (x.re ^ 2 + x.im ^ 2) + 12 * x.re + 9 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold shift
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have s2 : ‖shift x (x + 2)‖ ^ 2 =
      9 * (x.re ^ 2 + x.im ^ 2)^2 + 48 * x.re * (x.re ^ 2 + x.im ^ 2) +
      100 * x.re^2 + 28 * x.im^2 + 96 * x.re + 36 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold shift
    simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have se : ‖err x‖ ^ 2 =
      (x.re ^ 2 + x.im ^ 2)^2 + 4*x.re*(x.re ^ 2 + x.im ^ 2) + 4*(x.re ^ 2 + x.im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold err
    simp [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have st : ‖threshold x‖ ^ 2 =
      (x.re ^ 2 + x.im ^ 2)^2 - 4*x.re^2 + 4*x.im^2 + 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold threshold
    simp [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have sx : ‖x‖ ^ 2 = x.re^2 + x.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have m : 0 ≤ x.re * (x.re ^ 2 + x.im ^ 2) :=
    mul_nonneg hx (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have sqlt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 < b^2) : a < b := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg ha hb)]
  have h1 : 3 ≤ ‖shift x 1‖ := by
    by_contra! h
    have hn := norm_nonneg (shift x 1)
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 3 + ‖shift x 1‖ by linarith)
    nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  have h2 : ‖shift x 1‖ < ‖shift x (x+2)‖ := by
    apply sqlt (norm_nonneg _) (norm_nonneg _)
    rw [s1, s2]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg (x.re^2+x.im^2)]
  refine ⟨h1,h1,h2,h2,?_,?_,?_⟩
  · apply sqlt (norm_nonneg _) (norm_nonneg _)
    rw [se, s2]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg (x.re^2+x.im^2)]
  · apply sqlt (norm_nonneg _) (norm_nonneg _)
    rw [sx, s2]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg (x.re^2+x.im^2)]
  · apply sqlt (norm_nonneg _) (norm_nonneg _)
    rw [st, s2]
    nlinarith [sq_nonneg x.re, sq_nonneg x.im, sq_nonneg (x.re^2+x.im^2)]

private theorem advance (x a b c : ℂ) (h : good x a b c) :
    good x a c (mutate x a c b) := by
  rcases h with ⟨ha, hb, hac, hbc, he, hx, ht⟩
  have tri : ‖shift x a * shift x c‖ ≤
      ‖shift x (mutate x a c b)‖ + (‖shift x b‖ + ‖err x‖) := by
    have h₁ := norm_add_le (shift x (mutate x a c b)) (shift x b - err x)
    have h₂ := norm_sub_le (shift x b) (err x)
    have eq : shift x (mutate x a c b) + (shift x b - err x) =
        shift x a * shift x c := by rw [shifted_mutation]; ring
    rw [eq] at h₁
    linarith
  rw [norm_mul] at tri
  have prod := mul_nonneg (sub_nonneg.mpr ha) (norm_nonneg (shift x c))
  have inc : ‖shift x c‖ < ‖shift x (mutate x a c b)‖ := by nlinarith
  exact ⟨ha, ha.trans hac.le, hac.trans inc, inc, he.trans inc, hx.trans inc, ht.trans inc⟩

def evalPath (x : ℂ) : List Bool → ℂ × ℂ × ℂ
  | [] => (1, 1, x + 2)
  | b :: bs =>
    let (a, d, c) := evalPath x bs
    if b then (d, c, mutate x d c a) else (a, c, mutate x a c d)

theorem all_paths_good (x : ℂ) (hx : 0 ≤ x.re) (p : List Bool) :
    let (a, b, c) := evalPath x p
    good x a b c := by
  induction p with
  | nil => exact base x hx
  | cons bit p ih =>
    cases h : evalPath x p with
    | mk a t =>
      cases t with
      | mk b c =>
        rw [h] at ih
        change good x a b c at ih
        cases bit
        · simpa [evalPath, h] using advance x a b c ih
        · have ih' : good x b a c :=
            ⟨ih.2.1, ih.1, ih.2.2.2.1, ih.2.2.1, ih.2.2.2.2⟩
          simpa [evalPath, h] using advance x b a c ih'

theorem squared_center_nonvanishing (x : ℂ) (hx : 0 ≤ x.re) (p : List Bool) :
    (evalPath x p).2.2 ≠ 0 := by
  have h := all_paths_good x hx p
  cases hp : evalPath x p with
  | mk a t =>
    cases t with
    | mk b c =>
      rw [hp] at h
      change good x a b c at h
      change c ≠ 0
      intro hc
      have hh : ‖x‖ < ‖shift x c‖ := h.2.2.2.2.2.1
      rw [hc] at hh
      simp [shift] at hh

theorem invariant_norm_numerator_nonvanishing
    (x : ℂ) (hx : 0 ≤ x.re) (p : List Bool) :
    3 * (evalPath x p).2.2 + x - 2 ≠ 0 := by
  have h := all_paths_good x hx p
  cases hp : evalPath x p with
  | mk a t =>
    cases t with
    | mk b c =>
      rw [hp] at h
      change good x a b c at h
      change 3*c+x-2 ≠ 0
      intro hc
      have he : 3*c = 2-x := by linear_combination hc
      have e : shift x c = threshold x := by
        unfold shift threshold
        calc
          3*(x+1)*c-x = (x+1)*(3*c)-x := by ring
          _ = 2-x^2 := by rw [he]; ring
      have hh : ‖threshold x‖ < ‖shift x c‖ := h.2.2.2.2.2.2
      rw [e] at hh
      exact (lt_irrefl _) hh

/-- If a mirror function has the supplied norm identity, no nonzero
    root can have nonnegative real part. This does not construct the lift. -/
theorem nonzero_roots_left (p : List Bool) (f : ℂ → ℂ)
    (lift : ∀ z : ℂ, z ≠ 0 →
      f z * f z⁻¹ = (evalPath (z + z⁻¹) p).2.2)
    (z : ℂ) (hz : z ≠ 0) (hr : f z = 0) : z.re < 0 := by
  by_contra! h
  have hpos : 0 ≤ (z + z⁻¹).re := by
    rw [Complex.add_re, Complex.inv_re]
    exact add_nonneg h (div_nonneg h (Complex.normSq_nonneg z))
  have e := lift z hz
  rw [hr, zero_mul] at e
  exact squared_center_nonvanishing _ hpos p e.symm

#print axioms all_paths_good
#print axioms invariant_norm_numerator_nonvanishing
#print axioms nonzero_roots_left
#print axioms squared_center_nonvanishing

end MirrorMarkov.HalfPlane
