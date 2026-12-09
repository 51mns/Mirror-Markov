import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith

/-! # Real polynomials with all nonzero roots in the open left half-plane

For a real polynomial positive at 1, every coefficient is nonnegative.
If its constant coefficient is nonzero, all coefficients through its degree
are strictly positive. The proof divides off a real linear or real conjugate
quadratic factor and inducts on the degree. A zero root gives a factor X.
-/

open Polynomial
namespace MirrorMarkov.Hurwitz

private def PosCoeffs (p : ℝ[X]) : Prop :=
  ∀ n ≤ p.natDegree, 0 < p.coeff n

private def NonnegCoeffs (p : ℝ[X]) : Prop :=
  ∀ n, 0 ≤ p.coeff n

private theorem nonneg_of_pos {p : ℝ[X]} (hp : PosCoeffs p) : NonnegCoeffs p := by
  intro n
  by_cases h : n ≤ p.natDegree
  · exact (hp n h).le
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge h)]

private theorem mul_nonneg_coeff {p q : ℝ[X]} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p * q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp ij.1) (hq ij.2)

private theorem mul_pos_coeff {p q : ℝ[X]} (hp : PosCoeffs p) (hq : PosCoeffs q)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) : PosCoeffs (p * q) := by
  intro n hn
  rw [natDegree_mul hp0 hq0] at hn
  rw [coeff_mul]
  apply Finset.sum_pos'
  · intro ij _
    exact mul_nonneg (nonneg_of_pos hp ij.1) (nonneg_of_pos hq ij.2)
  · let i := min n p.natDegree
    let j := n - i
    have hi : i ≤ p.natDegree := Nat.min_le_right _ _
    have hi' : i ≤ n := Nat.min_le_left _ _
    have hj : j ≤ q.natDegree := by dsimp [i,j]; omega
    refine ⟨(i,j), ?_, mul_pos (hp i hi) (hq j hj)⟩
    exact Finset.mem_antidiagonal.2 (by show i + (n-i) = n; omega)

private theorem factors {p : ℝ[X]} (hp : 0 < p.natDegree)
    (hroots : ∀ z : ℂ, z ≠ 0 → aeval z p = 0 → z.re < 0) :
    ∃ f : ℝ[X], f ∣ p ∧ 0 < f.natDegree ∧ 0 < f.eval 1 ∧ NonnegCoeffs f ∧
      (f.coeff 0 ≠ 0 → PosCoeffs f) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (natDegree_pos_iff_degree_pos.mp hp).ne'
  by_cases h0 : z = 0
  · refine ⟨X, ?_, by simp, by simp, ?_, ?_⟩
    · rw [X_dvd_iff]
      rw [h0] at hz
      simpa [aeval_def] using hz
    · intro n
      rw [coeff_X]
      split <;> norm_num
    · simp
  have hzre := hroots z h0 hz
  by_cases hi : z.im = 0
  · let r := z.re
    have zeq : z = (r : ℂ) := Complex.ext (by simp [r]) (by simpa using hi)
    have hr : p.IsRoot r := by
      rw [zeq] at hz
      erw [aeval_ofReal] at hz
      exact RCLike.ofReal_eq_zero.mp hz
    have hpcoef : PosCoeffs (X - C r) := by
      intro n hn
      rw [natDegree_X_sub_C] at hn
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · simpa [coeff_X, r] using neg_pos.mpr hzre
      · norm_num [coeff_X]
    exact ⟨X - C r, dvd_iff_isRoot.mpr hr, by simp, by simp; linarith [show r < 0 from hzre],
      nonneg_of_pos hpcoef, fun _ => hpcoef⟩
  · let f : ℝ[X] := X^2 - C (2*z.re) * X + C (‖z‖^2)
    have fd : f.natDegree = 2 := by
      dsimp [f]
      compute_degree!
    have zn : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hpcoef : PosCoeffs f := by
      intro n hn
      rw [fd] at hn
      rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
      · simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
        exact pow_pos zn 2
      · simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
        linarith
      · simp only [f, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
    exact ⟨f, p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi, by rw [fd]; decide,
      by simp [f]; nlinarith [sq_nonneg ‖z‖], nonneg_of_pos hpcoef, fun _ => hpcoef⟩

private theorem both (p : ℝ[X]) (h1 : 0 < p.eval 1)
    (hroots : ∀ z : ℂ, z ≠ 0 → aeval z p = 0 → z.re < 0) :
    NonnegCoeffs p ∧ (p.coeff 0 ≠ 0 → PosCoeffs p) := by
  generalize hd : p.natDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases h : d = 0
    · have he : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (hd.trans h)
      have hpcoef : PosCoeffs p := by
        intro n hn
        rw [hd, h] at hn
        have hn' : n = 0 := Nat.eq_zero_of_le_zero hn
        subst n
        calc
          0 < p.eval 1 := h1
          _ = p.coeff 0 := by conv_lhs => rw [he]; simp
      exact ⟨nonneg_of_pos hpcoef, fun _ => hpcoef⟩
    have hdeg : 0 < p.natDegree := hd.symm ▸ Nat.pos_of_ne_zero h
    obtain ⟨f,⟨q,hpq⟩,hfdeg,hfe,hfn,hfp⟩ := factors hdeg hroots
    have hq_eval : 0 < q.eval 1 := by
      rw [hpq, eval_mul] at h1
      exact pos_of_mul_pos_right h1 hfe.le
    have hp0 : p ≠ 0 := by intro he; simp [he] at h1
    have hf0 : f ≠ 0 := by intro he; simp [he] at hfe
    have hq0 : q ≠ 0 := by intro he; simp [he] at hq_eval
    have hqdeg : q.natDegree < d := by
      rw [← hd,hpq,natDegree_mul hf0 hq0]; omega
    have hqroots (z : ℂ) (hz0 : z ≠ 0) (hzq : aeval z q = 0) : z.re < 0 := by
      apply hroots z hz0
      rw [hpq,map_mul,hzq,mul_zero]
    obtain ⟨hqn,hqp⟩ := ih q.natDegree hqdeg q hq_eval hqroots rfl
    refine ⟨hpq ▸ mul_nonneg_coeff hfn hqn, ?_⟩
    intro hc
    rw [hpq,mul_coeff_zero] at hc
    rw [hpq]
    exact mul_pos_coeff (hfp (left_ne_zero_of_mul hc)) (hqp (right_ne_zero_of_mul hc)) hf0 hq0

/-- Zero roots are allowed; all nonzero roots must have strictly negative real part. -/
theorem coeff_nonneg_of_nonzero_roots_left (p : ℝ[X]) (h1 : 0 < p.eval 1)
    (hroots : ∀ z : ℂ, z ≠ 0 → aeval z p = 0 → z.re < 0) (n : ℕ) :
    0 ≤ p.coeff n :=
  (both p h1 hroots).1 n

/-- A real polynomial positive at 1, with a nonzero constant term and all roots
    in the open left half-plane, has strictly positive coefficients up to its degree. -/
theorem coeff_pos_of_nonzero_roots_left (p : ℝ[X]) (h1 : 0 < p.eval 1) (h0 : p.coeff 0 ≠ 0)
    (hroots : ∀ z : ℂ, z ≠ 0 → aeval z p = 0 → z.re < 0) (n : ℕ) (hn : n ≤ p.natDegree) :
    0 < p.coeff n :=
  (both p h1 hroots).2 h0 n hn

#print axioms coeff_nonneg_of_nonzero_roots_left
#print axioms coeff_pos_of_nonzero_roots_left
end MirrorMarkov.Hurwitz
