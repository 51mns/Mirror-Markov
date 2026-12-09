import Mirror62Positive
import Mirror62Bridge
import MirrorCommonCorrespondence
import SquaredHalfPlane

/-!
Mirror Markov §6.2: transfer the checked half-plane result to integer
coefficients for a polynomial realization with its norm identity.
The norm identity is discharged separately by the mirror-to-squared-tree bridge.
-/
open Polynomial
namespace MirrorMarkov.Conjecture62

theorem eval_map_int_complex (p : Polynomial ℤ) (z : ℂ) :
    aeval z (p.map (Int.castRingHom ℝ)) =
      Polynomial.eval₂ (Int.castRingHom ℂ) z p := by
  rw [aeval_def, eval₂_map]
  congr 1

theorem eval_one_map_int_real (p : Polynomial ℤ) :
    (p.map (Int.castRingHom ℝ)).eval 1 = ((p.eval (1 : ℤ) : ℤ) : ℝ) := by
  rw [eval_map]
  simp [← Polynomial.eval₂_at_apply]

theorem coeff_pos_of_nonzero_roots_left (p : Polynomial ℤ) (h1 : 0 < p.eval 1)
    (h0 : p.coeff 0 ≠ 0) (roots : ∀ z : ℂ, z ≠ 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) z p = 0 → z.re < 0)
    (n : ℕ) (hn : n ≤ p.natDegree) : 0 < p.coeff n := by
  let r := p.map (Int.castRingHom ℝ)
  have hr1 : 0 < r.eval 1 := by
    change 0 < (p.map (Int.castRingHom ℝ)).eval 1
    rw [eval_one_map_int_real]
    exact_mod_cast h1
  have hr0 : r.coeff 0 ≠ 0 := by
    change (p.map (Int.castRingHom ℝ)).coeff 0 ≠ 0
    rw [coeff_map]
    change (↑(p.coeff 0) : ℝ) ≠ 0
    exact_mod_cast h0
  have hroot (z : ℂ) (hz : z ≠ 0) (h : aeval z r = 0) : z.re < 0 := by
    apply roots z hz
    exact (eval_map_int_complex p z).symm.trans h
  have hdeg : n ≤ r.natDegree := by
    dsimp [r]
    rw [natDegree_map_eq_of_injective (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))]
    exact hn
  have h := Hurwitz.coeff_pos_of_nonzero_roots_left r hr1 hr0 hroot n hdeg
  simpa [r] using h

theorem coefficients_of_mirror_center_with_norm {w : List Bool}
    {a b c : Polynomial ℤ} (realizes : Mutation.Realizes w a b c)
    (lift : ∀ z : ℂ, z ≠ 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) z c *
      Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ c =
      (HalfPlane.evalPath (z + z⁻¹) (w ++ [false])).2.2)
    (n : ℕ) (hn : n ≤ c.natDegree) : 0 < c.coeff n := by
  obtain ⟨_,_,hce,_,_,_,_,hc1⟩ := Mutation.all_realizations_good realizes
  exact coeff_pos_of_nonzero_roots_left c hc1 (ne_of_gt hce.1)
    (HalfPlane.nonzero_roots_left (w ++ [false])
      (fun z => Polynomial.eval₂ (Int.castRingHom ℂ) z c) lift) n hn


theorem coeff_nonneg_of_nonzero_roots_left (p : Polynomial ℤ) (h1 : 0 < p.eval 1)
    (roots : ∀ z : ℂ, z ≠ 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) z p = 0 → z.re < 0)
    (n : ℕ) : 0 ≤ p.coeff n := by
  let r := p.map (Int.castRingHom ℝ)
  have hr1 : 0 < r.eval 1 := by
    change 0 < (p.map (Int.castRingHom ℝ)).eval 1
    rw [eval_one_map_int_real]
    exact_mod_cast h1
  have hroot (z : ℂ) (hz : z ≠ 0) (h : aeval z r = 0) : z.re < 0 := by
    apply roots z hz
    exact (eval_map_int_complex p z).symm.trans h
  have h := Hurwitz.coeff_nonneg_of_nonzero_roots_left r hr1 hroot n
  simpa [r] using h

def PositiveCoefficients (p : Polynomial ℤ) : Prop :=
  ∀ n ≤ p.natDegree, 0 < p.coeff n


theorem initial_one_positive : PositiveCoefficients 1 := by
  intro n hn
  have hn0 : n = 0 := by simpa using hn
  subst n
  simp

theorem initial_p2_positive : PositiveCoefficients Mutation.p2 := by
  intro n hn
  have hdeg : Mutation.p2.natDegree = 1 := by
    unfold Mutation.p2
    rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp
  rw [hdeg] at hn
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · norm_num [Mutation.p2, coeff_X, coeff_one]
  · norm_num [Mutation.p2, coeff_X, coeff_one]

theorem all_mirror_coefficients_with_norm
    (lift : ∀ {w : List Bool} {a b c : Polynomial ℤ}, Mutation.Realizes w a b c →
      ∀ z : ℂ, z ≠ 0 →
      Polynomial.eval₂ (Int.castRingHom ℂ) z c *
      Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ c =
      (HalfPlane.evalPath (z + z⁻¹) (w ++ [false])).2.2)
    {w : List Bool} {a b c : Polynomial ℤ} (h : Mutation.Realizes w a b c) :
    PositiveCoefficients a ∧ PositiveCoefficients b ∧ PositiveCoefficients c := by
  induction h with
  | root =>
      refine ⟨?_,?_,coefficients_of_mirror_center_with_norm .root (lift .root)⟩
      · exact initial_one_positive
      · exact initial_p2_positive
  | left h hm ih =>
      exact ⟨ih.1,ih.2.2,coefficients_of_mirror_center_with_norm (.left h hm) (lift (.left h hm))⟩
  | right h hm ih =>
      exact ⟨ih.2.1,ih.2.2,coefficients_of_mirror_center_with_norm (.right h hm) (lift (.right h hm))⟩


/-- Original mirror tree from the paper: the two initial triples followed
by every exact polynomial realization of a finite path rooted at (1,2,5).
Existence of a polynomial lift for each finite path is the paper's separate
Theorem 4.4, not a hypothesis of coefficient positivity for a given lift. -/
inductive OriginalNode : Polynomial ℤ → Polynomial ℤ → Polynomial ℤ → Prop
  | initial111 : OriginalNode 1 1 1
  | initial112 : OriginalNode 1 1 Mutation.p2
  | fromPath {w a b c} : Mutation.Realizes w a b c → OriginalNode a b c

/-- Conjecture 6.2: every coefficient from 0 to the degree of each integer
polynomial in the original mirror tree is strictly positive. -/
theorem original_conjecture_6_2 {a b c : Polynomial ℤ} (h : OriginalNode a b c) :
    PositiveCoefficients a ∧ PositiveCoefficients b ∧ PositiveCoefficients c := by
  cases h with
  | initial111 => exact ⟨initial_one_positive,initial_one_positive,initial_one_positive⟩
  | initial112 => exact ⟨initial_one_positive,initial_one_positive,initial_p2_positive⟩
  | fromPath h => exact all_mirror_coefficients_with_norm Mutation.actual_center_norm h

/-- Stronger center assertion: every complex root lies in the open left
half-plane; the nonzero constant coefficient excludes a root at zero. -/
theorem mirror_center_roots_left {w : List Bool} {a b c : Polynomial ℤ}
    (r : Mutation.Realizes w a b c) (z : ℂ)
    (hz : Polynomial.eval₂ (Int.castRingHom ℂ) z c = 0) : z.re < 0 := by
  have hnz (h : z = 0) : False := by
    rw [h,eval₂_at_zero] at hz
    have hconst := (Mutation.all_realizations_good r).2.2.1.1
    have hcz : c.coeff 0 = 0 := by
      change ((c.coeff 0 : ℤ) : ℂ) = 0 at hz
      exact_mod_cast hz
    exact (ne_of_gt hconst) hcz
  exact HalfPlane.nonzero_roots_left (w ++ [false])
    (fun z => Polynomial.eval₂ (Int.castRingHom ℂ) z c)
    (Mutation.actual_center_norm r) z hnz hz

/-- Nonnegativity used by the corrected §6.1 formula. The cleared norm
identity is enough: roots at 0 are permitted, and no division by x+1 is
needed to exclude a nonzero root in the right half-plane. -/
theorem corrected_coeff_nonneg_of_norm (p : Polynomial ℤ) (hp : 0 < p.eval 1)
    (w : List Bool)
    (normIdentity : ∀ z : ℂ, z ≠ 0 →
      let x := z + z⁻¹
      (x + 1) * (Polynomial.eval₂ (Int.castRingHom ℂ) z p *
        Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ p) =
        3 * (HalfPlane.evalPath x (w ++ [false])).2.2 + x - 2)
    (n : ℕ) : 0 ≤ p.coeff n := by
  apply coeff_nonneg_of_nonzero_roots_left p hp _ n
  intro z hz heval
  by_contra! hre
  have hx : 0 ≤ (z+z⁻¹).re := by
    rw [Complex.add_re,Complex.inv_re]
    exact add_nonneg hre (div_nonneg hre (Complex.normSq_nonneg z))
  have e := normIdentity z hz
  dsimp at e
  rw [heval,zero_mul,mul_zero] at e
  exact HalfPlane.invariant_norm_numerator_nonvanishing _ hx _ e.symm


open LaurentPolynomial
open scoped LaurentPolynomial

open scoped LaurentPolynomial in
/-- Abstract Laurent norm-to-positivity bridge used independently of the
    construction of the corrected integral fixed-branch polynomial. -/
theorem corrected_coeff_nonneg_of_laurent_norm (p m : Polynomial ℤ)
    (hp : 0 < p.eval 1) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (identity :
      (1 + (T s : ℤ[T;T⁻¹]) + T (-s)) * Mutation.N p =
        3 * Mutation.N m + T s + T (-s) - 2)
    (mNorm : ∀ z : ℂ, z ≠ 0 → 0 ≤ (z + z⁻¹).re →
      3 * (Polynomial.eval₂ (Int.castRingHom ℂ) z m *
        Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ m) + (z + z⁻¹) - 2 ≠ 0)
    (n : ℕ) : 0 ≤ p.coeff n := by
  apply coeff_nonneg_of_nonzero_roots_left p hp _ n
  intro z hz hroot
  by_contra! hre
  have hx : 0 ≤ (z+z⁻¹).re := by
    rw [Complex.add_re,Complex.inv_re]
    exact add_nonneg hre (div_nonneg hre (Complex.normSq_nonneg z))
  let u : ℂˣ := Units.mk0 z hz
  let f := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u
  have hplus : f (T 1) = z := by
    simp [f,u]
  have hminus : f (T (-1)) = z⁻¹ := by
    simp [f,u]
  have hEvalNorm (r : Polynomial ℤ) :
      f (Mutation.N r) = Polynomial.eval₂ (Int.castRingHom ℂ) z r *
        Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ r := by
    exact LaurentBridge.eval_norm (Int.castRingHom ℂ) u r
  have e := congrArg f identity
  simp only [map_mul,map_add,map_one,map_ofNat,map_sub,hEvalNorm,hroot,zero_mul,mul_zero] at e
  apply mNorm z hz hx
  rcases hs with eS | eS
  · rw [eS,hplus,hminus] at e
    linear_combination -e
  · rw [eS,neg_neg,hminus,hplus] at e
    linear_combination -e

def Occurs (m : Polynomial ℤ) : Prop :=
  m = 1 ∨ m = Mutation.p2 ∨ ∃ w a b, Mutation.Realizes w a b m

theorem occurs_of_realizes {w : List Bool} {a b c : Polynomial ℤ}
    (r : Mutation.Realizes w a b c) : Occurs a ∧ Occurs b ∧ Occurs c := by
  induction r with
  | root => exact ⟨Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr ⟨[],1,Mutation.p2,.root⟩)⟩
  | @left w a b c d h hm ih =>
      exact ⟨ih.1,ih.2.2,Or.inr (Or.inr ⟨false::w,a,c,.left h hm⟩)⟩
  | @right w a b c d h hm ih =>
      exact ⟨ih.2.1,ih.2.2,Or.inr (Or.inr ⟨true::w,b,c,.right h hm⟩)⟩

theorem occurs_norm_numerator_ne_zero {m : Polynomial ℤ} (h : Occurs m)
    (z : ℂ) (hz : z ≠ 0) (hx : 0 ≤ (z + z⁻¹).re) :
    3 * (Polynomial.eval₂ (Int.castRingHom ℂ) z m *
      Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ m) + (z + z⁻¹) - 2 ≠ 0 := by
  have hx' : 0 ≤ z.re + z.re / Complex.normSq z := by simpa [Complex.add_re] using hx
  rcases h with rfl | rfl | ⟨w,a,b,r⟩
  · intro he
    simp only [eval₂_one, mul_one] at he
    have e := congrArg Complex.re he
    simp [Complex.add_re,Complex.sub_re] at e
    linarith
  · intro he
    have hmul : z*z⁻¹ = 1 := mul_inv_cancel₀ hz
    have e : 4*((z + z⁻¹)+1) = 0 := by
      simp only [Mutation.p2,eval₂_one,eval₂_add,eval₂_X] at he
      linear_combination he - 3 * hmul
    have e' : (z + z⁻¹)+1 = 0 := (mul_eq_zero.mp e).resolve_left (by norm_num)
    have ere := congrArg Complex.re e'
    simp [Complex.add_re] at ere
    linarith
  · rw [Mutation.actual_center_norm r z hz]
    exact HalfPlane.invariant_norm_numerator_nonvanishing _ hx _

#print axioms corrected_coeff_nonneg_of_laurent_norm
#print axioms occurs_norm_numerator_ne_zero
#print axioms original_conjecture_6_2
#print axioms mirror_center_roots_left
#print axioms corrected_coeff_nonneg_of_norm
end MirrorMarkov.Conjecture62
