import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Basic

/-! Laurent norm evaluations used by the Mirror Markov root-location bridge. -/
open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace MirrorMarkov.LaurentBridge

noncomputable section
variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Polynomial in x, expressed in the Laurent variable q by x = q + q⁻¹. -/
def subst : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (T 1 + T (-1))

theorem eval_invert (f : R →+* S) (u : Sˣ) (l : R[T;T⁻¹]) :
    LaurentPolynomial.eval₂ f u (LaurentPolynomial.invert l) =
      LaurentPolynomial.eval₂ f u⁻¹ l := by
  induction l using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n a => rw [map_mul, invert_C, invert_T, eval₂_C_mul_T,
      eval₂_C_mul_T, inv_zpow, zpow_neg]

theorem eval_norm (f : R →+* S) (u : Sˣ) (p : Polynomial R) :
    LaurentPolynomial.eval₂ f u
      (toLaurent p * LaurentPolynomial.invert (toLaurent p)) =
      Polynomial.eval₂ f u p * Polynomial.eval₂ f (↑(u⁻¹) : S) p := by
  rw [map_mul, eval_invert, eval₂_toLaurent, eval₂_toLaurent]

theorem eval_subst (f : R →+* S) (u : Sˣ) (P : Polynomial R) :
    LaurentPolynomial.eval₂ f u (subst P) =
      Polynomial.eval₂ f ((u : S) + (↑(u⁻¹) : S)) P := by
  change ((LaurentPolynomial.eval₂ f u).comp (subst : Polynomial R →+* _)) P =
    Polynomial.eval₂RingHom f ((u : S) + (↑(u⁻¹) : S)) P
  apply DFunLike.congr_fun
  apply Polynomial.ringHom_ext
  · intro r
    simp [subst, RingHom.comp_apply]
  · simp [subst, RingHom.comp_apply]

end

/-- A Laurent polynomial norm identity may be evaluated at any nonzero complex
    number, with inversion on the second copy. -/
theorem eval_complex_norm_identity {p P : Polynomial ℤ}
    (h : toLaurent p * LaurentPolynomial.invert (toLaurent p) = subst P)
    (z : ℂ) (hz : z ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom ℂ) z p *
      Polynomial.eval₂ (Int.castRingHom ℂ) z⁻¹ p =
      Polynomial.eval₂ (Int.castRingHom ℂ) (z + z⁻¹) P := by
  let u := Units.mk0 z hz
  have e:= congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u) h
  rw [eval_norm, eval_subst] at e
  exact e

#print axioms eval_complex_norm_identity
end MirrorMarkov.LaurentBridge
