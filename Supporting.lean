import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic

/-!
Two supporting lemmas, not the full statements of repaired 6.1 or 6.3.
-/
namespace MirrorMarkov

/-- Norm-exchange identity behind the corrected fixed-branch invariant.
    Here u = q^s, v = q^(-s); m, p, prior, next denote squared entries. -/
theorem fixed_branch_cross_identity {R : Type*} [CommRing R]
    (m p prior next u v : R)
    (reciprocal : u*v = 1)
    (exchange : next*prior = m^2 + (u+v)*m*p + p^2) :
    (m+u*next+v*p)*prior = (u*m+p)*(m+u*p+v*prior) := by
  linear_combination u * exchange + (m*p-m*prior) * reciprocal

/-- The proposed norm leading coefficient distinguishes admissible Farey labels.
    The all-path leading coefficient formula and path/label correspondence
    are separate obligations, not hypotheses proved here. -/
theorem farey_fingerprint_injective (a b c d : ℕ)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hab : a ≤ b) (hcd : c ≤ d)
    (he : 2^(b-a) * 3^(a-1) = 2^(d-c) * 3^(c-1)) :
    a = c ∧ b = d := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have f := congrArg Nat.factorization he
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide) : 2^(b-a) ≠ 0) (pow_ne_zero _ (by decide) : 3^(a-1) ≠ 0),
      Nat.factorization_mul (pow_ne_zero _ (by decide) : 2^(d-c) ≠ 0) (pow_ne_zero _ (by decide) : 3^(c-1) ≠ 0),
      h2.factorization_pow, h3.factorization_pow, h2.factorization_pow, h3.factorization_pow] at f
  have fb := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have fa := congrArg (fun g : ℕ →₀ ℕ => g 3) f
  have eb : b-a = d-c := by simpa [Finsupp.single_apply] using fb
  have ea : a-1 = c-1 := by simpa [Finsupp.single_apply] using fa
  omega

#print axioms fixed_branch_cross_identity
#print axioms farey_fingerprint_injective

end MirrorMarkov
