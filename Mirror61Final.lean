import MirrorCommonFixedBranch
import Mirror61Positive

open Polynomial
namespace Mirror61
open MirrorMarkov.Mutation

private theorem initial_center_degree : p5.natDegree = 2 := by
  have h5c : (2 * X^2 : ZP).natDegree = 2 := by
    change (C (2:ℤ) * X^2 : ZP).natDegree = 2
    rw [natDegree_C_mul (by decide), natDegree_X_pow]
  have h5a : (1+2*X : ZP).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    have h : (2 * X : ZP).natDegree = 1 := by
      change (C (2:ℤ) * X : ZP).natDegree = 1
      rw [natDegree_C_mul (by decide), natDegree_X]
    simp [h]
  unfold p5
  rw [natDegree_add_eq_right_of_natDegree_lt ((h5a.trans_lt (by decide)).trans_le h5c.ge), h5c]

private theorem center_degree_at_least_two {w a b c} (h : Realizes w a b c) :
    2 ≤ c.natDegree := by
  induction h with
  | root => exact initial_center_degree.ge
  | left h hs ih => exact ih.trans (all_realizations_good (.left h hs)).2.2.2.2.1.le
  | right h hs ih => exact ih.trans (all_realizations_good (.right h hs)).2.2.2.2.1.le

/-- The original `m(1) ≥ 5` bound implies the needed mirror degree
side condition: the only entries not created as centers are 1 and 1+q. -/
theorem degree_of_classical_at_least_five {m : ZP}
    (h : MirrorMarkov.Conjecture62.Occurs m) (hm : 5 ≤ m.eval 1) : 2 ≤ m.natDegree := by
  rcases h with rfl | rfl | ⟨w,a,b,H⟩
  · simp at hm
  · norm_num [p2] at hm
  · exact center_degree_at_least_two H

/-- Direct theorem on polynomial realizations of the original fixed-branch
mutation, with the corrected color sign and genuine consecutive triples. -/
theorem corrected_61_of_actual_fixed_branch {m : ZP} {p : ℕ → ZP} {w : List Bool}
    (start : BranchStart m (p 0) (p 1) w)
    (fixedClassical : 5 ≤ m.eval 1)
    (step : ∀ n, p (n+2)*(p n).reverse =
      shiftedNorm (p (n+1)) + X^(exponent (positive w) m (p (n+1)))*shiftedNorm m) :
    ∃ z : ZP,
      z.eval 1 = m.eval 1 ∧ (∀ n, 0 ≤ z.coeff n) ∧
      ∀ n, correctedCertificate m p (signed (positive w)) z n := by
  have mOccurs := (MirrorMarkov.Conjecture62.occurs_of_realizes start.realizes).1
  have hdeg := degree_of_classical_at_least_five mOccurs fixedClassical
  exact corrected_conjecture_6_1 (actual_fixed_branch start hdeg step) start.realizes

#print axioms corrected_61_of_actual_fixed_branch

end Mirror61
