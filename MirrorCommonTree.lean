import MirrorCommonEndpoints
import Mathlib.Tactic.NormNum

namespace MirrorMarkov.Mutation
open Polynomial

abbrev ZP := Polynomial ℤ

noncomputable def p2 : ZP := 1 + X
noncomputable def p5 : ZP := 1 + 2*X + 2*X^2

/-- true is a right mutation, which flips the incoming sign. -/
def positive : List Bool → Bool
  | [] => true
  | false :: w => positive w
  | true :: w => !(positive w)

def exponent (s : Bool) (a c : ZP) : ℕ :=
  c.natDegree - a.natDegree + (if s then 1 else 0) - (if s then 0 else 1)

inductive Realizes : List Bool → ZP → ZP → ZP → Prop where
  | root : Realizes [] 1 p2 p5
  | left {w a b c d} : Realizes w a b c →
      d * b.reverse = shiftedNorm c + X^(exponent (positive (false::w)) a c) * shiftedNorm a →
      Realizes (false :: w) a c d
  | right {w a b c d} : Realizes w a b c →
      d * a.reverse = shiftedNorm c + X^(exponent (positive (true::w)) b c) * shiftedNorm b →
      Realizes (true :: w) b c d

def Good (a b c : ZP) : Prop :=
  endpoints a ∧ endpoints b ∧ endpoints c ∧
  a.natDegree < c.natDegree ∧ b.natDegree < c.natDegree ∧
  0 < a.eval 1 ∧ 0 < b.eval 1 ∧ 0 < c.eval 1

private theorem bounded (s : Bool) {a c : ZP} (h : a.natDegree < c.natDegree) :
    2*a.natDegree + exponent s a c ≤ 2*c.natDegree := by
  cases s <;> simp [exponent] <;> omega

private theorem extend {a b c d : ZP} (h : Good a b c)
    (s : Bool)
    (hm : d*b.reverse = shiftedNorm c + X^(exponent s a c) * shiftedNorm a) :
    Good a c d := by
  rcases h with ⟨ha,hb,hc,had,hbd,ha1,hb1,hc1⟩
  have hs := bounded s had
  have he := mutation_preserves_endpoints ha hb hc _ hs hm
  have hd := mutation_degree ha hb hc _ hs hm
  have hcd : c.natDegree < d.natDegree := by omega
  exact ⟨ha,hc,he,had.trans hcd,hcd,ha1,hc1,mutation_positive_at_one hb1 hc1 _ hm⟩

private theorem base : Good 1 p2 p5 := by
  have h2 : p2.natDegree = 1 := by
    unfold p2
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simp
  have h5c : (2 * X^2 : ZP).natDegree = 2 := by
    change (C (2:ℤ) * X^2 : ZP).natDegree = 2
    rw [natDegree_C_mul (by decide), natDegree_X_pow]
  have h5a : (1+2*X : ZP).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    have h : (2 * X : ZP).natDegree = 1 := by
      change (C (2:ℤ) * X : ZP).natDegree = 1
      rw [natDegree_C_mul (by decide), natDegree_X]
    simp [h]
  have h5 : p5.natDegree = 2 := by
    unfold p5
    rw [natDegree_add_eq_right_of_natDegree_lt ((h5a.trans_lt (by decide)).trans_le h5c.ge), h5c]
  have e2 : endpoints p2 := by
    constructor
    · simp [p2]
    · rw [leadingCoeff,h2]
      simp [p2, coeff_one]
  have e5 : endpoints p5 := by
    constructor
    · simp [p5, coeff_add, coeff_zero_eq_eval_zero]
    · rw [leadingCoeff,h5]
      unfold p5
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (h5a.trans_lt (by decide)), zero_add]
      change 0 < (C (2:ℤ) * X^2 : ZP).coeff 2
      rw [coeff_C_mul, coeff_X_pow]
      decide
  refine ⟨by simp [endpoints],e2,e5,?_,?_,by simp,?_,?_⟩
  · simp [h5]
  · simp [h2,h5]
  · norm_num [p2]
  · norm_num [p5]

theorem all_realizations_good {w : List Bool} {a b c : ZP}
    (h : Realizes w a b c) : Good a b c := by
  induction h with
  | root => exact base
  | left _ hm ih => exact extend ih _ hm
  | right _ hm ih =>
    rcases ih with ⟨ha,hb,hc,had,hbd,ha1,hb1,hc1⟩
    exact extend ⟨hb,ha,hc,hbd,had,hb1,ha1,hc1⟩ _ hm

#print axioms all_realizations_good
end MirrorMarkov.Mutation
