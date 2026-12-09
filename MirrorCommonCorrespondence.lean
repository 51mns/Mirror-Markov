import MirrorCommonNorm
import Mirror62Bridge
import SquaredHalfPlane

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace MirrorMarkov.Mutation
open MirrorMarkov.LaurentBridge

noncomputable section
def sqP2 : ZP := X + 2
def sqP5 : ZP := 2 * X^2 + 6 * X + 5

def sqVertex : List Bool → ZP × ZP × ZP
  | [] => (1, sqP2, sqP5)
  | b :: w =>
      let (a,d,c) := sqVertex w
      if b then (d,c,sqMut X d a c) else (a,c,sqMut X a d c)

private theorem x_subst : subst (X : ZP) = x := by
  exact Polynomial.eval₂_X LaurentPolynomial.C _

theorem subst_mut (a b c : ZP) :
    subst (sqMut X a b c) = sqMut x (subst a) (subst b) (subst c) := by
  simp only [sqMut, map_mul, map_sub, map_add, map_ofNat, map_one, x_subst]

private theorem inverse_vars : (T 1 : LP) * T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add, Int.add_right_neg, T_zero]

private theorem base_norms :
    N (1 : ZP) = subst (1 : ZP) ∧ N p2 = subst sqP2 ∧ N p5 = subst sqP5 := by
  refine ⟨by simp [N], ?_, ?_⟩
  · unfold N p2 sqP2
    simp only [map_add, map_one, map_ofNat, toLaurent_X, invert_T, x_subst]
    unfold x
    linear_combination inverse_vars
  · unfold N p5 sqP5
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat, toLaurent_X, invert_T, x_subst]
    unfold x
    linear_combination (4*(T 1 + T (-1) + (T 1 : LP)*T (-1) + 1)) * inverse_vars

private theorem base_markov : Markov x (N 1) (N p2) (N p5) := by
  rw [base_norms.1, base_norms.2.1, base_norms.2.2]
  simp only [sqP2, sqP5, map_add, map_mul, map_pow, map_one, map_ofNat, x_subst, Markov]
  ring

private theorem Markov.swap {x a b c : LP} (h : Markov x a b c) :
    Markov x b a c := by
  unfold Markov at *
  linear_combination h

private theorem norm_mut {a b c d : ZP} (s : Bool)
    (hb : endpoints b) (hdeg : a.natDegree < c.natDegree)
    (hc : Markov x (N a) (N b) (N c))
    (hm : d*b.reverse = shiftedNorm c + X^(exponent s a c)*shiftedNorm a) :
    N d = sqMut x (N a) (N b) (N c) := by
  letI : NoZeroDivisors LP :=
    IsLocalization.noZeroDivisors (Submonoid.powers (X : ZP))
  apply mul_right_cancel₀ (N_ne_zero hb)
  rw [mutation_norm_exchange s hdeg hm, sq_exchange hc]

theorem all_realizations_norm_and_markov {w a b c} (h : Realizes w a b c) :
    (N a = subst (sqVertex w).1 ∧ N b = subst (sqVertex w).2.1 ∧
      N c = subst (sqVertex w).2.2) ∧ Markov x (N a) (N b) (N c) := by
  induction h with
  | root => exact ⟨base_norms, base_markov⟩
  | @left w a b c d h hm ih =>
    rcases ih with ⟨⟨ea,eb,ec⟩, mark⟩
    have g := all_realizations_good h
    have nd := norm_mut _ g.2.1 g.2.2.2.1 mark hm
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa [sqVertex] using ea
    · simpa [sqVertex] using ec
    · simpa [sqVertex, subst_mut, ← ea, ← eb, ← ec] using nd
    · rw [nd]
      exact sq_preserve mark
  | @right w a b c d h hm ih =>
    rcases ih with ⟨⟨ea,eb,ec⟩, mark⟩
    have g := all_realizations_good h
    have nd := norm_mut _ g.1 g.2.2.2.2.1 mark.swap hm
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · simpa [sqVertex] using eb
    · simpa [sqVertex] using ec
    · simpa [sqVertex, subst_mut, ← ea, ← eb, ← ec] using nd
    · rw [nd]
      exact sq_preserve mark.swap

theorem all_realizations_norm {w a b c} (h : Realizes w a b c) :
    N a = subst (sqVertex w).1 ∧ N b = subst (sqVertex w).2.1 ∧
      N c = subst (sqVertex w).2.2 :=
  (all_realizations_norm_and_markov h).1

open MirrorMarkov.HalfPlane in
theorem sqVertex_eval (w : List Bool) (z : ℂ) :
    (let v := sqVertex w
     (eval₂ (Int.castRingHom ℂ) z v.1, eval₂ (Int.castRingHom ℂ) z v.2.1,
      eval₂ (Int.castRingHom ℂ) z v.2.2)) = evalPath z (w ++ [false]) := by
  induction w with
  | nil =>
    simp only [sqVertex, sqP2, sqP5, eval₂_one, eval₂_add, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_ofNat, List.nil_append, evalPath, mutate, Bool.false_eq_true,
      if_false]
    congr 1
    apply Prod.ext
    · rfl
    · ring
  | cons b w ih =>
    rcases hv : sqVertex w with ⟨a,d,c⟩
    rw [hv] at ih
    cases b <;> simp only [sqVertex, hv, List.cons_append, evalPath, ← ih,
      sqMut, mutate, eval₂_add, eval₂_mul, eval₂_sub, eval₂_one, eval₂_X, eval₂_ofNat,
      Bool.false_eq_true, if_false, if_true]

open MirrorMarkov.HalfPlane in
theorem actual_center_norm {w a b c} (h : Realizes w a b c) (z : ℂ) (hz : z ≠ 0) :
    eval₂ (Int.castRingHom ℂ) z c * eval₂ (Int.castRingHom ℂ) z⁻¹ c =
      (evalPath (z+z⁻¹) (w ++ [false])).2.2 := by
  rw [eval_complex_norm_identity (all_realizations_norm h).2.2 z hz]
  exact congrArg (fun v : ℂ × ℂ × ℂ => v.2.2) (sqVertex_eval w (z+z⁻¹))

#print axioms all_realizations_norm
#print axioms actual_center_norm
end
end MirrorMarkov.Mutation
