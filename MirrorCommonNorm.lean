import MirrorCommonTree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace MirrorMarkov.Mutation

noncomputable section
abbrev LP := LaurentPolynomial ℤ
local instance : NoZeroDivisors LP :=
  IsLocalization.noZeroDivisors (Submonoid.powers (X : ZP))

def N (a : ZP) : LP := toLaurent a * LaurentPolynomial.invert (toLaurent a)

def x : LP := T 1 + T (-1)

def sqMut {R : Type*} [CommRing R] (x a b c : R) : R :=
  3*(x+1)*a*c - x*(a+c) - b

def Markov {R : Type*} [CommRing R] (x a b c : R) : Prop :=
  a^2+b^2+c^2+x*(a*b+a*c+b*c) = 3*(x+1)*a*b*c

theorem sq_exchange {R : Type*} [CommRing R] {x a b c : R}
    (h : Markov x a b c) :
    sqMut x a b c * b = a^2+x*a*c+c^2 := by
  unfold Markov at h
  unfold sqMut
  linear_combination -h

theorem sq_preserve {R : Type*} [CommRing R] {x a b c : R}
    (h : Markov x a b c) : Markov x a c (sqMut x a b c) := by
  unfold Markov sqMut at *
  linear_combination h

theorem N_ne_zero {a : ZP} (h : endpoints a) : N a ≠ 0 := by
  unfold N
  refine mul_ne_zero (Polynomial.toLaurent_ne_zero.mpr (endpoints_ne_zero h)) ?_
  intro hz
  exact (Polynomial.toLaurent_ne_zero.mpr (endpoints_ne_zero h))
    (LaurentPolynomial.invert.injective (hz.trans (map_zero LaurentPolynomial.invert).symm))

theorem inv_N (a : ZP) : LaurentPolynomial.invert (N a) = N a := by
  unfold N
  rw [map_mul, LaurentPolynomial.involutive_invert]
  exact mul_comm _ _

/-- The cleared positive/negative mirror mutation implies the exact
    norm exchange in Laurent polynomials. -/
theorem mutation_norm_exchange {a b c d : ZP} (s : Bool)
    (hdegree : a.natDegree < c.natDegree)
    (hm : d*b.reverse = shiftedNorm c + X^(exponent s a c) * shiftedNorm a) :
    N d * N b = (N a)^2 + x * N a * N c + (N c)^2 := by
  let e : ℤ := if s then 1 else -1
  let j : ℤ := (c.natDegree : ℤ) - b.natDegree
  have shift : (exponent s a c : ℤ) + a.natDegree = (c.natDegree : ℤ) + e := by
    cases s <;> simp [exponent,e] <;> omega
  have clear := congrArg (fun p : ZP => toLaurent p) hm
  change toLaurent (d * b.reverse) = toLaurent (shiftedNorm c + X^(exponent s a c)*shiftedNorm a) at clear
  simp only [shiftedNorm, map_add, map_mul, toLaurent_X_pow, toLaurent_reverse] at clear
  have eq : toLaurent d * LaurentPolynomial.invert (toLaurent b) =
      T j * (T e * N a + N c) := by
    calc
      _ = (toLaurent d * (LaurentPolynomial.invert (toLaurent b) * T b.natDegree)) * T (-(b.natDegree:ℤ)) := by
        rw [← mul_assoc (toLaurent d), LaurentPolynomial.mul_T_assoc]
        rw [add_neg_cancel, T_zero, mul_one]
      _ = _ := by
        rw [clear]
        have ht : T (exponent s a c : ℤ) * T (a.natDegree : ℤ) = (T (c.natDegree : ℤ) : LP) * T e := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, shift]
        have hj : T (c.natDegree : ℤ) * T (-(b.natDegree : ℤ)) = (T j : LP) := by
          exact (LaurentPolynomial.T_sub _ _).symm
        unfold N
        linear_combination (toLaurent a * LaurentPolynomial.invert (toLaurent a) * T (-(b.natDegree:ℤ))) * ht +
          (T e * toLaurent a * LaurentPolynomial.invert (toLaurent a) + toLaurent c * LaurentPolynomial.invert (toLaurent c)) * hj
  have eqInv := congrArg (LaurentPolynomial.invert (R := ℤ)) eq
  simp only [map_mul, map_add, invert_T, inv_N, LaurentPolynomial.involutive_invert] at eqInv
  have pair : (T j : LP) * T (-j) = 1 := by rw [← LaurentPolynomial.T_add, add_neg_cancel, T_zero]
  have paire : (T e : LP) * T (-e) = 1 := by rw [← LaurentPolynomial.T_add, add_neg_cancel, T_zero]
  have sum : (T e : LP) + T (-e) = x := by
    cases s <;> simp only [e, x, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
      neg_neg, add_comm]
  rw [LaurentPolynomial.involutive_invert _] at eqInv
  calc
    N d * N b =
      (toLaurent d * LaurentPolynomial.invert (toLaurent b)) *
        (LaurentPolynomial.invert (toLaurent d) * toLaurent b) := by unfold N; ring
    _ = (T j * T (-j)) * ((T e * N a + N c) * (T (-e) * N a + N c)) := by
      rw [eq, eqInv]
      ring
    _ = (T e * T (-e)) * (N a)^2 + (T e + T (-e)) * N a * N c + (N c)^2 := by
      rw [pair, one_mul]
      ring
    _ = _ := by rw [paire, sum, one_mul]

#print axioms mutation_norm_exchange
end
end MirrorMarkov.Mutation
