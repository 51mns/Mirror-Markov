import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith

/-!
Extreme coefficients in one exact mirror mutation. The exponent hypothesis
states that the shifted retained norm fits inside the current norm's support.
Existence of the quotient is the paper's Theorem 4.4, not assumed by an axiom.
-/
namespace MirrorMarkov.Mutation
open Polynomial

def endpoints (p : Polynomial ℤ) : Prop := 0 < p.coeff 0 ∧ 0 < p.leadingCoeff
noncomputable def shiftedNorm (p : Polynomial ℤ) : Polynomial ℤ := p * p.reverse

theorem endpoints_ne_zero {p : Polynomial ℤ} (hp : endpoints p) : p ≠ 0 := by
  rintro rfl
  simp [endpoints] at hp

theorem reverse_degree {p : Polynomial ℤ} (hp : endpoints p) :
    p.reverse.natDegree = p.natDegree := by
  have ht : p.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (ne_of_gt hp.1))
  simp [Polynomial.reverse_natDegree, ht]

private theorem coeff_zero_mul (a b : Polynomial ℤ) :
    (a*b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  simp only [coeff_zero_eq_eval_zero, eval_mul]

theorem norm_extremes {p : Polynomial ℤ} (hp : endpoints p) :
    (shiftedNorm p).natDegree = 2 * p.natDegree ∧ endpoints (shiftedNorm p) := by
  have hrev : p.reverse ≠ 0 := by
    intro he
    have h := Polynomial.coeff_zero_reverse p
    rw [he, coeff_zero] at h
    exact (ne_of_gt hp.2) h.symm
  have lc : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [leadingCoeff, reverse_degree hp, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftedNorm, natDegree_mul (endpoints_ne_zero hp) hrev, reverse_degree hp]; omega
  · rw [shiftedNorm, coeff_zero_mul, coeff_zero_reverse]
    exact mul_pos hp.1 hp.2
  · rw [shiftedNorm, leadingCoeff_mul, lc]
    exact mul_pos hp.2 hp.1

theorem shifted_top_nonneg {p : Polynomial ℤ} (hp : endpoints p)
    (k n : ℕ) (h : 2*p.natDegree + k ≤ n) :
    0 ≤ (X^k * shiftedNorm p).coeff n := by
  have hd := (norm_extremes hp).1
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · have hh : (shiftedNorm p).natDegree ≤ n - k := by omega
    rcases lt_or_eq_of_le hh with hh | hh
    · rw [coeff_eq_zero_of_natDegree_lt hh]
    · rw [← hh]
      exact (norm_extremes hp).2.2.le
  · exact le_rfl

theorem mutation_preserves_endpoints {a b c d : Polynomial ℤ}
    (ha : endpoints a) (hb : endpoints b) (hc : endpoints c)
    (k : ℕ) (bound : 2*a.natDegree + k ≤ 2*c.natDegree)
    (mutation : d * b.reverse = shiftedNorm c + X^k * shiftedNorm a) :
    endpoints d := by
  have hcc := norm_extremes hc
  have haa := norm_extremes ha
  have ho : 0 ≤ (X^k * shiftedNorm a).coeff 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hi
    · have hzero : 0 - k = 0 := by omega
      rw [hzero]
      exact haa.2.1.le
    · exact le_rfl
  have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) mutation
  change (d*b.reverse).coeff 0 = (shiftedNorm c + X^k * shiftedNorm a).coeff 0 at h0
  rw [coeff_zero_mul d b.reverse, coeff_zero_reverse, coeff_add] at h0
  have d0 : 0 < d.coeff 0 := by
    have hpos := hcc.2.1
    apply lt_of_not_ge
    intro hneg
    have hn := mul_nonpos_of_nonpos_of_nonneg hneg hb.2.le
    linarith
  let n := 2*c.natDegree
  have htop : 0 < (shiftedNorm c + X^k * shiftedNorm a).coeff n := by
    rw [coeff_add]
    have hh := shifted_top_nonneg ha k n bound
    have hp : 0 < (shiftedNorm c).coeff n := by
      change 0 < (shiftedNorm c).coeff (2*c.natDegree)
      rw [← hcc.1]
      exact hcc.2.2
    linarith
  have hd : (shiftedNorm c + X^k * shiftedNorm a).natDegree = n := by
    apply le_antisymm
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact hcc.1.le
      · exact (natDegree_mul_le.trans (by rw [natDegree_X_pow, haa.1]; omega))
    · exact le_natDegree_of_ne_zero (ne_of_gt htop)
  have hlead := congrArg (fun p : Polynomial ℤ => p.leadingCoeff) mutation
  change (d * b.reverse).leadingCoeff =
    (shiftedNorm c + X^k * shiftedNorm a).leadingCoeff at hlead
  rw [leadingCoeff_mul] at hlead
  have lcb : b.reverse.leadingCoeff = b.coeff 0 := by
    rw [leadingCoeff, reverse_degree hb, coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  rw [lcb] at hlead
  change d.leadingCoeff * b.coeff 0 =
    (shiftedNorm c + X^k * shiftedNorm a).coeff
      (shiftedNorm c + X^k * shiftedNorm a).natDegree at hlead
  rw [hd] at hlead
  refine ⟨d0, ?_⟩
  apply lt_of_not_ge
  intro hneg
  have hn := mul_nonpos_of_nonpos_of_nonneg hneg hb.1.le
  linarith

theorem reverse_ne_zero {b : Polynomial ℤ} (hb : endpoints b) : b.reverse ≠ 0 := by
  intro he
  have h := Polynomial.coeff_zero_reverse b
  rw [he, coeff_zero] at h
  exact (ne_of_gt hb.2) h.symm

theorem mutation_degree {a b c d : Polynomial ℤ}
    (ha : endpoints a) (hb : endpoints b) (hc : endpoints c)
    (k : ℕ) (bound : 2*a.natDegree + k ≤ 2*c.natDegree)
    (mutation : d * b.reverse = shiftedNorm c + X^k * shiftedNorm a) :
    d.natDegree + b.natDegree = 2*c.natDegree := by
  have hcc := norm_extremes hc
  have haa := norm_extremes ha
  let n := 2*c.natDegree
  have htop : 0 < (shiftedNorm c + X^k * shiftedNorm a).coeff n := by
    rw [coeff_add]
    have hh := shifted_top_nonneg ha k n bound
    have hp : 0 < (shiftedNorm c).coeff n := by
      change 0 < (shiftedNorm c).coeff (2*c.natDegree)
      rw [← hcc.1]
      exact hcc.2.2
    linarith
  have hd : (shiftedNorm c + X^k * shiftedNorm a).natDegree = n := by
    apply le_antisymm
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact hcc.1.le
      · exact (natDegree_mul_le.trans (by rw [natDegree_X_pow, haa.1]; omega))
    · exact le_natDegree_of_ne_zero (ne_of_gt htop)
  rw [← reverse_degree hb,
    ← natDegree_mul (endpoints_ne_zero (mutation_preserves_endpoints ha hb hc k bound mutation))
      (reverse_ne_zero hb), mutation, hd]

theorem mutation_positive_at_one {a b c d : Polynomial ℤ}
    (hb : 0 < b.eval 1) (hc : 0 < c.eval 1) (k : ℕ)
    (mutation : d * b.reverse = shiftedNorm c + X^k * shiftedNorm a) :
    0 < d.eval 1 := by
  have h := congrArg (fun p : Polynomial ℤ => p.eval 1) mutation
  change (d * b.reverse).eval 1 = (shiftedNorm c + X^k * shiftedNorm a).eval 1 at h
  have revone (p : Polynomial ℤ) : p.reverse.eval 1 = p.eval 1 := by
    letI : Invertible (1 : ℤ) := invertibleOne
    have g := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℤ) (1 : ℤ) p
    simp only [invOf_one, one_pow, mul_one] at g
    exact g
  simp [shiftedNorm, revone] at h
  apply lt_of_not_ge
  intro hneg
  have hmul := mul_nonpos_of_nonpos_of_nonneg hneg hb.le
  have hc2 := mul_pos hc hc
  have ha2 := mul_self_nonneg (a.eval 1)
  linarith

#print axioms mutation_preserves_endpoints
#print axioms mutation_degree
#print axioms mutation_positive_at_one
end MirrorMarkov.Mutation
