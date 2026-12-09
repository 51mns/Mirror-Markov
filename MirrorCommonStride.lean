import MirrorCommonCorrespondence
import Mirror63

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace MirrorMarkov.Mutation
open MirrorMarkov.LaurentBridge
noncomputable section

theorem common_degree_constraints {w a b c} (h : Realizes w a b c) :
    a.natDegree = (sqVertex w).1.natDegree ∧
    b.natDegree = (sqVertex w).2.1.natDegree ∧
    c.natDegree = (sqVertex w).2.2.natDegree := by
  have go := all_realizations_good h
  rcases all_realizations_norm h with ⟨ma,mb,mc⟩
  exact ⟨Conjecture63.mirror_degree ma (ne_of_gt go.1.1),
    Conjecture63.mirror_degree mb (ne_of_gt go.2.1.1),
    Conjecture63.mirror_degree mc (ne_of_gt go.2.2.1.1)⟩

private theorem sq_degree (a b c : ZP) (ha : 0 < a.natDegree)
    (hac : a.natDegree < c.natDegree) (hbc : b.natDegree < c.natDegree) :
    (sqMut X a b c).natDegree = a.natDegree+c.natDegree+1 := by
  have e : (3 : ZP) = Polynomial.C (3 : ℤ) := by norm_num
  simpa only [sqMut, Conjecture63.mutate, e] using
    (Conjecture63.mut_nonconstant a c b ha hac hbc).1

theorem left_stride {w a b c d} (h : Realizes w a b c) (ha : 0 < a.natDegree)
    (step : d * b.reverse =
      shiftedNorm c + X^(exponent (positive (false::w)) a c) * shiftedNorm a) :
    d.natDegree = c.natDegree + a.natDegree + 1 := by
  have g := all_realizations_good h
  obtain ⟨ma,mb,mc⟩ := common_degree_constraints h
  have nd := (common_degree_constraints (Realizes.left h step)).2.2
  rcases hv : sqVertex w with ⟨a',b',c'⟩
  rw [hv] at ma mb mc
  change a.natDegree = a'.natDegree at ma
  change b.natDegree = b'.natDegree at mb
  change c.natDegree = c'.natDegree at mc
  simp only [sqVertex, hv, Bool.false_eq_true, if_false] at nd
  rw [nd]
  have q := sq_degree a' b' c' (by omega) (by have := g.2.2.2.1; omega)
    (by have := g.2.2.2.2.1; omega)
  omega

theorem right_stride {w a b c d} (h : Realizes w a b c) (hb : 0 < b.natDegree)
    (step : d * a.reverse =
      shiftedNorm c + X^(exponent (positive (true::w)) b c) * shiftedNorm b) :
    d.natDegree = c.natDegree + b.natDegree + 1 := by
  have g := all_realizations_good h
  obtain ⟨ma,mb,mc⟩ := common_degree_constraints h
  have nd := (common_degree_constraints (Realizes.right h step)).2.2
  rcases hv : sqVertex w with ⟨a',b',c'⟩
  rw [hv] at ma mb mc
  change a.natDegree = a'.natDegree at ma
  change b.natDegree = b'.natDegree at mb
  change c.natDegree = c'.natDegree at mc
  simp only [sqVertex, hv, if_true] at nd
  rw [nd]
  have q := sq_degree b' a' c' (by omega) (by have := g.2.2.2.2.1; omega)
    (by have := g.2.2.2.1; omega)
  omega

#print axioms left_stride
#print axioms right_stride
end
end MirrorMarkov.Mutation
