import MirrorCommonStride
import Mirror61

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial
namespace MirrorMarkov.Mutation
open MirrorMarkov.LaurentBridge
noncomputable section

/-- A genuine fixed-smallest-entry branch starts with a step retaining m.
The finite certificate excludes the paper's auxiliary p_0=m convention. -/
inductive BranchStart (m p0 p1 : ZP) : List Bool → Prop where
  | fromLeft {w discarded} : Realizes w m discarded p0 →
      p1 * discarded.reverse =
        shiftedNorm p0 + X^(exponent (positive (false::w)) m p0)*shiftedNorm m →
      BranchStart m p0 p1 (false::w)
  | fromRight {w discarded} : Realizes w discarded m p0 →
      p1 * discarded.reverse =
        shiftedNorm p0 + X^(exponent (positive (true::w)) m p0)*shiftedNorm m →
      BranchStart m p0 p1 (true::w)

theorem BranchStart.realizes {m p0 p1 w} (h : BranchStart m p0 p1 w) :
    Realizes w m p0 p1 := by
  cases h with
  | fromLeft h hm => exact Realizes.left h hm
  | fromRight h hm => exact Realizes.right h hm

theorem BranchStart.stride {m p0 p1 w} (h : BranchStart m p0 p1 w)
    (hm : 0 < m.natDegree) :
    p1.natDegree = p0.natDegree + m.natDegree + 1 := by
  cases h with
  | fromLeft h hs => exact left_stride h hm hs
  | fromRight h hs => exact right_stride h hm hs

def signed (s : Bool) : ℤ := if s then 1 else -1

theorem signed_cases (s : Bool) : signed s = 1 ∨ signed s = -1 := by
  cases s <;> simp [signed]

private theorem positive_replicate (n : ℕ) (w : List Bool) :
    positive (List.replicate n false ++ w) = positive w := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, positive] using ih

private theorem norm_tree_matches (w : List Bool) :
    (let v := sqVertex w; (subst v.1, subst v.2.1, subst v.2.2)) =
      Mirror61.normTree x (w ++ [false]) := by
  induction w with
  | nil =>
    simp only [sqVertex, sqP2, sqP5, map_one, map_add, map_mul, map_pow,
      map_ofNat, List.nil_append, Mirror61.normTree, Mirror61.vieta,
      Bool.false_eq_true, if_false]
    have ex : subst (X : ZP) = x := Polynomial.eval₂_X LaurentPolynomial.C _
    rw [ex]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · ring
  | cons b w ih =>
    rcases hv : sqVertex w with ⟨a,d,c⟩
    rw [hv] at ih
    have ex : subst (X : ZP) = x := Polynomial.eval₂_X LaurentPolynomial.C _
    cases b <;> simp only [sqVertex, hv, List.cons_append, Mirror61.normTree,
      ← ih, sqMut, Mirror61.vieta, Bool.false_eq_true, if_false, if_true,
      map_sub, map_mul, map_add, map_ofNat, map_one, ex]

private theorem mirrorNorm_is_N (p : ZP) : Mirror61.mirrorNorm p = N p :=
  Mirror61.mirrorNorm_eq p

private theorem x_is_signed (s : Bool) :
    (T (signed s) : LP) + T (-signed s) = x := by
  cases s <;> simp only [signed, x, Bool.false_eq_true, Bool.true_eq, if_false, if_true,
    neg_neg, add_comm]

private theorem original_step_laurent {m b c d : ZP} (s : Bool)
    (deg : m.natDegree < c.natDegree)
    (hm : d*b.reverse = shiftedNorm c + X^(exponent s m c)*shiftedNorm m) :
    d.toLaurent * b.reverse.toLaurent =
      T (c.natDegree : ℤ) * (T (signed s) * Mirror61.mirrorNorm m + Mirror61.mirrorNorm c) := by
  have he : (exponent s m c : ℤ) + m.natDegree = c.natDegree + signed s := by
    cases s <;> simp [exponent,signed] <;> omega
  have h := congrArg (fun p : ZP => toLaurent p) hm
  change toLaurent (d*b.reverse) = toLaurent (shiftedNorm c + X^(exponent s m c)*shiftedNorm m) at h
  rw [map_mul] at h
  rw [h]
  simp only [shiftedNorm, map_add, map_mul, toLaurent_X_pow, toLaurent_reverse, mirrorNorm_is_N, N]
  have ht : (T (exponent s m c : ℤ) : LP)*T (m.natDegree : ℤ) =
      T (c.natDegree : ℤ)*T (signed s) := by
    rw [← T_add, ← T_add, he]
  linear_combination (toLaurent m * LaurentPolynomial.invert (toLaurent m)) * ht

theorem actual_fixed_branch {m : ZP} {p : ℕ → ZP} {w : List Bool}
    (start : BranchStart m (p 0) (p 1) w)
    (hm : 2 ≤ m.natDegree)
    (step : ∀ n, p (n+2)*(p n).reverse =
      shiftedNorm (p (n+1)) + X^(exponent (positive w) m (p (n+1)))*shiftedNorm m) :
    Mirror61.RealizedBranch m p (signed (positive w)) := by
  have allNodes : ∀ n, Realizes (List.replicate n false ++ w) m (p n) (p (n+1)) := by
    intro n
    induction n with
    | zero => exact start.realizes
    | succ n ih =>
      have h := step n
      rw [← positive_replicate n w] at h
      simpa only [List.replicate_succ, List.cons_append] using Realizes.left ih h
  refine ⟨signed_cases _, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ne_of_gt (all_realizations_good (allNodes n)).2.1.1
  · have ⟨ma,mb,mc⟩ := all_realizations_norm start.realizes
    refine ⟨w ++ [false], ?_⟩
    rw [x_is_signed, ← norm_tree_matches]
    simp only [mirrorNorm_is_N]
    exact Prod.ext ma.symm (Prod.ext mb.symm mc.symm)
  · intro n
    cases n with
    | zero => exact start.stride (by omega)
    | succ n =>
      have h := step n
      rw [← positive_replicate n w] at h
      exact left_stride (allNodes n) (by omega) h
  · exact ⟨hm,(all_realizations_good start.realizes).2.2.2.1.le⟩
  · intro n
    exact original_step_laurent (positive w) (all_realizations_good (allNodes n)).2.2.2.1 (step n)

#print axioms actual_fixed_branch
end
end MirrorMarkov.Mutation
