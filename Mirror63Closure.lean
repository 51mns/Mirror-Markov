import Mirror63
import MirrorCommonCorrespondence

namespace MirrorMarkov.Conjecture63
open Polynomial
open MirrorMarkov.Mutation (Realizes positive all_realizations_good)
noncomputable section

/-- The paper stores the endpoints as (retained, former midpoint), which
    swaps the increasing-slope order after one of the two choices.
    Normalize its path to the slope-ordered representation. -/
def normalizePath : List Bool → List Bool
  | [] => []
  | b::w => (if positive w then b else !b) :: normalizePath w

theorem normalize_injective : Function.Injective normalizePath := by
  intro p
  induction p with
  | nil => intro q he; cases q <;> simp [normalizePath] at he ⊢
  | cons bit p ih =>
    intro q h
    cases q with
    | nil => simp [normalizePath] at h
    | cons b q =>
      simp only [normalizePath,List.cons.injEq] at h
      have hp := ih h.2
      subst q
      have hb := h.1
      cases hg : positive p <;> cases bit <;> cases b <;> simp_all

def orderedAsPaper (w : List Bool) : P × P × P :=
  let (a,b,c) := vertex (normalizePath w)
  if positive w then (a,b,c) else (b,a,c)

theorem orderedAsPaper_base : orderedAsPaper [] = (1,X+C 2,baseC) := rfl

theorem orderedAsPaper_left (w : List Bool) :
    orderedAsPaper (false::w) =
      let (a,b,c) := orderedAsPaper w
      (a,c,mutate a c b) := by
  rcases hV : vertex (normalizePath w) with ⟨A,B,C⟩
  cases h : positive w <;> simp [orderedAsPaper,normalizePath,positive,h,vertex,hV]

theorem orderedAsPaper_right (w : List Bool) :
    orderedAsPaper (true::w) =
      let (a,b,c) := orderedAsPaper w
      (b,c,mutate b c a) := by
  rcases hV : vertex (normalizePath w) with ⟨A,B,C⟩
  cases h : positive w <;> simp [orderedAsPaper,normalizePath,positive,h,vertex,hV]

theorem orderedAsPaper_center (w : List Bool) :
    (orderedAsPaper w).2.2 = (vertex (normalizePath w)).2.2 := by
  rcases hV : vertex (normalizePath w) with ⟨A,B,C⟩
  cases h : positive w <;> simp [orderedAsPaper,positive,h,hV]

theorem paper_center_injective :
    Function.Injective (fun w => (orderedAsPaper w).2.2) := by
  intro p q h
  change (orderedAsPaper p).2.2 = (orderedAsPaper q).2.2 at h
  rw [orderedAsPaper_center,orderedAsPaper_center] at h
  exact normalize_injective (squared_center_injective h)

/-- Realizations of the same signed path agree as polynomial triples.
    Divisibility/existence is not assumed axiomatically: if the paper's
    mutation is polynomial, the associated cleared equation has at most
    one value. -/
theorem realizes_functional {w : List Bool} {a b c : P}
    (h : Realizes w a b c) (a' b' c' : P) (h' : Realizes w a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  induction h generalizing a' b' c' with
  | root => cases h'; exact ⟨rfl,rfl,rfl⟩
  | @left w a b c d h e ih =>
    cases h' with
    | @left _ aa bb cc dd hh ee =>
      obtain ⟨rfl,rfl,rfl⟩ := ih _ _ _ hh
      have hb := (all_realizations_good h).2.1
      have hb0 : b.reverse ≠ 0 := by
        intro hz
        have hz0 := congrArg (fun p : P => p.coeff 0) hz
        have hbpos := hb.2
        change b.reverse.coeff 0 = (0:P).coeff 0 at hz0
        rw [Polynomial.coeff_reverse, revAt_le (zero_le _), Nat.sub_zero, coeff_natDegree, Polynomial.coeff_zero] at hz0
        omega
      exact ⟨rfl,rfl,mul_right_cancel₀ hb0 (e.trans ee.symm)⟩
  | @right w a b c d h e ih =>
    cases h' with
    | @right _ aa bb cc dd hh ee =>
      obtain ⟨rfl,rfl,rfl⟩ := ih _ _ _ hh
      have ha := (all_realizations_good h).1
      have ha0 : a.reverse ≠ 0 := by
        intro hz
        have hz0 := congrArg (fun p : P => p.coeff 0) hz
        have hapos := ha.2
        change a.reverse.coeff 0 = (0:P).coeff 0 at hz0
        rw [Polynomial.coeff_reverse, revAt_le (zero_le _), Nat.sub_zero, coeff_natDegree, Polynomial.coeff_zero] at hz0
        omega
      exact ⟨rfl,rfl,mul_right_cancel₀ ha0 (e.trans ee.symm)⟩

#print axioms normalize_injective
#print axioms paper_center_injective
#print axioms realizes_functional

/-- The two initial vertices, followed by every realization of a finite
    signed path of Definitions 4.1–4.2. The initial triple and fixed choices
    are as in the paper. Polynomiality (Theorem 4.4) is an existence
    theorem, not a hidden hypothesis of the uniqueness implication. -/
inductive Vertex : P → P → P → Prop where
  | initial : Vertex 1 1 1
  | second : Vertex 1 1 Mutation.p2
  | forward {w : List Bool} {a b c : P} : Realizes w a b c → Vertex a b c

private theorem p2_degree : Mutation.p2.natDegree = 1 := by
  unfold Mutation.p2
  rw [natDegree_add_eq_right_of_natDegree_lt (by simp), natDegree_X]

private theorem center_ge_two {w : List Bool} {a b c : P} (h : Realizes w a b c) :
    2 ≤ c.natDegree := by
  induction h with
  | root =>
    have hc := (all_realizations_good Realizes.root).2.2.2.2.1
    rw [p2_degree] at hc
    omega
  | left hh e ih =>
    have hc := (all_realizations_good (Realizes.left hh e)).2.2.2.2.1
    omega
  | right hh e ih =>
    have hc := (all_realizations_good (Realizes.right hh e)).2.2.2.2.1
    omega

/-- Exactly the shared-maximum statement, expressed directly over the
    fixed paper tree, given its squared norm bridge. -/
theorem uniqueness_of_norm_correspondence
    (norm : ∀ {w : List Bool} {a b c : P}, Realizes w a b c →
      mirrorNorm c = subst (orderedAsPaper w).2.2)
    {a b c A B C : P} (h : Vertex a b c) (H : Vertex A B C)
    (f : P) (hf : f = a ∨ f = b ∨ f = c) (hF : f = A ∨ f = B ∨ f = C)
    (hmax : a.natDegree ≤ f.natDegree ∧ b.natDegree ≤ f.natDegree ∧
      c.natDegree ≤ f.natDegree)
    (hMax : A.natDegree ≤ f.natDegree ∧ B.natDegree ≤ f.natDegree ∧
      C.natDegree ≤ f.natDegree) : a = A ∧ b = B ∧ c = C := by
  have top {a b c : P} (hv : Vertex a b c) :
      ∀ {k : P}, (k = a ∨ k = b ∨ k = c) → c.natDegree ≤ k.natDegree → k = c := by
    intro k hk hd
    rcases hv with _ | _ | ⟨hh⟩
    · rcases hk with e|e|e <;> exact e
    · rcases hk with e|e|e
      · rw [e,natDegree_one,p2_degree] at hd; omega
      · rw [e,natDegree_one,p2_degree] at hd; omega
      · exact e
    · have he := all_realizations_good hh
      rcases hk with e|e|e
      · rw [e] at hd
        exact False.elim (not_lt_of_ge hd he.2.2.2.1)
      · rw [e] at hd
        exact False.elim (not_lt_of_ge hd he.2.2.2.2.1)
      · exact e
  have e := (top h hf hmax.2.2).symm.trans (top H hF hMax.2.2)
  cases h <;> cases H
  · exact ⟨rfl,rfl,rfl⟩
  · have x := congrArg Polynomial.natDegree e
    rw [natDegree_one,p2_degree] at x; omega
  · rename_i hh
    have hd := center_ge_two hh
    rw [← e,natDegree_one] at hd; omega
  · have x := congrArg Polynomial.natDegree e
    rw [natDegree_one,p2_degree] at x; omega
  · exact ⟨rfl,rfl,rfl⟩
  · rename_i hh
    have hd := center_ge_two hh
    rw [← e,p2_degree] at hd; omega
  · rename_i hh
    have hd := center_ge_two hh
    rw [e,natDegree_one] at hd; omega
  · rename_i hh
    have hd := center_ge_two hh
    rw [e,p2_degree] at hd; omega
  · rename_i u hU v hV
    have eq := (norm hU).symm.trans ((congrArg mirrorNorm e).trans (norm hV))
    have eqp := paper_center_injective (subst_injective eq)
    subst v
    exact realizes_functional hU _ _ _ hV

#print axioms uniqueness_of_norm_correspondence

theorem normTree_is_orderedAsPaper (w : List Bool) :
    Mutation.sqVertex w = orderedAsPaper w := by
  induction w with
  | nil => simp [orderedAsPaper_base, Mutation.sqVertex, Mutation.sqP2, Mutation.sqP5, baseC]
  | cons b w ih =>
    rcases hv : Mutation.sqVertex w with ⟨A,B,C⟩
    rw [hv] at ih
    have hc (p q r : P) : Mutation.sqMut X p q r = mutate p r q := by
      simp [Mutation.sqMut, mutate]
    cases b
    · rw [orderedAsPaper_left, ← ih]
      simp [Mutation.sqVertex, hv,hc]
    · rw [orderedAsPaper_right, ← ih]
      simp [Mutation.sqVertex, hv,hc]

/-- Mirror Markov Conjecture 6.3, for the fixed polynomial mutation tree of
    arXiv:2602.14802v1 and including both pre-branching initial vertices:
    if the two triples share a polynomial that has maximum degree in each,
    the triples coincide. No uniqueness of classical Markov numbers follows
    by setting q to 1. -/
theorem original_conjecture_6_3
    {a b c A B C : P} (h : Vertex a b c) (H : Vertex A B C)
    (f : P) (hf : f = a ∨ f = b ∨ f = c) (hF : f = A ∨ f = B ∨ f = C)
    (hmax : a.natDegree ≤ f.natDegree ∧ b.natDegree ≤ f.natDegree ∧
      c.natDegree ≤ f.natDegree)
    (hMax : A.natDegree ≤ f.natDegree ∧ B.natDegree ≤ f.natDegree ∧
      C.natDegree ≤ f.natDegree) : a = A ∧ b = B ∧ c = C := by
  apply uniqueness_of_norm_correspondence _ h H f hf hF hmax hMax
  intro w a b c H
  have hn := (Mutation.all_realizations_norm H).2.2
  rw [normTree_is_orderedAsPaper] at hn
  exact hn

#print axioms original_conjecture_6_3
end
end MirrorMarkov.Conjecture63
