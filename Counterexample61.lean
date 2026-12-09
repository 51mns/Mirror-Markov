import Lean

/-!
# Mirror Markov §6.1: finite certificate, independently reconstructed

Source: Bittmann et al., arXiv:2602.14802v1, Definitions 4.1–4.2 and §6.
Coefficient lists are in ascending powers of q. This file checks all four
polynomial mutation identities before specializing the two red rows at q = 2.
It does not prove the corrected statement for all branches.
-/
namespace MirrorMarkov

def conv : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => add (bs.map (a * ·)) (0 :: conv as bs)
where
  add : List Int → List Int → List Int
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => (x + y) :: add xs ys

def trim (p : List Int) : List Int := (p.reverse.dropWhile (· == 0)).reverse
def times (a b : List Int) : List Int := trim (conv a b)

def eval (q : Int) : List Int → Int
  | [] => 0
  | a :: as => a + q * eval q as

def deg (p : List Int) : Nat := p.length - 1
def liftedNorm (p : List Int) : List Int := times p p.reverse

/-- q^(deg current) (q^sign N(retained) + N(current)),
    with Laurent powers cleared by the displayed shifts. -/
def mutationRhs (retained current : List Int) (positive : Bool) : List Int :=
  let shift := deg current + (if positive then 1 else 0) -
    (deg retained + if positive then 0 else 1)
  trim (conv.add (List.replicate shift 0 ++ liftedNorm retained) (liftedNorm current))

def m : List Int := [1, 2, 2]
def p1 : List Int := [2, 4, 5, 2]
def p2 : List Int := [6, 24, 47, 55, 40, 18, 4]
def p3 : List Int := [12, 72, 226, 458, 650, 662, 483, 244, 78, 12]
def p4 : List Int := [36, 288, 1158, 3036, 5722, 8123, 8882, 7538, 4936, 2442, 872, 204, 24]

theorem mutation_path :
    times p1 [1, 1] = mutationRhs [1] m true ∧
    times p2 [1] = mutationRhs m p1 false ∧
    times p3 p1.reverse = mutationRhs m p2 false ∧
    times p4 p2.reverse = mutationRhs m p3 false := by decide

theorem classical_labels :
    [m, p1, p2, p3, p4].map (eval 1) = [5, 13, 194, 2897, 43261] := by decide

def normNumeratorAtTwo (p : List Int) : Int := eval 2 p * eval 2 p.reverse
def twoPow (d : Nat) : Int := 2 ^ d

def rowLhs (prior current : List Int) : Int := 7 * eval 2 current * eval 2 prior

def rowRhs (printed : Bool) (prior current next : List Int) : Int :=
  let k := deg next + 1 - (if printed then 0 else 2)
  let eCurrent := k + 1 - (if printed then 0 else 2)
  let ePrior := k + 1 - (if printed then 2 else 0)
  twoPow (k - deg m) * normNumeratorAtTwo m +
    twoPow (eCurrent - deg current) * normNumeratorAtTwo current +
    twoPow (ePrior - deg prior) * normNumeratorAtTwo prior

theorem printed_rows :
    (rowLhs p1 p2, rowRhs true p1 p2 p3) = (693588, 175515648) ∧
    (rowLhs p2 p3, rowRhs true p2 p3 p4) = (1878175992, 475551670272) := by decide

/-- Every integer polynomial evaluated at 2 has an integer value;
    in fact the two rows are incompatible even over the rationals. -/
theorem printed_sign_counterexample :
    ¬ ∃ a5AtTwo : Int,
      rowLhs p1 p2 * a5AtTwo = rowRhs true p1 p2 p3 ∧
      rowLhs p2 p3 * a5AtTwo = rowRhs true p2 p3 p4 := by
  rintro ⟨a, h1, h2⟩
  have l1 := congrArg Prod.fst printed_rows.1
  have r1 := congrArg Prod.snd printed_rows.1
  have l2 := congrArg Prod.fst printed_rows.2
  have r2 := congrArg Prod.snd printed_rows.2
  change rowLhs p1 p2 = 693588 at l1
  change rowRhs true p1 p2 p3 = 175515648 at r1
  change rowLhs p2 p3 = 1878175992 at l2
  change rowRhs true p2 p3 p4 = 475551670272 at r2
  rw [l1, r1] at h1
  rw [l2, r2] at h2
  omega

theorem no_common_ratio :
    rowRhs true p1 p2 p3 * rowLhs p2 p3 ≠
      rowRhs true p2 p3 p4 * rowLhs p1 p2 := by decide

theorem corrected_sign_matches_two_rows :
    rowLhs p1 p2 * 16 = rowRhs false p1 p2 p3 ∧
    rowLhs p2 p3 * 16 = rowRhs false p2 p3 p4 := by decide

def scaledRow (prior current next : List Int) : List Int :=
  let d := deg next - 1
  trim (conv.add (conv.add
    (List.replicate (d - deg m) 0 ++ liftedNorm m)
    (List.replicate (d - 1 - deg current) 0 ++ liftedNorm current))
    (List.replicate (d + 1 - deg prior) 0 ++ liftedNorm prior))

/-- The repaired invariant q(2+3q) checks coefficientwise on both displayed rows. -/
theorem corrected_two_polynomial_identities :
    scaledRow p1 p2 p3 = times (times [1, 1, 1] [0, 2, 3]) (times p1 p2) ∧
    scaledRow p2 p3 p4 = times (times [1, 1, 1] [0, 2, 3]) (times p2 p3) := by decide

#print axioms corrected_two_polynomial_identities
#print axioms mutation_path
#print axioms printed_sign_counterexample
#print axioms no_common_ratio
#print axioms corrected_sign_matches_two_rows

end MirrorMarkov
