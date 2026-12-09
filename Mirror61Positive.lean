import Mirror61
import Mirror62Main

open Polynomial LaurentPolynomial
open scoped LaurentPolynomial

namespace Mirror61

private theorem eval_one_pos_of_positive_coefficients {p : Polynomial ℤ}
    (h : MirrorMarkov.Conjecture62.PositiveCoefficients p) : 0 < p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow,mul_one]
  exact Finset.sum_pos
    (fun n hn => h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))

/-- Repaired-sign version of §6.1, for genuine polynomial realizations
of a fixed branch. The normalization denominator is cleared in the
certificate, and the exponent and sign are those of the source formula
with the sign matching the actual mutation. -/
theorem corrected_conjecture_6_1 {m : Polynomial ℤ} {p : ℕ → Polynomial ℤ}
    {s : ℤ} {w : List Bool}
    (branch : RealizedBranch m p s)
    (startNode : MirrorMarkov.Mutation.Realizes w m (p 0) (p 1)) :
    ∃ z : Polynomial ℤ,
      z.eval 1 = m.eval 1 ∧ (∀ n, 0 ≤ z.coeff n) ∧
      ∀ n, correctedCertificate m p s z n := by
  let facts := MirrorMarkov.Conjecture62.original_conjecture_6_2 (.fromPath startNode)
  have hm := eval_one_pos_of_positive_coefficients facts.1
  have h0 := eval_one_pos_of_positive_coefficients facts.2.1
  have h1 := eval_one_pos_of_positive_coefficients facts.2.2
  obtain ⟨z,hz⟩ := corrected_integral branch
  have he := corrected_specialization branch (hz 0) hm h0 h1
  have hpos : 0 < z.eval 1 := he ▸ hm
  have hn := corrected_norm branch (hz 0)
  have hm_norm := MirrorMarkov.Conjecture62.occurs_norm_numerator_ne_zero
    (MirrorMarkov.Conjecture62.occurs_of_realizes startNode).1
  have hn' : (1 + (T s : ℤ[T;T⁻¹]) + T (-s)) * MirrorMarkov.Mutation.N z =
      3*MirrorMarkov.Mutation.N m + T s + T (-s) - 2 := by
    simpa only [mirrorNorm_eq,MirrorMarkov.Mutation.N] using hn
  refine ⟨z,he,?_,hz⟩
  exact MirrorMarkov.Conjecture62.corrected_coeff_nonneg_of_laurent_norm
    z m hpos s branch.sign hn' hm_norm

#print axioms corrected_conjecture_6_1

end Mirror61
