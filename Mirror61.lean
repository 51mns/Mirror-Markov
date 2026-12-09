import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Divisibility.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors


import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas



namespace Mirror61

section Algebra
variable {R : Type*} [CommRing R]

def weight (m p r u v : R) : R := m + u*p + v*r

theorem norm_exchange (m p r n u v : R)
    (uv : u*v = 1)
    (exchange : n*r = m^2 + (u+v)*m*p + p^2) :
    weight m n p u v * r = (u*m+p) * weight m p r u v := by
  unfold weight
  linear_combination u*exchange + (m*p-m*r)*uv

/-- Both divisibility witnesses are explicit, with inverse scale `hInv`. -/
theorem numerator_factors (m a b ap bp cp ep u v h hInv : R)
    (uv : u*v = 1) (hh : h*hInv = 1)
    (before : b*ep = h*(u*m+a*ap))
    (after : cp*a = hInv*(v*m+b*bp)) :
    weight m (b*bp) (a*ap) u v = b*(v*hInv*ep + u*bp) ∧
    weight m (b*bp) (a*ap) u v = a*(u*h*cp + v*ap) := by
  constructor <;> unfold weight
  · linear_combination -v*hInv*before - v*(u*m+a*ap)*hh - m*uv
  · linear_combination -u*h*after - u*(v*m+b*bp)*hh - m*uv

theorem norm_of_weight (m p r u v : R)
    (uv : u*v = 1)
    (markov : m^2 + p^2 + r^2 + (u+v)*(m*p+m*r+p*r) = 3*(1+u+v)*m*p*r) :
    weight m p r u v * weight m p r v u =
      (1+u+v)*(3*m+u+v-2)*p*r := by
  unfold weight
  linear_combination markov + (p^2+r^2-2*p*r)*uv

end Algebra

section Invariance
variable {K : Type*} [Field K]

/-- Once the fixed-branch mutation and norm exchange are supplied,
the normalized fraction is invariant under every genuine forward step. -/
theorem corrected_step (m a b c ap bp cp u v h scale denom : K)
    (uv : u*v = 1) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hap : ap ≠ 0) (hd : denom ≠ 0)
    (mutation : c*ap = h*(u*m+b*bp))
    (exchange : (c*cp)*(a*ap) = m^2 + (u+v)*m*(b*bp) + (b*bp)^2) :
    (scale*h)*weight m (c*cp) (b*bp) u v / (denom*c*b) =
      scale*weight m (b*bp) (a*ap) u v / (denom*b*a) := by
  apply (div_eq_div_iff (by exact mul_ne_zero (mul_ne_zero hd hc) hb)
    (by exact mul_ne_zero (mul_ne_zero hd hb) ha)).2
  apply mul_right_cancel₀ hap
  have cross := norm_exchange m (b*bp) (a*ap) (c*cp) u v uv exchange
  linear_combination (scale*h*denom*b)*cross - (scale*denom*b*weight m (b*bp) (a*ap) u v)*mutation

def correctedValue (m u v denom : K) (p pStar scale : ℕ → K) (n : ℕ) : K :=
  scale n * weight m (p (n+1)*pStar (n+1)) (p n*pStar n) u v /
    (denom * p (n+1) * p n)

/-- Invariance over all indices, not merely a bounded set of branch tests. -/
theorem corrected_all_indices (m u v h denom : K) (p pStar scale : ℕ → K)
    (uv : u*v = 1) (hp : ∀ n, p n ≠ 0) (hs : ∀ n, pStar n ≠ 0)
    (hd : denom ≠ 0)
    (scale_step : ∀ n, scale (n+1) = scale n*h)
    (mutation : ∀ n, p (n+2)*pStar n = h*(u*m+p (n+1)*pStar (n+1)))
    (ex : ∀ n, (p (n+2)*pStar (n+2))*(p n*pStar n) =
      m^2 + (u+v)*m*(p (n+1)*pStar (n+1)) + (p (n+1)*pStar (n+1))^2)
    (n : ℕ) : correctedValue m u v denom p pStar scale n =
      correctedValue m u v denom p pStar scale 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold correctedValue at *
    rw [scale_step n]
    exact (corrected_step m (p n) (p (n+1)) (p (n+2)) (pStar n) (pStar (n+1))
      (pStar (n+2)) u v h (scale n) denom uv (hp _) (hp _) (hp _) (hs _) hd
      (mutation n) (ex n)).trans ih

end Invariance


section Integrality

variable {R : Type*} [CommRing R]

def unimodularTriple (a b c : R) : Prop := ∃ x y z : R, x*a + y*b + z*c = 1

/-- Invariant for the integer Laurent Vieta mutation; no UFD is needed. -/
theorem unimodular_vieta (x a b c : R) (h : unimodularTriple a b c) :
    unimodularTriple a c (3*(x+1)*a*c-x*(a+c)-b) := by
  obtain ⟨u,v,w,hw⟩ := h
  refine ⟨u+v*(3*(x+1)*c-x), w-v*x, -v, ?_⟩
  linear_combination hw

/-- Bezout, not just absence of common prime factors. If all three
squared entries generate the unit ideal and the Markov equation holds,
then each pair is coprime. Here we square the ternary Bezout identity. -/
theorem pair_bezout (x a b c : R) (h : unimodularTriple a b c)
    (markov : a^2+b^2+c^2+x*(a*b+a*c+b*c) = 3*(1+x)*a*b*c) :
    IsCoprime a b := by
  obtain ⟨u,v,w,hw⟩ := h
  refine ⟨u^2*a+2*u*v*b+2*u*w*c+w^2*(3*(1+x)*b*c-a-x*(b+c)),
    v^2*b+2*v*w*c+w^2*(-b-x*c), ?_⟩
  linear_combination (u*a+v*b+w*c+1)*hw - w^2*markov

theorem mod_one_vieta (d x a b c : R) (hd : d ∣ x+1)
    (ha : d ∣ a-1) (hb : d ∣ b-1) (hc : d ∣ c-1) :
    d ∣ (3*(x+1)*a*c-x*(a+c)-b)-1 := by
  obtain ⟨X,hX⟩ := hd
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC⟩ := hc
  refine ⟨X*(3*a*c-a-c)+A+C-B, ?_⟩
  linear_combination (3*a*c-a-c)*hX + hA + hC - hB

theorem denom_divides_weight (d m p r u v : R) (hq : d ∣ 1+u+v)
    (hm : d ∣ m-1) (hp : d ∣ p-1) (hr : d ∣ r-1) :
    d ∣ weight m p r u v := by
  obtain ⟨Q,hQ⟩ := hq
  obtain ⟨M,hM⟩ := hm
  obtain ⟨P,hP⟩ := hp
  obtain ⟨A,hA⟩ := hr
  refine ⟨Q+M+u*P+v*A, ?_⟩
  unfold weight
  linear_combination hQ + hM + u*hP + v*hA

private theorem factor_coprime (d a aStar : R) (h : d ∣ a*aStar-1) :
    IsCoprime d a := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,aStar,?_⟩
  linear_combination hk

/-- The denominator divides the numerator over the integral Laurent ring,
provided its exact branch equations and the norm-tree invariants hold. -/
theorem laurent_weight_divisibility (d m a b ap bp cp ep u v h hInv : R)
    (uv : u*v = 1) (hh : h*hInv = 1)
    (before : b*ep = h*(u*m+a*ap))
    (after : cp*a = hInv*(v*m+b*bp))
    (hmod : d ∣ 1+u+v) (hm : d ∣ m-1) (ha : d ∣ a*ap-1) (hb : d ∣ b*bp-1)
    (pair : IsCoprime (a*ap) (b*bp)) :
    d * (a*b) ∣ weight m (b*bp) (a*ap) u v := by
  have facts := numerator_factors m a b ap bp cp ep u v h hInv uv hh before after
  have h₁ : a ∣ weight m (b*bp) (a*ap) u v := ⟨_,facts.2⟩
  have h₂ : b ∣ weight m (b*bp) (a*ap) u v := ⟨_,facts.1⟩
  have hab : IsCoprime a b := pair.of_mul_left_left.of_mul_right_left
  exact ((factor_coprime d a ap ha).mul_right (factor_coprime d b bp hb)).mul_dvd
    (denom_divides_weight d m (b*bp) (a*ap) u v hmod hm hb ha)
    (hab.mul_dvd h₁ h₂)

end Integrality

#print axioms laurent_weight_divisibility

section LaurentDescent

open Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A Laurent quotient of ordinary polynomials is polynomial when the
denominator has nonzero constant coefficient. -/
theorem dvd_of_toLaurent_dvd {a b : R[X]} (ha : a.coeff 0 ≠ 0)
    (h : a.toLaurent ∣ b.toLaurent) : a ∣ b := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨n,d,hd⟩ := exists_T_pow c
  have H : b * X^n = a*d := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, hc, hd, mul_assoc]
  have hdvd : X^n ∣ a*d := H ▸ dvd_mul_left _ _
  have ha' : ¬ (X : R[X]) ∣ a := fun h => ha (X_dvd_iff.mp h)
  obtain ⟨e,he⟩ := (prime_X (R := R)).pow_dvd_of_dvd_mul_left n ha' hdvd
  refine ⟨e, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero n X_ne_zero)
  rw [H,he]
  ring

/-- Polynomial descent after an explicit degree-clearing numerator certificate. -/
theorem integral_polynomial_of_cleared_weight
    {d a b scaled : R[X]} {w z : R[T;T⁻¹]}
    (hd : d.coeff 0 ≠ 0) (ha : a.coeff 0 ≠ 0) (hb : b.coeff 0 ≠ 0)
    (hscale : scaled.toLaurent = z*w)
    (h : d.toLaurent * (a.toLaurent * b.toLaurent) ∣ w) :
    ∃ result : R[X], scaled = d*(a*b)*result := by
  have h' : (d*(a*b)).toLaurent ∣ scaled.toLaurent := by
    rw [hscale, map_mul, map_mul]
    exact dvd_mul_of_dvd_right h z
  exact dvd_of_toLaurent_dvd (by simp [mul_coeff_zero, hd, ha, hb]) h'

end LaurentDescent

#print axioms integral_polynomial_of_cleared_weight

section CorrectedNorm

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The exact corrected invariant satisfies the norm equation with
the denominator cleared; the two numerator witnesses are reciprocal. -/
theorem corrected_norm_identity (m a b ap bp u v s sp d dp z zp : R)
    (hp : a*ap ≠ 0) (hr : b*bp ≠ 0) (hx : 1+u+v ≠ 0)
    (uv : u*v = 1) (hs : s*sp = 1) (hd : d*dp = (1+u+v)^2)
    (markov : m^2 + (b*bp)^2 + (a*ap)^2 +
      (u+v)*(m*(b*bp)+m*(a*ap)+(b*bp)*(a*ap)) =
          3*(1+u+v)*m*(b*bp)*(a*ap))
    (h : d*(a*b)*z = s * weight m (b*bp) (a*ap) u v)
    (h' : dp*(ap*bp)*zp = sp * weight m (b*bp) (a*ap) v u) :
    (1+u+v)*(z*zp) = 3*m+u+v-2 := by
  have hn := norm_of_weight m (b*bp) (a*ap) u v uv markov
  have hm := congrArg₂ (· * ·) h h'
  have hc := mul_ne_zero (mul_ne_zero hx hr) hp
  apply mul_right_cancel₀ hc
  linear_combination hm - (a*ap*(b*bp)*z*zp)*hd +
    (weight m (b*bp) (a*ap) u v * weight m (b*bp) (a*ap) v u)*hs + hn

/-- At q=1, assuming the classical neighboring values are nonzero,
the corrected polynomial specializes to the fixed Markov number. -/
theorem corrected_eval_one (a b m z : R) (hd : (3 : R) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (markov : m^2+b^2+a^2 = 3*m*b*a)
    (certificate : 3*(a*b)*z = m^2+b^2+a^2) : z = m := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd ha) hb)
  linear_combination certificate + markov

end CorrectedNorm

#print axioms corrected_norm_identity

section VietaTree

variable {R : Type*} [CommRing R]

def vieta (x a c b : R) : R := 3*(x+1)*a*c-x*(a+c)-b

def markovEq (x a b c : R) : Prop :=
  a^2+b^2+c^2+x*(a*b+a*c+b*c) = 3*(1+x)*a*b*c

theorem markovEq_swap (x a b c : R) (h : markovEq x a b c) : markovEq x b a c := by
  unfold markovEq at *
  linear_combination h

theorem markovEq_vieta (x a b c : R) (h : markovEq x a b c) :
    markovEq x a c (vieta x a c b) := by
  unfold markovEq vieta at *
  linear_combination h

/-- Root (1,1,1), first step (1,1,x+2), then all binary paths.
The list stores the newest edge first. -/
def normTree (x : R) : List Bool → R × R × R
  | [] => (1,1,x+2)
  | w::ws =>
    let (a,b,c) := normTree x ws
    if w then (b,c,vieta x b c a) else (a,c,vieta x a c b)

theorem normTree_invariants (x d : R) (hd : d ∣ x+1) (path : List Bool) :
    let (a,b,c) := normTree x path
    markovEq x a b c ∧ unimodularTriple a b c ∧
      (d ∣ a-1) ∧ (d ∣ b-1) ∧ (d ∣ c-1) := by
  induction path with
  | nil =>
    have h : markovEq x 1 1 1 := by unfold markovEq; ring
    have hb := markovEq_vieta x 1 1 1 h
    have eq : vieta x 1 1 1 = x+2 := by unfold vieta; ring
    rw [eq] at hb
    refine ⟨hb,⟨1,0,0,by ring⟩,?_,?_,?_⟩
    · simp
    · simp
    · convert hd using 1
      ring
  | cons bit ws ih =>
    cases hv : normTree x ws with
    | mk a bc =>
      cases bc with
      | mk b c =>
        rw [hv] at ih
        rcases ih with ⟨h, hu, ha, hb, hc⟩
        cases bit
        · simp only [normTree,hv,Bool.false_eq_true,if_false]
          exact ⟨markovEq_vieta x a b c h, unimodular_vieta x a b c hu, ha,hc,
            mod_one_vieta d x a b c hd ha hb hc⟩
        · simp only [normTree,hv,if_true]
          obtain ⟨u,v,w,hw⟩ := hu
          have hu' : unimodularTriple b a c := ⟨v,u,w,by linear_combination hw⟩
          exact ⟨markovEq_vieta x b a c (markovEq_swap x a b c h),
            unimodular_vieta x b a c hu', hb,hc,mod_one_vieta d x b a c hd hb ha hc⟩

end VietaTree

section ClearedWeight

open Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

noncomputable def mirrorNorm (p : R[X]) : R[T;T⁻¹] :=
  p.toLaurent * p.reverse.toLaurent * T (-((p.natDegree : ℕ) : ℤ))

theorem clear_mirrorNorm (p : R[X]) (k : ℤ)
    (h : (p.natDegree : ℤ) ≤ k) :
    T k * mirrorNorm p =
      (p * p.reverse * X^(k - (p.natDegree : ℤ)).toNat).toLaurent := by
  simp only [mirrorNorm,map_mul,Polynomial.toLaurent_X_pow]
  rw [mul_comm (T k), mul_T_assoc, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  congr 1; omega

/-- Every numerator exponent is available as an ordinary polynomial
coefficient after clearing by q^d, using these three degree inequalities. -/
theorem clear_weight (m a b : R[X]) (d s : ℤ)
    (hm : (m.natDegree : ℤ) ≤ d)
    (hb : (b.natDegree : ℤ) ≤ d+s)
    (ha : (a.natDegree : ℤ) ≤ d-s) :
    ∃ scaled : R[X], scaled.toLaurent =
      T d * weight (mirrorNorm m) (mirrorNorm b) (mirrorNorm a) (T s) (T (-s)) := by
  refine ⟨m*m.reverse*X^(d-(m.natDegree : ℤ)).toNat +
    b*b.reverse*X^(d+s-(b.natDegree : ℤ)).toNat + a*a.reverse*X^(d-s-(a.natDegree : ℤ)).toNat,?_⟩
  rw [map_add,map_add,← clear_mirrorNorm m d hm,← clear_mirrorNorm b (d+s) hb,
    ← clear_mirrorNorm a (d-s) ha, T_add, T_sub]
  unfold weight
  simp only [mul_add, mul_assoc]

end ClearedWeight

#print axioms normTree_invariants
#print axioms clear_weight

section LaurentBridge

open Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

theorem mirrorNorm_eq (p : R[X]) :
    mirrorNorm p = p.toLaurent * invert p.toLaurent := by
  unfold mirrorNorm
  rw [toLaurent_reverse, ←mul_assoc, mul_T_assoc, add_neg_cancel, T_zero, mul_one]

@[simp] theorem invert_mirrorNorm (p : R[X]) : invert (mirrorNorm p) = mirrorNorm p := by
  rw [mirrorNorm_eq, map_mul, involutive_invert]
  exact mul_comm _ _

noncomputable def three : R[X] := X^2+X+1

theorem three_laurent (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (three : R[X]).toLaurent * T (-1) = 1 + T s + T (-s) := by
  have h1 : (T (2:ℕ) : R[T;T⁻¹]) * T (-1) = T 1 := by
    rw [← T_add]
    rfl
  have h2 : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by
    rw [← T_add]
    exact T_zero
  unfold three
  rw [map_add,map_add,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_X,map_one,
    add_mul,add_mul,h1,h2,one_mul]
  rcases hs with rfl | rfl <;> ring

theorem T_pair (h : ℤ) : (T h : R[T;T⁻¹]) * T (-h) = 1 := by
  rw [←T_add,add_neg_cancel,T_zero]

theorem three_norm (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (three : R[X]).toLaurent * invert (three : R[X]).toLaurent =
      (1 + T s + T (-s))^2 := by
  have e := three_laurent (R := R) s hs
  have inv := congrArg (invert (R := R)) e
  simp only [map_mul, map_add, map_one, invert_T, neg_neg] at inv
  calc
    (three : R[X]).toLaurent * invert (three : R[X]).toLaurent =
      ((three : R[X]).toLaurent * T (-1)) *
        (invert (three : R[X]).toLaurent * T 1) := by
        calc
          _ = ((three : R[X]).toLaurent * invert (three : R[X]).toLaurent) *
            ((T 1 : R[T;T⁻¹]) * T (-1)) := by rw [T_pair, mul_one]
          _ = _ := by ring
    _ = (1 + T s + T (-s))^2 := by
      rw [e,inv,pow_two]
      ring

end LaurentBridge

#print axioms three_norm

section IntegralBranch

open Polynomial LaurentPolynomial
local notation "L" => ℤ[T;T⁻¹]

/-- Polynomial realizations of a fixed-mirror-number branch. The
polynomiality theorem and degree arithmetic of the concrete original
mirror tree are not hidden axioms here; the branch provides certificates
of its steps and degree data explicitly. -/
structure RealizedBranch (m : ℤ[X]) (p : ℕ → ℤ[X]) (s : ℤ) : Prop where
  sign : s = 1 ∨ s = -1
  const : ∀ n, (p n).coeff 0 ≠ 0
  start : ∃ path : List Bool,
    normTree ((T s : L)+T (-s)) path = (mirrorNorm m, mirrorNorm (p 0), mirrorNorm (p 1))
  stride : ∀ n, (p (n+1)).natDegree = (p n).natDegree + m.natDegree + 1
  fixed_degree : 2 ≤ m.natDegree ∧ m.natDegree ≤ (p 1).natDegree
  mutation : ∀ n, (p (n+2)).toLaurent * (p n).reverse.toLaurent =
      T ((p (n+1)).natDegree : ℤ) * (T s * mirrorNorm m + mirrorNorm (p (n+1)))

private theorem shifted_branch_mutation {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ}
    (H : RealizedBranch m p s) (n : ℕ) :
    (p (n+2)).toLaurent * invert (p n).toLaurent =
      T ((m.natDegree : ℤ)+1) * (T s * mirrorNorm m + mirrorNorm (p (n+1))) := by
  have h := H.mutation n
  rw [toLaurent_reverse, ← mul_assoc] at h
  have h' := congrArg (· * (T (-((p n).natDegree : ℤ)) : L)) h
  simp only [mul_T_assoc, add_neg_cancel, T_zero, mul_one] at h'
  rw [mul_comm (T ((p (n+1)).natDegree : ℤ)), mul_T_assoc] at h'
  have degreeEq := H.stride n
  rw [show (↑(p (n+1)).natDegree : ℤ) + -↑(p n).natDegree = ↑m.natDegree + 1 by omega] at h'
  exact h'.trans (mul_comm _ _)

private theorem shifted_branch_exchange {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ}
    (H : RealizedBranch m p s) (n : ℕ) :
    mirrorNorm (p (n+2)) * mirrorNorm (p n) = mirrorNorm m ^ 2 +
      ((T s : L) + T (-s)) * mirrorNorm m * mirrorNorm (p (n+1)) + mirrorNorm (p (n+1))^2 := by
  have h := shifted_branch_mutation H n
  have inv := congrArg (invert (R := ℤ)) h
  simp only [map_mul, map_add, invert_T, invert_mirrorNorm] at inv
  rw [involutive_invert (p n).toLaurent] at inv
  calc
    _ = ((p (n+2)).toLaurent * invert (p n).toLaurent) *
      (invert (p (n+2)).toLaurent * (p n).toLaurent) := by
        simp only [mirrorNorm_eq]
        ring
    _ = (T s * mirrorNorm m + mirrorNorm (p (n+1))) *
      (T (-s) * mirrorNorm m + mirrorNorm (p (n+1))) := by
        rw [h,inv]
        calc
          _ = ((T (↑m.natDegree+1) : L) * T (-(↑m.natDegree+1))) *
            ((T s * mirrorNorm m + mirrorNorm (p (n+1))) *
            (T (-s) * mirrorNorm m + mirrorNorm (p (n+1)))) := by ring
          _ = _ := by rw [T_pair,one_mul]
    _ = _ := by
      linear_combination mirrorNorm m ^ 2 * T_pair (R := ℤ) s

private theorem mirrorNorm_ne_zero (f : ℤ[X]) (hf : f.coeff 0 ≠ 0) : mirrorNorm f ≠ 0 := by
  have fn : f ≠ 0 := by rintro rfl; exact hf (by simp)
  have fl : f.toLaurent ≠ 0 := Polynomial.toLaurent_ne_zero.mpr fn
  rw [mirrorNorm_eq]
  exact mul_ne_zero fl (map_ne_zero_iff _ (invert (R := ℤ)).injective |>.mpr fl)

private theorem markov_vieta_product {R : Type*} [CommRing R] (x a b c : R)
    (h : markovEq x a b c) : vieta x a c b * b = a^2+x*a*c+c^2 := by
  unfold markovEq vieta at *
  linear_combination -h

private theorem branch_norm_reachable {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ}
    (H : RealizedBranch m p s) (n : ℕ) :
    ∃ path : List Bool, normTree ((T s : L)+T (-s)) path =
      (mirrorNorm m, mirrorNorm (p n), mirrorNorm (p (n+1))) := by
  induction n with
  | zero => exact H.start
  | succ n ih =>
    obtain ⟨path,hpath⟩ := ih
    have hx : (three : ℤ[X]).toLaurent ∣ (T s : L)+T (-s)+1 := by
      refine ⟨T (-1),?_⟩
      rw [three_laurent s H.sign]
      ring
    have inv := normTree_invariants ((T s : L)+T (-s)) (three : ℤ[X]).toLaurent hx path
    rw [hpath] at inv
    have hm := markov_vieta_product ((T s : L)+T (-s)) (mirrorNorm m)
      (mirrorNorm (p n)) (mirrorNorm (p (n+1))) inv.1
    have unshift := shifted_branch_exchange H n
    have E : mirrorNorm (p (n+2)) =
      vieta ((T s : L)+T (-s)) (mirrorNorm m) (mirrorNorm (p (n+1))) (mirrorNorm (p n)) := by
      apply mul_right_cancel₀ (mirrorNorm_ne_zero _ (H.const n))
      rw [unshift,hm]
    refine ⟨false::path,?_⟩
    simp only [normTree,hpath,Bool.false_eq_true,if_false,←E]

private theorem corrected_certificate_equiv {R : Type*} [CommRing R] [IsDomain R]
    (m a b c ap bp cp u v h scale denom z : R)
    (ha : a ≠ 0) (hc : c ≠ 0) (hap : ap ≠ 0)
    (uv : u*v = 1) (mstep : c*ap = h*(u*m+b*bp))
    (ex : (c*cp)*(a*ap) = m^2 + (u+v)*m*(b*bp) + (b*bp)^2) :
    (denom*(a*b)*z = scale*weight m (b*bp) (a*ap) u v) ↔
      (denom*(b*c)*z = (scale*h)*weight m (c*cp) (b*bp) u v) := by
  have cross := norm_exchange m (b*bp) (a*ap) (c*cp) u v uv ex
  constructor
  · intro old
    apply mul_right_cancel₀ (mul_ne_zero ha hap)
    linear_combination (c*ap)*old + (scale*weight m (b*bp) (a*ap) u v)*mstep -
      (scale*h)*cross
  · intro new
    apply mul_right_cancel₀ (mul_ne_zero hc hap)
    linear_combination (a*ap)*new - (scale*weight m (b*bp) (a*ap) u v)*mstep +
      (scale*h)*cross

noncomputable def correctedCertificate (m : ℤ[X]) (p : ℕ → ℤ[X]) (s : ℤ) (z : ℤ[X]) (n : ℕ) : Prop :=
  (three : ℤ[X]).toLaurent * ((p n).toLaurent * (p (n+1)).toLaurent) * z.toLaurent =
  T ((p (n+2)).natDegree+s : ℤ) *
    weight (mirrorNorm m) (mirrorNorm (p (n+1))) (mirrorNorm (p n)) (T s) (T (-s))

private theorem branch_certificate_equiv {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ}
    (H : RealizedBranch m p s) (z : ℤ[X]) (n : ℕ) :
    correctedCertificate m p s z n ↔ correctedCertificate m p s z (n+1) := by
  have diff := H.stride (n+2)
  have shift : ((p (n+1+2)).natDegree+s : ℤ) =
      ((p (n+2)).natDegree+s : ℤ)+((m.natDegree : ℤ)+1) := by
    rw [show n+1+2 = n+2+1 by omega]
    omega
  have nz (i : ℕ) : (p i).toLaurent ≠ 0 := by
    apply Polynomial.toLaurent_ne_zero.mpr
    rintro h
    exact H.const i (by simp [h])
  unfold correctedCertificate
  rw [shift,T_add ((p (n+2)).natDegree+s : ℤ) ((m.natDegree : ℤ)+1)]
  rw [mirrorNorm_eq (p n),mirrorNorm_eq (p (n+1)),mirrorNorm_eq (p (n+2))]
  apply corrected_certificate_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ (nz n) (nz (n+2))
  · exact (map_ne_zero_iff _ (invert (R := ℤ)).injective).mpr (nz n)
  · exact T_pair s
  · simpa only [mirrorNorm_eq] using shifted_branch_mutation H n
  · simpa only [mirrorNorm_eq] using shifted_branch_exchange H n



/-- The repaired normalized value is represented by one integer polynomial,
simultaneously at every valid index of a realized fixed branch. -/
theorem corrected_integral {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ}
    (H : RealizedBranch m p s) :
    ∃ z : ℤ[X], ∀ n, correctedCertificate m p s z n := by
  let Xq : L := T s + T (-s)
  let D : ℤ[X] := three
  let d := ((p 3).natDegree+s : ℤ)
  have hd : D.toLaurent ∣ Xq+1 := by
    refine ⟨T (-1),?_⟩
    rw [show D.toLaurent * T (-1) = 1+Xq by
      unfold D Xq
      rw [three_laurent s H.sign]
      ring]
    ring
  have hd' : D.toLaurent ∣ 1+(T s : L)+T (-s) :=
    (show 1+(T s : L)+T (-s) = Xq+1 by unfold Xq; ring) ▸ hd
  obtain ⟨path,hpath⟩ := branch_norm_reachable H 1
  have r := normTree_invariants Xq D.toLaurent hd path
  change normTree Xq path = (mirrorNorm m,mirrorNorm (p 1),mirrorNorm (p 2)) at hpath
  rw [hpath] at r
  rcases r with ⟨mark,unim,modm,moda,modb⟩
  have mark' : markovEq Xq (mirrorNorm (p 1)) (mirrorNorm (p 2)) (mirrorNorm m) := by
    unfold markovEq at *
    linear_combination mark
  have unim' : unimodularTriple (mirrorNorm (p 1)) (mirrorNorm (p 2)) (mirrorNorm m) := by
    obtain ⟨x,y,z,h⟩ := unim
    exact ⟨y,z,x,by linear_combination h⟩
  have pair := pair_bezout _ _ _ _ unim' mark'
  have bef := shifted_branch_mutation H 0
  have aft := congrArg (invert (R := ℤ)) (shifted_branch_mutation H 1)
  simp only [map_mul,map_add,invert_mirrorNorm,invert_T] at aft
  rw [involutive_invert (p 1).toLaurent] at aft
  rw [mirrorNorm_eq (p 1),mirrorNorm_eq (p 2)] at pair
  rw [mirrorNorm_eq (p 1)] at moda bef
  rw [mirrorNorm_eq (p 2)] at modb aft
  have div := laurent_weight_divisibility D.toLaurent (mirrorNorm m) (p 1).toLaurent
    (p 2).toLaurent (invert (p 1).toLaurent) (invert (p 2).toLaurent)
    (invert (p 3).toLaurent) (invert (p 0).toLaurent) (T s) (T (-s))
    (T (↑m.natDegree+1)) (T (-(↑m.natDegree+1))) (T_pair s)
    (T_pair (↑m.natDegree+1)) bef aft
    hd' modm moda modb pair
  rw [←mirrorNorm_eq (p 2),←mirrorNorm_eq (p 1)] at div
  have eq1 := H.stride 1
  have eq2 := H.stride 2
  change (p 2).natDegree = (p 1).natDegree + m.natDegree + 1 at eq1
  change (p 3).natDegree = (p 2).natDegree + m.natDegree + 1 at eq2
  have hs := H.sign
  have hm := H.fixed_degree
  obtain ⟨scaled,hscaled⟩ := clear_weight m (p 1) (p 2) d s
    (by unfold d; omega) (by unfold d; omega) (by unfold d; omega)
  obtain ⟨z,hz⟩ := integral_polynomial_of_cleared_weight
    (show D.coeff 0 ≠ 0 by simp [D,three,pow_two,mul_coeff_zero])
    (H.const 1) (H.const 2) hscaled div
  have hcert : correctedCertificate m p s z 1 := by
    have e := congrArg (Polynomial.toLaurent (R := ℤ)) hz
    simp only [map_mul] at e
    rw [hscaled] at e
    exact e.symm
  refine ⟨z,?_⟩
  intro n
  induction n with
  | zero => exact (branch_certificate_equiv H z 0).mpr hcert
  | succ n ih => exact (branch_certificate_equiv H z n).mp ih



/-- The invariant has the proposed norm, without dividing a Laurent expression. -/
theorem corrected_norm {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ} {z : ℤ[X]}
    (H : RealizedBranch m p s) (hz : correctedCertificate m p s z 0) :
    (1+T s+T (-s))*mirrorNorm z = 3*mirrorNorm m+T s+T (-s)-2 := by
  let Xq : L := T s + T (-s)
  let D : ℤ[X] := three
  let e : ℤ := (p 2).natDegree+s
  have hD : D.coeff 0 ≠ 0 := by simp [D,three,pow_two,mul_coeff_zero]
  have nD : D.toLaurent ≠ 0 := by
    apply Polynomial.toLaurent_ne_zero.mpr
    intro h
    exact hD (by simp [h])
  have qnz : 1+T s+T (-s) ≠ (0 : L) := by
    rw [←three_laurent s H.sign]
    exact mul_ne_zero nD (isUnit_T _).ne_zero
  have hd : D.toLaurent ∣ Xq+1 := by
    refine ⟨T (-1),?_⟩
    unfold Xq D
    rw [three_laurent s H.sign]
    ring
  obtain ⟨path,hpath⟩ := H.start
  have r := normTree_invariants Xq D.toLaurent hd path
  change normTree Xq path = (mirrorNorm m,mirrorNorm (p 0),mirrorNorm (p 1)) at hpath
  rw [hpath] at r
  have mark : markovEq Xq (mirrorNorm m) (mirrorNorm (p 1)) (mirrorNorm (p 0)) := by
    unfold markovEq at *
    linear_combination r.1
  unfold correctedCertificate at hz
  simp only [Nat.zero_add] at hz
  have inv := congrArg (invert (R := ℤ)) hz
  simp only [map_mul,map_add,invert_mirrorNorm,invert_T,neg_neg,weight] at inv
  rw [mirrorNorm_eq (p 0),mirrorNorm_eq (p 1)] at mark hz inv
  have hp0 : (p 0).toLaurent * invert (p 0).toLaurent ≠ 0 := by
    rw [←mirrorNorm_eq]
    exact mirrorNorm_ne_zero _ (H.const 0)
  have hp1 : (p 1).toLaurent * invert (p 1).toLaurent ≠ 0 := by
    rw [←mirrorNorm_eq]
    exact mirrorNorm_ne_zero _ (H.const 1)
  have xadd : 1+Xq = 1+T s+T (-s) := by unfold Xq; ring
  unfold markovEq at mark
  rw [xadd] at mark
  rw [mirrorNorm_eq z]
  exact corrected_norm_identity (mirrorNorm m) (p 0).toLaurent (p 1).toLaurent
    (invert (p 0).toLaurent) (invert (p 1).toLaurent) (T s) (T (-s)) (T e) (T (-e))
    D.toLaurent (invert D.toLaurent) z.toLaurent (invert z.toLaurent)
    hp0 hp1 qnz (T_pair s) (T_pair e) (three_norm s H.sign) mark hz inv

noncomputable def laurentAtOne : L →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

@[simp] theorem atOne_T (n : ℤ) : laurentAtOne (T n) = 1 := by
  simp [laurentAtOne, LaurentPolynomial.eval₂_T]

@[simp] theorem atOne_poly (f : ℤ[X]) : laurentAtOne f.toLaurent = f.eval 1 := by
  exact LaurentPolynomial.eval₂_toLaurent (RingHom.id ℤ) _ f

theorem atOne_invert (f : L) : laurentAtOne (invert f) = laurentAtOne f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | C_mul_T n c => simp

@[simp] theorem atOne_mirrorNorm (f : ℤ[X]) : laurentAtOne (mirrorNorm f) = f.eval 1 * f.eval 1 := by
  rw [mirrorNorm_eq, map_mul, atOne_invert, atOne_poly]

/-- Evaluating the corrected polynomial at 1 returns the fixed classical value.
Positivity of the three classical entries chooses the positive square root. -/
theorem corrected_specialization {m : ℤ[X]} {p : ℕ → ℤ[X]} {s : ℤ} {z : ℤ[X]}
    (H : RealizedBranch m p s) (hz : correctedCertificate m p s z 0)
    (hm : 0 < m.eval 1) (hp0 : 0 < (p 0).eval 1) (hp1 : 0 < (p 1).eval 1) :
    z.eval 1 = m.eval 1 := by
  let Xq : L := T s + T (-s)
  let D : ℤ[X] := three
  have hd : D.toLaurent ∣ Xq+1 := by
    refine ⟨T (-1),?_⟩
    unfold Xq D
    rw [three_laurent s H.sign]
    ring
  obtain ⟨path,hpath⟩ := H.start
  have r := normTree_invariants Xq D.toLaurent hd path
  change normTree Xq path = (mirrorNorm m,mirrorNorm (p 0),mirrorNorm (p 1)) at hpath
  rw [hpath] at r
  have mark := r.1
  unfold markovEq at mark
  have mk := congrArg laurentAtOne mark
  simp only [Xq,map_pow,map_mul,map_add,map_one,map_ofNat,atOne_T,atOne_mirrorNorm] at mk
  let M := m.eval 1
  let A := (p 0).eval 1
  let B := (p 1).eval 1
  change 0 < M at hm
  change 0 < A at hp0
  change 0 < B at hp1
  change (M*M)^2+(A*A)^2+(B*B)^2+(1+1)*(M*M*(A*A)+M*M*(B*B)+A*A*(B*B)) =
    3*(1+(1+1))*(M*M)*(A*A)*(B*B) at mk
  have hProd : (M^2+B^2+A^2-3*M*B*A)*(M^2+B^2+A^2+3*M*B*A) = 0 := by
    linear_combination mk
  have hPlus : 0 < M^2+B^2+A^2+3*M*B*A := by positivity
  have hv : M^2+B^2+A^2 = 3*M*B*A :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hPlus.ne')
  have hInt := congrArg laurentAtOne hz
  simp only [correctedCertificate,weight,map_mul,map_add,atOne_T,atOne_poly,atOne_mirrorNorm,
    one_mul] at hInt
  have h3 : (three : ℤ[X]).eval 1 = 3 := by simp [three]
  rw [h3] at hInt
  apply corrected_eval_one A B M _ (by decide) hp0.ne' hp1.ne' hv
  linear_combination hInt

#print axioms corrected_norm
#print axioms corrected_specialization
#print axioms corrected_integral

end IntegralBranch

#print axioms branch_certificate_equiv
#print axioms numerator_factors
#print axioms norm_of_weight
#print axioms corrected_all_indices
end Mirror61
