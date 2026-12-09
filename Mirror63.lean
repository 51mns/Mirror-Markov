import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MirrorMarkov.Conjecture63
open Polynomial
noncomputable section

abbrev P := Polynomial ℤ
abbrev Label := ℕ × ℕ

def plus (a b : Label) : Label := (a.1+b.1,a.2+b.2)
def left (a : Label) : Label := (a.1,a.1+a.2)
def right (a : Label) : Label := (a.1+a.2,a.2)
def frame : List Bool → Label × Label
  | [] => ((0,1),(1,0))
  | bit::p => let (a,b) := frame p
              if bit then (plus a b,b) else (a,plus a b)
def label (p : List Bool) : Label := plus (frame p).1 (frame p).2

private theorem frame_append_single (p : List Bool) (b : Bool) :
    frame (p ++ [b]) =
      let (u,v) := frame p
      if b then (right u,right v) else (left u,left v) := by
  induction p with
  | nil => cases b <;> rfl
  | cons bit p ih =>
    simp only [List.cons_append, frame, ih]
    cases hp : frame p with
    | mk u v =>
      rcases u with ⟨u₁,u₂⟩
      rcases v with ⟨v₁,v₂⟩
      cases b <;> cases bit <;> simp [plus,left,right] <;> omega

theorem label_append (p : List Bool) (b : Bool) :
    label (p ++ [b]) = if b then right (label p) else left (label p) := by
  unfold label
  rw [frame_append_single]
  cases h : frame p with
  | mk u v =>
    rcases u with ⟨u₁,u₂⟩
    rcases v with ⟨v₁,v₂⟩
    cases b <;> simp [plus,left,right] <;> omega

theorem label_pos (p : List Bool) : 0 < (label p).1 ∧ 0 < (label p).2 := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p b ih =>
    rw [label_append]
    cases b <;> simp [left,right] <;> omega

theorem label_injective : Function.Injective label := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro q h
    induction q using List.reverseRecOn with
    | nil => rfl
    | append_singleton q b _ =>
      have hx := label_pos q
      rw [label_append] at h
      change ((1,1) : Label) = _ at h
      cases b
      · have hf := congrArg Prod.snd h
        simp [left] at hf
        omega
      · have hf := congrArg Prod.fst h
        simp [right] at hf
        omega
  | append_singleton p a ih =>
    intro q h
    have hp := label_pos p
    rw [label_append] at h
    induction q using List.reverseRecOn with
    | nil =>
      change _ = ((1,1) : Label) at h
      cases a
      · have hf := congrArg Prod.snd h
        simp [left] at hf
        omega
      · have hf := congrArg Prod.fst h
        simp [right] at hf
        omega
    | append_singleton q b _ =>
      rw [label_append] at h
      have hq := label_pos q
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      cases a <;> cases b <;> simp [left,right] at h₁ h₂
      · have e : label p = label q := Prod.ext (by omega) (by omega)
        rw [ih e]
      · omega
      · omega
      · have e : label p = label q := Prod.ext (by omega) (by omega)
        rw [ih e]

def mutate (a c b : P) : P := C 3 * (X+1)*a*c - X*(a+c) - b

def baseC : P := C 2 * X^2 + C 6 * X + C 5

def vertex : List Bool → P × P × P
  | [] => (1,X+C 2,baseC)
  | bit::p => let (a,b,c) := vertex p
              if bit then (c,b,mutate b c a) else (a,c,mutate a c b)

private theorem top_of_add {f g : P} (h : g.natDegree < f.natDegree) :
    (f+g).natDegree = f.natDegree ∧ (f+g).leadingCoeff = f.leadingCoeff := by
  have hn := natDegree_add_eq_left_of_natDegree_lt h
  refine ⟨hn,?_⟩
  rw [leadingCoeff, hn, coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero, coeff_natDegree]

private theorem mul_le (a b : P) : (a*b).natDegree ≤ a.natDegree+b.natDegree :=
  natDegree_mul_le

theorem mut_nonconstant (a c b : P) (ha : 0 < a.natDegree)
    (hac : a.natDegree < c.natDegree) (hbc : b.natDegree < c.natDegree) :
    (mutate a c b).natDegree = a.natDegree + c.natDegree + 1 ∧
    (mutate a c b).leadingCoeff = 3 * a.leadingCoeff * c.leadingCoeff := by
  have ha0 : a ≠ 0 := by intro hh; rw [hh,natDegree_zero] at ha; omega
  have hc0 : c ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hac; omega
  have ht : (C (3:ℤ) * X * a * c).natDegree = a.natDegree+c.natDegree+1 := by
    rw [natDegree_mul (by exact mul_ne_zero (mul_ne_zero (by simp) X_ne_zero) ha0) hc0,
        natDegree_mul (mul_ne_zero (by simp) X_ne_zero) ha0,
        natDegree_mul (by simp) X_ne_zero, natDegree_C, natDegree_X]
    omega
  have hb₁ := mul_le (C 3 * a) c
  have hb₂ := mul_le (C 3) a
  have hb₃ := mul_le X (a+c)
  have hb₄ := natDegree_add_le a c
  have hb₅ := natDegree_sub_le (C 3*a*c) (X*(a+c))
  have hb₆ := natDegree_sub_le (C 3*a*c - X*(a+c)) b
  rw [natDegree_C] at hb₂
  rw [natDegree_X] at hb₃
  rw [Nat.max_eq_right hac.le] at hb₄
  have hh : (C (3:ℤ)*a*c-X*(a+c)-b).natDegree < (C (3:ℤ)*X*a*c).natDegree := by
    rw [ht]
    omega
  have id : mutate a c b = C 3*X*a*c + (C 3*a*c-X*(a+c)-b) := by unfold mutate; ring
  rw [id]
  obtain ⟨hd,hl⟩ := top_of_add hh
  exact ⟨hd.trans ht, by rw [hl]; simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]⟩

private theorem mut_one (c b : P) (hc : 0 < c.natDegree) (hbc : b.natDegree < c.natDegree) :
    (mutate 1 c b).natDegree = c.natDegree + 1 ∧
    (mutate 1 c b).leadingCoeff = 2 * c.leadingCoeff := by
  have hc0 : c ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hc; omega
  have ht : (C (2:ℤ)*X*c).natDegree = c.natDegree+1 := by
    rw [natDegree_mul (mul_ne_zero (by simp) X_ne_zero) hc0,
        natDegree_mul (by simp) X_ne_zero, natDegree_C, natDegree_X]
    omega
  have hb₁ := mul_le (C 3) c
  rw [natDegree_C] at hb₁
  have hb₂ := natDegree_sub_le (C (3:ℤ)*c) X
  rw [natDegree_X] at hb₂
  have hb₃ := natDegree_sub_le (C 3*c-X) b
  have hh : (C (3:ℤ)*c-X-b).natDegree < (C (2:ℤ)*X*c).natDegree := by
    rw [ht]
    omega
  have id : mutate 1 c b = C 2*X*c + (C 3*c-X-b) := by
    unfold mutate
    have h3 : (C (3:ℤ) : P) = C 2 + 1 := by rw [← map_one C, ← map_add]; norm_num
    rw [h3]
    ring
  rw [id]
  obtain ⟨hd,hl⟩ := top_of_add hh
  exact ⟨hd.trans ht, by rw [hl]; simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]⟩


/- The coordinates of a fraction a/b are (a, b-a); mediants add these
   pairs. The endpoints 0/1 and 1/1 are therefore (0,1) and (1,0). -/
def fingerprint (l : Label) : ℤ :=
  if l.1 = 0 then 1 else 2 ^ l.2 * 3 ^ (l.1 - 1)

structure Fits (l : Label) (p : P) : Prop where
  degree : p.natDegree = 2*l.1 + l.2 - 1
  leading : p.leadingCoeff = fingerprint l
  zeroEndpoint : l.1 = 0 → l.2 = 1 ∧ p = 1

private theorem base_fits :
    Fits (0,1) 1 ∧ Fits (1,0) (X+C 2) ∧ Fits (1,1) baseC := by
  have hD : (X+C (2:ℤ)).natDegree = 1 ∧ (X+C (2:ℤ)).leadingCoeff = 1 := by
    simpa using (top_of_add (f := (X : P)) (g := C 2) (by simp))
  have hd₂ : (C (2:ℤ)*X^2).natDegree = 2 := by
    rw [natDegree_mul (by simp) (by simp), natDegree_C,natDegree_X_pow]
  have hr : (C (6:ℤ)*X+C 5).natDegree < (C (2:ℤ)*X^2).natDegree := by
    have h := natDegree_add_le (C (6:ℤ)*X) (C 5)
    have hmul := mul_le (C 6) X
    rw [natDegree_C,natDegree_X] at hmul
    rw [natDegree_C] at h
    omega
  obtain ⟨hd, hl⟩ := top_of_add hr
  refine ⟨⟨by simp, by simp [fingerprint], by simp⟩,⟨hD.1, by simpa [fingerprint] using hD.2, by simp⟩,
    ⟨?_, ?_, by simp⟩⟩
  · unfold baseC
    rw [add_assoc, hd, hd₂]
    decide
  · unfold baseC
    rw [add_assoc, hl]
    simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, leadingCoeff_X]
    norm_num [fingerprint]

private theorem next_fits (u v : Label) (a c b : P)
    (fa : Fits u a) (fc : Fits v c)
    (hv1 : 0 < v.1) (hv2 : 0 < v.2)
    (hac : a.natDegree < c.natDegree) (hbc : b.natDegree < c.natDegree) :
    Fits (plus u v) (mutate a c b) := by
  by_cases hu : u.1 = 0
  · obtain ⟨hu2,ha⟩ := fa.zeroEndpoint hu
    rw [ha] at *
    have hc : 0 < c.natDegree := by rw [fc.degree]; omega
    obtain ⟨hd, hl⟩ := mut_one c b hc hbc
    refine ⟨?_,?_,?_⟩
    · rw [hd, fc.degree]; simp [plus]; omega
    · rw [hl, fc.leading]
      simp only [plus,fingerprint,Prod.fst,Prod.snd,hu,hu2,zero_add,
        if_neg (Nat.ne_of_gt hv1)]
      rw [pow_add,pow_one]
      ring
    · simp [plus,hu,Nat.ne_of_gt hv1]
  · have ha : 0 < a.natDegree := by rw [fa.degree]; omega
    obtain ⟨hd, hl⟩ := mut_nonconstant a c b ha hac hbc
    refine ⟨?_,?_,?_⟩
    · rw [hd,fa.degree,fc.degree]; simp [plus]; omega
    · rw [hl, fa.leading, fc.leading]
      have hsum : u.1 + v.1 ≠ 0 := by omega
      simp only [plus,fingerprint,Prod.fst,Prod.snd,
        if_neg hu,if_neg (Nat.ne_of_gt hv1),if_neg hsum]
      have hpow : u.1 + v.1 - 1 = (u.1-1) + (v.1-1) + 1 := by omega
      rw [hpow]
      simp only [pow_add, pow_one]
      ring
    · simp [plus]
      omega

private theorem props (p : List Bool) :
    Fits (frame p).1 (vertex p).1 ∧
    Fits (frame p).2 (vertex p).2.1 ∧
    Fits (label p) (vertex p).2.2 ∧
    (vertex p).1.natDegree < (vertex p).2.2.natDegree ∧
    (vertex p).2.1.natDegree < (vertex p).2.2.natDegree := by
  induction p with
  | nil =>
    obtain ⟨h1,h2,h3⟩ := base_fits
    refine ⟨h1,h2,h3,?_,?_⟩
    · change (1:P).natDegree < baseC.natDegree
      rw [h1.degree,h3.degree]; decide
    · change (X+C (2:ℤ)).natDegree < baseC.natDegree
      rw [h2.degree,h3.degree]; decide
  | cons bit p ih =>
    have hp := label_pos p
    rcases hxy : frame p with ⟨u,v⟩
    rcases habc : vertex p with ⟨a,b,c⟩
    rw [hxy,habc] at ih
    rcases ih with ⟨fa,fb,fc,hac,hbc⟩
    have hlabel : label p = plus u v := by simp [label,hxy]
    rw [hlabel] at hp fc
    have hnext {l : Label} {q : P} (fq : Fits l q)
        (hn : Fits (plus (plus u v) l) (mutate q c (if bit then a else b))) :
        c.natDegree < (mutate q c (if bit then a else b)).natDegree := by
      rw [fc.degree,hn.degree]
      rcases l with ⟨x,y⟩
      by_cases hx : x = 0
      · have hy := (fq.zeroEndpoint hx).1
        simp only [plus,Prod.fst,Prod.snd] at *
        omega
      · simp only [plus,Prod.fst,Prod.snd] at *
        omega
    cases bit
    · have fnew := next_fits u (plus u v) a c b fa fc hp.1 hp.2 hac hbc
      have hc : c.natDegree < (mutate a c b).natDegree := by
        apply hnext fa
        simpa [plus,Nat.add_comm] using fnew
      simpa [frame,vertex,label,hxy,habc] using
        And.intro fa (And.intro fc (And.intro fnew (And.intro (hac.trans hc) hc)))
    · have fnew := next_fits v (plus u v) b c a fb fc hp.1 hp.2 hbc hac
      have hc : c.natDegree < (mutate b c a).natDegree := by
        apply hnext fb
        simpa [plus,Nat.add_comm] using fnew
      have fnew' : Fits (plus (plus u v) v) (mutate b c a) := by
        simpa [plus,Nat.add_comm] using fnew
      simpa [frame,vertex,label,hxy,habc] using
        And.intro fc (And.intro fb (And.intro fnew' (And.intro hc (hbc.trans hc))))

/-- All paths, not a finite enumeration: if `label p = (a,b-a)`, the squared
center has degree `a+b-1` and leading coefficient `2^(b-a)*3^(a-1)`. -/
theorem all_paths_formula (p : List Bool) :
    (vertex p).2.2.natDegree = 2*(label p).1 + (label p).2 - 1 ∧
    (vertex p).2.2.leadingCoeff = 2^(label p).2 * 3^((label p).1 - 1) := by
  have f := (props p).2.2.1
  exact ⟨f.degree, by simpa [fingerprint, (Nat.ne_of_gt (label_pos p).1)] using f.leading⟩

theorem center_unique_degree (p : List Bool) :
    (vertex p).1.natDegree < (vertex p).2.2.natDegree ∧
    (vertex p).2.1.natDegree < (vertex p).2.2.natDegree :=
  (props p).2.2.2


private theorem decode_integral_powers (a b c d : ℕ)
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (he : (2:ℤ)^b * 3^(a-1) = 2^d * 3^(c-1)) :
    a = c ∧ b = d := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have G : (2:ℕ)^b * 3^(a-1) = 2^d * 3^(c-1) := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
  have f := congrArg Nat.factorization G
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide) : 2^b ≠ 0)
        (pow_ne_zero _ (by decide) : 3^(a-1) ≠ 0),
      Nat.factorization_mul (pow_ne_zero _ (by decide) : 2^d ≠ 0)
        (pow_ne_zero _ (by decide) : 3^(c-1) ≠ 0),
      h2.factorization_pow, h3.factorization_pow, h2.factorization_pow, h3.factorization_pow] at f
  have fb := congrArg (fun g : ℕ →₀ ℕ => g 2) f
  have fa := congrArg (fun g : ℕ →₀ ℕ => g 3) f
  have eb : b = d := by simpa [Finsupp.single_apply] using fb
  have ea : a-1 = c-1 := by simpa [Finsupp.single_apply] using fa
  omega

/-- The squared center's leading coefficient alone recovers its path. -/
theorem leadingCoeff_injective :
    Function.Injective (fun p => (vertex p).2.2.leadingCoeff) := by
  intro p q he
  change (vertex p).2.2.leadingCoeff = (vertex q).2.2.leadingCoeff at he
  rw [(all_paths_formula p).2, (all_paths_formula q).2] at he
  obtain ⟨ha,hb⟩ := decode_integral_powers _ _ _ _ (label_pos p).1 (label_pos q).1 he
  exact label_injective (Prod.ext ha hb)

theorem squared_center_injective : Function.Injective (fun p => (vertex p).2.2) := by
  intro a b h
  exact leadingCoeff_injective (congrArg Polynomial.leadingCoeff h)

#print axioms label_injective
#print axioms all_paths_formula
#print axioms squared_center_injective


abbrev LP := LaurentPolynomial ℤ

/-- Substitution of x by q+q⁻¹, as an exact Laurent-polynomial ring map. -/
def subst : P →+* LP :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

def mirrorNorm (p : P) : LP :=
  p.toLaurent * LaurentPolynomial.invert p.toLaurent

private def topAt (f : LP) (d k : ℤ) : Prop :=
  f d = k ∧ ∀ i : ℤ, d < i → f i = 0

private theorem shift_apply (f : LP) (n i : ℤ) :
    (f * (LaurentPolynomial.T n : LP) : LP) i = f (i - n) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | C_mul_T m a =>
    rw [LaurentPolynomial.mul_T_assoc]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, Finsupp.single_apply]
    by_cases h : m+n=i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

private theorem topAt_shift (f : LP) (d k n : ℤ) (h : topAt f d k) :
    topAt (f * LaurentPolynomial.T n) (d+n) k := by
  refine ⟨?_, ?_⟩
  · rw [shift_apply, add_sub_cancel_right]
    exact h.1
  · intro i hi
    rw [shift_apply]
    exact h.2 _ (by omega)

private theorem topAt_unshift (f : LP) (d k n : ℤ)
    (h : topAt (f * LaurentPolynomial.T n) (d+n) k) : topAt f d k := by
  have he := topAt_shift (f * LaurentPolynomial.T n) (d+n) k (-n) h
  simpa [add_assoc] using he

private theorem topAt_add_lower {f g : LP} {d k e l : ℤ}
    (hf : topAt f d k) (hg : topAt g e l) (hlt : e < d) : topAt (f+g) d k := by
  refine ⟨?_,?_⟩
  · rw [Finsupp.add_apply,hf.1,hg.2 _ hlt,add_zero]
  · intro i hi
    rw [Finsupp.add_apply,hf.2 i hi,hg.2 i (hlt.trans hi),add_zero]

private theorem topAt_C (a : ℤ) : topAt (LaurentPolynomial.C a) 0 a := by
  refine ⟨?_,?_⟩
  · rw [LaurentPolynomial.C_apply, if_pos rfl]
  · intro i hi
    rw [LaurentPolynomial.C_apply, if_neg (ne_of_gt hi)]

@[simp] theorem subst_C (a : ℤ) : subst (C a) = LaurentPolynomial.C a := by simp [subst]
@[simp] theorem subst_X : subst X = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  simp [subst]

private theorem topAt_subst (p : P) :
    topAt (subst p) (p.natDegree : ℤ) p.leadingCoeff := by
  induction p using Polynomial.recOnHorner with
  | M0 => simp [topAt,Finsupp.zero_apply]
  | MC p a hp0 _ ih =>
    by_cases hp : p = 0
    · rw [hp,zero_add,Polynomial.natDegree_C,leadingCoeff_C,Nat.cast_zero,subst_C]
      exact topAt_C a
    have hd : 0 < p.natDegree := by
      by_contra! h
      exact hp (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),hp0,map_zero])
    have ht := top_of_add (f:=p) (g:=C a) (by simpa using hd)
    rw [map_add,subst_C,ht.1,ht.2]
    exact topAt_add_lower ih (topAt_C a) (by exact_mod_cast hd)
  | MX p hp ih =>
    rw [map_mul,subst_X,mul_add,natDegree_mul_X hp,leadingCoeff_mul,leadingCoeff_X,mul_one]
    exact_mod_cast (topAt_add_lower (topAt_shift _ _ _ (1:ℤ) ih)
      (topAt_shift _ _ _ (-1:ℤ) ih) (by omega))

private theorem topAt_toLaurent (p : P) :
    topAt p.toLaurent (p.natDegree : ℤ) p.leadingCoeff := by
  induction p using Polynomial.recOnHorner with
  | M0 => simp [topAt,Finsupp.zero_apply]
  | MC p a hp0 _ ih =>
    by_cases hp : p = 0
    · rw [hp,zero_add,Polynomial.natDegree_C,leadingCoeff_C,Nat.cast_zero,Polynomial.toLaurent_C]
      exact topAt_C a
    have hd : 0 < p.natDegree := by
      by_contra! h
      exact hp (by rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),hp0,map_zero])
    have ht := top_of_add (f:=p) (g:=C a) (by simpa using hd)
    rw [map_add,Polynomial.toLaurent_C,ht.1,ht.2]
    exact topAt_add_lower ih (topAt_C a) (by exact_mod_cast hd)
  | MX p hp ih =>
    rw [map_mul,Polynomial.toLaurent_X,natDegree_mul_X hp,leadingCoeff_mul,leadingCoeff_X,mul_one]
    exact_mod_cast (topAt_shift _ _ _ (1:ℤ) ih)

theorem subst_injective : Function.Injective subst := by
  intro p q h
  have hs : subst (p-q) = 0 := by rw [map_sub,h,sub_self]
  have ht := (topAt_subst (p-q)).1
  rw [hs,Finsupp.zero_apply,eq_comm,leadingCoeff_eq_zero] at ht
  exact sub_eq_zero.mp ht

private theorem topAt_mirrorNorm (p : P) (h : p.coeff 0 ≠ 0) :
    topAt (mirrorNorm p) (p.natDegree : ℤ) (p.leadingCoeff * p.coeff 0) := by
  have hp : p ≠ 0 := by intro hz; simp [hz] at h
  have hrev : p.reverse ≠ 0 := by
    intro hz
    have hc : p.reverse.coeff 0 = p.leadingCoeff := by
      rw [coeff_reverse, revAt_le (zero_le _), Nat.sub_zero, coeff_natDegree]
    rw [hz,coeff_zero] at hc
    exact leadingCoeff_ne_zero.mpr hp hc.symm
  have hd : p.reverse.natDegree = p.natDegree := by
    rw [reverse_natDegree, (natTrailingDegree_eq_zero).2 (Or.inr h), Nat.sub_zero]
  have hl : p.reverse.leadingCoeff = p.coeff 0 := by
    rw [leadingCoeff, hd, coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
  have ht := topAt_toLaurent (p*p.reverse)
  rw [natDegree_mul hp hrev,hd,leadingCoeff_mul,hl,Nat.cast_add,map_mul,
    LaurentPolynomial.toLaurent_reverse,←mul_assoc] at ht
  exact topAt_unshift _ _ _ _ ht

/-- No degree-identification assumption: it is derived from the Laurent norm
    relation and the nonzero constant coefficient of the mirror. -/
theorem mirror_degree {p f : P} (hnorm : mirrorNorm p = subst f)
    (hp : p.coeff 0 ≠ 0) : p.natDegree = f.natDegree := by
  classical
  have hp0 : p ≠ 0 := by intro hz; simp [hz] at hp
  have htop := topAt_mirrorNorm p hp
  rw [hnorm] at htop
  have hq : f ≠ 0 := by
    intro hzero
    rw [hzero,map_zero] at htop
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) hp
      (by simpa using htop.1.symm)
  by_contra h
  have hcases : p.natDegree < f.natDegree ∨ f.natDegree < p.natDegree := by omega
  rcases hcases with hlt|hgt
  · have hh := htop.2 (f.natDegree : ℤ) (by exact_mod_cast hlt)
    rw [(topAt_subst f).1] at hh
    exact leadingCoeff_ne_zero.mpr hq hh
  · have hh := (topAt_subst f).2 (p.natDegree : ℤ) (by exact_mod_cast hgt)
    rw [htop.1] at hh
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) hp hh

#print axioms subst_injective
#print axioms mirror_degree

end
end MirrorMarkov.Conjecture63
