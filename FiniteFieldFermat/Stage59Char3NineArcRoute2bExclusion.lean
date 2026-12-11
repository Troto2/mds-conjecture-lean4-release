import FiniteFieldFermat.Stage58NineArcQuadricPairingAndRoute2aReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Stage 59: Characteristic-3 9-Arc Route 2b Exclusion (`supp = 9`, `rk(Ver_2) = 8`)

This module proves **Route 2b (`ROUTE2_RHO8_D32_EXCL`, `supp = 9` branch)** over any field `F`
with `CharP F 3`:

> On any `9`-arc `X₀ ⊂ ℙ^3(F)` with `finrank F (ver2Span X₀ v) = 8`, canonical determinant
> hyperplane functionals `α C ξ = s_C * detFunctional v C hC ξ` (`s_C^2 = 1`), and a nowhere-zero
> Veronese-2 linear dependence `∑_{y ∈ X₀} c_y v_y v_y^T = 0`, there exists a pair `U ⊆ X₀`
> (`|U| = 2`) and a presented `3`-matching `P` in `X₀ \ U` with
> `matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0`.
-/

namespace FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion

open Matrix Finset BigOperators
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.InclusionBallot
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.LocalMatchingTheorem
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage57Char3NineArcCollapseAndRoute2Bridge
open FiniteFieldFermat.Stage58NineArcQuadricPairingAndRoute2aReduction

/-! ### Section 1: Abstract 5D Algebra Parameters & `Iassoc` / `IPP1` Equations -/

section AlgebraCore

variable {K : Type*} [Field K]

/-- Total projection `Fin 5 → Fin 4` sending `0 ↦ 0` and `i.succ ↦ i` (reduces by `rfl`). -/
def fin5To4 : Fin 5 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨i + 1, h⟩ => ⟨i, by omega⟩

@[simp] lemma fin5To4_succ (i : Fin 4) : fin5To4 i.succ = i := rfl

/-- Trace-shifted diagonal parameter `a_m = -∑_{r ≠ m} X r m`. -/
def diagShift (X : Fin 4 → Fin 4 → K) (m : Fin 4) : K :=
  ∑ r : Fin 4, if r = m then 0 else -X r m

/-- Pair of remaining indices in `Fin 4` for `a ≠ b`. -/
def otherTwo (a b : Fin 4) : Fin 4 × Fin 4 :=
  match a, b with
  | 0, 1 | 1, 0 => (2, 3)
  | 0, 2 | 2, 0 => (1, 3)
  | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3)
  | 1, 3 | 3, 1 => (0, 2)
  | 2, 3 | 3, 2 => (0, 1)
  | _, _ => (0, 0)

/-- Unique fourth index in `Fin 4` distinct from distinct `m, r, s`. -/
def fourthIdx (m r s : Fin 4) : Fin 4 :=
  if (0 : Fin 4) ≠ m ∧ (0 : Fin 4) ≠ r ∧ (0 : Fin 4) ≠ s then 0
  else if (1 : Fin 4) ≠ m ∧ (1 : Fin 4) ≠ r ∧ (1 : Fin 4) ≠ s then 1
  else if (2 : Fin 4) ≠ m ∧ (2 : Fin 4) ≠ r ∧ (2 : Fin 4) ≠ s then 2
  else 3

/-- Basis multiplication `e_a * e_b` in the 5D algebra with basis `{1, p₀, p₁, p₂, p₃}`
    (indexed by `Fin 5`: `0` is the unit `1`, `i.succ` is `p_i`). -/
def mulBasis (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K) (a b : Fin 5) : Fin 5 → K :=
  if a = 0 then Pi.single b 1
  else if b = 0 then Pi.single a 1
  else
    let fi := fin5To4 a
    let fj := fin5To4 b
    if fi = fj then
      fun q =>
        if q = 0 then g
        else
          let fr := fin5To4 q
          if fr = fi then diagShift X fi + S fi else X fi fr
    else
      let p := otherTwo fi fj
      fun q =>
        if q = 0 then 0
        else
          let fr := fin5To4 q
          if fr = fi then X fi fj
          else if fr = fj then X fj fi
          else if fr = p.1 then T p.2
          else T p.1

/-- Multiply a 5-vector `v` by basis element `e_b`. -/
def mulVecBasis (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (v : Fin 5 → K) (b : Fin 5) : Fin 5 → K :=
  fun q => ∑ a : Fin 5, v a * mulBasis X T S g a b q

/-- Associativity discrepancy `((p_i * p_j) * p_k - (p_j * p_k) * p_i)_m`. -/
def assocEq (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (i j k : Fin 4) (m : Fin 5) : K :=
  mulVecBasis X T S g (mulBasis X T S g i.succ j.succ) k.succ m -
  mulVecBasis X T S g (mulBasis X T S g j.succ k.succ) i.succ m

/-- Third-moment matrix `(M_m)_{r,s} = ∑_a d_a p_{a,r} p_{a,s} p_{a,m}` expressed in `(X, T, S)`. -/
def momentMat (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (m r s : Fin 4) : K :=
  if r = s then
    if r = m then diagShift X m + S m else X r m
  else if r = m then X m s
  else if s = m then X m r
  else T (fourthIdx m r s)

/-- Polarized operator `R_m = L(M_m)` for the single pairing `(01|23)`. -/
def Rmat (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (m r s : Fin 4) : K :=
  match r, s with
  | 0, 0 => momentMat X T S m 2 2 - momentMat X T S m 3 3
  | 1, 1 => -(momentMat X T S m 2 2 - momentMat X T S m 3 3)
  | 2, 2 => momentMat X T S m 0 0 - momentMat X T S m 1 1
  | 3, 3 => -(momentMat X T S m 0 0 - momentMat X T S m 1 1)
  | 0, 2 | 2, 0 => -momentMat X T S m 0 2
  | 0, 3 | 3, 0 =>  momentMat X T S m 0 3
  | 1, 2 | 2, 1 =>  momentMat X T S m 1 2
  | 1, 3 | 3, 1 => -momentMat X T S m 1 3
  | _, _ => 0

/-- Coefficient `C_{u,v}(b, q)` in the expansion of `F_{u,v}(p_i, p_j)` in the basis
    `{1, p₀, p₁, p₂, p₃}` for `p_j` (indexed by `b : Fin 5`) and `p_i` (indexed by `q : Fin 5`). -/
def pp1Coeff (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (u v : Fin 4) (b q : Fin 5) : K :=
  ∑ a : Fin 4, ∑ c : Fin 4,
    (Rmat X T S u a c *
      ((if b = c.succ then mulBasis X T S g a.succ v.succ q -
          (if q = a.succ then S v else 0) else 0) +
       (if q = a.succ then mulBasis X T S g c.succ v.succ b else 0)) -
     Rmat X T S v a c *
      ((if b = c.succ then mulBasis X T S g a.succ u.succ q -
          (if q = a.succ then S u else 0) else 0) +
       (if q = a.succ then mulBasis X T S g c.succ u.succ b else 0)))

/-- The `ginv`-divided constant term `c0(u, v) / ginv` in `F_{u,v}`. -/
def pp1C0Div (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (u v : Fin 4) (q : Fin 5) : K :=
  if q = 0 then 0 else Rmat X T S u (fin5To4 q) v - Rmat X T S v (fin5To4 q) u

lemma mulBasis_succ_succ (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (a b : Fin 4) (q : Fin 5) :
    mulBasis X T S g a.succ b.succ q =
    if a = b then
      if q = 0 then g
      else if fin5To4 q = a then diagShift X a + S a else X a (fin5To4 q)
    else
      if q = 0 then 0
      else if fin5To4 q = a then X a b
      else if fin5To4 q = b then X b a
      else if fin5To4 q = (otherTwo a b).1 then T (otherTwo a b).2
      else T (otherTwo a b).1 := by
  unfold mulBasis
  by_cases h : a = b <;> simp [Fin.succ_ne_zero, h]
  rfl

lemma mulBasis_succ_succ_zero (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (a b : Fin 4) :
    mulBasis X T S g a.succ b.succ 0 = if a = b then g else 0 := by
  rw [mulBasis_succ_succ]
  by_cases h : a = b <;> simp [h]

lemma pp1Coeff_zero_eq (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (u v : Fin 4) (q : Fin 5) :
    pp1Coeff X T S g u v 0 q = g * pp1C0Div X T S u v q := by
  unfold pp1Coeff
  have h0ne : ∀ c : Fin 4, (0 : Fin 5) ≠ c.succ := fun c => (Fin.succ_ne_zero c).symm
  simp only [h0ne, ↓reduceIte, zero_add, mulBasis_succ_succ_zero]
  refine Fin.cases ?_ (fun fq => ?_) q
  · simp [pp1C0Div, h0ne]
  · simp only [pp1C0Div, Fin.succ_ne_zero, ↓reduceIte, fin5To4_succ, Fin.succ_inj]
    have hsum : ∀ (w y : Fin 4),
        (∑ a : Fin 4, ∑ c : Fin 4,
          Rmat X T S w a c * (if fq = a then (if c = y then g else 0) else 0)) =
        g * Rmat X T S w fq y := by
      intro w y
      rw [Finset.sum_eq_single fq]
      · simp only [↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        ring
      · intro a _ ha; simp [ha.symm]
      · intro h; exact absurd (Finset.mem_univ fq) h
    simp only [Finset.sum_sub_distrib, hsum]
    ring

lemma pp1Coeff_succ (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (u v b : Fin 4) (q : Fin 5) :
    pp1Coeff X T S g u v b.succ q =
    (∑ a : Fin 4,
      (Rmat X T S u a b * (mulBasis X T S g a.succ v.succ q - if q = a.succ then S v else 0) -
       Rmat X T S v a b * (mulBasis X T S g a.succ u.succ q - if q = a.succ then S u else 0))) +
    (if q = 0 then 0 else
      ∑ c : Fin 4,
        (Rmat X T S u (fin5To4 q) c * mulBasis X T S g c.succ v.succ b.succ -
         Rmat X T S v (fin5To4 q) c * mulBasis X T S g c.succ u.succ b.succ)) := by
  unfold pp1Coeff
  have hsplit : ∀ a : Fin 4,
      (∑ c : Fin 4,
        (Rmat X T S u a c *
          ((if b.succ = c.succ then mulBasis X T S g a.succ v.succ q -
              (if q = a.succ then S v else 0) else 0) +
           (if q = a.succ then mulBasis X T S g c.succ v.succ b.succ else 0)) -
         Rmat X T S v a c *
          ((if b.succ = c.succ then mulBasis X T S g a.succ u.succ q -
              (if q = a.succ then S u else 0) else 0) +
           (if q = a.succ then mulBasis X T S g c.succ u.succ b.succ else 0)))) =
      (Rmat X T S u a b * (mulBasis X T S g a.succ v.succ q - if q = a.succ then S v else 0) -
       Rmat X T S v a b * (mulBasis X T S g a.succ u.succ q - if q = a.succ then S u else 0)) +
      (if q = a.succ then
        ∑ c : Fin 4,
          (Rmat X T S u a c * mulBasis X T S g c.succ v.succ b.succ -
           Rmat X T S v a c * mulBasis X T S g c.succ u.succ b.succ)
       else 0) := by
    intro a
    have h1 : ∀ c : Fin 4,
        Rmat X T S u a c *
          ((if b.succ = c.succ then mulBasis X T S g a.succ v.succ q -
              (if q = a.succ then S v else 0) else 0) +
           (if q = a.succ then mulBasis X T S g c.succ v.succ b.succ else 0)) -
        Rmat X T S v a c *
          ((if b.succ = c.succ then mulBasis X T S g a.succ u.succ q -
              (if q = a.succ then S u else 0) else 0) +
           (if q = a.succ then mulBasis X T S g c.succ u.succ b.succ else 0)) =
        (if b = c then
          Rmat X T S u a c * (mulBasis X T S g a.succ v.succ q - if q = a.succ then S v else 0) -
          Rmat X T S v a c * (mulBasis X T S g a.succ u.succ q - if q = a.succ then S u else 0)
         else 0) +
        (if q = a.succ then
          Rmat X T S u a c * mulBasis X T S g c.succ v.succ b.succ -
          Rmat X T S v a c * mulBasis X T S g c.succ u.succ b.succ
         else 0) := by
      intro c; by_cases hbc : b = c <;> by_cases hqa : q = a.succ
      · simp [hbc, hqa]; ring
      · simp [hbc, hqa]
      · simp [hbc, hqa]
      · simp [hbc, hqa]
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [hcb.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · by_cases hqa : q = a.succ <;> simp [hqa]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  refine Fin.cases ?_ (fun fq => ?_) q
  · simp only [↓reduceIte]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr fun h => absurd h.symm (Fin.succ_ne_zero x)
  · simp only [Fin.succ_ne_zero, ↓reduceIte, fin5To4_succ, Fin.succ_inj]
    rw [Finset.sum_eq_single fq]
    · simp
    · intro a _ haf; simp [haf.symm]
    · intro h; exact absurd (Finset.mem_univ fq) h

/-- Pure degree-2 `IPP1` polynomial equation `C_{u,v}(b.succ, q) - (c0Div * e_{b.succ})_q`. -/
def pp1Eq (X : Fin 4 → Fin 4 → K) (T S : Fin 4 → K) (g : K)
    (u v b : Fin 4) (q : Fin 5) : K :=
  pp1Coeff X T S g u v b.succ q - mulVecBasis X T S g (pp1C0Div X T S u v) b.succ q

/-- Abstract algebraic data `(X, T, S, g)` satisfying `Iassoc` and `IPP1`. -/
structure AlgParams (K : Type*) [Field K] where
  X : Fin 4 → Fin 4 → K
  T : Fin 4 → K
  S : Fin 4 → K
  g : K
  hg : g ≠ 0
  hAssoc : ∀ i j k : Fin 4, ∀ m : Fin 5, assocEq X T S g i j k m = 0
  hPP1 : ∀ u v b : Fin 4, ∀ q : Fin 5, u < v → pp1Eq X T S g u v b q = 0

end AlgebraCore

/-! ### Section 2: Six-Step Elementary Proof of `T = 0` from `Iassoc + IPP1` (`CharP K 3`) -/

section AlgebraicTauKill

variable {K : Type*} [Field K] [CharP K 3]

private lemma three_eq_zero_K : (3 : K) = 0 := CharP.cast_eq_zero K 3

/-- Rescaling `(X, T, S, g) ↦ (λ⁻¹ X, λ⁻¹ T, λ⁻¹ S, λ⁻² g)` preserves `AlgParams`. -/
private def AlgParams.scale (P : AlgParams K) (lam : K) (hlam : lam ≠ 0) : AlgParams K where
  X i j := lam⁻¹ * P.X i j
  T i := lam⁻¹ * P.T i
  S i := lam⁻¹ * P.S i
  g := lam⁻¹ ^ 2 * P.g
  hg := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hlam)) P.hg
  hAssoc i j k m := by
    have hds : ∀ r : Fin 4, diagShift (fun a b => lam⁻¹ * P.X a b) r = lam⁻¹ * diagShift P.X r := by
      intro r; unfold diagShift; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    have hmul : ∀ a b : Fin 4, ∀ q : Fin 5,
        mulBasis (fun r s => lam⁻¹ * P.X r s) (fun r => lam⁻¹ * P.T r)
          (fun r => lam⁻¹ * P.S r) (lam⁻¹ ^ 2 * P.g) a.succ b.succ q =
        (if q = 0 then lam⁻¹ ^ 2 else lam⁻¹) * mulBasis P.X P.T P.S P.g a.succ b.succ q := by
      intro a b q
      rw [mulBasis_succ_succ, mulBasis_succ_succ]
      simp only [hds]
      split_ifs <;> ring
    have hvec : ∀ (v : Fin 5 → K) (c : Fin 4) (q : Fin 5),
        mulVecBasis (fun r s => lam⁻¹ * P.X r s) (fun r => lam⁻¹ * P.T r)
          (fun r => lam⁻¹ * P.S r) (lam⁻¹ ^ 2 * P.g)
          (fun a => (if a = 0 then lam⁻¹ ^ 2 else lam⁻¹) * v a) c.succ q =
        (if q = 0 then lam⁻¹ ^ 3 else lam⁻¹ ^ 2) * mulVecBasis P.X P.T P.S P.g v c.succ q := by
      intro v c q
      unfold mulVecBasis
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [mul_add, Finset.mul_sum]
      simp only [↓reduceIte, Fin.succ_ne_zero, hmul]
      congr 1
      · unfold mulBasis
        simp only [↓reduceIte, Pi.single_apply]
        by_cases hq : q = 0
        · simp [hq, (Fin.succ_ne_zero c).symm]
        · simp only [hq, ↓reduceIte]; split_ifs <;> ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hq : q = 0 <;> simp only [hq, ↓reduceIte] <;> ring
    unfold assocEq
    have h1 : mulBasis (fun r s => lam⁻¹ * P.X r s) (fun r => lam⁻¹ * P.T r)
        (fun r => lam⁻¹ * P.S r) (lam⁻¹ ^ 2 * P.g) i.succ j.succ =
        fun a => (if a = 0 then lam⁻¹ ^ 2 else lam⁻¹) *
          mulBasis P.X P.T P.S P.g i.succ j.succ a := funext (hmul i j)
    have h2 : mulBasis (fun r s => lam⁻¹ * P.X r s) (fun r => lam⁻¹ * P.T r)
        (fun r => lam⁻¹ * P.S r) (lam⁻¹ ^ 2 * P.g) j.succ k.succ =
        fun a => (if a = 0 then lam⁻¹ ^ 2 else lam⁻¹) *
          mulBasis P.X P.T P.S P.g j.succ k.succ a := funext (hmul j k)
    rw [h1, h2, hvec, hvec, ← mul_sub]
    have h0 := P.hAssoc i j k m
    unfold assocEq at h0
    rw [h0, mul_zero]
  hPP1 u v b q huv := by
    have hds : ∀ r : Fin 4, diagShift (fun a c => lam⁻¹ * P.X a c) r = lam⁻¹ * diagShift P.X r := by
      intro r; unfold diagShift; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    have hM : ∀ m r s : Fin 4,
        momentMat (fun a c => lam⁻¹ * P.X a c) (fun a => lam⁻¹ * P.T a)
          (fun a => lam⁻¹ * P.S a) m r s = lam⁻¹ * momentMat P.X P.T P.S m r s := by
      intro m r s; unfold momentMat; rw [hds]
      split_ifs <;> ring
    have hR : ∀ m r s : Fin 4,
        Rmat (fun a c => lam⁻¹ * P.X a c) (fun a => lam⁻¹ * P.T a)
          (fun a => lam⁻¹ * P.S a) m r s = lam⁻¹ * Rmat P.X P.T P.S m r s := by
      intro m r s
      fin_cases r <;> fin_cases s <;> simp [Rmat, hM] <;> ring
    have hmul : ∀ a c : Fin 4, ∀ r : Fin 5,
        mulBasis (fun i j => lam⁻¹ * P.X i j) (fun i => lam⁻¹ * P.T i)
          (fun i => lam⁻¹ * P.S i) (lam⁻¹ ^ 2 * P.g) a.succ c.succ r =
        (if r = 0 then lam⁻¹ ^ 2 else lam⁻¹) * mulBasis P.X P.T P.S P.g a.succ c.succ r := by
      intro a c r
      rw [mulBasis_succ_succ, mulBasis_succ_succ]
      simp only [hds]
      split_ifs <;> ring
    have hCoeff : pp1Coeff (fun i j => lam⁻¹ * P.X i j) (fun i => lam⁻¹ * P.T i)
        (fun i => lam⁻¹ * P.S i) (lam⁻¹ ^ 2 * P.g) u v b.succ q =
        (if q = 0 then lam⁻¹ ^ 3 else lam⁻¹ ^ 2) * pp1Coeff P.X P.T P.S P.g u v b.succ q := by
      unfold pp1Coeff
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [hR, hmul, Fin.succ_ne_zero, ↓reduceIte]
      by_cases hq : q = 0
      · simp only [hq, ↓reduceIte, (Fin.succ_ne_zero a).symm]
        split_ifs <;> ring
      · simp only [hq, ↓reduceIte]
        split_ifs <;> ring
    have hVec : mulVecBasis (fun i j => lam⁻¹ * P.X i j) (fun i => lam⁻¹ * P.T i)
        (fun i => lam⁻¹ * P.S i) (lam⁻¹ ^ 2 * P.g)
        (pp1C0Div (fun i j => lam⁻¹ * P.X i j) (fun i => lam⁻¹ * P.T i)
          (fun i => lam⁻¹ * P.S i) u v) b.succ q =
        (if q = 0 then lam⁻¹ ^ 3 else lam⁻¹ ^ 2) *
          mulVecBasis P.X P.T P.S P.g (pp1C0Div P.X P.T P.S u v) b.succ q := by
      unfold mulVecBasis
      rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [pp1C0Div, ↓reduceIte, zero_mul, zero_add, Fin.succ_ne_zero, hmul, hR]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hq : q = 0 <;> simp only [hq, ↓reduceIte] <;> ring
    unfold pp1Eq
    rw [hCoeff, hVec, ← mul_sub]
    have h0 := P.hPP1 u v b q huv
    unfold pp1Eq at h0
    rw [h0, mul_zero]

private lemma step1_x01_t1 (P : AlgParams K) :
    P.X 0 1 * P.T 1 = P.X 0 2 * P.T 2 := by
  have h1 := P.hAssoc 0 1 3 3
  have h2 := P.hPP1 1 3 0 3 (by decide)
  have h3 := P.hPP1 2 3 0 2 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3
  norm_num at h1 h2 h3
  linear_combination h1 - h2 - h3 +
    (-P.S 1 * P.T 1 + P.S 3 * P.T 3 - P.T 0 * P.X 3 0 + P.T 1 * P.X 0 1 +
      2 * P.T 1 * P.X 2 1 + P.T 1 * P.X 3 1 - P.T 3 * P.X 0 3 - 2 * P.T 3 * P.X 2 3) * hchar

private lemma step1_x02_t2 (P : AlgParams K) :
    P.X 0 2 * P.T 2 = P.X 0 3 * P.T 3 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hAssoc 0 1 3 3
  have h3 := P.hPP1 1 2 0 4 (by decide)
  have h4 := P.hPP1 1 3 0 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linear_combination h1 - h2 + h3 + h4 +
    (P.S 2 * P.T 2 - P.S 3 * P.T 3 - P.T 0 * P.X 2 0 + P.T 0 * P.X 3 0 - P.T 1 * P.X 2 1 +
      P.T 1 * P.X 3 1 - P.T 2 * P.X 0 2 - 2 * P.T 2 * P.X 3 2 + P.T 3 * P.X 0 3 +
      2 * P.T 3 * P.X 2 3) * hchar

private lemma step1_x10_t0 (P : AlgParams K) :
    P.X 1 0 * P.T 0 = P.X 1 2 * P.T 2 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hPP1 0 3 1 3 (by decide)
  have h3 := P.hPP1 2 3 0 2 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3
  norm_num at h1 h2 h3
  linear_combination h1 + h2 + h3 +
    (-P.S 0 * P.T 0 + P.S 3 * P.T 3 + P.T 0 * P.X 1 0 + 2 * P.T 0 * P.X 2 0 +
      P.T 0 * P.X 3 0 - P.T 1 * P.X 3 1 - P.T 3 * P.X 1 3 - 2 * P.T 3 * P.X 2 3) * hchar

private lemma step1_x12_t2 (P : AlgParams K) :
    P.X 1 2 * P.T 2 = P.X 1 3 * P.T 3 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hAssoc 0 1 3 3
  have h3 := P.hPP1 0 2 1 4 (by decide)
  have h4 := P.hPP1 0 3 1 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linear_combination -h1 + h2 - h3 - h4 +
    (P.S 2 * P.T 2 - P.S 3 * P.T 3 - P.T 0 * P.X 2 0 + P.T 0 * P.X 3 0 - P.T 1 * P.X 2 1 +
      P.T 1 * P.X 3 1 - P.T 2 * P.X 1 2 - 2 * P.T 2 * P.X 3 2 + P.T 3 * P.X 1 3 +
      2 * P.T 3 * P.X 2 3) * hchar

private lemma step1_x20_t0_eq_x21_t1 (P : AlgParams K) :
    P.X 2 0 * P.T 0 = P.X 2 1 * P.T 1 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hAssoc 0 1 3 3
  have h3 := P.hPP1 0 3 1 3 (by decide)
  have h4 := P.hPP1 1 3 0 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linear_combination h1 - h2 - h3 - h4 +
    (P.S 0 * P.T 0 - P.S 1 * P.T 1 - 2 * P.T 0 * P.X 1 0 - P.T 0 * P.X 2 0 +
      2 * P.T 1 * P.X 0 1 + P.T 1 * P.X 2 1 - P.T 2 * P.X 0 2 + P.T 2 * P.X 1 2 -
      P.T 3 * P.X 0 3 + P.T 3 * P.X 1 3) * hchar

private lemma step1_x20_t0_eq_x23_t3 (P : AlgParams K) :
    P.X 2 0 * P.T 0 = P.X 2 3 * P.T 3 := by
  have h1 := P.hAssoc 0 1 3 3
  have h2 := P.hPP1 0 1 2 4 (by decide)
  have h3 := P.hPP1 1 3 0 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3
  norm_num at h1 h2 h3
  linear_combination -h1 + h2 - h3 +
    (-P.S 1 * P.T 1 + P.S 3 * P.T 3 + 2 * P.T 1 * P.X 0 1 + P.T 1 * P.X 2 1 +
      P.T 2 * P.X 1 2 - 2 * P.T 3 * P.X 0 3 - P.T 3 * P.X 1 3 - P.T 3 * P.X 2 3) * hchar

private lemma step1_x30_t0_eq_x31_t1 (P : AlgParams K) :
    P.X 3 0 * P.T 0 = P.X 3 1 * P.T 1 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hAssoc 0 1 3 3
  have h3 := P.hPP1 0 2 1 4 (by decide)
  have h4 := P.hPP1 1 2 0 4 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linear_combination -h1 + h2 + h3 + h4 +
    (P.S 0 * P.T 0 - P.S 1 * P.T 1 - 2 * P.T 0 * P.X 1 0 - P.T 0 * P.X 3 0 +
      2 * P.T 1 * P.X 0 1 + P.T 1 * P.X 3 1 - P.T 2 * P.X 0 2 + P.T 2 * P.X 1 2 -
      P.T 3 * P.X 0 3 + P.T 3 * P.X 1 3) * hchar

private lemma step1_x30_t0_eq_x32_t2 (P : AlgParams K) :
    P.X 3 0 * P.T 0 = P.X 3 2 * P.T 2 := by
  have h1 := P.hAssoc 0 1 2 4
  have h2 := P.hPP1 0 1 2 4 (by decide)
  have h3 := P.hPP1 1 2 0 4 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3
  norm_num at h1 h2 h3
  linear_combination -h1 - h2 + h3 +
    (-P.S 1 * P.T 1 + P.S 2 * P.T 2 + 2 * P.T 1 * P.X 0 1 + P.T 1 * P.X 3 1 -
      2 * P.T 2 * P.X 0 2 - P.T 2 * P.X 1 2 - P.T 2 * P.X 3 2 + P.T 3 * P.X 1 3) * hchar

omit [CharP K 3] in
private lemma step1_sym_01_h78 (P : AlgParams K) :
    -2 * P.S 0 * P.T 1 + 2 * P.S 1 * P.T 0 + 2 * P.S 2 * P.X 0 3 - 2 * P.S 2 * P.X 1 3 +
    2 * P.S 3 * P.X 0 2 - 2 * P.S 3 * P.X 1 2 - 2 * P.T 0 * P.X 2 1 - 2 * P.T 0 * P.X 3 1 +
    2 * P.T 1 * P.X 2 0 + 2 * P.T 1 * P.X 3 0 - 2 * P.X 0 2 * P.X 0 3 - 4 * P.X 0 2 * P.X 2 3 -
    4 * P.X 0 3 * P.X 3 2 + 2 * P.X 1 2 * P.X 1 3 + 4 * P.X 1 2 * P.X 2 3 + 4 * P.X 1 3 * P.X 3 2 = 0 := by
  have h7 := P.hPP1 2 3 0 1 (by decide)
  have h8 := P.hPP1 2 3 1 2 (by decide)
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h7 h8
  norm_num at h7 h8
  linear_combination h7 + h8

private lemma step1_sym_01 (P : AlgParams K) :
    P.X 0 1 * P.T 0 = P.X 1 0 * P.T 1 := by
  have h1 := P.hAssoc 0 0 2 4
  have h2 := P.hAssoc 1 1 2 4
  have h3 := P.hPP1 0 2 0 4 (by decide)
  have h4 := P.hPP1 0 3 0 3 (by decide)
  have h5 := P.hPP1 1 2 1 4 (by decide)
  have h6 := P.hPP1 1 3 1 3 (by decide)
  have h78 := step1_sym_01_h78 P
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2
  norm_num at h1 h2
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat, diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h3 h4 h5 h6
  norm_num at h3 h4 h5 h6
  linear_combination h1 - h2 - h3 + h4 - h5 + h6 + h78 +
    (-P.S 0 * P.T 1 + P.S 1 * P.T 0 - P.S 2 * P.X 0 3 + P.S 2 * P.X 1 3 - P.S 3 * P.X 0 2 +
      P.S 3 * P.X 1 2 - 3 * P.T 0 * P.X 0 1 - 2 * P.T 0 * P.X 2 1 - 2 * P.T 0 * P.X 3 1 +
      3 * P.T 1 * P.X 1 0 + 2 * P.T 1 * P.X 2 0 + 2 * P.T 1 * P.X 3 0 +
      3 * P.X 0 2 * P.X 0 3 + P.X 0 2 * P.X 2 3 + P.X 0 3 * P.X 3 2 -
      3 * P.X 1 2 * P.X 1 3 - P.X 1 2 * P.X 2 3 - P.X 1 3 * P.X 3 2) * hchar

private lemma step1_sym_02 (P : AlgParams K) :
    P.X 0 2 * P.T 0 = P.X 2 0 * P.T 2 := by
  have h1 := P.hPP1 0 1 0 4 (by decide)
  have h2 := P.hPP1 1 2 2 4 (by decide)
  have h3 := P.hPP1 1 3 0 1 (by decide)
  have h4 := P.hPP1 1 3 1 2 (by decide)
  have h5 := P.hPP1 1 3 2 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat, diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2
  norm_num at h1 h2
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat, diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h3 h4 h5
  norm_num at h3 h4 h5
  linear_combination h1 - h2 - h3 + h4 - h5 +
    (P.S 1 * P.X 0 3 - P.S 3 * P.X 2 1 + P.T 0 * P.X 0 2 - P.T 2 * P.X 2 0 -
      P.X 0 1 * P.X 0 3 - P.X 0 1 * P.X 1 3 - P.X 0 3 * P.X 3 1 + P.X 1 3 * P.X 2 1 +
      P.X 2 1 * P.X 2 3 + P.X 2 3 * P.X 3 1) * hchar

private lemma step1_sym_03 (P : AlgParams K) :
    P.X 0 3 * P.T 0 = P.X 3 0 * P.T 3 := by
  have h1 := P.hAssoc 0 0 1 3
  have h2 := P.hAssoc 1 2 3 4
  have h3 := P.hPP1 1 2 0 1 (by decide)
  have h4 := P.hPP1 1 2 1 2 (by decide)
  have h5 := P.hPP1 1 2 2 3 (by decide)
  have h6 := P.hPP1 1 2 3 4 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6
  linear_combination -h1 + h2 + h3 - h4 - h5 + h6 +
    (P.S 1 * P.X 0 2 - P.S 2 * P.X 3 1 + P.T 0 * P.X 0 3 - P.T 3 * P.X 3 0 -
      P.X 0 1 * P.X 0 2 - P.X 0 1 * P.X 1 2 - P.X 0 2 * P.X 2 1 + P.X 1 2 * P.X 3 1 +
      P.X 2 1 * P.X 3 2 + P.X 3 1 * P.X 3 2) * hchar

private lemma step1_sym_12 (P : AlgParams K) :
    P.X 1 2 * P.T 1 = P.X 2 1 * P.T 2 := by
  have h1 := P.hPP1 0 1 1 4 (by decide)
  have h2 := P.hPP1 0 2 2 4 (by decide)
  have h3 := P.hPP1 0 3 0 1 (by decide)
  have h4 := P.hPP1 0 3 1 2 (by decide)
  have h5 := P.hPP1 0 3 2 3 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  linear_combination h1 + h2 - h3 + h4 + h5 +
    (P.S 0 * P.X 1 3 - P.S 3 * P.X 2 0 + P.T 1 * P.X 1 2 - P.T 2 * P.X 2 1 -
      P.X 0 3 * P.X 1 0 + P.X 0 3 * P.X 2 0 - P.X 1 0 * P.X 1 3 - P.X 1 3 * P.X 3 0 +
      P.X 2 0 * P.X 2 3 + P.X 2 3 * P.X 3 0) * hchar

private lemma step1_sym_13 (P : AlgParams K) :
    P.X 1 3 * P.T 1 = P.X 3 1 * P.T 3 := by
  have h1 := P.hAssoc 0 1 1 3
  have h2 := P.hAssoc 0 2 3 4
  have h3 := P.hPP1 0 2 0 1 (by decide)
  have h4 := P.hPP1 0 2 1 2 (by decide)
  have h5 := P.hPP1 0 2 2 3 (by decide)
  have h6 := P.hPP1 0 2 3 4 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6
  linear_combination h1 + h2 + h3 - h4 + h5 - h6 +
    (P.S 0 * P.X 1 2 - P.S 2 * P.X 3 0 + P.T 1 * P.X 1 3 - P.T 3 * P.X 3 1 -
      P.X 0 2 * P.X 1 0 + P.X 0 2 * P.X 3 0 - P.X 1 0 * P.X 1 2 - P.X 1 2 * P.X 2 0 +
      P.X 2 0 * P.X 3 2 + P.X 3 0 * P.X 3 2) * hchar

private lemma step1_sym_23 (P : AlgParams K) :
    P.X 2 3 * P.T 2 = P.X 3 2 * P.T 3 := by
  have h1 := P.hAssoc 0 1 2 3
  have h2 := P.hAssoc 0 1 3 4
  have h3 := P.hPP1 0 1 0 1 (by decide)
  have h4 := P.hPP1 0 1 1 2 (by decide)
  have h5 := P.hPP1 0 1 2 3 (by decide)
  have h6 := P.hPP1 0 1 3 4 (by decide)
  have hchar : (3 : K) = 0 := three_eq_zero_K
  simp only [assocEq, pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2 h3 h4 h5 h6
  norm_num at h1 h2 h3 h4 h5 h6
  linear_combination -h1 + h2 - h3 - h4 + h5 + h6 +
    (-P.S 0 * P.X 2 1 + P.S 0 * P.X 3 1 - P.S 1 * P.X 2 0 + P.S 1 * P.X 3 0 +
      P.S 2 * P.T 3 - P.S 3 * P.T 2 + 2 * P.T 2 * P.X 0 3 + 2 * P.T 2 * P.X 1 3 +
      P.T 2 * P.X 2 3 - 2 * P.T 3 * P.X 0 2 - 2 * P.T 3 * P.X 1 2 - P.T 3 * P.X 3 2 +
      3 * P.X 0 1 * P.X 2 0 - 3 * P.X 0 1 * P.X 3 0 + 3 * P.X 1 0 * P.X 2 1 -
      3 * P.X 1 0 * P.X 3 1 + P.X 2 0 * P.X 2 1 - P.X 3 0 * P.X 3 1) * hchar

/-- Unified Step 1: `X i j * T j = X i k * T k` for all distinct `i, j, k`. -/
private lemma step1_row (P : AlgParams K) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) : P.X i j * P.T j = P.X i k * P.T k := by
  have h012 := step1_x01_t1 P
  have h023 := step1_x02_t2 P
  have h102 := step1_x10_t0 P
  have h123 := step1_x12_t2 P
  have h201 := step1_x20_t0_eq_x21_t1 P
  have h203 := step1_x20_t0_eq_x23_t3 P
  have h301 := step1_x30_t0_eq_x31_t1 P
  have h302 := step1_x30_t0_eq_x32_t2 P
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Unified Step 1 symmetry: `X i j * T i = X j i * T j` for all `i ≠ j`. -/
private lemma step1_sym (P : AlgParams K) {i j : Fin 4} (hij : i ≠ j) :
    P.X i j * P.T i = P.X j i * P.T j := by
  have h01 := step1_sym_01 P
  have h02 := step1_sym_02 P
  have h03 := step1_sym_03 P
  have h12 := step1_sym_12 P
  have h13 := step1_sym_13 P
  have h23 := step1_sym_23 P
  fin_cases i <;> fin_cases j <;> simp_all

/-- Step 2 (All-or-nothing for `T`): if `T a ≠ 0`, then `T b ≠ 0` for all `b : Fin 4`. -/
private lemma step2_kill_pair (P : AlgParams K) {a b : Fin 4} (c d : Fin 4)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (ha : P.T a ≠ 0) (hb : P.T b = 0)
    (h1 : P.X c a = 0 → P.X d a = 0 → P.X a b = 0 → P.X a c = 0 → P.X a d = 0 →
      P.T b = 0 → P.g - P.T d ^ 2 = 0 ∧ P.g - P.T c ^ 2 = 0 ∧ P.T c * P.T d = 0) : False := by
  have hxca : P.X c a = 0 :=
    (mul_eq_zero.mp (by rw [step1_row P hca hcb, hb, mul_zero])).resolve_right ha
  have hxda : P.X d a = 0 :=
    (mul_eq_zero.mp (by rw [step1_row P hda hdb, hb, mul_zero])).resolve_right ha
  have hxab : P.X a b = 0 :=
    (mul_eq_zero.mp (by rw [step1_sym P hab, hb, mul_zero])).resolve_right ha
  have hxac : P.X a c = 0 :=
    (mul_eq_zero.mp (by rw [step1_sym P hca.symm, hxca, zero_mul])).resolve_right ha
  have hxad : P.X a d = 0 :=
    (mul_eq_zero.mp (by rw [step1_sym P hda.symm, hxda, zero_mul])).resolve_right ha
  rcases h1 hxca hxda hxab hxac hxad hb with ⟨hg1, hg2, hcd0⟩
  have hg_sq : P.g ^ 2 = 0 := by
    linear_combination P.g * hg1 + P.T d ^ 2 * hg2 + (P.T c * P.T d) * hcd0
  exact P.hg (eq_zero_of_pow_eq_zero hg_sq)

omit [CharP K 3] in
private lemma step2_assoc_0 (P : AlgParams K) {b c d : Fin 4}
    (hperm : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 2 ∧ c = 1 ∧ d = 3) ∨ (b = 3 ∧ c = 1 ∧ d = 2))
    (hxca : P.X c 0 = 0) (hxda : P.X d 0 = 0) (hxab : P.X 0 b = 0)
    (hxac : P.X 0 c = 0) (hxad : P.X 0 d = 0) (hb : P.T b = 0) :
    P.g - P.T d ^ 2 = 0 ∧ P.g - P.T c ^ 2 = 0 ∧ P.T c * P.T d = 0 := by
  have hA1 := P.hAssoc 0 0 c c.succ
  have hA2 := P.hAssoc 0 0 d d.succ
  have hA3 := P.hAssoc 0 0 c d.succ
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at hA1 hA2 hA3
    norm_num at hA1 hA2 hA3
    simp only [hb, hxca, hxda, hxab, hxac, hxad] at hA1 hA2 hA3
    exact ⟨by linear_combination hA1, by linear_combination hA2, by linear_combination -hA3⟩

omit [CharP K 3] in
private lemma step2_assoc_1 (P : AlgParams K) {b c d : Fin 4}
    (hperm : (b = 0 ∧ c = 2 ∧ d = 3) ∨ (b = 2 ∧ c = 0 ∧ d = 3) ∨ (b = 3 ∧ c = 0 ∧ d = 2))
    (hxca : P.X c 1 = 0) (hxda : P.X d 1 = 0) (hxab : P.X 1 b = 0)
    (hxac : P.X 1 c = 0) (hxad : P.X 1 d = 0) (hb : P.T b = 0) :
    P.g - P.T d ^ 2 = 0 ∧ P.g - P.T c ^ 2 = 0 ∧ P.T c * P.T d = 0 := by
  have hA1 := P.hAssoc 1 1 c c.succ
  have hA2 := P.hAssoc 1 1 d d.succ
  have hA3 := P.hAssoc 1 1 c d.succ
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at hA1 hA2 hA3
    norm_num at hA1 hA2 hA3
    simp only [hb, hxca, hxda, hxab, hxac, hxad] at hA1 hA2 hA3
    exact ⟨by linear_combination hA1, by linear_combination hA2, by linear_combination -hA3⟩

omit [CharP K 3] in
private lemma step2_assoc_2 (P : AlgParams K) {b c d : Fin 4}
    (hperm : (b = 0 ∧ c = 1 ∧ d = 3) ∨ (b = 1 ∧ c = 0 ∧ d = 3) ∨ (b = 3 ∧ c = 0 ∧ d = 1))
    (hxca : P.X c 2 = 0) (hxda : P.X d 2 = 0) (hxab : P.X 2 b = 0)
    (hxac : P.X 2 c = 0) (hxad : P.X 2 d = 0) (hb : P.T b = 0) :
    P.g - P.T d ^ 2 = 0 ∧ P.g - P.T c ^ 2 = 0 ∧ P.T c * P.T d = 0 := by
  have hA1 := P.hAssoc 2 2 c c.succ
  have hA2 := P.hAssoc 2 2 d d.succ
  have hA3 := P.hAssoc 2 2 c d.succ
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at hA1 hA2 hA3
    norm_num at hA1 hA2 hA3
    simp only [hb, hxca, hxda, hxab, hxac, hxad] at hA1 hA2 hA3
    exact ⟨by linear_combination hA1, by linear_combination hA2, by linear_combination -hA3⟩

omit [CharP K 3] in
private lemma step2_assoc_3 (P : AlgParams K) {b c d : Fin 4}
    (hperm : (b = 0 ∧ c = 1 ∧ d = 2) ∨ (b = 1 ∧ c = 0 ∧ d = 2) ∨ (b = 2 ∧ c = 0 ∧ d = 1))
    (hxca : P.X c 3 = 0) (hxda : P.X d 3 = 0) (hxab : P.X 3 b = 0)
    (hxac : P.X 3 c = 0) (hxad : P.X 3 d = 0) (hb : P.T b = 0) :
    P.g - P.T d ^ 2 = 0 ∧ P.g - P.T c ^ 2 = 0 ∧ P.T c * P.T d = 0 := by
  have hA1 := P.hAssoc 3 3 c c.succ
  have hA2 := P.hAssoc 3 3 d d.succ
  have hA3 := P.hAssoc 3 3 c d.succ
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at hA1 hA2 hA3
    norm_num at hA1 hA2 hA3
    simp only [hb, hxca, hxda, hxab, hxac, hxad] at hA1 hA2 hA3
    exact ⟨by linear_combination hA1, by linear_combination hA2, by linear_combination -hA3⟩

private lemma step2_all_nonzero (P : AlgParams K) {a b : Fin 4}
    (ha : P.T a ≠ 0) : P.T b ≠ 0 := by
  intro hb
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact step2_kill_pair P 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_0 P (by simp))
  · exact step2_kill_pair P 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_0 P (by simp))
  · exact step2_kill_pair P 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_0 P (by simp))
  · exact step2_kill_pair P 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_1 P (by simp))
  · exact absurd rfl hab
  · exact step2_kill_pair P 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_1 P (by simp))
  · exact step2_kill_pair P 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_1 P (by simp))
  · exact step2_kill_pair P 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_2 P (by simp))
  · exact step2_kill_pair P 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_2 P (by simp))
  · exact absurd rfl hab
  · exact step2_kill_pair P 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_2 P (by simp))
  · exact step2_kill_pair P 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_3 P (by simp))
  · exact step2_kill_pair P 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_3 P (by simp))
  · exact step2_kill_pair P 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) ha hb
      (step2_assoc_3 P (by simp))
  · exact absurd rfl hab

/-- Step 4 helper 1: `t1 * P(0,2;0,2) + t3 * P(0,2;0,4) = 0 ⟹ (t3^2 - t1^2)(c - t1 t2 t3)^2 = 0`. -/
private lemma step4_fac1 (P : AlgParams K) {t1 t2 t3 c : K}
    (ht0 : P.T 0 = 1) (ht1_eq : P.T 1 = t1) (ht2_eq : P.T 2 = t2) (ht3_eq : P.T 3 = t3)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hx01 : P.X 0 1 = c / t1) (hx02 : P.X 0 2 = c / t2) (hx03 : P.X 0 3 = c / t3)
    (hx10 : P.X 1 0 = c / t1 ^ 2) (hx12 : P.X 1 2 = c / (t1 ^ 2 * t2))
    (hx20 : P.X 2 0 = c / t2 ^ 2) (hx21 : P.X 2 1 = c / (t2 ^ 2 * t1))
    (hx23 : P.X 2 3 = c / (t2 ^ 2 * t3)) (hx30 : P.X 3 0 = c / t3 ^ 2)
    (hx32 : P.X 3 2 = c / (t3 ^ 2 * t2)) :
    (t3 ^ 2 - t1 ^ 2) * (c - t1 * t2 * t3) ^ 2 = 0 := by
  have hchar : (3 : K) = 0 := three_eq_zero_K
  have h1 := P.hPP1 0 2 0 2 (by decide)
  have h2 := P.hPP1 0 2 0 4 (by decide)
  have hcomb : t1 * pp1Eq P.X P.T P.S P.g 0 2 0 2 + t3 * pp1Eq P.X P.T P.S P.g 0 2 0 4 = 0 := by
    rw [h1, h2]; ring
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at hcomb
  norm_num at hcomb
  simp only [hx01, hx02, hx03, hx10, hx12, hx20, hx21, hx23, hx30, hx32,
    ht0, ht1_eq, ht2_eq, ht3_eq] at hcomb
  field_simp [ht1, ht2, ht3] at hcomb
  have hmul : t2 ^ 2 * ((t3 ^ 2 - t1 ^ 2) * (c - t1 * t2 * t3) ^ 2) = 0 := by
    linear_combination hcomb +
      (-c ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + c ^ 2 * t1 ^ 2 * t3 ^ 2 + c ^ 2 * t2 ^ 2 * t3 ^ 2 -
        c * t1 ^ 3 * t2 ^ 3 * t3 - 2 * c * t1 ^ 3 * t2 * t3 ^ 3 - 3 * c * t1 * t2 ^ 3 * t3 ^ 3 +
        P.S 0 * t1 ^ 3 * t2 ^ 3 * t3 ^ 3 + t1 ^ 2 * t2 ^ 4 * t3 ^ 4) * hchar
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht2)

omit [CharP K 3] in
/-- Step 4 helper 2: `t2 * P(0,1;0,3) + t3 * P(0,1;0,4) = 0 ⟹ (t3^2 - t2^2)(c - t1 t2 t3)^2 = 0`. -/
private lemma step4_fac2 (P : AlgParams K) {t1 t2 t3 c : K}
    (ht0 : P.T 0 = 1) (ht1_eq : P.T 1 = t1) (ht2_eq : P.T 2 = t2) (ht3_eq : P.T 3 = t3)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hx01 : P.X 0 1 = c / t1) (hx02 : P.X 0 2 = c / t2) (hx03 : P.X 0 3 = c / t3)
    (hx10 : P.X 1 0 = c / t1 ^ 2) (hx12 : P.X 1 2 = c / (t1 ^ 2 * t2))
    (hx13 : P.X 1 3 = c / (t1 ^ 2 * t3)) (hx20 : P.X 2 0 = c / t2 ^ 2)
    (hx21 : P.X 2 1 = c / (t2 ^ 2 * t1)) (hx30 : P.X 3 0 = c / t3 ^ 2)
    (hx31 : P.X 3 1 = c / (t3 ^ 2 * t1)) :
    (t3 ^ 2 - t2 ^ 2) * (c - t1 * t2 * t3) ^ 2 = 0 := by
  have h1 := P.hPP1 0 1 0 3 (by decide)
  have h2 := P.hPP1 0 1 0 4 (by decide)
  have hcomb : t2 * pp1Eq P.X P.T P.S P.g 0 1 0 3 + t3 * pp1Eq P.X P.T P.S P.g 0 1 0 4 = 0 := by
    rw [h1, h2]; ring
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at hcomb
  norm_num at hcomb
  simp only [hx01, hx02, hx03, hx10, hx12, hx13, hx20, hx21, hx30, hx31,
    ht0, ht1_eq, ht2_eq, ht3_eq] at hcomb
  field_simp [ht1, ht2, ht3] at hcomb
  have hmul : t1 ^ 2 * ((t3 ^ 2 - t2 ^ 2) * (c - t1 * t2 * t3) ^ 2) = 0 := by
    linear_combination -hcomb
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ht1)

/-- Step 4 helper 3: `P(1,2;1,1) + t3 * P(1,2;1,4) = 0 ⟹ (t3^2 - 1)(c - t1 t2 t3)^2 = 0`. -/
private lemma step4_fac3 (P : AlgParams K) {t1 t2 t3 c : K}
    (ht0 : P.T 0 = 1) (ht1_eq : P.T 1 = t1) (ht2_eq : P.T 2 = t2) (ht3_eq : P.T 3 = t3)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hx01 : P.X 0 1 = c / t1) (hx02 : P.X 0 2 = c / t2)
    (hx10 : P.X 1 0 = c / t1 ^ 2) (hx12 : P.X 1 2 = c / (t1 ^ 2 * t2))
    (hx13 : P.X 1 3 = c / (t1 ^ 2 * t3)) (hx20 : P.X 2 0 = c / t2 ^ 2)
    (hx21 : P.X 2 1 = c / (t2 ^ 2 * t1)) (hx23 : P.X 2 3 = c / (t2 ^ 2 * t3))
    (hx31 : P.X 3 1 = c / (t3 ^ 2 * t1))
    (hx32 : P.X 3 2 = c / (t3 ^ 2 * t2)) :
    (t3 ^ 2 - 1) * (c - t1 * t2 * t3) ^ 2 = 0 := by
  have hchar : (3 : K) = 0 := three_eq_zero_K
  have h1 := P.hPP1 1 2 1 1 (by decide)
  have h2 := P.hPP1 1 2 1 4 (by decide)
  have hcomb : pp1Eq P.X P.T P.S P.g 1 2 1 1 + t3 * pp1Eq P.X P.T P.S P.g 1 2 1 4 = 0 := by
    rw [h1, h2]; ring
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at hcomb
  norm_num at hcomb
  simp only [hx01, hx02, hx10, hx12, hx13, hx20, hx21, hx23, hx31, hx32,
    ht0, ht1_eq, ht2_eq, ht3_eq] at hcomb
  field_simp [ht1, ht2, ht3] at hcomb
  have hmul : (t1 ^ 2 * t2 ^ 2) * ((t3 ^ 2 - 1) * (c - t1 * t2 * t3) ^ 2) = 0 := by
    linear_combination -hcomb +
      (c ^ 2 * t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + c ^ 2 * t1 ^ 2 * t3 ^ 2 - c ^ 2 * t2 ^ 2 * t3 ^ 2 -
        3 * c * t1 ^ 3 * t2 ^ 3 * t3 ^ 3 - c * t1 ^ 3 * t2 ^ 3 * t3 - 2 * c * t1 ^ 3 * t2 * t3 ^ 3 +
        P.S 1 * t1 ^ 4 * t2 ^ 3 * t3 ^ 3 + t1 ^ 4 * t2 ^ 4 * t3 ^ 4) * hchar
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 ht1) (pow_ne_zero 2 ht2))

/-- Step 6 helper: once `c = t1 * t2 * t3`, `g = 0` contradicts `P.hg`. -/
private lemma step6_kill_c (P : AlgParams K) {t1 t2 t3 c : K}
    (ht0 : P.T 0 = 1) (ht1_eq : P.T 1 = t1) (ht2_eq : P.T 2 = t2) (ht3_eq : P.T 3 = t3)
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (ht3 : t3 ≠ 0)
    (hx01 : P.X 0 1 = c / t1) (hx02 : P.X 0 2 = c / t2) (hx03 : P.X 0 3 = c / t3)
    (hx10 : P.X 1 0 = c / t1 ^ 2) (hx12 : P.X 1 2 = c / (t1 ^ 2 * t2))
    (hx13 : P.X 1 3 = c / (t1 ^ 2 * t3)) (hx20 : P.X 2 0 = c / t2 ^ 2)
    (hx21 : P.X 2 1 = c / (t2 ^ 2 * t1)) (hx30 : P.X 3 0 = c / t3 ^ 2)
    (hx31 : P.X 3 1 = c / (t3 ^ 2 * t1)) (hc : c = t1 * t2 * t3) : False := by
  have hchar : (3 : K) = 0 := three_eq_zero_K
  have hA1 := P.hAssoc 0 0 1 2
  have hA2 := P.hAssoc 0 0 1 3
  have hA3 := P.hAssoc 0 1 1 3
  simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
    Fin.sum_univ_five, Fin.sum_univ_four] at hA1 hA2 hA3
  norm_num at hA1 hA2 hA3
  have hps : Pi.single (M := fun _ : Fin 5 => K) (Fin.succ 1) (1 : K) 2 = 1 := by simp
  simp only [hps, hx01, hx02, hx03, hx10, hx12, hx13, hx20, hx21, hx30, hx31,
    ht0, ht1_eq, ht2_eq, ht3_eq, hc] at hA1 hA2 hA3
  have h1' : P.g * t1 ^ 2 + P.S 0 * t1 * t2 * t3 + P.S 1 * t1 ^ 2 * t2 * t3 +
      t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 + t2 ^ 2 * t3 ^ 2 = 0 := by
    field_simp [ht1, ht2, ht3] at hA1
    linear_combination hA1 +
      (t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 + t2 ^ 2 * t3 ^ 2) * hchar
  have h2' : P.S 0 * t1 * t2 * t3 -
      (t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 + t2 ^ 2 * t3 ^ 2) = 0 := by
    field_simp [ht1, ht2, ht3] at hA2
    linear_combination hA2
  have h3' : -P.S 1 * t1 ^ 2 * t2 * t3 +
      (t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 + t2 ^ 2 * t3 ^ 2) = 0 := by
    field_simp [ht1, ht2, ht3] at hA3
    linear_combination hA3
  have hg0 : P.g * t1 ^ 2 = 0 := by
    linear_combination h1' - h2' + h3' -
      (t1 ^ 2 * t2 ^ 2 * t3 ^ 2 + t1 ^ 2 * t2 ^ 2 + t1 ^ 2 * t3 ^ 2 + t2 ^ 2 * t3 ^ 2) * hchar
  exact P.hg ((mul_eq_zero.mp hg0).resolve_right (pow_ne_zero 2 ht1))

/-- Step 3–6: If `T 0 = 1` and `T 1, T 2, T 3 ≠ 0`, then `False`. -/
private lemma step3_to_6_false (P : AlgParams K)
    (ht0 : P.T 0 = 1) (ht1 : P.T 1 ≠ 0) (ht2 : P.T 2 ≠ 0) (ht3 : P.T 3 ≠ 0) : False := by
  have hchar : (3 : K) = 0 := three_eq_zero_K
  set t1 := P.T 1
  set t2 := P.T 2
  set t3 := P.T 3
  set c : K := P.X 1 0 * t1 ^ 2
  have hx10 : P.X 1 0 = c / t1 ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 ht1)]
  have hx01 : P.X 0 1 = c / t1 := by
    have h := step1_sym_01 P; rw [ht0, mul_one] at h
    change P.X 0 1 = P.X 1 0 * t1 at h
    rw [h, hx10, eq_div_iff ht1]; field_simp [ht1]
  have hx02 : P.X 0 2 = c / t2 := by
    have h := step1_x01_t1 P
    exact eq_div_of_mul_eq ht2 (by rw [← h, hx01]; exact div_mul_cancel₀ c ht1)
  have hx03 : P.X 0 3 = c / t3 := by
    have h := step1_x02_t2 P
    exact eq_div_of_mul_eq ht3 (by rw [← h, hx02]; exact div_mul_cancel₀ c ht2)
  have hx20 : P.X 2 0 = c / t2 ^ 2 := by
    have h := step1_sym_02 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (pow_ne_zero 2 ht2)]
    calc P.X 2 0 * t2 ^ 2 = (P.X 2 0 * t2) * t2 := by ring
      _ = P.X 0 2 * t2 := by rw [← h]
      _ = c := by rw [hx02]; exact div_mul_cancel₀ c ht2
  have hx30 : P.X 3 0 = c / t3 ^ 2 := by
    have h := step1_sym_03 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (pow_ne_zero 2 ht3)]
    calc P.X 3 0 * t3 ^ 2 = (P.X 3 0 * t3) * t3 := by ring
      _ = P.X 0 3 * t3 := by rw [← h]
      _ = c := by rw [hx03]; exact div_mul_cancel₀ c ht3
  have hx12 : P.X 1 2 = c / (t1 ^ 2 * t2) := by
    have h := step1_x10_t0 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht1) ht2)]
    calc P.X 1 2 * (t1 ^ 2 * t2) = (P.X 1 2 * t2) * t1 ^ 2 := by ring
      _ = P.X 1 0 * t1 ^ 2 := by rw [← h]
      _ = c := rfl
  have hx13 : P.X 1 3 = c / (t1 ^ 2 * t3) := by
    have h := (step1_x10_t0 P).trans (step1_x12_t2 P); rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht1) ht3)]
    calc P.X 1 3 * (t1 ^ 2 * t3) = (P.X 1 3 * t3) * t1 ^ 2 := by ring
      _ = P.X 1 0 * t1 ^ 2 := by rw [← h]
      _ = c := rfl
  have hx21 : P.X 2 1 = c / (t2 ^ 2 * t1) := by
    have h := step1_x20_t0_eq_x21_t1 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht2) ht1)]
    calc P.X 2 1 * (t2 ^ 2 * t1) = (P.X 2 1 * t1) * t2 ^ 2 := by ring
      _ = P.X 2 0 * t2 ^ 2 := by rw [← h]
      _ = c := by rw [hx20]; exact div_mul_cancel₀ c (pow_ne_zero 2 ht2)
  have hx23 : P.X 2 3 = c / (t2 ^ 2 * t3) := by
    have h := step1_x20_t0_eq_x23_t3 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht2) ht3)]
    calc P.X 2 3 * (t2 ^ 2 * t3) = (P.X 2 3 * t3) * t2 ^ 2 := by ring
      _ = P.X 2 0 * t2 ^ 2 := by rw [← h]
      _ = c := by rw [hx20]; exact div_mul_cancel₀ c (pow_ne_zero 2 ht2)
  have hx31 : P.X 3 1 = c / (t3 ^ 2 * t1) := by
    have h := step1_x30_t0_eq_x31_t1 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht3) ht1)]
    calc P.X 3 1 * (t3 ^ 2 * t1) = (P.X 3 1 * t1) * t3 ^ 2 := by ring
      _ = P.X 3 0 * t3 ^ 2 := by rw [← h]
      _ = c := by rw [hx30]; exact div_mul_cancel₀ c (pow_ne_zero 2 ht3)
  have hx32 : P.X 3 2 = c / (t3 ^ 2 * t2) := by
    have h := step1_x30_t0_eq_x32_t2 P; rw [ht0, mul_one] at h
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ht3) ht2)]
    calc P.X 3 2 * (t3 ^ 2 * t2) = (P.X 3 2 * t2) * t3 ^ 2 := by ring
      _ = P.X 3 0 * t3 ^ 2 := by rw [← h]
      _ = c := by rw [hx30]; exact div_mul_cancel₀ c (pow_ne_zero 2 ht3)
  have hfac1 := step4_fac1 P ht0 rfl rfl rfl ht1 ht2 ht3 hx01 hx02 hx03 hx10 hx12 hx20 hx21 hx23 hx30 hx32
  have hfac2 := step4_fac2 P ht0 rfl rfl rfl ht1 ht2 ht3 hx01 hx02 hx03 hx10 hx12 hx13 hx20 hx21 hx30 hx31
  have hfac3 := step4_fac3 P ht0 rfl rfl rfl ht1 ht2 ht3 hx01 hx02 hx10 hx12 hx13 hx20 hx21 hx23 hx31 hx32
  by_cases hc : c = t1 * t2 * t3
  · exact step6_kill_c P ht0 rfl rfl rfl ht1 ht2 ht3 hx01 hx02 hx03 hx10 hx12 hx13 hx20 hx21 hx30 hx31 hc
  have hcnz : (c - t1 * t2 * t3) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
  have ht3sq : t3 ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac3).resolve_right hcnz)
  have ht1sq : t1 ^ 2 = 1 := by
    have h := sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_right hcnz)
    rw [ht3sq] at h; exact h.symm
  have ht2sq : t2 ^ 2 = 1 := by
    have h := sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_right hcnz)
    rw [ht3sq] at h; exact h.symm
  -- Step 5: `t1^2 = t2^2 = t3^2 = 1` forces `c^3 * (t1*t2*t3) = 1`, hence `c = t1*t2*t3`!
  let u : K := t1 * t2 * t3
  have husq : u ^ 2 = 1 := by
    dsimp [u]
    calc (t1 * t2 * t3) ^ 2 = t1 ^ 2 * t2 ^ 2 * t3 ^ 2 := by ring
      _ = 1 * 1 * 1 := by rw [ht1sq, ht2sq, ht3sq]
      _ = 1 := by ring
  have hA0013 := P.hAssoc 0 0 1 3
  have hA0123 := P.hAssoc 0 1 2 3
  have hP0202 := P.hPP1 0 2 0 2 (by decide)
  simp only [assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
    Fin.sum_univ_five, Fin.sum_univ_four] at hA0013 hA0123
  simp only [pp1Eq, pp1Coeff_succ, pp1C0Div, mulVecBasis, mulBasis, Rmat, momentMat,
    diagShift, otherTwo, fourthIdx, fin5To4, Fin.sum_univ_five, Fin.sum_univ_four] at hP0202
  norm_num at hA0013 hA0123 hP0202
  have ht1_eq : P.T 1 = t1 := rfl
  have ht2_eq : P.T 2 = t2 := rfl
  have ht3_eq : P.T 3 = t3 := rfl
  simp only [hx01, hx02, hx03, hx10, hx12, hx20, hx21, hx23, hx30, hx32, ht0, ht1_eq, ht2_eq, ht3_eq] at hA0013 hA0123 hP0202
  field_simp [ht1, ht2, ht3] at hA0013 hA0123 hP0202
  have ht1_4 : t1 ^ 4 = 1 := by rw [show t1 ^ 4 = (t1 ^ 2) ^ 2 by ring, ht1sq]; ring
  have ht2_4 : t2 ^ 4 = 1 := by rw [show t2 ^ 4 = (t2 ^ 2) ^ 2 by ring, ht2sq]; ring
  have ht1_3 : t1 ^ 3 = t1 := by rw [show t1 ^ 3 = t1 ^ 2 * t1 by ring, ht1sq, one_mul]
  have ht2_3 : t2 ^ 3 = t2 := by rw [show t2 ^ 3 = t2 ^ 2 * t2 by ring, ht2sq, one_mul]
  have ht3_3 : t3 ^ 3 = t3 := by rw [show t3 ^ 3 = t3 ^ 2 * t3 by ring, ht3sq, one_mul]
  have hs0 : P.S 0 = c + u * (1 - c ^ 2) := by
    ring_nf at hA0013
    simp only [ht1sq, ht2sq, ht3sq, ht1_4, ht2_4, ht1_3, ht2_3] at hA0013
    have h : P.S 0 * (t1 * t2) - c * (t1 * t2) - t3 * (1 - c ^ 2) = 0 := by
      linear_combination hA0013 + (c * t1 * t2) * hchar
    dsimp [u]
    linear_combination (t1 * t2) * h - (P.S 0 - c) * t2 ^ 2 * ht1sq - (P.S 0 - c) * ht2sq
  have hs2 : t2 * P.S 2 = P.S 0 := by
    ring_nf at hA0123
    simp only [ht1sq, ht2sq, ht3sq, ht1_4, ht2_4, ht1_3, ht2_3] at hA0123
    have h : P.S 2 * t1 - (c * t1 * t2 + t3 * (1 - c ^ 2)) = 0 := by
      linear_combination hA0123 + (c * t1 * t2) * hchar
    have h1 : P.S 2 = c * t2 + t1 * t3 * (1 - c ^ 2) := by
      linear_combination t1 * h - (P.S 2 - c * t2) * ht1sq
    rw [h1, hs0]
    dsimp [u]
    linear_combination c * ht2sq
  have hc3u : c ^ 3 * u = 1 := by
    ring_nf at hP0202
    simp only [ht1sq, ht2sq, ht3sq, ht1_4, ht2_4, ht1_3, ht2_3, ht3_3] at hP0202
    have h : c ^ 2 + c * (t2 * P.S 2) - P.S 0 * u - 1 = 0 := by
      dsimp [u]
      linear_combination hP0202 + (2 * c ^ 2 - 2 * c * t1 * t2 * t3) * hchar
    rw [hs2, hs0] at h
    linear_combination -h - (1 - c ^ 2) * husq + (c ^ 2 - 1) * hchar
  have hcu3 : (c - u) ^ 3 = 0 := by
    have hc3 : c ^ 3 = u := by
      calc c ^ 3 = (c ^ 3 * u) * u := by rw [mul_assoc, ← sq, husq, mul_one]
        _ = 1 * u := by rw [hc3u]
        _ = u := one_mul u
    have hu3 : u ^ 3 = u := by
      calc u ^ 3 = u ^ 2 * u := by ring
        _ = 1 * u := by rw [husq]
        _ = u := one_mul u
    linear_combination (hc3.trans hu3.symm) - (c ^ 2 * u - c * u ^ 2) * hchar
  exact step6_kill_c P ht0 rfl rfl rfl ht1 ht2 ht3 hx01 hx02 hx03 hx10 hx12 hx13 hx20 hx21 hx30 hx31
    (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcu3))

/-- **Master Algebraic Theorem (Section 2)**: Over any field `K` with `CharP K 3`,
    `Iassoc + IPP1 + (g ≠ 0)` forces `T = 0` identically. -/
theorem AlgParams.t_eq_zero (P : AlgParams K) (u : Fin 4) : P.T u = 0 := by
  by_contra hu
  have ht0 : P.T 0 ≠ 0 := step2_all_nonzero P hu
  let Q := P.scale (P.T 0) ht0
  have hQ0 : Q.T 0 = 1 := inv_mul_cancel₀ ht0
  have hQ1 : Q.T 1 ≠ 0 := step2_all_nonzero Q (by rw [hQ0]; exact one_ne_zero)
  have hQ2 : Q.T 2 ≠ 0 := step2_all_nonzero Q (by rw [hQ0]; exact one_ne_zero)
  have hQ3 : Q.T 3 ≠ 0 := step2_all_nonzero Q (by rw [hQ0]; exact one_ne_zero)
  exact step3_to_6_false Q hQ0 hQ1 hQ2 hQ3

end AlgebraicTauKill


/-! ### Section 3: Normalized 5-Point Configuration `Norm5 K` and `Iassoc + IPP1` -/

section NormalizedFivePoint

variable {K : Type*} [Field K]

/-- Polarized single-pairing `(01|23)` biquadratic form `Ψ(z; u, w)`. -/
def psiForm (z u w : Fin 4 → K) : K :=
  (z 1 * u 3 - z 3 * u 1) * (z 1 * w 3 - z 3 * w 1) -
  (z 1 * u 2 - z 2 * u 1) * (z 1 * w 2 - z 2 * w 1) -
  (z 0 * u 3 - z 3 * u 0) * (z 0 * w 3 - z 3 * w 0) +
  (z 0 * u 2 - z 2 * u 0) * (z 0 * w 2 - z 2 * w 0)

lemma psiForm_self_left (u w : Fin 4 → K) : psiForm u u w = 0 := by
  unfold psiForm; ring

lemma psiForm_self_right (u w : Fin 4 → K) : psiForm w u w = 0 := by
  unfold psiForm; ring

/-- Normalized 5-point configuration `{e₀, e₁, e₂, e₃, p₀, p₁, p₂, p₃, p₄}` over a field `K`
    with `c(e_m) = -1`, `c(p_k) = d_k ≠ 0`, `p_{k,m} ≠ 0`, Veronese-2 orthogonality,
    `γ = ∑ d_k ≠ 0`, and vanishing of the `(01|23)` pairing functional `Ψ`. -/
structure Norm5 (K : Type*) [Field K] where
  d : Fin 5 → K
  p : Fin 5 → Fin 4 → K
  hd_nz : ∀ k, d k ≠ 0
  hp_nz : ∀ k m, p k m ≠ 0
  hsum_p : ∀ m : Fin 4, ∑ k : Fin 5, d k * p k m = 0
  hsum_pp : ∀ m n : Fin 4, ∑ k : Fin 5, d k * p k m * p k n = if m = n then 1 else 0
  hγ : (∑ k : Fin 5, d k) ≠ 0
  hΨ : ∀ i j a b : Fin 5, i ≠ j → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
    d a * psiForm (p a) (p i) (p j) = d b * psiForm (p b) (p i) (p j)

namespace Norm5

def γ (N : Norm5 K) : K := ∑ k : Fin 5, N.d k

def basisMat (N : Norm5 K) : Matrix (Fin 5) (Fin 5) K :=
  fun k a => if a = 0 then 1 else N.p k (fin5To4 a)

def gramMat (N : Norm5 K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.diagonal (fun a : Fin 5 => if a = 0 then N.γ else 1)

def gramInv (N : Norm5 K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.diagonal (fun a : Fin 5 => if a = 0 then N.γ⁻¹ else 1)

def coordMat (N : Norm5 K) : Matrix (Fin 5) (Fin 5) K :=
  N.gramInv * N.basisMatᵀ * Matrix.diagonal N.d

lemma basisMat_zero (N : Norm5 K) (k : Fin 5) : N.basisMat k 0 = 1 := rfl

lemma basisMat_succ (N : Norm5 K) (k : Fin 5) (m : Fin 4) :
    N.basisMat k m.succ = N.p k m := by
  simp [basisMat, Fin.succ_ne_zero]

lemma gramInv_mul_gramMat (N : Norm5 K) : N.gramInv * N.gramMat = 1 := by
  ext a b
  simp only [gramInv, gramMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte]; exact inv_mul_cancel₀ N.hγ
    · simp [ha]
  · simp [hab]

lemma basisMat_transpose_mul_diag_mul_basisMat (N : Norm5 K) :
    N.basisMatᵀ * Matrix.diagonal N.d * N.basisMat = N.gramMat := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, gramMat, Matrix.diagonal_apply]
  refine Fin.cases ?_ (fun fa => ?_) a <;> refine Fin.cases ?_ (fun fb => ?_) b
  · simp [basisMat_zero, γ]
  · simp only [basisMat_zero, basisMat_succ, ↓reduceIte, one_mul,
      (Fin.succ_ne_zero fb).symm]
    exact N.hsum_p fb
  · simp only [basisMat_zero, basisMat_succ, Fin.succ_ne_zero, ↓reduceIte, mul_one]
    convert N.hsum_p fa using 2 with k
    ring
  · simp only [basisMat_succ, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    have h := N.hsum_pp fa fb
    convert h using 2 with k
    ring

lemma coordMat_mul_basisMat (N : Norm5 K) : N.coordMat * N.basisMat = 1 := by
  unfold coordMat
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc N.basisMatᵀ,
    N.basisMat_transpose_mul_diag_mul_basisMat, N.gramInv_mul_gramMat]

lemma basisMat_mul_coordMat (N : Norm5 K) : N.basisMat * N.coordMat = 1 :=
  mul_eq_one_comm.mp N.coordMat_mul_basisMat

lemma coordMat_apply (N : Norm5 K) (a k : Fin 5) :
    N.coordMat a k = (if a = 0 then N.γ⁻¹ else 1) * N.basisMat k a * N.d k := by
  simp only [coordMat, gramInv]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]

lemma gale_diag (N : Norm5 K) (k : Fin 5) :
    N.γ⁻¹ + ∑ m : Fin 4, N.p k m * N.p k m = (N.d k)⁻¹ := by
  have h := congr_fun (congr_fun N.basisMat_mul_coordMat k) k
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
  simp only [coordMat_apply, Matrix.one_apply_eq, basisMat_zero, basisMat_succ,
    ↓reduceIte, Fin.succ_ne_zero, one_mul, mul_one] at h
  have h1 : (N.γ⁻¹ + ∑ m : Fin 4, N.p k m * N.p k m) * N.d k = 1 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1; refine Finset.sum_congr rfl fun m _ => by ring
  exact eq_inv_of_mul_eq_one_left h1

/-- Coordinate extraction `f ↦ (G⁻¹ Bᵀ D) f` in the basis `{1, p₀, p₁, p₂, p₃}`. -/
def coords (N : Norm5 K) (f : Fin 5 → K) : Fin 5 → K := N.coordMat.mulVec f

lemma coords_zero (N : Norm5 K) (f : Fin 5 → K) :
    N.coords f 0 = N.γ⁻¹ * ∑ k : Fin 5, N.d k * f k := by
  simp only [coords, Matrix.mulVec, dotProduct, coordMat_apply, ↓reduceIte, basisMat_zero,
    mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma coords_succ (N : Norm5 K) (f : Fin 5 → K) (m : Fin 4) :
    N.coords f m.succ = ∑ k : Fin 5, N.d k * N.p k m * f k := by
  simp only [coords, Matrix.mulVec, dotProduct, coordMat_apply, Fin.succ_ne_zero, ↓reduceIte,
    basisMat_succ, one_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma basisMat_mulVec_coords (N : Norm5 K) (f : Fin 5 → K) :
    N.basisMat.mulVec (N.coords f) = f := by
  unfold coords
  rw [Matrix.mulVec_mulVec, N.basisMat_mul_coordMat, Matrix.one_mulVec]

lemma coords_basisMat_mulVec (N : Norm5 K) (v : Fin 5 → K) :
    N.coords (N.basisMat.mulVec v) = v := by
  unfold coords
  rw [Matrix.mulVec_mulVec, N.coordMat_mul_basisMat, Matrix.one_mulVec]

/-- Structure constants extracted directly from `Norm5`. -/
def X (N : Norm5 K) (i j : Fin 4) : K := ∑ k : Fin 5, N.d k * N.p k i * N.p k i * N.p k j

def T (N : Norm5 K) (m : Fin 4) : K :=
  ∑ k : Fin 5, N.d k * ∏ r ∈ Finset.univ.erase m, N.p k r

def S (N : Norm5 K) (m : Fin 4) : K := ∑ k : Fin 5, N.p k m

def g (N : Norm5 K) : K := N.γ⁻¹

lemma T_eq_triple (N : Norm5 K) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    N.T d = ∑ k : Fin 5, N.d k * N.p k a * N.p k b * N.p k c := by
  unfold T
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : Finset.univ.erase d = {a, b, c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;>
      simp_all
  rw [hs, Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  ring

lemma sum_cube_eq_diagShift_add_S (N : Norm5 K) (m : Fin 4) :
    ∑ k : Fin 5, N.d k * N.p k m * N.p k m * N.p k m = diagShift N.X m + N.S m := by
  have hsum_all : ∑ r : Fin 4, ∑ k : Fin 5, N.d k * N.p k r * N.p k r * N.p k m = N.S m := by
    rw [Finset.sum_comm]
    unfold S
    have h1 : ∀ k : Fin 5,
        (∑ r : Fin 4, N.d k * N.p k r * N.p k r * N.p k m) =
        N.p k m - N.γ⁻¹ * (N.d k * N.p k m) := by
      intro k
      have hg := N.gale_diag k
      have hdk := N.hd_nz k
      have hmul : N.d k * (∑ r : Fin 4, N.p k r * N.p k r) = 1 - N.γ⁻¹ * N.d k := by
        have h' : ∑ r : Fin 4, N.p k r * N.p k r = (N.d k)⁻¹ - N.γ⁻¹ := by
          linear_combination hg
        rw [h', mul_sub, mul_inv_cancel₀ hdk]; ring
      calc ∑ r : Fin 4, N.d k * N.p k r * N.p k r * N.p k m
          = (N.d k * ∑ r : Fin 4, N.p k r * N.p k r) * N.p k m := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = (1 - N.γ⁻¹ * N.d k) * N.p k m := by rw [hmul]
        _ = N.p k m - N.γ⁻¹ * (N.d k * N.p k m) := by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, N.hsum_p m, mul_zero, sub_zero]
  have hsplit : ∑ r : Fin 4, ∑ k : Fin 5, N.d k * N.p k r * N.p k r * N.p k m =
      (∑ k : Fin 5, N.d k * N.p k m * N.p k m * N.p k m) - diagShift N.X m := by
    unfold diagShift X
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    have h2 : ∑ s : Fin 4, (if s = m then (0 : K) else -∑ k : Fin 5, N.d k * N.p k s * N.p k s * N.p k m) =
        -(∑ s ∈ Finset.univ.erase m, ∑ k : Fin 5, N.d k * N.p k s * N.p k s * N.p k m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [↓reduceIte, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
    rw [h2]; ring
  linear_combination hsum_all - hsplit

lemma coords_mul_basis (N : Norm5 K) (a b : Fin 5) :
    N.coords (fun k => N.basisMat k a * N.basisMat k b) = mulBasis N.X N.T N.S N.g a b := by
  ext q
  refine Fin.cases ?_ (fun fa => ?_) a
  · simp only [basisMat_zero, one_mul, mulBasis, ↓reduceIte]
    have h1 : (fun k => N.basisMat k b) = N.basisMat.mulVec (Pi.single b 1) := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, N.coords_basisMat_mulVec]
  · refine Fin.cases ?_ (fun fb => ?_) b
    · simp only [basisMat_zero, mul_one, mulBasis, Fin.succ_ne_zero, ↓reduceIte]
      have h1 : (fun k => N.basisMat k fa.succ) = N.basisMat.mulVec (Pi.single fa.succ 1) := by
        ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, N.coords_basisMat_mulVec]
    · rw [mulBasis_succ_succ]
      simp only [basisMat_succ]
      refine Fin.cases ?_ (fun fq => ?_) q
      · rw [N.coords_zero]
        have h := N.hsum_pp fa fb
        have h' : ∑ k : Fin 5, N.d k * (N.p k fa * N.p k fb) = if fa = fb then 1 else 0 := by
          convert h using 2 with k; ring
        rw [h']
        by_cases hab : fa = fb <;> simp [hab, g]
      · rw [N.coords_succ]
        simp only [Fin.succ_ne_zero, ↓reduceIte, fin5To4_succ]
        by_cases hab : fa = fb
        · subst hab
          simp only [↓reduceIte]
          by_cases hqa : fq = fa
          · subst hqa
            simp only [↓reduceIte, ← N.sum_cube_eq_diagShift_add_S]
            refine Finset.sum_congr rfl fun k _ => by ring
          · simp only [hqa, ↓reduceIte, X]
            refine Finset.sum_congr rfl fun k _ => by ring
        · simp only [hab, ↓reduceIte]
          by_cases hqa : fq = fa
          · subst hqa; simp only [↓reduceIte, X]
            refine Finset.sum_congr rfl fun k _ => by ring
          · by_cases hqb : fq = fb
            · subst hqb; simp only [hqa, ↓reduceIte, X]
              refine Finset.sum_congr rfl fun k _ => by ring
            · simp only [hqa, hqb, ↓reduceIte]
              have hd : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b →
                  let d := if c = (otherTwo a b).1 then (otherTwo a b).2 else (otherTwo a b).1
                  a ≠ d ∧ b ≠ d ∧ c ≠ d := by decide
              have hne := hd fa fb fq hab hqa hqb
              have hT := N.T_eq_triple hab (Ne.symm hqa) hne.1 (Ne.symm hqb) hne.2.1 hne.2.2
              by_cases h1 : fq = (otherTwo fa fb).1
              · simp only [h1, ↓reduceIte] at hT ⊢
                rw [hT]; refine Finset.sum_congr rfl fun k _ => by ring
              · simp only [h1, ↓reduceIte] at hT ⊢
                rw [hT]; refine Finset.sum_congr rfl fun k _ => by ring

lemma coords_mulVec_basis (N : Norm5 K) (v : Fin 5 → K) (b : Fin 5) :
    N.coords (fun k => N.basisMat.mulVec v k * N.basisMat k b) =
    mulVecBasis N.X N.T N.S N.g v b := by
  ext q
  unfold mulVecBasis
  have hexp : (fun k => N.basisMat.mulVec v k * N.basisMat k b) =
      fun k => ∑ a : Fin 5, v a * (N.basisMat k a * N.basisMat k b) := by
    ext k; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hexp]
  have hlin : N.coords (fun k => ∑ a : Fin 5, v a * (N.basisMat k a * N.basisMat k b)) q =
      ∑ a : Fin 5, v a * N.coords (fun k => N.basisMat k a * N.basisMat k b) q := by
    simp only [coords, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hlin]
  refine Finset.sum_congr rfl fun a _ => by rw [N.coords_mul_basis]

lemma momentMat_eq (N : Norm5 K) (m r s : Fin 4) :
    momentMat N.X N.T N.S m r s = ∑ k : Fin 5, N.d k * N.p k m * N.p k r * N.p k s := by
  unfold momentMat
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte]
    by_cases hrm : r = m
    · subst hrm; simp only [↓reduceIte, N.sum_cube_eq_diagShift_add_S]
    · simp only [hrm, ↓reduceIte, X]
      refine Finset.sum_congr rfl fun k _ => by ring
  · simp only [hrs, ↓reduceIte]
    by_cases hrm : r = m
    · subst hrm; simp only [↓reduceIte, X]
    · by_cases hsm : s = m
      · subst hsm; simp only [hrm, ↓reduceIte, X]
        refine Finset.sum_congr rfl fun k _ => by ring
      · simp only [hrm, hsm, ↓reduceIte]
        have h4 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
            a ≠ fourthIdx a b c ∧ b ≠ fourthIdx a b c ∧ c ≠ fourthIdx a b c := by decide
        have hne := h4 m r s (Ne.symm hrm) (Ne.symm hsm) hrs
        rw [N.T_eq_triple (Ne.symm hrm) (Ne.symm hsm) hne.1 hrs hne.2.1 hne.2.2]

lemma sum_psiForm_eq_Rmat (N : Norm5 K) (m : Fin 4) (u w : Fin 4 → K) :
    ∑ a : Fin 5, N.d a * N.p a m * psiForm (N.p a) u w =
    ∑ r : Fin 4, ∑ s : Fin 4, Rmat N.X N.T N.S m r s * u r * w s := by
  simp only [Fin.sum_univ_four, Rmat, N.momentMat_eq, psiForm, zero_mul, add_zero, zero_add]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma Rmat_bilin_off_diag (N : Norm5 K) {i j : Fin 5} (hij : i ≠ j) :
    ∃ C : K, ∀ m : Fin 4,
      ∑ r : Fin 4, ∑ s : Fin 4, Rmat N.X N.T N.S m r s * N.p i r * N.p j s =
      C * (N.S m - N.p i m - N.p j m) := by
  have hmem : ∃ a0 : Fin 5, a0 ≠ i ∧ a0 ≠ j := by
    by_contra h
    push Not at h
    have hcard : (Finset.univ : Finset (Fin 5)).card ≤ ({i, j} : Finset (Fin 5)).card := by
      refine Finset.card_le_card fun x _ => ?_
      by_cases hxi : x = i
      · simp [hxi]
      · simp [h x hxi]
    have h2 : ({i, j} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
    omega
  rcases hmem with ⟨a0, ha0i, ha0j⟩
  refine ⟨N.d a0 * psiForm (N.p a0) (N.p i) (N.p j), fun m => ?_⟩
  rw [← N.sum_psiForm_eq_Rmat m (N.p i) (N.p j)]
  have hterm : ∀ a : Fin 5,
      N.d a * N.p a m * psiForm (N.p a) (N.p i) (N.p j) =
      (N.d a0 * psiForm (N.p a0) (N.p i) (N.p j)) *
        (if a = i ∨ a = j then 0 else N.p a m) := by
    intro a
    by_cases hai : a = i
    · subst hai; simp [psiForm_self_left]
    · by_cases haj : a = j
      · subst haj; simp [psiForm_self_right]
      · simp only [hai, haj, or_self, ↓reduceIte]
        have hψ := N.hΨ i j a a0 hij hai haj ha0i ha0j
        calc N.d a * N.p a m * psiForm (N.p a) (N.p i) (N.p j)
            = (N.d a * psiForm (N.p a) (N.p i) (N.p j)) * N.p a m := by ring
          _ = (N.d a0 * psiForm (N.p a0) (N.p i) (N.p j)) * N.p a m := by rw [hψ]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  unfold S
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have h0 : ∑ a ∈ (Finset.univ.erase i).erase j, (if a = i ∨ a = j then (0 : K) else N.p a m) =
      ∑ a ∈ (Finset.univ.erase i).erase j, N.p a m := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haj : a ≠ j := Finset.ne_of_mem_erase ha
    have hai : a ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    simp [hai, haj]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [true_or, or_true, ↓reduceIte, zero_add, h0]
  ring

/-- Every `Norm5 K` induces an `AlgParams K` satisfying `Iassoc` and `IPP1`. -/
def toAlgParams (N : Norm5 K) : AlgParams K where
  X := N.X
  T := N.T
  S := N.S
  g := N.g
  hg := inv_ne_zero N.hγ
  hAssoc i j k m := by
    unfold assocEq
    have h1 : mulVecBasis N.X N.T N.S N.g (mulBasis N.X N.T N.S N.g i.succ j.succ) k.succ =
        N.coords (fun l => (N.p l i * N.p l j) * N.p l k) := by
      rw [← N.coords_mul_basis, ← N.coords_mulVec_basis, N.basisMat_mulVec_coords]
      simp only [basisMat_succ]
    have h2 : mulVecBasis N.X N.T N.S N.g (mulBasis N.X N.T N.S N.g j.succ k.succ) i.succ =
        N.coords (fun l => (N.p l j * N.p l k) * N.p l i) := by
      rw [← N.coords_mul_basis, ← N.coords_mulVec_basis, N.basisMat_mulVec_coords]
      simp only [basisMat_succ]
    rw [h1, h2]
    have heq : (fun l => (N.p l i * N.p l j) * N.p l k) =
        (fun l => (N.p l j * N.p l k) * N.p l i) := funext fun l => by ring
    rw [heq, sub_self]
  hPP1 u v b q _huv := by
    unfold pp1Eq
    -- Define the bilinear pairing discrepancy `F(i, j)`
    let F : Fin 5 → Fin 5 → K := fun i j =>
      (∑ a : Fin 4, ∑ c : Fin 4, Rmat N.X N.T N.S u a c * N.p i a * N.p j c) *
        (N.p i v + N.p j v - N.S v) -
      (∑ a : Fin 4, ∑ c : Fin 4, Rmat N.X N.T N.S v a c * N.p i a * N.p j c) *
        (N.p i u + N.p j u - N.S u)
    -- `F(i, j) = 0` for all `i ≠ j`
    have hF_off : ∀ i j : Fin 5, i ≠ j → F i j = 0 := by
      intro i j hij
      rcases N.Rmat_bilin_off_diag hij with ⟨C, hC⟩
      dsimp only [F]
      rw [hC u, hC v]
      ring
    -- Expansion of `F(i, j)` in the basis `{1, p₀, p₁, p₂, p₃}` for `j` and `i`
    have hF_exp : ∀ i j : Fin 5,
        F i j = ∑ b' : Fin 5, (∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v b' q' * N.basisMat i q') *
          N.basisMat j b' := by
      intro i j
      have hprod : ∀ (r w : Fin 4) (k : Fin 5),
          N.p k r * N.p k w =
          ∑ q' : Fin 5, mulBasis N.X N.T N.S N.g r.succ w.succ q' * N.basisMat k q' := by
        intro r w k
        have h := congr_fun (N.basisMat_mulVec_coords (fun l => N.basisMat l r.succ * N.basisMat l w.succ)) k
        rw [N.coords_mul_basis] at h
        simp only [Matrix.mulVec, dotProduct, basisMat_succ] at h
        rw [← h]
        refine Finset.sum_congr rfl fun q' _ => mul_comm _ _
      have hsingle : ∀ (r : Fin 4) (k : Fin 5),
          N.p k r = ∑ q' : Fin 5, (if q' = r.succ then (1 : K) else 0) * N.basisMat k q' := by
        intro r k
        rw [Finset.sum_eq_single r.succ]
        · simp [basisMat_succ]
        · intro q' _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm : ∀ (w y : Fin 4),
          (∑ a : Fin 4, ∑ c : Fin 4, Rmat N.X N.T N.S w a c * N.p i a * N.p j c) *
            (N.p i y + N.p j y - N.S y) =
          ∑ b' : Fin 5, (∑ q' : Fin 5,
            (∑ a : Fin 4, ∑ c : Fin 4, Rmat N.X N.T N.S w a c *
              ((if b' = c.succ then mulBasis N.X N.T N.S N.g a.succ y.succ q' -
                  (if q' = a.succ then N.S y else 0) else 0) +
               (if q' = a.succ then mulBasis N.X N.T N.S N.g c.succ y.succ b' else 0))) *
            N.basisMat i q') * N.basisMat j b' := by
        intro w y
        -- Swap sums on RHS to `(a, c)` outermost
        have hrhs : ∀ (a c : Fin 4),
            Rmat N.X N.T N.S w a c * N.p i a * N.p j c * (N.p i y + N.p j y - N.S y) =
            ∑ b' : Fin 5, ∑ q' : Fin 5, Rmat N.X N.T N.S w a c *
              ((if b' = c.succ then mulBasis N.X N.T N.S N.g a.succ y.succ q' -
                  (if q' = a.succ then N.S y else 0) else 0) +
               (if q' = a.succ then mulBasis N.X N.T N.S N.g c.succ y.succ b' else 0)) *
              N.basisMat i q' * N.basisMat j b' := by
          intro a c
          have h1 : N.p i a * N.p i y - N.S y * N.p i a =
              ∑ q' : Fin 5, (mulBasis N.X N.T N.S N.g a.succ y.succ q' -
                if q' = a.succ then N.S y else 0) * N.basisMat i q' := by
            rw [hprod a y i]
            nth_rw 1 [hsingle a i]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun q' _ => by split_ifs <;> ring
          have h2 : N.p j c * N.p j y =
              ∑ b' : Fin 5, mulBasis N.X N.T N.S N.g c.succ y.succ b' * N.basisMat j b' :=
            hprod c y j
          have hA : ∑ b' : Fin 5, ∑ q' : Fin 5,
              (if b' = c.succ then mulBasis N.X N.T N.S N.g a.succ y.succ q' -
                (if q' = a.succ then N.S y else 0) else 0) * N.basisMat i q' * N.basisMat j b' =
              (N.p i a * N.p i y - N.S y * N.p i a) * N.p j c := by
            rw [Finset.sum_eq_single c.succ]
            · simp only [↓reduceIte, basisMat_succ, ← Finset.sum_mul, h1]
            · intro b' _ hb'; simp [hb']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hB : ∑ b' : Fin 5, ∑ q' : Fin 5,
              (if q' = a.succ then mulBasis N.X N.T N.S N.g c.succ y.succ b' else 0) *
                N.basisMat i q' * N.basisMat j b' =
              N.p i a * (N.p j c * N.p j y) := by
            rw [Finset.sum_comm, Finset.sum_eq_single a.succ]
            · simp only [↓reduceIte, basisMat_succ]
              rw [h2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b' _ => by ring
            · intro q' _ hq'; simp [hq']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hAB : (N.p i a * N.p i y - N.S y * N.p i a) * N.p j c +
              N.p i a * (N.p j c * N.p j y) =
              N.p i a * N.p j c * (N.p i y + N.p j y - N.S y) := by ring
          calc Rmat N.X N.T N.S w a c * N.p i a * N.p j c * (N.p i y + N.p j y - N.S y)
              = Rmat N.X N.T N.S w a c * ((N.p i a * N.p i y - N.S y * N.p i a) * N.p j c +
                  N.p i a * (N.p j c * N.p j y)) := by rw [hAB]; ring
            _ = Rmat N.X N.T N.S w a c * (∑ b' : Fin 5, ∑ q' : Fin 5,
                  ((if b' = c.succ then mulBasis N.X N.T N.S N.g a.succ y.succ q' -
                      (if q' = a.succ then N.S y else 0) else 0) +
                   (if q' = a.succ then mulBasis N.X N.T N.S N.g c.succ y.succ b' else 0)) *
                  N.basisMat i q' * N.basisMat j b') := by
                rw [← hA, ← hB, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun b' _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun q' _ => by ring
            _ = _ := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun q' _ => by ring
        simp_rw [Finset.sum_mul, hrhs]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      dsimp only [F]
      rw [hterm u v, hterm v u, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [← sub_mul]
      congr 1
      unfold pp1Coeff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_sub_distrib]
    -- Extract `j`-coordinates of `F(i, ·)` for fixed `i`
    have hcoord_j : ∀ (i : Fin 5) (b' : Fin 5),
        N.coords (fun j => F i j) b' =
        ∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v b' q' * N.basisMat i q' := by
      intro i b'
      have hfun : (fun j => F i j) = N.basisMat.mulVec
          (fun b'' => ∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v b'' q' * N.basisMat i q') := by
        ext j
        rw [hF_exp i j]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b'' _ => mul_comm _ _
      rw [hfun, N.coords_basisMat_mulVec]
    -- Since `F(i, j) = 0` for `j ≠ i`, `coord_{b.succ}(F i ·) = γ * p i b * coord_0(F i ·)`
    have hrel_i : ∀ i : Fin 5,
        ∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v b.succ q' * N.basisMat i q' =
        (∑ q' : Fin 5, pp1C0Div N.X N.T N.S u v q' * N.basisMat i q') * N.basisMat i b.succ := by
      intro i
      rw [← hcoord_j i b.succ, N.coords_succ]
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hF_off i j hji.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)]
      have hc0 := hcoord_j i 0
      rw [N.coords_zero, Finset.sum_eq_single i (fun j _ hji => by rw [hF_off i j hji.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)] at hc0
      have hc0' : ∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v 0 q' * N.basisMat i q' =
          N.γ⁻¹ * ∑ q' : Fin 5, pp1C0Div N.X N.T N.S u v q' * N.basisMat i q' := by
        simp_rw [pp1Coeff_zero_eq, g, mul_assoc, ← Finset.mul_sum]
      rw [hc0'] at hc0
      have hdi : N.d i * F i i = ∑ q' : Fin 5, pp1C0Div N.X N.T N.S u v q' * N.basisMat i q' :=
        mul_left_cancel₀ (inv_ne_zero N.hγ) hc0
      rw [basisMat_succ, ← hdi]
      ring
    -- Compare `i`-coordinates of both sides!
    have hEqVec : (fun q' => pp1Coeff N.X N.T N.S N.g u v b.succ q') =
        mulVecBasis N.X N.T N.S N.g (pp1C0Div N.X N.T N.S u v) b.succ := by
      rw [← N.coords_mulVec_basis, ← N.coords_basisMat_mulVec (fun q' => pp1Coeff N.X N.T N.S N.g u v b.succ q')]
      congr 1
      ext i
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ q' : Fin 5, N.basisMat i q' * pp1Coeff N.X N.T N.S N.g u v b.succ q'
          = ∑ q' : Fin 5, pp1Coeff N.X N.T N.S N.g u v b.succ q' * N.basisMat i q' :=
              Finset.sum_congr rfl fun q' _ => mul_comm _ _
        _ = (∑ q' : Fin 5, pp1C0Div N.X N.T N.S u v q' * N.basisMat i q') * N.basisMat i b.succ :=
              hrel_i i
        _ = (∑ q' : Fin 5, N.basisMat i q' * pp1C0Div N.X N.T N.S u v q') * N.basisMat i b.succ := by
              congr 1; exact Finset.sum_congr rfl fun q' _ => mul_comm _ _
    rw [congr_fun hEqVec q, sub_self]

/-- In characteristic 3, every `Norm5 K` satisfies `T = 0`. -/
theorem t_eq_zero [CharP K 3] (N : Norm5 K) (u : Fin 4) : N.T u = 0 :=
  N.toAlgParams.t_eq_zero u

end Norm5

end NormalizedFivePoint

/-! ### Section 4: `T = 0` Forces Three Linearly Independent Vanishing Quadrics -/

section RankThreeQuadrics

variable {K : Type*} [Field K] [CharP K 3]

namespace Norm5

lemma prod_eq_linear_of_t_zero (N : Norm5 K) {r s : Fin 4} (hrs : r ≠ s) (k : Fin 5) :
    N.p k r * N.p k s = N.X r s * N.p k r + N.X s r * N.p k s := by
  have h := congr_fun (N.basisMat_mulVec_coords (fun l => N.basisMat l r.succ * N.basisMat l s.succ)) k
  rw [N.coords_mul_basis] at h
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h
  simp only [basisMat_succ, basisMat_zero, mulBasis_succ_succ, hrs, ↓reduceIte,
    Fin.succ_ne_zero, fin5To4_succ, mul_zero, zero_add] at h
  have hT := N.t_eq_zero
  have hsum : ∑ x : Fin 4,
      N.p k x * (if x = r then N.X r s else if x = s then N.X s r
        else if x = (otherTwo r s).1 then N.T (otherTwo r s).2 else N.T (otherTwo r s).1) =
      N.X r s * N.p k r + N.X s r * N.p k s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase r).erase s,
        N.p k x * (if x = r then N.X r s else if x = s then N.X s r
          else if x = (otherTwo r s).1 then N.T (otherTwo r s).2 else N.T (otherTwo r s).1) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxs : x ≠ s := Finset.ne_of_mem_erase hx
      have hxr : x ≠ r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [hxr, hxs, hT]
    simp only [↓reduceIte, hrs.symm, hrest, add_zero]
    ring
  rw [← h, ← hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxr : x = r
  · simp [hxr]
  · by_cases hxs : x = s
    · simp [hxs]
    · by_cases hx1 : x = (otherTwo r s).1 <;> simp [hxr, hxs, hx1]

lemma X_ne_zero (N : Norm5 K) {r s : Fin 4} (hrs : r ≠ s) : N.X r s ≠ 0 := by
  intro h0
  have hconst : ∀ k : Fin 5, N.p k r = N.X s r := by
    intro k
    have h := N.prod_eq_linear_of_t_zero hrs k
    rw [h0, zero_mul, zero_add] at h
    exact mul_right_cancel₀ (N.hp_nz k s) h
  have hsum : N.X s r * N.γ = 0 := by
    unfold γ
    rw [Finset.mul_sum]
    have h := N.hsum_p r
    convert h using 2 with k
    rw [hconst k]; ring
  have hxsr : N.X s r = 0 := (mul_eq_zero.mp hsum).resolve_right N.hγ
  exact N.hp_nz 0 r (by rw [hconst 0, hxsr])

lemma cyclic_triple_eq_zero (N : Norm5 K) {a b c : Fin 4}
    (hperm : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 3)) :
    N.X a b * N.X b c * N.X c a + N.X a c * N.X c b * N.X b a = 0 := by
  have hT := N.t_eq_zero
  have h1 := N.toAlgParams.hAssoc a b c c.succ
  have h2 := N.toAlgParams.hAssoc a b c a.succ
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [toAlgParams, assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2
    norm_num at h1 h2; simp only [hT] at h1 h2
    linear_combination N.X 0 2 * h1 - N.X 2 0 * h2
  · simp only [toAlgParams, assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2
    norm_num at h1 h2; simp only [hT] at h1 h2
    linear_combination N.X 0 3 * h1 - N.X 3 0 * h2
  · simp only [toAlgParams, assocEq, mulVecBasis, mulBasis, diagShift, otherTwo, fin5To4,
      Fin.sum_univ_five, Fin.sum_univ_four] at h1 h2
    norm_num at h1 h2; simp only [hT] at h1 h2
    linear_combination N.X 0 3 * h1 - N.X 3 0 * h2

/-- Explicit quadric functional `qTriple a b c : SymPair4 → K` vanishing on `{e₀..e₃, p₀..p₄}`. -/
def qTriple (N : Norm5 K) (a b c : Fin 4) : SymPair4 → K := fun q =>
  if q.1 = (a, b) then N.X a c * N.X b c
  else if q.1 = (a, c) then -(N.X a b * N.X b c)
  else if q.1 = (b, c) then -(N.X a c * N.X b a)
  else 0

omit [CharP K 3] in
lemma qTriple_eval_std (N : Norm5 K) {a b c : Fin 4} (hab : a < b) (hbc : b < c) (m : Fin 4) :
    ∑ q : SymPair4, N.qTriple a b c q * ver2Vec (Pi.single m (1 : K)) q = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  unfold qTriple ver2Vec
  have hac : a < c := lt_trans hab hbc
  by_cases h1 : q.1 = (a, b)
  · simp [h1, Pi.single_apply]
    by_cases hma : a = m <;> by_cases hmb : b = m <;> simp [hma, hmb]
    exact absurd (hma.trans hmb.symm) (ne_of_lt hab)
  · by_cases h2 : q.1 = (a, c)
    · simp [h2, Pi.single_apply]
      by_cases hma : a = m <;> by_cases hmc : c = m <;> simp [hma, hmc]
      exact absurd (hma.trans hmc.symm) (ne_of_lt hac)
    · by_cases h3 : q.1 = (b, c)
      · simp [h3, Pi.single_apply]
        by_cases hmb : b = m <;> by_cases hmc : c = m <;> simp [hmb, hmc]
        exact absurd (hmb.trans hmc.symm) (ne_of_lt hbc)
      · simp [h1, h2, h3]

lemma qTriple_eval_p (N : Norm5 K) {a b c : Fin 4}
    (hperm : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 3))
    (k : Fin 5) :
    ∑ q : SymPair4, N.qTriple a b c q * ver2Vec (N.p k) q = 0 := by
  have hab : a < b := by rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hbc : b < c := by rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hac : a < c := lt_trans hab hbc
  let qab : SymPair4 := ⟨(a, b), le_of_lt hab⟩
  let qac : SymPair4 := ⟨(a, c), le_of_lt hac⟩
  let qbc : SymPair4 := ⟨(b, c), le_of_lt hbc⟩
  have hne12 : qab ≠ qac := by intro h; exact ne_of_lt hbc (congrArg (fun x => x.1.2) h)
  have hne13 : qab ≠ qbc := by intro h; exact ne_of_lt hab (congrArg (fun x => x.1.1) h)
  have hne23 : qac ≠ qbc := by intro h; exact ne_of_lt hab (congrArg (fun x => x.1.1) h)
  have hsum : ∑ q : SymPair4, N.qTriple a b c q * ver2Vec (N.p k) q =
      N.X a c * N.X b c * (N.p k a * N.p k b) -
      N.X a b * N.X b c * (N.p k a * N.p k c) -
      N.X a c * N.X b a * (N.p k b * N.p k c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ qab),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ qac⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne23.symm, Finset.mem_erase.mpr ⟨hne13.symm, Finset.mem_univ qbc⟩⟩)]
    have hzero : ∑ q ∈ ((Finset.univ.erase qab).erase qac).erase qbc,
        N.qTriple a b c q * ver2Vec (N.p k) q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have h3 : q ≠ qbc := Finset.ne_of_mem_erase hq
      have h2 : q ≠ qac := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
      have h1 : q ≠ qab := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
      have h1' : q.1 ≠ (a, b) := fun e => h1 (Subtype.ext e)
      have h2' : q.1 ≠ (a, c) := fun e => h2 (Subtype.ext e)
      have h3' : q.1 ≠ (b, c) := fun e => h3 (Subtype.ext e)
      simp [qTriple, h1', h2', h3']
    have hqab : N.qTriple a b c qab = N.X a c * N.X b c := by simp [qTriple, qab]
    have hqac : N.qTriple a b c qac = -(N.X a b * N.X b c) := by
      have : (a, c) ≠ (a, b) := fun e => ne_of_lt hbc (Prod.mk.inj e).2.symm
      simp [qTriple, qac, this]
    have hqbc : N.qTriple a b c qbc = -(N.X a c * N.X b a) := by
      have h1 : (b, c) ≠ (a, b) := fun e => ne_of_lt hab (Prod.mk.inj e).1.symm
      have h2 : (b, c) ≠ (a, c) := fun e => ne_of_lt hab (Prod.mk.inj e).1.symm
      simp [qTriple, qbc, h1, h2]
    rw [hzero, add_zero, hqab, hqac, hqbc]
    simp only [ver2Vec, qab, qac, qbc]
    ring
  rw [hsum, N.prod_eq_linear_of_t_zero (ne_of_lt hab) k,
    N.prod_eq_linear_of_t_zero (ne_of_lt hac) k,
    N.prod_eq_linear_of_t_zero (ne_of_lt hbc) k]
  have hcyc := N.cyclic_triple_eq_zero hperm
  linear_combination -(N.p k c) * hcyc

lemma qTriples_linearIndependent (N : Norm5 K) :
    LinearIndependent K ![N.qTriple 0 1 2, N.qTriple 0 1 3, N.qTriple 0 2 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h12 : g 0 * (-(N.X 0 2 * N.X 1 0)) = 0 := by
    have h := congr_fun hg ⟨(1, 2), by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have e0 : N.qTriple 0 1 2 ⟨(1, 2), by decide⟩ = -(N.X 0 2 * N.X 1 0) := by simp [qTriple]
    have e1 : N.qTriple 0 1 3 ⟨(1, 2), by decide⟩ = 0 := by simp [qTriple]
    have e2 : N.qTriple 0 2 3 ⟨(1, 2), by decide⟩ = 0 := by simp [qTriple]
    rw [e0, e1, e2] at h; linear_combination h
  have h13 : g 1 * (-(N.X 0 3 * N.X 1 0)) = 0 := by
    have h := congr_fun hg ⟨(1, 3), by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have e0 : N.qTriple 0 1 2 ⟨(1, 3), by decide⟩ = 0 := by simp [qTriple]
    have e1 : N.qTriple 0 1 3 ⟨(1, 3), by decide⟩ = -(N.X 0 3 * N.X 1 0) := by simp [qTriple]
    have e2 : N.qTriple 0 2 3 ⟨(1, 3), by decide⟩ = 0 := by simp [qTriple]
    rw [e0, e1, e2] at h; linear_combination h
  have h23 : g 2 * (-(N.X 0 3 * N.X 2 0)) = 0 := by
    have h := congr_fun hg ⟨(2, 3), by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
    have e0 : N.qTriple 0 1 2 ⟨(2, 3), by decide⟩ = 0 := by simp [qTriple]
    have e1 : N.qTriple 0 1 3 ⟨(2, 3), by decide⟩ = 0 := by simp [qTriple]
    have e2 : N.qTriple 0 2 3 ⟨(2, 3), by decide⟩ = -(N.X 0 3 * N.X 2 0) := by simp [qTriple]
    rw [e0, e1, e2] at h; linear_combination h
  have hg0 : g 0 = 0 := (mul_eq_zero.mp h12).resolve_right
    (neg_ne_zero.mpr (mul_ne_zero (N.X_ne_zero (by decide)) (N.X_ne_zero (by decide))))
  have hg1 : g 1 = 0 := (mul_eq_zero.mp h13).resolve_right
    (neg_ne_zero.mpr (mul_ne_zero (N.X_ne_zero (by decide)) (N.X_ne_zero (by decide))))
  have hg2 : g 2 = 0 := (mul_eq_zero.mp h23).resolve_right
    (neg_ne_zero.mpr (mul_ne_zero (N.X_ne_zero (by decide)) (N.X_ne_zero (by decide))))
  intro i; fin_cases i <;> assumption

end Norm5

end RankThreeQuadrics


/-! ### Section 5: Normalization Bridge via `AlgebraicClosure F` and Rank Contradiction -/

section NormalizationBridge

/-- Base change `F → K` does not decrease `Module.finrank` of `ver2Span`. -/
lemma finrank_ver2Span_le_baseChange {F K X : Type*} [Field F] [Field K] [Algebra F K]
    (S : Finset X) (v : X → (Fin 4 → F)) :
    Module.finrank F (ver2Span S v) ≤
      Module.finrank K (ver2Span S (fun x i => algebraMap F K (v x i))) := by
  let ι := algebraMap F K
  let vK : X → (Fin 4 → K) := fun x i => ι (v x i)
  let n := Module.finrank F (ver2Span S v)
  let b := Module.finBasis F (ver2Span S v)
  have hmem : ∀ w : SymPair4 → F, w ∈ ver2Span S v →
      (fun q => ι (w q)) ∈ ver2Span S vK := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩
      refine Submodule.subset_span ⟨x, hx, ?_⟩
      ext q; simp [ver2Vec, vK, ι]
    | zero =>
      have : (fun q : SymPair4 => ι ((0 : SymPair4 → F) q)) = 0 := by ext q; simp
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : (fun q => ι ((x + y) q)) = (fun q => ι (x q)) + (fun q => ι (y q)) := by
        ext q; simp
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : (fun q => ι ((a • x) q)) = ι a • (fun q => ι (x q)) := by
        ext q; simp
      rw [this]; exact Submodule.smul_mem _ _ hx
  let bK : Fin n → ver2Span S vK := fun r => ⟨fun q => ι ((b r : SymPair4 → F) q), hmem _ (b r).2⟩
  have hli : LinearIndependent K bK := by
    rw [Fintype.linearIndependent_iff]
    intro k hk r₀
    by_contra hkr₀
    let B := Module.Basis.ofVectorSpace F K
    have hrepr : B.repr (k r₀) ≠ 0 := fun h => hkr₀ (B.repr.injective (by simpa using h))
    obtain ⟨idx, hidx⟩ : ∃ idx, B.repr (k r₀) idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
    let ℓ : K →ₗ[F] F := (Finsupp.lapply idx).comp B.repr.toLinearMap
    have hcomb : ∑ r : Fin n, ℓ (k r) • b r = 0 := by
      apply Subtype.ext
      ext q
      have hq := congr_fun (congrArg Subtype.val hk) q
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, bK] at hq ⊢
      have h0 : ℓ (∑ r : Fin n, k r * ι ((b r : SymPair4 → F) q)) = 0 := by rw [hq, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ r : Fin n, ℓ (k r * ι ((b r : SymPair4 → F) q)) =
          ℓ (k r) * (b r : SymPair4 → F) q := by
        intro r
        have : k r * ι ((b r : SymPair4 → F) q) = ((b r : SymPair4 → F) q) • k r := by
          rw [Algebra.smul_def, mul_comm]
        rw [this, map_smul, smul_eq_mul, mul_comm]
      simp_rw [hterm] at h0
      exact h0
    have hzero := (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun r => ℓ (k r)) hcomb r₀
    exact hidx hzero
  simpa [n] using hli.fintype_card_le_finrank

/-- Linear action of a `4 × 4` matrix `A` on `SymPair4 → K` compatible with `ver2Vec`. -/
def sym2Map {K : Type*} [Field K] (A : Matrix (Fin 4) (Fin 4) K) :
    (SymPair4 → K) →ₗ[K] (SymPair4 → K) where
  toFun u p := ∑ i : Fin 4, ∑ j : Fin 4, A p.1.1 i * A p.1.2 j *
    u (if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩)
  map_add' u w := by
    ext p; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma sym2Map_ver2Vec {K : Type*} [Field K] (A : Matrix (Fin 4) (Fin 4) K) (ξ : Fin 4 → K) :
    sym2Map A (ver2Vec ξ) = ver2Vec (A.mulVec ξ) := by
  ext p
  simp only [sym2Map, LinearMap.coe_mk, AddHom.coe_mk, ver2Vec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma ver2Span_map_linear {K X : Type*} [Field K] (S : Finset X) (w : X → (Fin 4 → K))
    (A : Matrix (Fin 4) (Fin 4) K) :
    ver2Span S (fun x => A.mulVec (w x)) = (ver2Span S w).map (sym2Map A) := by
  unfold ver2Span
  rw [Submodule.map_span, ← Set.image_comp]
  congr 1; ext y; simp [sym2Map_ver2Vec]

lemma finrank_ver2Span_mulVec_eq {K X : Type*} [Field K] (S : Finset X) (w : X → (Fin 4 → K))
    (A : Matrix (Fin 4) (Fin 4) K) (hA : IsUnit A.det) :
    Module.finrank K (ver2Span S (fun x => A.mulVec (w x))) = Module.finrank K (ver2Span S w) := by
  apply le_antisymm
  · rw [ver2Span_map_linear]; exact Submodule.finrank_map_le _ _
  · have hback : w = fun x => A⁻¹.mulVec (A.mulVec (w x)) := by
      ext x i; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    conv_lhs => rw [hback]
    rw [ver2Span_map_linear]; exact Submodule.finrank_map_le _ _

lemma ver2Span_smul_eq {K X : Type*} [Field K] (S : Finset X) (w : X → (Fin 4 → K))
    (lam : X → K) (hlam : ∀ x ∈ S, lam x ≠ 0) :
    ver2Span S (fun x => lam x • w x) = ver2Span S w := by
  unfold ver2Span
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨x, hx, rfl⟩
  · dsimp only
    have hvec : ver2Vec (lam x • w x) = (lam x * lam x) • ver2Vec (w x) := by
      ext q; simp [ver2Vec]; ring
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  · dsimp only
    have hvec : ver2Vec (w x) = (lam x * lam x)⁻¹ • ver2Vec (lam x • w x) := by
      ext q; simp only [ver2Vec, Pi.smul_apply, smul_eq_mul]
      have hnz : lam x ≠ 0 := hlam x hx
      field_simp [hnz]
    rw [hvec]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- Three linearly independent vanishing quadrics force `finrank (ver2Span S w) ≤ 7`. -/
lemma finrank_ver2Span_le_of_three_quadrics {K X : Type*} [Field K]
    {S : Finset X} {w : X → (Fin 4 → K)}
    (Q : Fin 3 → (SymPair4 → K)) (hQ_li : LinearIndependent K Q)
    (hQ_van : ∀ t : Fin 3, ∀ x ∈ S, ∑ q : SymPair4, Q t q * ver2Vec (w x) q = 0) :
    Module.finrank K (ver2Span S w) ≤ 7 := by
  let Φ : (SymPair4 → K) →ₗ[K] (Fin 3 → K) :=
    { toFun := fun u t => ∑ q : SymPair4, Q t q * u q
      map_add' := fun u₁ u₂ => by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring }
  have hle : ver2Span S w ≤ LinearMap.ker Φ := by
    unfold ver2Span; rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext t; exact hQ_van t x hx
  have hsurj : LinearMap.range Φ = ⊤ := by
    by_contra hne
    have hlt : LinearMap.range Φ < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨v₀, _, hv₀⟩ := IsConcreteLE.exists_of_lt hlt
    let qπ := (LinearMap.range Φ).mkQ
    have hqnz : qπ v₀ ≠ 0 := fun h => hv₀ ((Submodule.Quotient.mk_eq_zero _).mp h)
    let B := Module.Basis.ofVectorSpace K ((Fin 3 → K) ⧸ LinearMap.range Φ)
    have hrepr : B.repr (qπ v₀) ≠ 0 := fun h => hqnz (B.repr.injective (by simpa using h))
    obtain ⟨idx, hidx⟩ : ∃ idx, B.repr (qπ v₀) idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
    let ℓ : (Fin 3 → K) →ₗ[K] K := ((Finsupp.lapply idx).comp B.repr.toLinearMap).comp qπ
    have hℓ_range : ∀ u, ℓ (Φ u) = 0 := fun u => by
      simp only [ℓ, LinearMap.comp_apply, qπ]
      have : (LinearMap.range Φ).mkQ (Φ u) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
      rw [this, map_zero, map_zero]
    have hcomb : ∑ t : Fin 3, ℓ (Pi.single t 1) • Q t = 0 := by
      ext q
      have h0 := hℓ_range (Pi.single q 1)
      have hΦq : Φ (Pi.single q 1) = ∑ t : Fin 3, Q t q • Pi.single t 1 := by
        ext t
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        simp
      rw [hΦq, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      convert h0 using 2 with t; ring
    have hℓ0 : ∀ t : Fin 3, ℓ (Pi.single t 1) = 0 :=
      Fintype.linearIndependent_iff.mp hQ_li _ hcomb
    have hℓv₀ : ℓ v₀ = 0 := by
      have hv : v₀ = ∑ t : Fin 3, v₀ t • Pi.single t (1 : K) := by
        ext t; simp [Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [map_smul, hℓ0 t, smul_zero]
    exact hidx hℓv₀
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hrank
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_fin, symPair4_card] at hrank
  have hmono : Module.finrank K (ver2Span S w) ≤ Module.finrank K (LinearMap.ker Φ) :=
    Submodule.finrank_mono hle
  omega

/-- Product of two `4 × 4` determinants with columns `(e_r, e_s, u, w₁)` and `(e_r, e_s, u, w₂)`
    kills all permutation signs and yields `(u r' * w₁ s' - u s' * w₁ r') * (u r' * w₂ s' - u s' * w₂ r')`. -/
lemma det4_std_pair_mul {K : Type*} [Field K] (r s r' s' : Fin 4) (u w₁ w₂ : Fin 4 → K)
    (hcase : (r = 0 ∧ s = 2 ∧ r' = 1 ∧ s' = 3) ∨
             (r = 0 ∧ s = 3 ∧ r' = 1 ∧ s' = 2) ∨
             (r = 1 ∧ s = 2 ∧ r' = 0 ∧ s' = 3) ∨
             (r = 1 ∧ s = 3 ∧ r' = 0 ∧ s' = 2)) :
    (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => (Pi.single r 1 : Fin 4 → K) i | 1 => (Pi.single s 1 : Fin 4 → K) i | 2 => u i | 3 => w₁ i).det *
    (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => (Pi.single r 1 : Fin 4 → K) i | 1 => (Pi.single s 1 : Fin 4 → K) i | 2 => u i | 3 => w₂ i).det =
    (u r' * w₁ s' - u s' * w₁ r') * (u r' * w₂ s' - u s' * w₂ r') := by
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.succAbove, Fin.castSucc_lt_iff_succ_le,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.single_apply]
    norm_num
    ring

/-- On a 3-set `C = {x₀, x₁, x₂}`, the product `detFunctional v C hC ξ₁ * detFunctional v C hC ξ₂`
    is independent of the `orderEmbOfFin` column ordering of `C`. -/
lemma detFunctional_mul_eq_det_cols {K X : Type*} [Field K] [LinearOrder X]
    (v : X → (Fin 4 → K)) (x₀ x₁ x₂ : X) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂)
    (C : Finset X) (hCeq : C = {x₀, x₁, x₂}) (hC : C.card = 3) (ξ₁ ξ₂ : Fin 4 → K) :
    detFunctional v C hC ξ₁ * detFunctional v C hC ξ₂ =
    (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ₁ i).det *
    (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ₂ i).det := by
  let f : Fin 3 → X := ![x₀, x₁, x₂]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
  have hf_mem : ∀ j : Fin 3, f j ∈ C := fun j => by
    rw [hCeq]; fin_cases j <;> simp [f]
  let eC : Fin 3 ≃ {y // y ∈ C} := (C.orderIsoOfFin hC).toEquiv
  let τ : Equiv.Perm (Fin 3) := Equiv.ofBijective (fun j => eC.symm ⟨f j, hf_mem j⟩)
    (Finite.injective_iff_bijective.mp fun a b hab =>
      hf_inj (congrArg Subtype.val (eC.symm.injective hab)))
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := fun j => if hj : j.1 < 3 then ⟨(τ.symm ⟨j.1, hj⟩).1, by omega⟩ else 3
      invFun := fun j => if hj : j.1 < 3 then ⟨(τ ⟨j.1, hj⟩).1, by omega⟩ else 3
      left_inv := fun j => by
        by_cases hj : j.1 < 3
        · simp only [hj, ↓reduceDIte, (τ.symm ⟨j.1, hj⟩).2, Equiv.apply_symm_apply, Fin.eta]
        · have hj3 : j = 3 := Fin.ext (by have := j.2; omega)
          subst hj3; simp
      right_inv := fun j => by
        by_cases hj : j.1 < 3
        · simp only [hj, ↓reduceDIte, (τ ⟨j.1, hj⟩).2, Equiv.symm_apply_apply, Fin.eta]
        · have hj3 : j = 3 := Fin.ext (by have := j.2; omega)
          subst hj3; simp }
  have hsub : ∀ ξ : Fin 4 → K,
      (Matrix.of fun i (j : Fin 4) =>
        if hj : j.1 < 3 then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else ξ i) =
      (Matrix.of fun i (j : Fin 4) =>
        match j with | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ i).submatrix id σ := by
    intro ξ; ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    by_cases hj : j.1 < 3
    · simp only [hj, ↓reduceDIte, σ]
      have hord : C.orderEmbOfFin hC ⟨j.1, hj⟩ = f (τ.symm ⟨j.1, hj⟩) := by
        have h1 : τ (τ.symm ⟨j.1, hj⟩) = ⟨j.1, hj⟩ := τ.apply_symm_apply _
        have h2 : eC (τ (τ.symm ⟨j.1, hj⟩)) = ⟨f (τ.symm ⟨j.1, hj⟩), hf_mem _⟩ := by
          change eC (eC.symm _) = _; simp
        rw [h1] at h2
        exact congrArg Subtype.val h2
      simp only [Equiv.coe_fn_mk, hj, ↓reduceDIte]
      rw [hord]
      have hmatch : ∀ t : Fin 3, v (f t) i =
          match (⟨t.1, by omega⟩ : Fin 4) with
          | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ i := by
        intro t; fin_cases t <;> rfl
      exact hmatch (τ.symm ⟨j.1, hj⟩)
    · have hj3 : j = 3 := Fin.ext (by have := j.2; omega)
      subst hj3; simp [σ]
  change (Matrix.of fun i (j : Fin 4) =>
      if hj : j.1 < 3 then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else ξ₁ i).det *
    (Matrix.of fun i (j : Fin 4) =>
      if hj : j.1 < 3 then v (C.orderEmbOfFin hC ⟨j.1, hj⟩) i else ξ₂ i).det = _
  rw [hsub ξ₁, hsub ξ₂, Matrix.det_permute', Matrix.det_permute']
  have hsq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  linear_combination (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ₁ i).det *
    (Matrix.of fun i (j : Fin 4) =>
      match j with | 0 => v x₀ i | 1 => v x₁ i | 2 => v x₂ i | 3 => ξ₂ i).det * hsq

/-- Auxiliary: `IsArcOn X₀ v` lifts to `K = AlgebraicClosure F` along `algebraMap F K`. -/
lemma isArcOn_map {F K X : Type*} [Field F] [Field K] [LinearOrder X] [Algebra F K]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) :
    IsArcOn X₀ (fun y i => algebraMap F K (v y i)) := by
  intro S hScard hSsub
  have hunit := hv S hScard hSsub
  have hmat : arcCols (fun y i => algebraMap F K (v y i)) S hScard =
      (arcCols v S hScard).map (algebraMap F K) := by
    ext i j; rfl
  rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  exact (map_ne_zero (algebraMap F K)).mpr (isUnit_iff_ne_zero.mp hunit)


/-- Modular helper: `![(e 0, e 1), (e 2, e 3), (q a, q b)]` is a presented 3-matching. -/
lemma isPresentedMatching_eq_pair {X : Type*} (e : Fin 4 → X) (q : Fin 5 → X)
    (he_inj : Function.Injective e) (hq_inj : Function.Injective q)
    (heq_disj : ∀ (m : Fin 4) (k : Fin 5), e m ≠ q k) {a b : Fin 5} (hab : a ≠ b) :
    IsPresentedMatching ![(e 0, e 1), (e 2, e 3), (q a, q b)] := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  fin_cases i₁ <;> fin_cases b₁ <;> fin_cases i₂ <;> fin_cases b₂ <;>
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h
  all_goals first
    | rfl
    | exact absurd (he_inj h) (by decide)
    | exact absurd h (heq_disj _ _)
    | exact absurd h.symm (heq_disj _ _)
    | exact absurd (hq_inj h) hab
    | exact absurd (hq_inj h).symm hab

/-- Modular helper: matching support of `![(e 0, e 1), (e 2, e 3), (q a, q b)]` lies in `X₀ \ {q i, q j}`. -/
lemma matchingSupport_eq_pair_subset {X : Type*} [DecidableEq X] {X₀ : Finset X}
    (e : Fin 4 → X) (q : Fin 5 → X)
    (he_mem : ∀ m : Fin 4, e m ∈ X₀) (hq_mem : ∀ k : Fin 5, q k ∈ X₀)
    (hq_inj : Function.Injective q) (heq_disj : ∀ (m : Fin 4) (k : Fin 5), e m ≠ q k)
    {i j a b : Fin 5} (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j) :
    matchingSupport ![(e 0, e 1), (e 2, e 3), (q a, q b)] ⊆ X₀ \ {q i, q j} := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨idx, b₀⟩, _, rfl⟩
  rw [Finset.mem_sdiff]
  fin_cases idx <;> cases b₀ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  · exact ⟨he_mem 0, heq_disj 0 i, heq_disj 0 j⟩
  · exact ⟨he_mem 1, heq_disj 1 i, heq_disj 1 j⟩
  · exact ⟨he_mem 2, heq_disj 2 i, heq_disj 2 j⟩
  · exact ⟨he_mem 3, heq_disj 3 i, heq_disj 3 j⟩
  · exact ⟨hq_mem a, fun h => hai (hq_inj h), fun h => haj (hq_inj h)⟩
  · exact ⟨hq_mem b, fun h => hbi (hq_inj h), fun h => hbj (hq_inj h)⟩

/-- Modular helper: 8-term alternating sum over `Fin 3 → Bool` evaluates to `κ * (d a * Ψ_a - d b * Ψ_b)`. -/
lemma sum_bool3_matching_eq_psiForm {K : Type*} [Field K]
    (p : Fin 5 → Fin 4 → K) (d : Fin 5 → K) (κ : K) (i j a b : Fin 5)
    (g : (Fin 3 → Bool) → K)
    (heval : ∀ (ε : Fin 3 → Bool) (r s₀ r' s' : Fin 4) (t : Fin 5),
      r = (if ε 0 then 1 else 0) →
      s₀ = (if ε 1 then 3 else 2) →
      t = (if ε 2 then b else a) →
      ((r = 0 ∧ s₀ = 2 ∧ r' = 1 ∧ s' = 3) ∨
       (r = 0 ∧ s₀ = 3 ∧ r' = 1 ∧ s' = 2) ∨
       (r = 1 ∧ s₀ = 2 ∧ r' = 0 ∧ s' = 3) ∨
       (r = 1 ∧ s₀ = 3 ∧ r' = 0 ∧ s' = 2)) →
      g ε = κ * (d t * ((p t r' * p i s' - p t s' * p i r') * (p t r' * p j s' - p t s' * p j r')))) :
    (∑ ε : Fin 3 → Bool, (matchingSign ε : K) * g ε) =
      κ * (d a * psiForm (p a) (p i) (p j) - d b * psiForm (p b) (p i) (p j)) := by
  let e000 : Fin 3 → Bool := ![false, false, false]
  let e001 : Fin 3 → Bool := ![false, false, true]
  let e010 : Fin 3 → Bool := ![false, true, false]
  let e011 : Fin 3 → Bool := ![false, true, true]
  let e100 : Fin 3 → Bool := ![true, false, false]
  let e101 : Fin 3 → Bool := ![true, false, true]
  let e110 : Fin 3 → Bool := ![true, true, false]
  let e111 : Fin 3 → Bool := ![true, true, true]
  have huniv : (Finset.univ : Finset (Fin 3 → Bool)) =
      {e000, e001, e010, e011, e100, e101, e110, e111} := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hε : ε = ![ε 0, ε 1, ε 2] := by ext k; fin_cases k <;> rfl
    rw [hε]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp [e000, e001, e010, e011, e100, e101, e110, e111]
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs000 : matchingSign e000 = 1 := by decide
  have hs001 : matchingSign e001 = -1 := by decide
  have hs010 : matchingSign e010 = -1 := by decide
  have hs011 : matchingSign e011 = 1 := by decide
  have hs100 : matchingSign e100 = -1 := by decide
  have hs101 : matchingSign e101 = 1 := by decide
  have hs110 : matchingSign e110 = 1 := by decide
  have hs111 : matchingSign e111 = -1 := by decide
  rw [hs000, hs001, hs010, hs011, hs100, hs101, hs110, hs111,
    heval e000 0 2 1 3 a rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
    heval e001 0 2 1 3 b rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
    heval e010 0 3 1 2 a rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)),
    heval e011 0 3 1 2 b rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)),
    heval e100 1 2 0 3 a rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))),
    heval e101 1 2 0 3 b rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))),
    heval e110 1 3 0 2 a rfl rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))),
    heval e111 1 3 0 2 b rfl rfl rfl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))]
  push_cast; unfold psiForm; ring

/-- Modular helper: a normalized `Norm5 K` configuration on `X₀ = {e 0..3} ∪ {q 0..4}`
    forces `Module.finrank K (ver2Span X₀ vK) ≤ 7` via the three linearly independent
    quadrics `N.qTriple 0 1 2`, `N.qTriple 0 1 3`, `N.qTriple 0 2 3`. -/
lemma norm5_ver2Span_finrank_le_seven {K X : Type*} [Field K] [CharP K 3] [DecidableEq X]
    {X₀ : Finset X} (vK : X → (Fin 4 → K))
    (e : Fin 4 → X) (q : Fin 5 → X)
    (he_inj : Function.Injective e) (hq_inj : Function.Injective q)
    (heq_disj : ∀ (m : Fin 4) (k : Fin 5), e m ≠ q k)
    (hX₀_split : X₀ = Finset.univ.image e ∪ Finset.univ.image q)
    (M₀ : Matrix (Fin 4) (Fin 4) K) (hM₀_unit : IsUnit M₀.det)
    (μ : Fin 4 → K) (hμ_nz : ∀ m : Fin 4, μ m ≠ 0)
    (s : Fin 5 → K) (hs_nz : ∀ k : Fin 5, s k ≠ 0)
    (N : Norm5 K)
    (hu_e : ∀ m : Fin 4, M₀⁻¹.mulVec (vK (e m)) = Pi.single m (1 : K))
    (hp_def : ∀ (k : Fin 5) (m : Fin 4), N.p k m = (μ m)⁻¹ * (s k)⁻¹ * M₀⁻¹.mulVec (vK (q k)) m) :
    Module.finrank K (ver2Span X₀ vK) ≤ 7 := by
  let A : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal (fun m => (μ m)⁻¹) * M₀⁻¹
  have hA_unit : IsUnit A.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    have hdiag : IsUnit (∏ m : Fin 4, (μ m)⁻¹) :=
      isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun m _ => inv_ne_zero (hμ_nz m))
    have hinv : IsUnit M₀⁻¹.det := by
      have h := congrArg Matrix.det (Matrix.nonsing_inv_mul M₀ hM₀_unit)
      rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)
    exact hdiag.mul hinv
  let lam : X → K := fun y =>
    if hy : ∃ m : Fin 4, e m = y then μ hy.choose
    else if hq : ∃ k : Fin 5, q k = y then (s hq.choose)⁻¹
    else 1
  have hlamnz : ∀ y ∈ X₀, lam y ≠ 0 := fun y _ => by
    dsimp only [lam]; split_ifs
    · exact hμ_nz _
    · exact inv_ne_zero (hs_nz _)
    · exact one_ne_zero
  let w : X → (Fin 4 → K) := fun y => lam y • A.mulVec (vK y)
  have hw_e : ∀ m : Fin 4, w (e m) = Pi.single m (1 : K) := fun m => by
    have hex : ∃ r : Fin 4, e r = e m := ⟨m, rfl⟩
    have hch : hex.choose = m := he_inj hex.choose_spec
    have hlamm : lam (e m) = μ m := by simp only [lam, hex, ↓reduceDIte, hch]
    ext i
    simp only [w, hlamm, A, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, hu_e m]
    by_cases him : i = m
    · subst him; simp [mul_inv_cancel₀ (hμ_nz i)]
    · simp [him]
  have hw_q : ∀ k : Fin 5, w (q k) = N.p k := fun k => by
    have hne : ¬∃ m : Fin 4, e m = q k := fun ⟨m, hm⟩ => heq_disj m k hm
    have hex : ∃ r : Fin 5, q r = q k := ⟨k, rfl⟩
    have hch : hex.choose = k := hq_inj hex.choose_spec
    have hlamk : lam (q k) = (s k)⁻¹ := by simp only [lam, hne, hex, ↓reduceDIte, hch]
    ext i
    simp only [w, hlamk, A, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, hp_def k i]
    ring
  have hvan : ∀ t : Fin 3, ∀ y ∈ X₀,
      ∑ r : SymPair4, (![N.qTriple 0 1 2, N.qTriple 0 1 3, N.qTriple 0 2 3] t) r * ver2Vec (w y) r = 0 := by
    intro t y hy
    rw [hX₀_split] at hy
    rcases Finset.mem_union.mp hy with hyE | hyQ
    · rcases Finset.mem_image.mp hyE with ⟨m, _, rfl⟩
      rw [hw_e m]
      fin_cases t
      · exact N.qTriple_eval_std (by decide) (by decide) m
      · exact N.qTriple_eval_std (by decide) (by decide) m
      · exact N.qTriple_eval_std (by decide) (by decide) m
    · rcases Finset.mem_image.mp hyQ with ⟨k, _, rfl⟩
      rw [hw_q k]
      fin_cases t
      · exact N.qTriple_eval_p (Or.inl ⟨rfl, rfl, rfl⟩) k
      · exact N.qTriple_eval_p (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) k
      · exact N.qTriple_eval_p (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) k
  have hle7 : Module.finrank K (ver2Span X₀ w) ≤ 7 :=
    finrank_ver2Span_le_of_three_quadrics
      ![N.qTriple 0 1 2, N.qTriple 0 1 3, N.qTriple 0 2 3] N.qTriples_linearIndependent hvan
  have heq_span : Module.finrank K (ver2Span X₀ w) = Module.finrank K (ver2Span X₀ vK) := by
    change Module.finrank K (ver2Span X₀ (fun y => lam y • A.mulVec (vK y))) = _
    rw [ver2Span_smul_eq X₀ (fun y => A.mulVec (vK y)) lam hlamnz,
      finrank_ver2Span_mulVec_eq X₀ vK A hA_unit]
  omega

/-- **Theorem 59.1 (Route 2b `supp = 9` Exclusion for Canonical Determinant Functionals)**:
    Over any field `F` with `CharP F 3`, on any `9`-arc `X₀ ⊂ ℙ^3(F)` with
    `Module.finrank F (ver2Span X₀ v) = 8`, canonical determinant functionals
    `α C ξ = s_C * detFunctional v C hC ξ` (`s_C^2 = 1`), and a nowhere-zero Veronese-2
    dependence `∑ y ∈ X₀, c y * (v y i * v y j) = 0`, there exists a pair `U ⊆ X₀` (`|U| = 2`)
    and a presented `3`-matching `P` in `X₀ \ U` where `matchingDiff P f_U ≠ 0`. -/
theorem char3_dim3_9arc_rk8_supp9_R2b_detFunctional {F X : Type*} [Field F] [LinearOrder X]
    [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (hrk8 : Module.finrank F (ver2Span X₀ v) = 8)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_det : ∀ C, C ⊆ X₀ → ∀ hC : C.card = 3, ∃ s : F, s ^ 2 = 1 ∧
      ∀ ξ, α C ξ = s * detFunctional v C hC ξ)
    (c : X → F) (hc_nz : ∀ y ∈ X₀, c y ≠ 0)
    (hdep : ∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0) :
    ∃ U, U ⊆ X₀ ∧ U.card = 2 ∧
      ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ X₀ \ U ∧
        matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0 := by
  by_contra hcontra
  push Not at hcontra
  -- Step 1: Base change to K = AlgebraicClosure F (CharP K 3, IsAlgClosed K)
  let K := AlgebraicClosure F
  let ι : F →+* K := algebraMap F K
  have : CharP K 3 := charP_of_injective_algebraMap ι.injective 3
  let vK : X → (Fin 4 → K) := fun y i => ι (v y i)
  let cK : X → K := fun y => ι (c y)
  have hvK : IsArcOn X₀ vK := isArcOn_map hv
  have hcK_nz : ∀ y ∈ X₀, cK y ≠ 0 := fun y hy => (map_ne_zero ι).mpr (hc_nz y hy)
  have hdepK : ∀ i j : Fin 4, ∑ y ∈ X₀, cK y * (vK y i * vK y j) = 0 := fun i j => by
    have h := congrArg ι (hdep i j)
    simpa [map_sum, map_mul, cK, vK, ι] using h
  -- Step 2: Partition X₀ into 4 basis points e : Fin 4 → X and 5 remaining points q : Fin 5 → X
  let φ : Fin 9 ↪o X := X₀.orderEmbOfFin hX₀card
  let e : Fin 4 → X := fun m => φ ⟨m.1, by omega⟩
  let q : Fin 5 → X := fun k => φ ⟨k.1 + 4, by omega⟩
  have he_mem : ∀ m : Fin 4, e m ∈ X₀ := fun m => X₀.orderEmbOfFin_mem hX₀card _
  have hq_mem : ∀ k : Fin 5, q k ∈ X₀ := fun k => X₀.orderEmbOfFin_mem hX₀card _
  have he_inj : Function.Injective e := fun a b h => Fin.ext (by
    have := congrArg Fin.val (φ.injective h); simpa using this)
  have hq_inj : Function.Injective q := fun a b h => Fin.ext (by
    have := congrArg Fin.val (φ.injective h); dsimp at this; omega)
  have heq_disj : ∀ (m : Fin 4) (k : Fin 5), e m ≠ q k := fun m k h => by
    have := congrArg Fin.val (φ.injective h); dsimp at this; omega
  have hX₀_split : X₀ = Finset.univ.image e ∪ Finset.univ.image q := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin X₀ hX₀card]; exact hx)
      by_cases h4 : j.1 < 4
      · left; exact ⟨⟨j.1, h4⟩, hj⟩
      · right; exact ⟨⟨j.1 - 4, by omega⟩, by convert hj using 2; ext; dsimp; omega⟩
    · rintro (⟨m, rfl⟩ | ⟨k, rfl⟩)
      · exact he_mem m
      · exact hq_mem k
  have hsum_split : ∀ f : X → K, ∑ y ∈ X₀, f y = (∑ m : Fin 4, f (e m)) + (∑ k : Fin 5, f (q k)) := by
    intro f
    rw [hX₀_split, Finset.sum_union]
    · rw [Finset.sum_image (fun a _ b _ h => he_inj h),
        Finset.sum_image (fun a _ b _ h => hq_inj h)]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨m, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨k, _, hmk⟩
      exact heq_disj m k hmk.symm
  -- Step 3: Change-of-basis matrix M₀ sending e_m ↦ standard basis vector
  let M₀ : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => vK (e j) i
  have hM₀_unit : IsUnit M₀.det := by
    let E : Finset X := Finset.univ.image e
    have hEcard : E.card = 4 := by rw [Finset.card_image_of_injective _ he_inj, Finset.card_fin]
    have hEsub : E ⊆ X₀ := Finset.image_subset_iff.mpr fun m _ => he_mem m
    have hord : ∀ j : Fin 4, E.orderEmbOfFin hEcard j = e j := by
      have he_strict : StrictMono e := fun a b hab => φ.strictMono (by simpa using hab)
      have hmemE : ∀ j : Fin 4, e j ∈ E := fun j => Finset.mem_image_of_mem e (Finset.mem_univ j)
      have heq_emb : e = E.orderEmbOfFin hEcard :=
        Finset.orderEmbOfFin_unique hEcard hmemE he_strict
      intro j; exact (congrFun heq_emb j).symm
    have hM₀_eq : M₀ = arcCols vK E hEcard := by
      ext i j; simp [M₀, arcCols, hord j]
    rw [hM₀_eq]; exact hvK E hEcard hEsub
  have hM₀_det_nz : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp hM₀_unit
  let u : X → (Fin 4 → K) := fun y => M₀⁻¹.mulVec (vK y)
  have hu_e : ∀ m : Fin 4, u (e m) = Pi.single m (1 : K) := by
    intro m
    have hcol : vK (e m) = M₀.mulVec (Pi.single m 1) := by
      ext i; simp [M₀, Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [u, hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ hM₀_unit, Matrix.one_mulVec]
  have hu_dep : ∀ i j : Fin 4, ∑ y ∈ X₀, cK y * (u y i * u y j) = 0 := by
    intro i j
    have hexp : ∀ y : X, cK y * (u y i * u y j) =
        ∑ r : Fin 4, ∑ s : Fin 4, M₀⁻¹ i r * M₀⁻¹ j s * (cK y * (vK y r * vK y s)) := by
      intro y
      simp only [u, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Finset.mul_sum, hdepK r s, mul_zero]
  have hu_q_nz : ∀ (k : Fin 5) (m : Fin 4), u (q k) m ≠ 0 := by
    intro k m h0
    let S : Finset X := (Finset.univ.image e).erase (e m) |> insert (q k)
    have hqnot : q k ∉ (Finset.univ.image e).erase (e m) := by
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨_, ⟨r, hr⟩⟩; exact heq_disj r k hr
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem hqnot, Finset.card_erase_of_mem (Finset.mem_image_of_mem e (Finset.mem_univ m)),
        Finset.card_image_of_injective _ he_inj, Finset.card_fin]
    have hSsub : S ⊆ X₀ := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hq_mem k
      · rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy') with ⟨r, _, rfl⟩; exact he_mem r
    have hSunit := isUnit_iff_ne_zero.mp (hvK S hScard hSsub)
    let f : Fin 4 → X := fun j => if j = m then q k else e j
    have hf_inj : Function.Injective f := fun a b hab => by
      dsimp only [f] at hab
      by_cases ha : a = m <;> by_cases hb : b = m
      · exact ha.trans hb.symm
      · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab.symm (heq_disj b k)
      · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (heq_disj a k)
      · simp only [ha, hb, ↓reduceIte] at hab; exact he_inj hab
    have hf_mem : ∀ j : Fin 4, f j ∈ S := fun j => by
      dsimp only [f]; by_cases hj : j = m
      · simp [hj, S]
      · simp only [hj, ↓reduceIte, S, Finset.mem_insert, Finset.mem_erase]
        right; exact ⟨fun h => hj (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
    let eS : Fin 4 ≃ {y // y ∈ S} := (S.orderIsoOfFin hScard).toEquiv
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (fun j => eS.symm ⟨f j, hf_mem j⟩)
      (Finite.injective_iff_bijective.mp fun a b hab =>
        hf_inj (congrArg Subtype.val (eS.symm.injective hab)))
    let Mf : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j => vK (f j) i
    have hMf_eq : Mf = (arcCols vK S hScard).submatrix id σ := by
      ext i j; simp only [Mf, Matrix.of_apply, Matrix.submatrix_apply, id_eq, arcCols]
      have : S.orderEmbOfFin hScard (σ j) = f j := by
        change (eS (eS.symm ⟨f j, hf_mem j⟩) : X) = f j; simp
      rw [this]
    have hMf_det_nz : Mf.det ≠ 0 := by
      rw [hMf_eq, Matrix.det_permute']
      exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]) hSunit
    have hprod_det : (M₀⁻¹ * Mf).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero m
      intro j
      have hmul : (M₀⁻¹ * Mf) m j = u (f j) m := by
        simp only [u, Mf, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [hmul]
      dsimp only [f]
      by_cases hj : j = m
      · simp [hj, h0]
      · simp [hj, hu_e, Ne.symm hj]
    rw [Matrix.det_mul] at hprod_det
    have hinv_nz : M₀⁻¹.det ≠ 0 := by
      intro h; have := congrArg Matrix.det (Matrix.nonsing_inv_mul M₀ hM₀_unit)
      rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at this; exact zero_ne_one this
    exact (mul_ne_zero hinv_nz hMf_det_nz) hprod_det
  -- Step 4: Choose μ_m with μ_m^2 = -cK (e m) in algebraically closed K
  have hμ_ex : ∀ m : Fin 4, ∃ μ : K, μ ^ 2 = -cK (e m) := fun m =>
    IsAlgClosed.exists_pow_nat_eq (-cK (e m)) (by norm_num : 0 < 2)
  choose μ hμ_sq using hμ_ex
  have hμ_nz : ∀ m : Fin 4, μ m ≠ 0 := fun m h0 => by
    have := hμ_sq m; rw [h0, zero_pow (by norm_num)] at this
    exact hcK_nz (e m) (he_mem m) (neg_eq_zero.mp this.symm)
  -- Step 5: Choose nonzero weights s : Fin 5 → K in the 1D kernel of the 4×5 matrix (cK (q k) * (μ m)⁻¹ * u (q k) m)
  let Lmat : Matrix (Fin 4) (Fin 5) K := Matrix.of fun m k => cK (q k) * (μ m)⁻¹ * u (q k) m
  have hker_nontriv : ∃ s : Fin 5 → K, s ≠ 0 ∧ Lmat.mulVec s = 0 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker Lmat.mulVecLin
    have hle : Module.finrank K (LinearMap.range Lmat.mulVecLin) ≤ 4 := by
      have h1 := Submodule.finrank_le (LinearMap.range Lmat.mulVecLin)
      simpa [Module.finrank_pi_fintype] using h1
    have h5 : Module.finrank K (Fin 5 → K) = 5 := by simp
    have hpos : 0 < Module.finrank K (LinearMap.ker Lmat.mulVecLin) := by omega
    obtain ⟨⟨s, hs⟩, hsnz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    exact ⟨s, fun h => hsnz (Subtype.ext h), LinearMap.mem_ker.mp hs⟩
  obtain ⟨s, hs_ne, hs_ker⟩ := hker_nontriv
  have hs_nz : ∀ k : Fin 5, s k ≠ 0 := by
    intro k₀ hk₀
    have h4nz : ∃ k₁ : Fin 5, k₁ ≠ k₀ ∧ s k₁ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hs_ne; ext k
      by_cases hk : k = k₀
      · subst hk; exact hk₀
      · exact hall k hk
    obtain ⟨k₁, hk₁ne, hk₁nz⟩ := h4nz
    let Q4 : Finset X := (Finset.univ.image q).erase (q k₀)
    have hQ4card : Q4.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem q (Finset.mem_univ k₀)),
        Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hQ4sub : Q4 ⊆ X₀ := fun y hy => by
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨k, _, rfl⟩; exact hq_mem k
    have hQ4unit := isUnit_iff_ne_zero.mp (hvK Q4 hQ4card hQ4sub)
    -- The 4 columns of Q4 have a nontrivial linear combination equal to 0!
    let w : Fin 4 → K := fun j =>
      let y := Q4.orderEmbOfFin hQ4card j
      ∑ k : Fin 5, if q k = y then s k * cK (q k) else 0
    have hw_mul : (arcCols vK Q4 hQ4card).mulVec w = 0 := by
      have hu_sum : ∀ m : Fin 4, ∑ k : Fin 5, s k * cK (q k) * u (q k) m = 0 := fun m => by
        have hm := congr_fun hs_ker m
        simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply, Pi.zero_apply] at hm
        have hm' : (μ m)⁻¹ * ∑ k : Fin 5, s k * cK (q k) * u (q k) m = 0 := by
          rw [Finset.mul_sum]; convert hm using 2 with k; ring
        exact (mul_eq_zero.mp hm').resolve_left (inv_ne_zero (hμ_nz m))
      have hv_sum : ∀ i : Fin 4, ∑ k : Fin 5, s k * cK (q k) * vK (q k) i = 0 := fun i => by
        have hback : ∀ k : Fin 5, vK (q k) i = ∑ m : Fin 4, M₀ i m * u (q k) m := fun k => by
          have := congr_fun (by simp only [u, Matrix.mulVec_mulVec,
            Matrix.mul_nonsing_inv M₀ hM₀_unit, Matrix.one_mulVec] : M₀.mulVec (u (q k)) = vK (q k)) i
          simpa [Matrix.mulVec, dotProduct] using this.symm
        simp_rw [hback, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun m _ => ?_
        have h1 : (∑ k : Fin 5, s k * cK (q k) * (M₀ i m * u (q k) m)) =
            M₀ i m * ∑ k : Fin 5, s k * cK (q k) * u (q k) m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hu_sum m, mul_zero]
      ext i
      simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply, w]
      have hreidx : ∑ j : Fin 4, vK (Q4.orderEmbOfFin hQ4card j) i *
          (∑ k : Fin 5, if q k = Q4.orderEmbOfFin hQ4card j then s k * cK (q k) else 0) =
          ∑ k : Fin 5, s k * cK (q k) * vK (q k) i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = k₀
        · rw [hk, hk₀, zero_mul, zero_mul]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : q k₀ ≠ Q4.orderEmbOfFin hQ4card j := fun heq => by
            have hmem := Q4.orderEmbOfFin_mem hQ4card j
            rw [← heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
          simp [hne]
        · have hmem : q k ∈ Q4 := Finset.mem_erase.mpr
            ⟨fun h => hk (hq_inj h), Finset.mem_image_of_mem q (Finset.mem_univ k)⟩
          obtain ⟨j₀, hj₀⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin Q4 hQ4card]; exact hmem)
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]; ring
          · intro j _ hjj₀
            have hne : q k ≠ Q4.orderEmbOfFin hQ4card j := fun h =>
              hjj₀ ((Q4.orderEmbOfFin hQ4card).injective (h.symm.trans hj₀.symm))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hreidx, hv_sum i]
    have hw_nz : w ≠ 0 := by
      have hmem : q k₁ ∈ Q4 := Finset.mem_erase.mpr
        ⟨fun h => hk₁ne (hq_inj h), Finset.mem_image_of_mem q (Finset.mem_univ k₁)⟩
      obtain ⟨j₁, hj₁⟩ := Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin Q4 hQ4card]; exact hmem)
      intro hw0
      have hj := congr_fun hw0 j₁
      simp only [w, hj₁, Pi.zero_apply] at hj
      rw [Finset.sum_eq_single k₁] at hj
      · simp only [↓reduceIte] at hj
        exact mul_ne_zero hk₁nz (hcK_nz (q k₁) (hq_mem k₁)) hj
      · intro k _ hkk₁; simp [hq_inj.ne hkk₁]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    have hmul0 := congrArg (fun z => (arcCols vK Q4 hQ4card)⁻¹.mulVec z) hw_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hvK Q4 hQ4card hQ4sub),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul0
    exact hw_nz hmul0
  -- Step 6: Define normalized p k m and d k and verify all Norm5 K axioms!
  let p : Fin 5 → Fin 4 → K := fun k m => (μ m)⁻¹ * (s k)⁻¹ * u (q k) m
  let d : Fin 5 → K := fun k => cK (q k) * (s k) ^ 2
  have hd_nz : ∀ k : Fin 5, d k ≠ 0 := fun k =>
    mul_ne_zero (hcK_nz (q k) (hq_mem k)) (pow_ne_zero 2 (hs_nz k))
  have hp_nz : ∀ (k : Fin 5) (m : Fin 4), p k m ≠ 0 := fun k m =>
    mul_ne_zero (mul_ne_zero (inv_ne_zero (hμ_nz m)) (inv_ne_zero (hs_nz k))) (hu_q_nz k m)
  have hsum_p : ∀ m : Fin 4, ∑ k : Fin 5, d k * p k m = 0 := fun m => by
    have hm := congr_fun hs_ker m
    simp only [Matrix.mulVec, dotProduct, Lmat, Matrix.of_apply, Pi.zero_apply] at hm
    convert hm using 2 with k
    dsimp only [d, p]
    have hsk := hs_nz k
    field_simp [hsk]
  have hsum_pp : ∀ m n : Fin 4, ∑ k : Fin 5, d k * p k m * p k n = if m = n then 1 else 0 := by
    intro m n
    have hdmn := hu_dep m n
    rw [hsum_split] at hdmn
    have he_term : ∑ r : Fin 4, cK (e r) * (u (e r) m * u (e r) n) =
        if m = n then -(μ m) ^ 2 else 0 := by
      by_cases hmn : m = n
      · subst hmn
        rw [Finset.sum_eq_single m]
        · simp [hu_e, hμ_sq]
        · intro r _ hrm; simp [hu_e, hrm]
        · intro h; exact absurd (Finset.mem_univ m) h
      · simp only [hmn, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp only [hu_e, Pi.single_apply]
        by_cases hrm : m = r <;> by_cases hrn : n = r <;> simp [hrm, hrn]
        exact absurd (hrm.trans hrn.symm) hmn
    rw [he_term] at hdmn
    have hq_sum : ∑ k : Fin 5, cK (q k) * (u (q k) m * u (q k) n) =
        if m = n then (μ m) ^ 2 else 0 := by
      split_ifs at hdmn ⊢ <;> linear_combination hdmn
    have hfactor : ∑ k : Fin 5, d k * p k m * p k n =
        (μ m)⁻¹ * (μ n)⁻¹ * ∑ k : Fin 5, cK (q k) * (u (q k) m * u (q k) n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [d, p]
      have hsk := hs_nz k
      field_simp [hsk]
    rw [hfactor, hq_sum]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte]; have hμm := hμ_nz m; field_simp [hμm]
    · simp [hmn]
  have hγ : ∑ k : Fin 5, d k ≠ 0 := by
    intro hγ0
    let B : Matrix (Fin 5) (Fin 5) K := Matrix.of fun k a =>
      if h : a = 0 then 1 else p k (fin5To4 a)
    have hBt_d : Bᵀ.mulVec d = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply, Pi.zero_apply]
      refine Fin.cases ?_ (fun m => ?_) a
      · simp only [↓reduceDIte, one_mul]; exact hγ0
      · simp only [Fin.succ_ne_zero, ↓reduceDIte, fin5To4_succ]
        convert hsum_p m using 2 with k; ring
    have hB_det : B.det = 0 := by
      by_contra hdet
      have hunit : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
      have hmul := congrArg (fun z => Bᵀ⁻¹.mulVec z) hBt_d
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hd_nz 0 (congr_fun hmul 0)
    obtain ⟨w, hwnz, hBw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB_det
    -- Clean direct matrix identity: Bᵀ * diagonal d * B = diagonal (0, 1, 1, 1, 1)
    have hBtDB : Bᵀ * Matrix.diagonal d * B = Matrix.diagonal (fun a : Fin 5 => if a = 0 then 0 else 1) := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, B, Matrix.of_apply]
      refine Fin.cases ?_ (fun fa => ?_) a <;> refine Fin.cases ?_ (fun fb => ?_) b
      · simp only [↓reduceDIte, ↓reduceIte, one_mul, mul_one]; exact hγ0
      · simp only [↓reduceDIte, Fin.succ_ne_zero, fin5To4_succ, one_mul, (Fin.succ_ne_zero fb).symm, ↓reduceIte]
        exact hsum_p fb
      · simp only [Fin.succ_ne_zero, ↓reduceDIte, fin5To4_succ, mul_one, ↓reduceIte]
        convert hsum_p fa using 2 with k; ring
      · simp only [Fin.succ_ne_zero, ↓reduceDIte, fin5To4_succ, Fin.succ_inj, ↓reduceIte]
        convert hsum_pp fa fb using 2 with k; ring
    have h0 := congrArg (fun z => (Bᵀ * Matrix.diagonal d).mulVec z) hBw
    rw [Matrix.mulVec_mulVec, hBtDB, Matrix.mulVec_zero] at h0
    have hw_succ : ∀ m : Fin 4, w m.succ = 0 := fun m => by
      have hm := congr_fun h0 m.succ
      simpa [Matrix.mulVec_diagonal, Fin.succ_ne_zero] using hm
    have hw_zero : w 0 = 0 := by
      have h00 := congr_fun hBw 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h00
      simp only [B, Matrix.of_apply, ↓reduceDIte, one_mul, hw_succ, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.zero_apply] at h00
      exact h00
    apply hwnz; ext a; refine Fin.cases hw_zero hw_succ a
  -- Step 7: Derive Norm5.hΨ from hcontra on U = {q i, q j} and P = [(e 0, e 1), (e 2, e 3), (q a, q b)]
  have hΨ : ∀ {i j a b : Fin 5},
      i ≠ j → a ≠ b → a ≠ i → a ≠ j → b ≠ i → b ≠ j →
      d a * psiForm (p a) (p i) (p j) = d b * psiForm (p b) (p i) (p j) := by
    intro i j a b hij hab hai haj hbi hbj
    let U : Finset X := {q i, q j}
    have hUsub : U ⊆ X₀ := by
      intro y hy; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl; exacts [hq_mem i, hq_mem j]
    have hUcard : U.card = 2 := Finset.card_pair (fun h => hij (hq_inj h))
    let P : Fin 3 → X × X := ![(e 0, e 1), (e 2, e 3), (q a, q b)]
    have hP : IsPresentedMatching P :=
      isPresentedMatching_eq_pair e q he_inj hq_inj heq_disj hab
    have hPsupp : matchingSupport P ⊆ X₀ \ U :=
      matchingSupport_eq_pair_subset e q he_mem hq_mem hq_inj heq_disj hai haj hbi hbj
    have hdiff0 : matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) = 0 :=
      hcontra U hUsub hUcard P hP hPsupp
    have hdiffK : ∑ ε : Fin 3 → Bool, (matchingSign ε : K) *
        ((∏ y ∈ transversal P ε, cK y) * ∏ w ∈ U, ι (α (transversal P ε) (v w))) = 0 := by
      have h := congrArg ι hdiff0
      rw [matchingDiff, map_sum, map_zero] at h
      convert h using 2 with ε
      rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_prod, map_prod]
    let κ : K := M₀.det ^ 2 * (μ 0) ^ 2 * (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 3) ^ 2 * s i * s j
    have hκ_nz : κ ≠ 0 := by
      dsimp only [κ]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 2 hM₀_det_nz) (pow_ne_zero 2 (hμ_nz 0)))
        (pow_ne_zero 2 (hμ_nz 1))) (pow_ne_zero 2 (hμ_nz 2)))
        (pow_ne_zero 2 (hμ_nz 3))) (hs_nz i)) (hs_nz j)
    -- Evaluate each of the 8 terms of hdiffK!
    have heval : ∀ (ε : Fin 3 → Bool) (r s₀ r' s' : Fin 4) (t : Fin 5),
        r = (if ε 0 then 1 else 0) →
        s₀ = (if ε 1 then 3 else 2) →
        t = (if ε 2 then b else a) →
        ((r = 0 ∧ s₀ = 2 ∧ r' = 1 ∧ s' = 3) ∨
         (r = 0 ∧ s₀ = 3 ∧ r' = 1 ∧ s' = 2) ∨
         (r = 1 ∧ s₀ = 2 ∧ r' = 0 ∧ s' = 3) ∨
         (r = 1 ∧ s₀ = 3 ∧ r' = 0 ∧ s' = 2)) →
        (∏ y ∈ transversal P ε, cK y) * ∏ w ∈ U, ι (α (transversal P ε) (v w)) =
        κ * (d t * ((p t r' * p i s' - p t s' * p i r') * (p t r' * p j s' - p t s' * p j r'))) := by
      intro ε r s₀ r' s' t hr hs₀ ht hcase
      let C := transversal P ε
      have hCcard : C.card = 3 := transversal_card hP ε
      have hCsub : C ⊆ X₀ := (transversal_subset_support P ε).trans (hPsupp.trans Finset.sdiff_subset)
      have hCeq : C = {e r, e s₀, q t} := by
        ext y
        simp only [C, transversal, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨idx, rfl⟩
          fin_cases idx
          · left; rw [hr]; cases h0 : ε 0 <;> simp [P, h0]
          · right; left; rw [hs₀]; cases h1 : ε 1 <;> simp [P, h1]
          · right; right; rw [ht]; cases h2 : ε 2 <;> simp [P, h2]
        · rintro (rfl | rfl | rfl)
          · refine ⟨0, ?_⟩; rw [hr]; cases ε 0 <;> simp [P]
          · refine ⟨1, ?_⟩; rw [hs₀]; cases ε 1 <;> simp [P]
          · refine ⟨2, ?_⟩; rw [ht]; cases ε 2 <;> simp [P]
      have hrs_ne : r ≠ s₀ := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;> decide
      have h01 : e r ≠ e s₀ := fun h => hrs_ne (he_inj h)
      have h02 : e r ≠ q t := heq_disj r t
      have h12 : e s₀ ≠ q t := heq_disj s₀ t
      have hprod_c : ∏ y ∈ C, cK y = (μ r) ^ 2 * (μ s₀) ^ 2 * d t / (s t) ^ 2 := by
        rw [hCeq, Finset.prod_insert (by simp [h01, h02]),
          Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
        have hr_eq : cK (e r) = -(μ r) ^ 2 := by linear_combination hμ_sq r
        have hs_eq : cK (e s₀) = -(μ s₀) ^ 2 := by linear_combination hμ_sq s₀
        rw [hr_eq, hs_eq]
        dsimp only [d]
        have hst := hs_nz t
        field_simp [hst]
      obtain ⟨sC, hsC_sq, hαC⟩ := hα_det C hCsub hCcard
      have hprod_α : ∏ w ∈ U, ι (α C (v w)) =
          detFunctional vK C hCcard (vK (q i)) * detFunctional vK C hCcard (vK (q j)) := by
        rw [Finset.prod_pair (fun h => hij (hq_inj h)), hαC (v (q i)), hαC (v (q j))]
        have hdet_map : ∀ w : X, ι (detFunctional v C hCcard (v w)) =
            detFunctional vK C hCcard (vK w) := fun w => by
          simp only [detFunctional, LinearMap.coe_mk, AddHom.coe_mk]
          rw [RingHom.map_det]
          congr 1; ext a b
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, vK]
          split_ifs <;> rfl
        rw [map_mul, map_mul, hdet_map (q i), hdet_map (q j)]
        have hsC_sqK : ι sC * ι sC = 1 := by
          have := congrArg ι hsC_sq; simpa [sq] using this
        calc (ι sC * detFunctional vK C hCcard (vK (q i))) *
              (ι sC * detFunctional vK C hCcard (vK (q j)))
            = (ι sC * ι sC) * (detFunctional vK C hCcard (vK (q i)) *
                detFunctional vK C hCcard (vK (q j))) := by ring
          _ = _ := by rw [hsC_sqK, one_mul]
      rw [hprod_α, detFunctional_mul_eq_det_cols vK (e r) (e s₀) (q t) h01 h02 h12 C hCeq hCcard]
      have hfact : ∀ w : X,
          (Matrix.of fun i₀ (j₀ : Fin 4) =>
            match j₀ with | 0 => vK (e r) i₀ | 1 => vK (e s₀) i₀ | 2 => vK (q t) i₀ | 3 => vK w i₀) =
          M₀ * (Matrix.of fun i₀ (j₀ : Fin 4) =>
            match j₀ with | 0 => (Pi.single r 1 : Fin 4 → K) i₀ | 1 => (Pi.single s₀ 1 : Fin 4 → K) i₀ | 2 => u (q t) i₀ | 3 => u w i₀) := by
        intro w
        have hback : ∀ y : X, M₀.mulVec (u y) = vK y := fun y => by
          simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₀ hM₀_unit, Matrix.one_mulVec]
        ext i₀ j₀
        simp only [Matrix.of_apply, Matrix.mul_apply]
        fin_cases j₀
        · have := congr_fun (hback (e r)) i₀
          rw [hu_e r] at this; simpa [Matrix.mulVec, dotProduct] using this.symm
        · have := congr_fun (hback (e s₀)) i₀
          rw [hu_e s₀] at this; simpa [Matrix.mulVec, dotProduct] using this.symm
        · have := congr_fun (hback (q t)) i₀
          simpa [Matrix.mulVec, dotProduct] using this.symm
        · have := congr_fun (hback w) i₀
          simpa [Matrix.mulVec, dotProduct] using this.symm
      rw [hfact (q i), hfact (q j), Matrix.det_mul, Matrix.det_mul]
      have hdet_pair := det4_std_pair_mul r s₀ r' s' (u (q t)) (u (q i)) (u (q j)) hcase
      have hup : ∀ (k : Fin 5) (m : Fin 4), u (q k) m = μ m * s k * p k m := fun k m => by
        dsimp only [p]; have hμm := hμ_nz m; have hsk := hs_nz k; field_simp [hμm, hsk]
      have hμ_prod : (μ r) ^ 2 * (μ s₀) ^ 2 * (μ r') ^ 2 * (μ s') ^ 2 =
          (μ 0) ^ 2 * (μ 1) ^ 2 * (μ 2) ^ 2 * (μ 3) ^ 2 := by
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> ring
      rw [hprod_c]
      have hst := hs_nz t
      calc ((μ r) ^ 2 * (μ s₀) ^ 2 * d t / (s t) ^ 2) *
            ((M₀.det * _) * (M₀.det * _))
          = ((μ r) ^ 2 * (μ s₀) ^ 2 * d t / (s t) ^ 2) *
              (M₀.det ^ 2 * ((u (q t) r' * u (q i) s' - u (q t) s' * u (q i) r') *
                (u (q t) r' * u (q j) s' - u (q t) s' * u (q j) r'))) := by
              rw [← hdet_pair]; ring
        _ = ((μ r) ^ 2 * (μ s₀) ^ 2 * (μ r') ^ 2 * (μ s') ^ 2) * M₀.det ^ 2 * s i * s j *
              (d t * ((p t r' * p i s' - p t s' * p i r') * (p t r' * p j s' - p t s' * p j r'))) := by
              rw [hup t r', hup t s', hup i r', hup i s', hup j r', hup j s']
              field_simp [hst]
        _ = κ * (d t * ((p t r' * p i s' - p t s' * p i r') * (p t r' * p j s' - p t s' * p j r'))) := by
              rw [hμ_prod]; dsimp only [κ]; ring
    have hsum8 : (∑ ε : Fin 3 → Bool, (matchingSign ε : K) *
        ((∏ y ∈ transversal P ε, cK y) * ∏ w ∈ U, ι (α (transversal P ε) (v w)))) =
        κ * (d a * psiForm (p a) (p i) (p j) - d b * psiForm (p b) (p i) (p j)) :=
      sum_bool3_matching_eq_psiForm p d κ i j a b _ heval
    rw [hsum8] at hdiffK
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiffK).resolve_left hκ_nz)
  -- Step 8: Build N : Norm5 K and deduce finrank K (ver2Span X₀ vK) ≤ 7, contradicting hrk8 = 8!
  let N : Norm5 K :=
    { d := d, p := p, hd_nz := hd_nz, hp_nz := hp_nz,
      hsum_p := hsum_p, hsum_pp := hsum_pp, hγ := hγ,
      hΨ := fun i j a b hij hai haj hbi hbj => by
        by_cases hab : a = b
        · subst hab; rfl
        · exact hΨ hij hab hai haj hbi hbj }
  have hle7 : Module.finrank K (ver2Span X₀ vK) ≤ 7 :=
    norm5_ver2Span_finrank_le_seven vK e q he_inj hq_inj heq_disj hX₀_split
      M₀ hM₀_unit μ hμ_nz s hs_nz N hu_e (fun _ _ => rfl)
  have hge8 : 8 ≤ Module.finrank K (ver2Span X₀ vK) := by
    rw [← hrk8]; exact finrank_ver2Span_le_baseChange X₀ v
  omega

end NormalizationBridge

/-! ### Section 6: Master Route 2b Closure (Eliminating `hR2b_supp9` from Stage 58) -/

section MasterClosure

variable {F X : Type*} [Field F]

/-- **Theorem 59.2a (Local 9-Arc RNC Closure from `IsParallelS2` Alone)**:
    Plugs Theorem 59.1 directly into `Stage58::char3_dim3_9arc_onRNC_from_parallelS2_and_R2b`,
    eliminating the `hR2b_supp9` hypothesis completely. -/
theorem char3_dim3_9arc_onRNC_from_parallelS2 [LinearOrder X] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_det : ∀ C, C ⊆ X₀ → ∀ hC : C.card = 3, ∃ s : F, s ^ 2 = 1 ∧
      ∀ ξ, α C ξ = s * detFunctional v C hC ξ)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hStep1 : 8 ≤ Module.finrank F (ver2Span X₀ v) →
      StarTensorSystem 2 X₀ α x → IsParallelS2 X₀ v x) :
    OnRNCOn X₀ v :=
  char3_dim3_9arc_onRNC_from_parallelS2_and_R2b hv hX₀card α hα_van hα_ne x
    hC₀sub hC₀card hC₀nz hker hStep1
    (fun hrk8 c hc_nz hdep =>
      char3_dim3_9arc_rk8_supp9_R2b_detFunctional hv hX₀card hrk8 α hα_det c hc_nz hdep)

/-- **Theorem 59.2b (Global Finite-Field `r = 3` MDS Closure from `IsParallelS2` Alone)**:
    Plugs Theorem 59.1 directly into `Stage58::char3_dim3_T2_from_parallelS2_and_R2b`,
    eliminating the `hR2b_supp9` hypothesis completely. -/
theorem char3_dim3_T2_from_parallelS2 [LinearOrder X] [Fintype F] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀ : 9 ≤ X₀.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_det : ∀ C, C ⊆ X₀ → ∀ hC : C.card = 3, ∃ s : F, s ^ 2 = 1 ∧
      ∀ ξ, α C ξ = s * detFunctional v C hC ξ)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 9 → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hStep1 : ∀ S, S ⊆ X₀ → S.card = 9 → 8 ≤ Module.finrank F (ver2Span S v) →
      StarTensorSystem 2 S α x → IsParallelS2 S v x) :
    OnRNCOn X₀ v ∧ X₀.card ≤ Fintype.card F + 1 :=
  char3_dim3_T2_from_parallelS2_and_R2b hv hX₀ α hα_van hα_ne x hC₀sub hC₀card hC₀nz hker hStep1
    (fun _S hSsub hScard hrk8 c hc_nz hdep =>
      char3_dim3_9arc_rk8_supp9_R2b_detFunctional
        (fun T hTc hTs => hv T hTc (hTs.trans hSsub)) hScard hrk8 α
        (fun C hCsub hCcard => hα_det C (hCsub.trans hSsub) hCcard) c hc_nz hdep)

end MasterClosure

end FiniteFieldFermat.Stage59Char3NineArcRoute2bExclusion
