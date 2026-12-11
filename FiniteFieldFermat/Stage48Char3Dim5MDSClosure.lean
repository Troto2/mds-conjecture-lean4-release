/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import FiniteFieldFermat.BallDeBeuleMDS

/-!
# Stage 48: Elementary Closure of the Characteristic-3 Dimension-5 MDS Conjecture (`k = 5, q = 3^h ≥ 27`)

This module breaks past the Ball–De Beule `k ≤ 2p - 2` barrier (`k ≤ 4` for `p = 3`) in odd
characteristic by proving, via 100% pure elementary algebra (zero algebraic geometry, zero
Hasse–Weil bounds, zero computer search), that NO `[q + 2, 5]_q` MDS code (and by duality,
NO `[q + 2, q - 3]_q` MDS code) exists over ANY finite field `K` of characteristic `3` with
`|K| ≥ 10` (in particular, all non-prime cubic and higher extensions `q = 3^h`, `h ≥ 3`,
such as `𝔽₂₇, 𝔽₈₁, 𝔽₂₄₃, ...`).

## Proof Architecture

1. **Section 1 — Elementary Conic Rigidity in `ℙ²` & Conic-Projection Obstruction in `ℙ⁴`**
   (valid over ANY finite field `K` of ANY characteristic):
   - `planar_arc_conic_unique_of_five`: any two nonzero homogeneous quadratic forms on `K³`
     vanishing on `≥ 5` points of a planar arc are scalar multiples of each other.
   - `no_mds_q_plus_2_dim5_of_all_two_point_projections_conic`: if a `[q + 2, 5]_q` MDS code
     (`q ≥ 8`) has the property that every 2-point projection `π_L(ι \ L)` lies on a nonzero
     conic in `ℙ²`, then three coordinate conics `Q_{01}, Q_{02}, Q_{12}` force an injection
     `ι \ {e₀, e₁, e₂, e₃, e₄} ↪ K \ {0, -a₃/a₄, -b₃/b₄, -c₃/c₄}`, contradicting `q - 3 > q - 4`.

2. **Section 2 — Elementary Univariate-Resultant Cubic Pencil Factorization**
   (valid over ANY field `K` of ANY characteristic):
   - `planar_arc_two_cubics_extract_conic`: given two non-proportional cubics
     `aᵢ(x) z² + bᵢ(x) z + cᵢ(x) = 0` (`deg aᵢ ≤ 1, deg bᵢ ≤ 2, cᵢ = κᵢ x (βᵢ x - αᵢ)`)
     vanishing on a planar arc of size `N ≥ 10` through `e₀, e₁, e₂`, their `K[x]`-resultant
     `r(x) = (a₂ c₁ - a₁ c₂)² + (a₂ b₁ - a₁ b₂)(b₁ c₂ - b₂ c₁)` has degree `≤ 7 < 8 ≤ N - 2`,
     forcing `r(x) = 0` and extracting a nonzero conic vanishing on `≥ N - 2` points (including `e₁`).

3. **Section 3 — Characteristic-3 Dim-5 Ball–De Beule Cubic Pencil & Universal Conic Extraction**:
   - Applying `BallDeBeuleMDS.ball_de_beule_alternating_sum` at `k = 5, p = 3, r = 2` produces,
     for every 2-subset `L` and every 4-subset `{x₀, x₁, y₀, y₁} ⊆ ι \ L`, a nonzero cubic curve
     through ALL `q` points of `π_L(ι \ L)`. Varying `y₁` yields two non-proportional cubics,
     and Section 2 + 5-point uniqueness proves ALL `q` points of `π_L(ι \ L)` lie on a conic.

4. **Section 4 — Master Theorems**:
   - `no_mds_q_plus_2_char3_dim5`: no `[q + 2, 5]_q` MDS code over any `K` with `CharP K 3`, `10 ≤ |K|`.
   - `no_mds_q_plus_2_char3_codim5`: dual closure for `[q + 2, q - 3]_q` MDS codes.
   - `mds_conjecture_char3_dim5_of_pow_ge_three`: explicit `|K| = 3^h` (`h ≥ 3`) corollary.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms).
-/

namespace FiniteFieldFermat.Stage48

open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.BallDeBeuleMDS
open FiniteFieldFermat.MDSDualAndBallLemma
open Polynomial

/-! ## Section 1: Elementary Conic Rigidity in `ℙ²` & Conic-Projection Obstruction in `ℙ⁴` -/

/-- A homogeneous quadratic form `cXX X² + cYY Y² + cZZ Z² + cYZ Y Z + cXZ X Z + cXY X Y` on `K³`. -/
structure QuadForm3 (K : Type*) where
  cXX : K
  cYY : K
  cZZ : K
  cYZ : K
  cXZ : K
  cXY : K

namespace QuadForm3

variable {K : Type*} [Field K]

/-- Evaluate a `QuadForm3` at a vector `v : Fin 3 → K`. -/
def eval (Q : QuadForm3 K) (v : Fin 3 → K) : K :=
  Q.cXX * (v 0) ^ 2 + Q.cYY * (v 1) ^ 2 + Q.cZZ * (v 2) ^ 2 +
    Q.cYZ * (v 1 * v 2) + Q.cXZ * (v 0 * v 2) + Q.cXY * (v 0 * v 1)

/-- Predicate stating all 6 coefficients of `Q` are zero. -/
def IsZero (Q : QuadForm3 K) : Prop :=
  Q.cXX = 0 ∧ Q.cYY = 0 ∧ Q.cZZ = 0 ∧ Q.cYZ = 0 ∧ Q.cXZ = 0 ∧ Q.cXY = 0

/-- Scalar multiplication of a `QuadForm3`. -/
def smul (t : K) (Q : QuadForm3 K) : QuadForm3 K :=
  ⟨t * Q.cXX, t * Q.cYY, t * Q.cZZ, t * Q.cYZ, t * Q.cXZ, t * Q.cXY⟩

@[simp] lemma eval_smul_form (t : K) (Q : QuadForm3 K) (v : Fin 3 → K) :
    (Q.smul t).eval v = t * Q.eval v := by
  simp only [smul, eval]; ring

lemma eval_smul_vec (Q : QuadForm3 K) (t : K) (v : Fin 3 → K) :
    Q.eval (t • v) = t ^ 2 * Q.eval v := by
  simp only [eval, Pi.smul_apply, smul_eq_mul]; ring

lemma eval_e0 (Q : QuadForm3 K) : Q.eval ![1, 0, 0] = Q.cXX := by
  simp [eval]

lemma eval_e1 (Q : QuadForm3 K) : Q.eval ![0, 1, 0] = Q.cYY := by
  simp [eval]

lemma eval_e2 (Q : QuadForm3 K) : Q.eval ![0, 0, 1] = Q.cZZ := by
  simp [eval]

/-- Pullback of a `QuadForm3` along a `3 × 3` matrix `T`: `(Q.pullback T).eval v = Q.eval (T.mulVec v)`. -/
def pullback (Q : QuadForm3 K) (T : Matrix (Fin 3) (Fin 3) K) : QuadForm3 K where
  cXX := Q.eval (fun i => T i 0)
  cYY := Q.eval (fun i => T i 1)
  cZZ := Q.eval (fun i => T i 2)
  cYZ := 2 * (Q.cXX * T 0 1 * T 0 2 + Q.cYY * T 1 1 * T 1 2 + Q.cZZ * T 2 1 * T 2 2) +
    Q.cYZ * (T 1 1 * T 2 2 + T 1 2 * T 2 1) +
    Q.cXZ * (T 0 1 * T 2 2 + T 0 2 * T 2 1) +
    Q.cXY * (T 0 1 * T 1 2 + T 0 2 * T 1 1)
  cXZ := 2 * (Q.cXX * T 0 0 * T 0 2 + Q.cYY * T 1 0 * T 1 2 + Q.cZZ * T 2 0 * T 2 2) +
    Q.cYZ * (T 1 0 * T 2 2 + T 1 2 * T 2 0) +
    Q.cXZ * (T 0 0 * T 2 2 + T 0 2 * T 2 0) +
    Q.cXY * (T 0 0 * T 1 2 + T 0 2 * T 1 0)
  cXY := 2 * (Q.cXX * T 0 0 * T 0 1 + Q.cYY * T 1 0 * T 1 1 + Q.cZZ * T 2 0 * T 2 1) +
    Q.cYZ * (T 1 0 * T 2 1 + T 1 1 * T 2 0) +
    Q.cXZ * (T 0 0 * T 2 1 + T 0 1 * T 2 0) +
    Q.cXY * (T 0 0 * T 1 1 + T 0 1 * T 1 0)

lemma eval_pullback (Q : QuadForm3 K) (T : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    (Q.pullback T).eval v = Q.eval (T.mulVec v) := by
  simp only [pullback, eval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma pullback_smul (t : K) (Q : QuadForm3 K) (T : Matrix (Fin 3) (Fin 3) K) :
    (Q.smul t).pullback T = (Q.pullback T).smul t := by
  cases Q
  simp only [smul, pullback, eval]
  congr 1 <;> ring

lemma pullback_mul (Q : QuadForm3 K) (T₁ T₂ : Matrix (Fin 3) (Fin 3) K) :
    (Q.pullback T₁).pullback T₂ = Q.pullback (T₁ * T₂) := by
  cases Q
  simp only [pullback, eval, Matrix.mul_apply, Fin.sum_univ_three]
  congr 1 <;> ring

lemma pullback_one (Q : QuadForm3 K) : Q.pullback 1 = Q := by
  cases Q
  simp [pullback, eval]

lemma isZero_of_pullback_isZero {Q : QuadForm3 K} {T : Matrix (Fin 3) (Fin 3) K}
    (hT : IsUnit T.det) (h0 : (Q.pullback T).IsZero) : Q.IsZero := by
  have hinv : (Q.pullback T).pullback T⁻¹ = Q := by
    rw [pullback_mul, Matrix.mul_nonsing_inv T hT, pullback_one]
  rw [← hinv]
  generalize hP : Q.pullback T = P at h0 ⊢
  rcases h0 with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [pullback, eval, h1, h2, h3, h4, h5, h6]

lemma pullback_ne_zero {Q : QuadForm3 K} {T : Matrix (Fin 3) (Fin 3) K}
    (hT : IsUnit T.det) (hQ : ¬ Q.IsZero) : ¬ (Q.pullback T).IsZero :=
  fun h0 => hQ (isZero_of_pullback_isZero hT h0)

end QuadForm3

/-- A planar arc in `K³`: every subset of at most 3 points is linearly independent. -/
def IsPlanarArc {K α : Type*} [Field K] (p : α → Fin 3 → K) : Prop :=
  ∀ (a b c : α), a ≠ b → a ≠ c → b ≠ c →
    (Matrix.of fun i j : Fin 3 => p (![a, b, c] j) i).det ≠ 0

/-- **5-Point Conic Uniqueness on a Planar Arc**:
Over ANY field `K`, any two nonzero homogeneous quadratic forms `Q₁, Q₂` on `K³` vanishing on
at least 5 points of a planar arc `p : α → Fin 3 → K` are nonzero scalar multiples of each other. -/
theorem planar_arc_conic_unique_of_five {K α : Type*} [Field K] [DecidableEq α]
    {p : α → Fin 3 → K} (hp : IsPlanarArc p)
    {Q₁ Q₂ : QuadForm3 K} (hQ₁ : ¬ Q₁.IsZero) (hQ₂ : ¬ Q₂.IsZero)
    {S : Finset α} (hS5 : 5 ≤ S.card)
    (h1 : ∀ a ∈ S, Q₁.eval (p a) = 0)
    (h2 : ∀ a ∈ S, Q₂.eval (p a) = 0) :
    ∃ t : K, t ≠ 0 ∧ Q₁ = Q₂.smul t := by
  -- Extract 5 distinct points i₀, i₁, i₂, i₃, i₄ ∈ S.
  obtain ⟨S5, hS5_sub, hS5_card⟩ := Finset.exists_subset_card_eq hS5
  let e : Fin 5 ≃ S5 := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hS5_card])).symm
  let i0 : α := (e 0).1
  let i1 : α := (e 1).1
  let i2 : α := (e 2).1
  let i3 : α := (e 3).1
  let i4 : α := (e 4).1
  have hinj : Function.Injective (fun j : Fin 5 => (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hmem : ∀ j : Fin 5, (e j).1 ∈ S := fun j => hS5_sub (e j).2
  -- Change coordinates via T = [p i0 | p i1 | p i2].
  let T : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c => p (![i0, i1, i2] c) r
  have hT_det : T.det ≠ 0 :=
    hp i0 i1 i2 (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT_det
  let P₁ : QuadForm3 K := Q₁.pullback T
  let P₂ : QuadForm3 K := Q₂.pullback T
  have hP₁_nz : ¬ P₁.IsZero := QuadForm3.pullback_ne_zero hT_unit hQ₁
  have hP₂_nz : ¬ P₂.IsZero := QuadForm3.pullback_ne_zero hT_unit hQ₂
  have hT_e : ∀ c : Fin 3, T.mulVec (Pi.single c 1) = p (![i0, i1, i2] c) := by
    intro c; ext r
    simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hT_e0 : T.mulVec ![1, 0, 0] = p i0 := by
    ext r; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hT_e1 : T.mulVec ![0, 1, 0] = p i1 := by
    ext r; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hT_e2 : T.mulVec ![0, 0, 1] = p i2 := by
    ext r; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP1_e : P₁.cXX = 0 ∧ P₁.cYY = 0 ∧ P₁.cZZ = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← QuadForm3.eval_e0, QuadForm3.eval_pullback, hT_e0]; exact h1 i0 (hmem 0)
    · rw [← QuadForm3.eval_e1, QuadForm3.eval_pullback, hT_e1]; exact h1 i1 (hmem 1)
    · rw [← QuadForm3.eval_e2, QuadForm3.eval_pullback, hT_e2]; exact h1 i2 (hmem 2)
  have hP2_e : P₂.cXX = 0 ∧ P₂.cYY = 0 ∧ P₂.cZZ = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← QuadForm3.eval_e0, QuadForm3.eval_pullback, hT_e0]; exact h2 i0 (hmem 0)
    · rw [← QuadForm3.eval_e1, QuadForm3.eval_pullback, hT_e1]; exact h2 i1 (hmem 1)
    · rw [← QuadForm3.eval_e2, QuadForm3.eval_pullback, hT_e2]; exact h2 i2 (hmem 2)
  -- Express p i3 and p i4 in the basis T.
  let v3 : Fin 3 → K := T⁻¹.mulVec (p i3)
  let v4 : Fin 3 → K := T⁻¹.mulVec (p i4)
  have hv3_eq : T.mulVec v3 = p i3 := by
    simp [v3, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT_unit]
  have hv4_eq : T.mulVec v4 = p i4 := by
    simp [v4, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT_unit]
  -- Helper: coordinates of v3, v4 are nonzero and cross-products are nonzero (planar arc!).
  have hdet_mul : ∀ (a b c : α),
      (Matrix.of fun r j : Fin 3 => p (![a, b, c] j) r).det =
        T.det * (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![a, b, c] j)) r).det := by
    intro a b c
    rw [← Matrix.det_mul]
    congr 1
    ext r j
    have hmul : (T * Matrix.of fun r' j' : Fin 3 => T⁻¹.mulVec (p (![a, b, c] j') ) r') r j =
        (T.mulVec (T⁻¹.mulVec (p (![a, b, c] j)))) r := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT_unit, Matrix.one_mulVec]
    rfl
  have hTinv_e : ∀ j : Fin 3, T⁻¹.mulVec (p (![i0, i1, i2] j)) = Pi.single j 1 := by
    intro j
    rw [← hT_e j, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mulVec]
  have he0 : T⁻¹.mulVec (p i0) = Pi.single 0 1 := by simpa using hTinv_e 0
  have he1 : T⁻¹.mulVec (p i1) = Pi.single 1 1 := by simpa using hTinv_e 1
  have he2 : T⁻¹.mulVec (p i2) = Pi.single 2 1 := by simpa using hTinv_e 2
  have hv3_2 : v3 2 ≠ 0 := by
    have h := hp i0 i1 i3 (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    rw [hdet_mul] at h
    have h2' : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i0, i1, i3] j)) r).det ≠ 0 :=
      right_ne_zero_of_mul h
    have hmat : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i0, i1, i3] j)) r).det = v3 2 := by
      rw [Matrix.det_fin_three]; simp [v3, he0, he1]
    rwa [hmat] at h2'
  have hv4_2 : v4 2 ≠ 0 := by
    have h := hp i0 i1 i4 (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    rw [hdet_mul] at h
    have h2' : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i0, i1, i4] j)) r).det ≠ 0 :=
      right_ne_zero_of_mul h
    have hmat : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i0, i1, i4] j)) r).det = v4 2 := by
      rw [Matrix.det_fin_three]; simp [v4, he0, he1]
    rwa [hmat] at h2'
  have hcross : v3 0 * v4 1 - v3 1 * v4 0 ≠ 0 := by
    have h := hp i3 i4 i2 (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    rw [hdet_mul] at h
    have h2' : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i3, i4, i2] j)) r).det ≠ 0 :=
      right_ne_zero_of_mul h
    have hmat : (Matrix.of fun r j : Fin 3 => T⁻¹.mulVec (p (![i3, i4, i2] j)) r).det =
        v3 0 * v4 1 - v3 1 * v4 0 := by
      rw [Matrix.det_fin_three]; simp [v3, v4, he2]; ring
    rwa [hmat] at h2'
  -- The 2×2 minor on (cYZ, cXZ) is Δ = (v3 1 * v3 2) * (v4 0 * v4 2) - (v3 0 * v3 2) * (v4 1 * v4 2) ≠ 0.
  have hΔ : (v3 1 * v3 2) * (v4 0 * v4 2) - (v3 0 * v3 2) * (v4 1 * v4 2) ≠ 0 := by
    have heq : (v3 1 * v3 2) * (v4 0 * v4 2) - (v3 0 * v3 2) * (v4 1 * v4 2) =
        -(v3 2 * v4 2 * (v3 0 * v4 1 - v3 1 * v4 0)) := by ring
    rw [heq]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hv3_2 hv4_2) hcross)
  -- For any P with cXX = cYY = cZZ = 0 vanishing on v3, v4, (cYZ, cXZ) is uniquely determined by cXY!
  have hsolve : ∀ P : QuadForm3 K, P.cXX = 0 → P.cYY = 0 → P.cZZ = 0 →
      P.eval v3 = 0 → P.eval v4 = 0 →
      P.cYZ * ((v3 1 * v3 2) * (v4 0 * v4 2) - (v3 0 * v3 2) * (v4 1 * v4 2)) =
        P.cXY * ((v3 0 * v3 2) * (v4 0 * v4 1) - (v3 0 * v3 1) * (v4 0 * v4 2)) ∧
      P.cXZ * ((v3 1 * v3 2) * (v4 0 * v4 2) - (v3 0 * v3 2) * (v4 1 * v4 2)) =
        P.cXY * ((v3 0 * v3 1) * (v4 1 * v4 2) - (v3 1 * v3 2) * (v4 0 * v4 1)) := by
    intro P hxx hyy hzz he3 he4
    simp only [QuadForm3.eval, hxx, hyy, hzz, zero_mul, zero_add] at he3 he4
    constructor
    · linear_combination (v4 0 * v4 2) * he3 - (v3 0 * v3 2) * he4
    · linear_combination (v3 1 * v3 2) * he4 - (v4 1 * v4 2) * he3
  have hP1_v3 : P₁.eval v3 = 0 := by rw [QuadForm3.eval_pullback, hv3_eq]; exact h1 i3 (hmem 3)
  have hP1_v4 : P₁.eval v4 = 0 := by rw [QuadForm3.eval_pullback, hv4_eq]; exact h1 i4 (hmem 4)
  have hP2_v3 : P₂.eval v3 = 0 := by rw [QuadForm3.eval_pullback, hv3_eq]; exact h2 i3 (hmem 3)
  have hP2_v4 : P₂.eval v4 = 0 := by rw [QuadForm3.eval_pullback, hv4_eq]; exact h2 i4 (hmem 4)
  have hs1 := hsolve P₁ hP1_e.1 hP1_e.2.1 hP1_e.2.2 hP1_v3 hP1_v4
  have hs2 := hsolve P₂ hP2_e.1 hP2_e.2.1 hP2_e.2.2 hP2_v3 hP2_v4
  have hP1_xy_ne : P₁.cXY ≠ 0 := by
    intro h0
    apply hP₁_nz
    have hyz : P₁.cYZ = 0 := mul_right_cancel₀ hΔ (by rw [hs1.1, h0, zero_mul, zero_mul])
    have hxz : P₁.cXZ = 0 := mul_right_cancel₀ hΔ (by rw [hs1.2, h0, zero_mul, zero_mul])
    exact ⟨hP1_e.1, hP1_e.2.1, hP1_e.2.2, hyz, hxz, h0⟩
  have hP2_xy_ne : P₂.cXY ≠ 0 := by
    intro h0
    apply hP₂_nz
    have hyz : P₂.cYZ = 0 := mul_right_cancel₀ hΔ (by rw [hs2.1, h0, zero_mul, zero_mul])
    have hxz : P₂.cXZ = 0 := mul_right_cancel₀ hΔ (by rw [hs2.2, h0, zero_mul, zero_mul])
    exact ⟨hP2_e.1, hP2_e.2.1, hP2_e.2.2, hyz, hxz, h0⟩
  refine ⟨P₁.cXY / P₂.cXY, div_ne_zero hP1_xy_ne hP2_xy_ne, ?_⟩
  have hP_eq : P₁ = P₂.smul (P₁.cXY / P₂.cXY) := by
    have h1_cYZ : P₁.cYZ = (P₁.cXY / P₂.cXY) * P₂.cYZ := by
      apply mul_right_cancel₀ hΔ
      have h1' := hs1.1; have h2' := hs2.1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hP2_xy_ne]
      linear_combination P₂.cXY * h1' - P₁.cXY * h2'
    have h1_cXZ : P₁.cXZ = (P₁.cXY / P₂.cXY) * P₂.cXZ := by
      apply mul_right_cancel₀ hΔ
      have h1' := hs1.2; have h2' := hs2.2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hP2_xy_ne]
      linear_combination P₂.cXY * h1' - P₁.cXY * h2'
    have h1_cXY : P₁.cXY = (P₁.cXY / P₂.cXY) * P₂.cXY := by
      rw [div_mul_cancel₀ _ hP2_xy_ne]
    cases hP1 : P₁; cases hP2 : P₂
    simp only [hP1, hP2] at hP1_e hP2_e h1_cYZ h1_cXZ h1_cXY
    simp only [QuadForm3.smul, QuadForm3.mk.injEq]
    refine ⟨?_, ?_, ?_, h1_cYZ, h1_cXZ, h1_cXY⟩
    · rw [hP1_e.1, hP2_e.1, mul_zero]
    · rw [hP1_e.2.1, hP2_e.2.1, mul_zero]
    · rw [hP1_e.2.2, hP2_e.2.2, mul_zero]
  have hback : P₁.pullback T⁻¹ = (P₂.smul (P₁.cXY / P₂.cXY)).pullback T⁻¹ :=
    congr_arg (fun Q => Q.pullback T⁻¹) hP_eq
  rw [QuadForm3.pullback_smul] at hback
  simp only [P₁, P₂, QuadForm3.pullback_mul, Matrix.mul_nonsing_inv T hT_unit,
    QuadForm3.pullback_one] at hback
  exact hback

/-- **Conic-Projection Obstruction in `ℙ⁴` (Elementary Castelnuovo Contradiction)**:
Over ANY finite field `K` with `|K| ≥ 8`, if a `[q + 2, 5]_q` MDS generator matrix `G` has the
property that for EVERY 3-subset `T = {e₀, e₁, e₂}` and 2-subset `L ⊆ T`, the projected `q`-arc
in `K⁵ / span(L)` lies on a nonzero conic `Q_L`, then `False`.

Concretely, we only need 3 coordinate conics `Q_{01}, Q_{02}, Q_{12}` in a basis
`{e₀, e₁, e₂, e₃, e₄}` of `K⁵`! -/
theorem no_mds_q_plus_2_dim5_of_three_coord_conics {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (hq8 : 8 ≤ Fintype.card K) (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0)
    (hconic : ∀ (e : Fin 5 → ι), Function.Injective e →
      let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
      let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
      (∃ Q01 : QuadForm3 K, ¬ Q01.IsZero ∧ ∀ u : ι, Q01.eval ![x u 2, x u 3, x u 4] = 0) ∧
      (∃ Q02 : QuadForm3 K, ¬ Q02.IsZero ∧ ∀ u : ι, Q02.eval ![x u 1, x u 3, x u 4] = 0) ∧
      (∃ Q12 : QuadForm3 K, ¬ Q12.IsZero ∧ ∀ u : ι, Q12.eval ![x u 0, x u 3, x u 4] = 0)) :
    False := by
  -- Pick 5 distinct columns e : Fin 5 → ι.
  have h5le : 5 ≤ Fintype.card ι := by omega
  obtain ⟨S5, _, hS5_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := 5) (by
    rw [Finset.card_univ]; exact h5le)
  let eq5 : Fin 5 ≃ S5 := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hS5_card])).symm
  let e : Fin 5 → ι := fun j => (eq5 j).1
  have he_inj : Function.Injective e := Subtype.val_injective.comp eq5.injective
  let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
  have hM_det : M.det ≠ 0 := hG e he_inj
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hx_basis : ∀ j : Fin 5, x (e j) = Pi.single j 1 := by
    intro j
    have hMe : M.mulVec (Pi.single j 1) = fun r => G r (e j) := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [x]
    rw [← hMe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  -- Every u ∉ S5 has all 5 coordinates x u j ≠ 0!
  have hx_coord_ne : ∀ u : ι, u ∉ S5 → ∀ j : Fin 5, x u j ≠ 0 := by
    intro u hu j h0
    let f : Fin 5 → ι := Function.update e j u
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · rw [ha, hb]
      · simp only [f, ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd (hab ▸ (eq5 b).2) hu
      · simp only [f, hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd (hab.symm ▸ (eq5 a).2) hu
      · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact he_inj hab
    have hdet_ne : detCols G f ≠ 0 := hG f hf_inj
    have hmat : (Matrix.of fun r c : Fin 5 => G r (f c)) =
        M * Matrix.of (fun r c : Fin 5 => x (f c) r) := by
      ext r c
      have h := congr_fun (hMx (f c)) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h.symm
    have hdet_x : (Matrix.of fun r c : Fin 5 => x (f c) r).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero j fun c => ?_
      simp only [Matrix.of_apply]
      by_cases hc : c = j
      · subst hc; simp [f, h0]
      · simp [f, Function.update_of_ne hc, hx_basis c, Pi.single_eq_of_ne (Ne.symm hc)]
    simp only [detCols] at hdet_ne
    rw [hmat, Matrix.det_mul, hdet_x, mul_zero] at hdet_ne
    exact hdet_ne rfl
  -- Helper: any nonzero linear relation ∑ c_i x u i = 0 holds for at most 4 points u ∉ S5.
  -- In fact, no two coordinates have constant ratio on all u ∉ S5 (since |univ \ S5| = q - 3 ≥ 5 > 4).
  have hno_hyperplane : ∀ (w : Fin 5 → K), w ≠ 0 → ∃ u ∈ (Finset.univ \ S5), ∑ i : Fin 5, w i * x u i ≠ 0 := by
    intro w hw
    by_contra hall
    push Not at hall
    have hcard_rem : 5 ≤ (Finset.univ \ S5).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hS5_card]; omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hcard_rem
    let eqU : Fin 5 ≃ U := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hU_card])).symm
    have hf_inj : Function.Injective (fun j : Fin 5 => (eqU j).1) :=
      Subtype.val_injective.comp eqU.injective
    have hdet_ne : detCols G (fun j => (eqU j).1) ≠ 0 := hG _ hf_inj
    have hmat : (Matrix.of fun r c : Fin 5 => G r (eqU c).1) =
        M * Matrix.of (fun r c : Fin 5 => x (eqU c).1 r) := by
      ext r c
      have h := congr_fun (hMx (eqU c).1) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h.symm
    have hvec : (Matrix.of fun r c : Fin 5 => x (eqU c).1 r).transpose.mulVec w = 0 := by
      ext c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
      have hmem := hU_sub (eqU c).2
      simpa [mul_comm] using hall (eqU c).1 hmem
    have hdet_x_ne : (Matrix.of fun r c : Fin 5 => x (eqU c).1 r).det ≠ 0 := by
      simp only [detCols] at hdet_ne
      rw [hmat, Matrix.det_mul] at hdet_ne
      exact right_ne_zero_of_mul hdet_ne
    have hunit_t : IsUnit (Matrix.of fun r c : Fin 5 => x (eqU c).1 r).transpose.det := by
      rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hdet_x_ne
    have hw0 : w = 0 := by
      have h := congr_arg (Matrix.of fun r c : Fin 5 => x (eqU c).1 r).transpose⁻¹.mulVec hvec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit_t, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
      exact h
    exact hw hw0
  -- Extract the three coordinate conics Q01, Q02, Q12.
  obtain ⟨⟨Q01, hQ01_nz, hQ01⟩, ⟨Q02, hQ02_nz, hQ02⟩, ⟨Q12, hQ12_nz, hQ12⟩⟩ := hconic e he_inj
  -- Helper: a nonzero conic Q on coordinates (x u i, x u 3, x u 4) vanishing on all u has
  -- cXX = cYY = cZZ = 0 and all three cross-coefficients cYZ, cXZ, cXY nonzero!
  have hconic_form : ∀ (i : Fin 5) (hi3 : i ≠ 3) (hi4 : i ≠ 4) (Q : QuadForm3 K),
      ¬ Q.IsZero → (∀ u : ι, Q.eval ![x u i, x u 3, x u 4] = 0) →
      Q.cXX = 0 ∧ Q.cYY = 0 ∧ Q.cZZ = 0 ∧ Q.cYZ ≠ 0 ∧ Q.cXZ ≠ 0 ∧ Q.cXY ≠ 0 := by
    intro i hi3 hi4 Q hQ_nz hQ
    have hxx : Q.cXX = 0 := by
      have h := hQ (e i)
      simp [hx_basis i, Pi.single_eq_of_ne hi3.symm, Pi.single_eq_of_ne hi4.symm, QuadForm3.eval] at h
      exact h
    have hyy : Q.cYY = 0 := by
      have h := hQ (e 3)
      simp [hx_basis 3, Pi.single_eq_of_ne hi3, QuadForm3.eval] at h
      exact h
    have hzz : Q.cZZ = 0 := by
      have h := hQ (e 4)
      simp [hx_basis 4, Pi.single_eq_of_ne hi4, QuadForm3.eval] at h
      exact h
    have hyz : Q.cYZ ≠ 0 := by
      intro h0
      -- Then x u i * (Q.cXZ * x u 4 + Q.cXY * x u 3) = 0 for all u ∉ S5, so Q.cXZ * x u 4 + Q.cXY * x u 3 = 0!
      let w : Fin 5 → K := fun k => if k = 4 then Q.cXZ else if k = 3 then Q.cXY else 0
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hQ_nz
        have hxz : Q.cXZ = 0 := by simpa [w] using congr_fun hw0 4
        have hxy : Q.cXY = 0 := by simpa [w] using congr_fun hw0 3
        exact ⟨hxx, hyy, hzz, h0, hxz, hxy⟩
      obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
      have huS5 : u ∉ S5 := (Finset.mem_sdiff.mp hu).2
      have hQu := hQ u
      simp only [QuadForm3.eval, hxx, hyy, hzz, h0, zero_mul, zero_add,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQu
      have hfact : x u i * (Q.cXZ * x u 4 + Q.cXY * x u 3) = 0 := by linear_combination hQu
      have hlin : Q.cXZ * x u 4 + Q.cXY * x u 3 = 0 :=
        (mul_eq_zero.mp hfact).resolve_left (hx_coord_ne u huS5 i)
      apply hwu
      simp only [w, Fin.sum_univ_five]
      simpa [add_comm] using hlin
    have hxz : Q.cXZ ≠ 0 := by
      intro h0
      let w : Fin 5 → K := fun k => if k = 4 then Q.cYZ else if k = i then Q.cXY else 0
      have hw_ne : w ≠ 0 := by
        intro hw0
        have : Q.cYZ = 0 := by simpa [w] using congr_fun hw0 4
        exact hyz this
      obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
      have huS5 : u ∉ S5 := (Finset.mem_sdiff.mp hu).2
      have hQu := hQ u
      simp only [QuadForm3.eval, hxx, hyy, hzz, h0, zero_mul, zero_add, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQu
      have hfact : x u 3 * (Q.cYZ * x u 4 + Q.cXY * x u i) = 0 := by linear_combination hQu
      have hlin : Q.cYZ * x u 4 + Q.cXY * x u i = 0 :=
        (mul_eq_zero.mp hfact).resolve_left (hx_coord_ne u huS5 3)
      apply hwu
      have hsum : ∑ k : Fin 5, w k * x u k = Q.cYZ * x u 4 + Q.cXY * x u i := by
        rw [Finset.sum_eq_add (4 : Fin 5) i (by exact hi4.symm)
          (fun k _ h => by simp [w, h.1, h.2]) (fun h => absurd (Finset.mem_univ _) h)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [w, hi4]
      rw [hsum]; exact hlin
    have hxy : Q.cXY ≠ 0 := by
      intro h0
      let w : Fin 5 → K := fun k => if k = 3 then Q.cYZ else if k = i then Q.cXZ else 0
      have hw_ne : w ≠ 0 := by
        intro hw0
        have : Q.cYZ = 0 := by simpa [w] using congr_fun hw0 3
        exact hyz this
      obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
      have huS5 : u ∉ S5 := (Finset.mem_sdiff.mp hu).2
      have hQu := hQ u
      simp only [QuadForm3.eval, hxx, hyy, hzz, h0, zero_mul, zero_add, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hQu
      have hfact : x u 4 * (Q.cYZ * x u 3 + Q.cXZ * x u i) = 0 := by linear_combination hQu
      have hlin : Q.cYZ * x u 3 + Q.cXZ * x u i = 0 :=
        (mul_eq_zero.mp hfact).resolve_left (hx_coord_ne u huS5 4)
      apply hwu
      have hsum : ∑ k : Fin 5, w k * x u k = Q.cYZ * x u 3 + Q.cXZ * x u i := by
        rw [Finset.sum_eq_add (3 : Fin 5) i (by exact hi3.symm)
          (fun k _ h => by simp [w, h.1, h.2]) (fun h => absurd (Finset.mem_univ _) h)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [w, hi3]
      rw [hsum]; exact hlin
    exact ⟨hxx, hyy, hzz, hyz, hxz, hxy⟩
  have hf01 := hconic_form 2 (by decide) (by decide) Q01 hQ01_nz hQ01
  have hf02 := hconic_form 1 (by decide) (by decide) Q02 hQ02_nz hQ02
  have hf12 := hconic_form 0 (by decide) (by decide) Q12 hQ12_nz hQ12
  -- Define t(u) = x u 3 / x u 4 for u ∈ univ \ S5.
  let t : ι → K := fun u => x u 3 / x u 4
  -- From Q01: Q01.cYZ / x u 2 + Q01.cXZ / x u 3 + Q01.cXY / x u 4 = 0, etc.
  have hrel01 : ∀ u ∉ S5, Q01.cYZ * (x u 3 * x u 4) + Q01.cXZ * (x u 2 * x u 4) + Q01.cXY * (x u 2 * x u 3) = 0 := by
    intro u _
    have h := hQ01 u
    simp only [QuadForm3.eval, hf01.1, hf01.2.1, hf01.2.2.1, zero_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
    exact h
  have hrel02 : ∀ u ∉ S5, Q02.cYZ * (x u 3 * x u 4) + Q02.cXZ * (x u 1 * x u 4) + Q02.cXY * (x u 1 * x u 3) = 0 := by
    intro u _
    have h := hQ02 u
    simp only [QuadForm3.eval, hf02.1, hf02.2.1, hf02.2.2.1, zero_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
    exact h
  have hrel12 : ∀ u ∉ S5, Q12.cYZ * (x u 3 * x u 4) + Q12.cXZ * (x u 0 * x u 4) + Q12.cXY * (x u 0 * x u 3) = 0 := by
    intro u _
    have h := hQ12 u
    simp only [QuadForm3.eval, hf12.1, hf12.2.1, hf12.2.2.1, zero_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h
    exact h
  -- The 4 forbidden values in K: 0, -Q01.cXZ/Q01.cXY, -Q02.cXZ/Q02.cXY, -Q12.cXZ/Q12.cXY.
  let r2 : K := -(Q01.cXZ / Q01.cXY)
  let r1 : K := -(Q02.cXZ / Q02.cXY)
  let r0 : K := -(Q12.cXZ / Q12.cXY)
  -- Show t(u) avoids {0, r0, r1, r2} for all u ∈ univ \ S5.
  have ht_ne_0 : ∀ u ∈ Finset.univ \ S5, t u ≠ 0 := fun u hu =>
    div_ne_zero (hx_coord_ne u (Finset.mem_sdiff.mp hu).2 3) (hx_coord_ne u (Finset.mem_sdiff.mp hu).2 4)
  have ht_ne_r2 : ∀ u ∈ Finset.univ \ S5, t u ≠ r2 := by
    intro u hu heq
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h4 := hx_coord_ne u huS5 4
    have h3 := hx_coord_ne u huS5 3
    have hrel := hrel01 u huS5
    have hlin : Q01.cXZ * x u 4 + Q01.cXY * x u 3 = 0 := by
      have : x u 3 / x u 4 = -(Q01.cXZ / Q01.cXY) := heq
      field_simp [h4, hf01.2.2.2.2.2] at this
      linear_combination this
    have h0 : Q01.cYZ * (x u 3 * x u 4) = 0 := by linear_combination hrel - x u 2 * hlin
    exact mul_ne_zero hf01.2.2.2.1 (mul_ne_zero h3 h4) h0
  have ht_ne_r1 : ∀ u ∈ Finset.univ \ S5, t u ≠ r1 := by
    intro u hu heq
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h4 := hx_coord_ne u huS5 4
    have h3 := hx_coord_ne u huS5 3
    have hrel := hrel02 u huS5
    have hlin : Q02.cXZ * x u 4 + Q02.cXY * x u 3 = 0 := by
      have : x u 3 / x u 4 = -(Q02.cXZ / Q02.cXY) := heq
      field_simp [h4, hf02.2.2.2.2.2] at this
      linear_combination this
    have h0 : Q02.cYZ * (x u 3 * x u 4) = 0 := by linear_combination hrel - x u 1 * hlin
    exact mul_ne_zero hf02.2.2.2.1 (mul_ne_zero h3 h4) h0
  have ht_ne_r0 : ∀ u ∈ Finset.univ \ S5, t u ≠ r0 := by
    intro u hu heq
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h4 := hx_coord_ne u huS5 4
    have h3 := hx_coord_ne u huS5 3
    have hrel := hrel12 u huS5
    have hlin : Q12.cXZ * x u 4 + Q12.cXY * x u 3 = 0 := by
      have : x u 3 / x u 4 = -(Q12.cXZ / Q12.cXY) := heq
      field_simp [h4, hf12.2.2.2.2.2] at this
      linear_combination this
    have h0 : Q12.cYZ * (x u 3 * x u 4) = 0 := by linear_combination hrel - x u 0 * hlin
    exact mul_ne_zero hf12.2.2.2.1 (mul_ne_zero h3 h4) h0
  -- Show 0, r0, r1, r2 are pairwise distinct!
  have hr2_ne_0 : r2 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hf01.2.2.2.2.1 hf01.2.2.2.2.2)
  have hr1_ne_0 : r1 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hf02.2.2.2.2.1 hf02.2.2.2.2.2)
  have hr0_ne_0 : r0 ≠ 0 := neg_ne_zero.mpr (div_ne_zero hf12.2.2.2.2.1 hf12.2.2.2.2.2)
  have hr1_ne_r2 : r1 ≠ r2 := by
    intro heq
    -- Then Q02.cXZ / Q02.cXY = Q01.cXZ / Q01.cXY, forcing a constant ratio between x u 1 and x u 2!
    let w : Fin 5 → K := fun k =>
      if k = 1 then Q01.cYZ * Q02.cXY else if k = 2 then -(Q02.cYZ * Q01.cXY) else 0
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : Q01.cYZ * Q02.cXY = 0 := by simpa [w] using congr_fun hw0 1
      exact mul_ne_zero hf01.2.2.2.1 hf02.2.2.2.2.2 this
    obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h3 := hx_coord_ne u huS5 3
    have h4 := hx_coord_ne u huS5 4
    have hcr : Q02.cXZ * Q01.cXY = Q01.cXZ * Q02.cXY := by
      have : Q02.cXZ / Q02.cXY = Q01.cXZ / Q01.cXY := neg_inj.mp heq
      field_simp [hf02.2.2.2.2.2, hf01.2.2.2.2.2] at this
      linear_combination this
    have h1 := hrel01 u huS5; have h2 := hrel02 u huS5
    have hkill : (Q01.cYZ * Q02.cXY * x u 1 - Q02.cYZ * Q01.cXY * x u 2) * (x u 3 * x u 4) = 0 := by
      linear_combination (Q02.cXY * x u 1) * h1 - (Q01.cXY * x u 2) * h2 +
        (x u 1 * x u 2 * x u 4) * hcr
    have hlin : Q01.cYZ * Q02.cXY * x u 1 - Q02.cYZ * Q01.cXY * x u 2 = 0 :=
      (mul_eq_zero.mp hkill).resolve_right (mul_ne_zero h3 h4)
    apply hwu
    simp [w, Fin.sum_univ_five]; linear_combination hlin
  have hr0_ne_r2 : r0 ≠ r2 := by
    intro heq
    let w : Fin 5 → K := fun k =>
      if k = 0 then Q01.cYZ * Q12.cXY else if k = 2 then -(Q12.cYZ * Q01.cXY) else 0
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : Q01.cYZ * Q12.cXY = 0 := by simpa [w] using congr_fun hw0 0
      exact mul_ne_zero hf01.2.2.2.1 hf12.2.2.2.2.2 this
    obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h3 := hx_coord_ne u huS5 3; have h4 := hx_coord_ne u huS5 4
    have hcr : Q12.cXZ * Q01.cXY = Q01.cXZ * Q12.cXY := by
      have : Q12.cXZ / Q12.cXY = Q01.cXZ / Q01.cXY := neg_inj.mp heq
      field_simp [hf12.2.2.2.2.2, hf01.2.2.2.2.2] at this
      linear_combination this
    have h1 := hrel01 u huS5; have h2 := hrel12 u huS5
    have hkill : (Q01.cYZ * Q12.cXY * x u 0 - Q12.cYZ * Q01.cXY * x u 2) * (x u 3 * x u 4) = 0 := by
      linear_combination (Q12.cXY * x u 0) * h1 - (Q01.cXY * x u 2) * h2 +
        (x u 0 * x u 2 * x u 4) * hcr
    have hlin : Q01.cYZ * Q12.cXY * x u 0 - Q12.cYZ * Q01.cXY * x u 2 = 0 :=
      (mul_eq_zero.mp hkill).resolve_right (mul_ne_zero h3 h4)
    apply hwu
    simp [w, Fin.sum_univ_five]; linear_combination hlin
  have hr0_ne_r1 : r0 ≠ r1 := by
    intro heq
    let w : Fin 5 → K := fun k =>
      if k = 0 then Q02.cYZ * Q12.cXY else if k = 1 then -(Q12.cYZ * Q02.cXY) else 0
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : Q02.cYZ * Q12.cXY = 0 := by simpa [w] using congr_fun hw0 0
      exact mul_ne_zero hf02.2.2.2.1 hf12.2.2.2.2.2 this
    obtain ⟨u, hu, hwu⟩ := hno_hyperplane w hw_ne
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have h3 := hx_coord_ne u huS5 3; have h4 := hx_coord_ne u huS5 4
    have hcr : Q12.cXZ * Q02.cXY = Q02.cXZ * Q12.cXY := by
      have : Q12.cXZ / Q12.cXY = Q02.cXZ / Q02.cXY := neg_inj.mp heq
      field_simp [hf12.2.2.2.2.2, hf02.2.2.2.2.2] at this
      linear_combination this
    have h1 := hrel02 u huS5; have h2 := hrel12 u huS5
    have hkill : (Q02.cYZ * Q12.cXY * x u 0 - Q12.cYZ * Q02.cXY * x u 1) * (x u 3 * x u 4) = 0 := by
      linear_combination (Q12.cXY * x u 0) * h1 - (Q02.cXY * x u 1) * h2 +
        (x u 0 * x u 1 * x u 4) * hcr
    have hlin : Q02.cYZ * Q12.cXY * x u 0 - Q12.cYZ * Q02.cXY * x u 1 = 0 :=
      (mul_eq_zero.mp hkill).resolve_right (mul_ne_zero h3 h4)
    apply hwu
    simp [w, Fin.sum_univ_five]; linear_combination hlin
  -- Show t is injective on univ \ S5 (since equal t forces proportional columns!).
  have ht_inj : Set.InjOn t (Finset.univ \ S5 : Finset ι) := by
    intro u hu v hv huv
    by_contra hne
    have huS5 := (Finset.mem_sdiff.mp hu).2
    have hvS5 := (Finset.mem_sdiff.mp hv).2
    let s : K := x u 4 / x v 4
    have hs_ne : s ≠ 0 := div_ne_zero (hx_coord_ne u huS5 4) (hx_coord_ne v hvS5 4)
    have hx4 : x u 4 = s * x v 4 := by
      simp only [s]; field_simp [hx_coord_ne v hvS5 4]
    have hx3 : x u 3 = s * x v 3 := by
      have h34 : x u 3 / x u 4 = x v 3 / x v 4 := huv
      field_simp [hx_coord_ne u huS5 4, hx_coord_ne v hvS5 4] at h34
      simp only [s]; field_simp [hx_coord_ne v hvS5 4]; linear_combination h34
    have hden2 : Q01.cXZ * x v 4 + Q01.cXY * x v 3 ≠ 0 := by
      intro h0
      apply ht_ne_r2 v hv
      simp only [t, r2]
      field_simp [hx_coord_ne v hvS5 4, hf01.2.2.2.2.2]
      linear_combination h0
    have hden1 : Q02.cXZ * x v 4 + Q02.cXY * x v 3 ≠ 0 := by
      intro h0
      apply ht_ne_r1 v hv
      simp only [t, r1]
      field_simp [hx_coord_ne v hvS5 4, hf02.2.2.2.2.2]
      linear_combination h0
    have hden0 : Q12.cXZ * x v 4 + Q12.cXY * x v 3 ≠ 0 := by
      intro h0
      apply ht_ne_r0 v hv
      simp only [t, r0]
      field_simp [hx_coord_ne v hvS5 4, hf12.2.2.2.2.2]
      linear_combination h0
    have hx2 : x u 2 = s * x v 2 := by
      have hu' := hrel01 u huS5; have hv' := hrel01 v hvS5
      rw [hx3, hx4] at hu'
      have h0 : s * (x u 2 - s * x v 2) * (Q01.cXZ * x v 4 + Q01.cXY * x v 3) = 0 := by
        linear_combination hu' - s ^ 2 * hv'
      have h1 : x u 2 - s * x v 2 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden2)).resolve_left hs_ne
      exact sub_eq_zero.mp h1
    have hx1 : x u 1 = s * x v 1 := by
      have hu' := hrel02 u huS5; have hv' := hrel02 v hvS5
      rw [hx3, hx4] at hu'
      have h0 : s * (x u 1 - s * x v 1) * (Q02.cXZ * x v 4 + Q02.cXY * x v 3) = 0 := by
        linear_combination hu' - s ^ 2 * hv'
      have h1 : x u 1 - s * x v 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden1)).resolve_left hs_ne
      exact sub_eq_zero.mp h1
    have hx0 : x u 0 = s * x v 0 := by
      have hu' := hrel12 u huS5; have hv' := hrel12 v hvS5
      rw [hx3, hx4] at hu'
      have h0 : s * (x u 0 - s * x v 0) * (Q12.cXZ * x v 4 + Q12.cXY * x v 3) = 0 := by
        linear_combination hu' - s ^ 2 * hv'
      have h1 : x u 0 - s * x v 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hden0)).resolve_left hs_ne
      exact sub_eq_zero.mp h1
    -- Therefore column u = s • column v, contradicting MDS (take {u, v, e 0, e 1, e 2})!
    have hcol : (fun r => G r u) = s • (fun r => G r v) := by
      rw [← hMx u, ← hMx v]
      have hxuv : x u = s • x v := by
        ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
      rw [hxuv, Matrix.mulVec_smul]
    let f : Fin 5 → ι := Function.update (Function.update e 3 u) 4 v
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_cases ha4 : a = 4 <;> by_cases hb4 : b = 4
      · rw [ha4, hb4]
      · simp only [f, ha4, Function.update_self, Function.update_of_ne hb4] at hab
        by_cases hb3 : b = 3
        · rw [hb3, Function.update_self] at hab; exact absurd hab.symm hne
        · rw [Function.update_of_ne hb3] at hab; exact absurd (hab ▸ (eq5 b).2) hvS5
      · simp only [f, hb4, Function.update_self, Function.update_of_ne ha4] at hab
        by_cases ha3 : a = 3
        · rw [ha3, Function.update_self] at hab; exact absurd hab hne
        · rw [Function.update_of_ne ha3] at hab; exact absurd (hab.symm ▸ (eq5 a).2) hvS5
      · simp only [f, Function.update_of_ne ha4, Function.update_of_ne hb4] at hab
        by_cases ha3 : a = 3 <;> by_cases hb3 : b = 3
        · rw [ha3, hb3]
        · rw [ha3, Function.update_self, Function.update_of_ne hb3] at hab
          exact absurd (hab ▸ (eq5 b).2) huS5
        · rw [hb3, Function.update_self, Function.update_of_ne ha3] at hab
          exact absurd (hab.symm ▸ (eq5 a).2) huS5
        · rw [Function.update_of_ne ha3, Function.update_of_ne hb3] at hab
          exact he_inj hab
    have hdet0 : detCols G f = 0 := by
      simp only [detCols]
      let A : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r' c' => G r' (f c')
      have hcol_eq : ∀ r, A r 3 = s * A r 4 := fun r => by
        have hr := congr_fun hcol r
        simpa [A, f] using hr
      have hupd := Matrix.det_updateCol_add_smul_self A (by decide : (3 : Fin 5) ≠ 4) (-s)
      rw [← hupd]
      refine Matrix.det_eq_zero_of_column_eq_zero 3 (fun r => ?_)
      simp [Matrix.updateCol_self, hcol_eq r]
    exact hG f hf_inj hdet0
  -- Pigeonhole contradiction: |univ \ S5| = q - 3 ≤ |K \ {0, r0, r1, r2}| = q - 4!
  let Fset : Finset K := {0, r0, r1, r2}
  have hFset_card : Fset.card = 4 := by
    simp [Fset, hr0_ne_0.symm, hr1_ne_0.symm, hr2_ne_0.symm, hr0_ne_r1, hr0_ne_r2, hr1_ne_r2]
  have himg_sub : (Finset.univ \ S5).image t ⊆ Finset.univ \ Fset := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ht_ne_0 u hu, ht_ne_r0 u hu, ht_ne_r1 u hu, ht_ne_r2 u hu⟩
  have hle := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injOn ht_inj, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    hN, hS5_card, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hFset_card] at hle
  omega

/-!
## Section 2: Elementary Univariate-Resultant Cubic Pencil Factorization & Conic Extraction

Over ANY field `K`, given a planar arc `p : α → Fin 3 → K` of size `N ≥ 10` normalized so that
`p e0 = ![1, 0, 0]`, `p e1 = ![0, 1, 0]`, `p e2 = ![0, 0, 1]`, two non-proportional cubics
`aᵢ(x) z² + bᵢ(x) z + cᵢ(x) = 0` (`deg aᵢ ≤ 1`, `aᵢ(0) ≠ 0`, `deg bᵢ ≤ 2`,
`cᵢ(x) = κᵢ x (βᵢ x - αᵢ)` with `β₁ α₂ - α₁ β₂ ≠ 0`) vanishing on `S' = univ \ {e0, e2}`
have `K[x]`-resultant `R(x)` of degree `≤ 7 < 8 ≤ |S'|`, forcing `R = 0` and extracting a
nonzero conic vanishing at `e1` and on at least `N - 2` points of `α`.
-/

private lemma poly_eq_of_natDegree_le_one {K : Type*} [Field K] (f : Polynomial K)
    (hf : f.natDegree ≤ 1) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hgt : f.natDegree < n + 2 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma poly_eq_of_natDegree_le_two {K : Type*} [Field K] (f : Polynomial K)
    (hf : f.natDegree ≤ 2) :
    f = Polynomial.C (f.coeff 0) + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 2) * Polynomial.X ^ 2 := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp [Polynomial.coeff_X_pow]
  | n + 3 =>
    have hgt : f.natDegree < n + 3 := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma planar_arc_line_meets_at_most_two {K α : Type*} [Field K] [DecidableEq K] [DecidableEq α]
    {p : α → Fin 3 → K} (hp : IsPlanarArc p)
    (c0 c1 c2 : K) (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) (S : Finset α) :
    (S.filter fun u => c0 * p u 0 + c1 * p u 1 + c2 * p u 2 = 0).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgt
  let e : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hT_card])).symm
  let a : α := (e 0).1
  let b : α := (e 1).1
  let c : α := (e 2).1
  have hinj : Function.Injective (fun j : Fin 3 => (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hmem : ∀ j : Fin 3, c0 * p ((e j).1) 0 + c1 * p ((e j).1) 1 + c2 * p ((e j).1) 2 = 0 :=
    fun j => (Finset.mem_filter.mp (hT_sub (e j).2)).2
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r j => p (![a, b, c] j) r
  have hM_det : M.det ≠ 0 :=
    hp a b c (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  have hMt_det : M.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hM_det
  let v : Fin 3 → K := ![c0, c1, c2]
  have hv_ne : v ≠ 0 := by
    intro h0
    rcases hc with h | h | h
    · exact h (by simpa [v] using congr_fun h0 0)
    · exact h (by simpa [v] using congr_fun h0 1)
    · exact h (by simpa [v] using congr_fun h0 2)
  have hMv : M.transpose.mulVec v = 0 := by
    ext j
    fin_cases j
    · simpa [M, v, a, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hmem 0
    · simpa [M, v, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hmem 1
    · simpa [M, v, c, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using hmem 2
  have hinv := congr_arg (M.transpose⁻¹.mulVec) hMv
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMt_det),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hv_ne hinv

/-- **Univariate-Resultant Cubic Pencil Conic Extraction on a Planar Arc**:
Given two non-proportional cubics `aᵢ(x) z² + bᵢ(x) z + cᵢ(x) = 0` vanishing on all affine
points `S' = univ \ {e0, e2}` of a planar arc `p` of size `N ≥ 10`, extracts a nonzero conic
`Q` vanishing at `e1` and on at least `N - 2` points of `α`. -/
theorem planar_arc_two_cubics_extract_conic {K α : Type*} [Field K] [DecidableEq K]
    [Fintype α] [DecidableEq α]
    {p : α → Fin 3 → K} (hp : IsPlanarArc p)
    (hN : 10 ≤ Fintype.card α)
    {e0 e1 e2 : α} (he01 : e0 ≠ e1) (he02 : e0 ≠ e2) (he12 : e1 ≠ e2)
    (hpe0 : p e0 = ![1, 0, 0]) (hpe1 : p e1 = ![0, 1, 0]) (hpe2 : p e2 = ![0, 0, 1])
    (a₁ b₁ c₁ a₂ b₂ c₂ : Polynomial K)
    (ha1_deg : a₁.natDegree ≤ 1) (ha2_deg : a₂.natDegree ≤ 1)
    (ha1_0 : a₁.eval 0 ≠ 0) (ha2_0 : a₂.eval 0 ≠ 0)
    (hb1_deg : b₁.natDegree ≤ 2) (hb2_deg : b₂.natDegree ≤ 2)
    {κ₁ α₁ β₁ κ₂ α₂ β₂ : K}
    (hκ1 : κ₁ ≠ 0) (hα1 : α₁ ≠ 0) (hβ1 : β₁ ≠ 0)
    (hκ2 : κ₂ ≠ 0) (hα2 : α₂ ≠ 0) (hβ2 : β₂ ≠ 0)
    (hcross : β₁ * α₂ - α₁ * β₂ ≠ 0)
    (hc1 : c₁ = Polynomial.C κ₁ * Polynomial.X * (Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁))
    (hc2 : c₂ = Polynomial.C κ₂ * Polynomial.X * (Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂))
    (hf1 : ∀ u : α, u ≠ e0 → u ≠ e2 →
      let x := p u 0 / p u 1
      let z := p u 2 / p u 1
      a₁.eval x * z ^ 2 + b₁.eval x * z + c₁.eval x = 0)
    (hf2 : ∀ u : α, u ≠ e0 → u ≠ e2 →
      let x := p u 0 / p u 1
      let z := p u 2 / p u 1
      a₂.eval x * z ^ 2 + b₂.eval x * z + c₂.eval x = 0) :
    ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ Q.eval (p e1) = 0 ∧
      ∃ S : Finset α, Fintype.card α - 2 ≤ S.card ∧ ∀ u ∈ S, Q.eval (p u) = 0 := by
  let S' : Finset α := Finset.univ \ {e0, e2}
  have hS'_card : S'.card = Fintype.card α - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair he02]
  have he1_S' : e1 ∈ S' := by
    simp [S', he01.symm, he12]
  -- Every u ∈ S' has p u 1 ≠ 0.
  have hp1_ne : ∀ u ∈ S', p u 1 ≠ 0 := by
    intro u hu h0
    simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hu
    have hdet := hp e0 e2 u he02 (Ne.symm hu.1) (Ne.symm hu.2)
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![e0, e2, u] j) i).det = -p u 1 := by
      rw [Matrix.det_fin_three]
      simp [hpe0, hpe2]
    rw [hcalc, h0, neg_zero] at hdet
    exact hdet rfl
  -- Affine coordinate x(u) = p u 0 / p u 1 is injective on S'.
  let xcoord : α → K := fun u => p u 0 / p u 1
  let zcoord : α → K := fun u => p u 2 / p u 1
  have hx_inj : Set.InjOn xcoord S' := by
    intro u hu v hv huv
    by_contra hne
    have hu_ne2 : u ≠ e2 := by
      have hu' := Finset.mem_coe.mp hu
      simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hu'
      exact hu'.2
    have hv_ne2 : v ≠ e2 := by
      have hv' := Finset.mem_coe.mp hv
      simp only [S', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hv'
      exact hv'.2
    have hdet := hp u v e2 hne hu_ne2 hv_ne2
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![u, v, e2] j) i).det =
        p u 0 * p v 1 - p u 1 * p v 0 := by
      rw [Matrix.det_fin_three]
      simp [hpe2]
      ring
    have h0 : p u 0 * p v 1 - p u 1 * p v 0 = 0 := by
      have hu1 := hp1_ne u hu
      have hv1 := hp1_ne v hv
      dsimp only [xcoord] at huv
      rw [div_eq_div_iff hu1 hv1] at huv
      linear_combination huv
    exact hdet (hcalc.trans h0)
  have ha1_ne : a₁ ≠ 0 := fun h => ha1_0 (by simp [h])
  have ha2_ne : a₂ ≠ 0 := fun h => ha2_0 (by simp [h])
  -- Basic properties of c₁, c₂.
  have hc1_ne : c₁ ≠ 0 := by
    rw [hc1]
    refine mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hκ1) Polynomial.X_ne_zero) ?_
    intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    simp [hα1] at hev
  have hc2_ne : c₂ ≠ 0 := by
    rw [hc2]
    refine mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hκ2) Polynomial.X_ne_zero) ?_
    intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    simp [hα2] at hev
  have hc1_deg : c₁.natDegree = 2 := by
    rw [hc1]
    have hlin : (Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁).natDegree = 1 := by
      have h1 : Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁ =
          Polynomial.C β₁ * Polynomial.X + Polynomial.C (-α₁) := by
        rw [sub_eq_add_neg, map_neg]
      rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X _ hβ1
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hβ1]; omega
    have hlin_ne : Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁ ≠ 0 := by
      intro h0; have := congr_arg (Polynomial.eval 0) h0; simp [hα1] at this
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hκ1) Polynomial.X_ne_zero) hlin_ne,
      Polynomial.natDegree_C_mul_X _ hκ1, hlin]
  have hc2_deg : c₂.natDegree = 2 := by
    rw [hc2]
    have hlin : (Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂).natDegree = 1 := by
      have h1 : Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂ =
          Polynomial.C β₂ * Polynomial.X + Polynomial.C (-α₂) := by
        rw [sub_eq_add_neg, map_neg]
      rw [h1, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_C_mul_X _ hβ2
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hβ2]; omega
    have hlin_ne : Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂ ≠ 0 := by
      intro h0; have := congr_arg (Polynomial.eval 0) h0; simp [hα2] at this
    rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hκ2) Polynomial.X_ne_zero) hlin_ne,
      Polynomial.natDegree_C_mul_X _ hκ2, hlin]
  -- c₁ and c₂ are NOT proportional!
  have hc_not_prop : ∀ t₁ t₂ : K, t₁ ≠ 0 → Polynomial.C t₁ * c₂ ≠ Polynomial.C t₂ * c₁ := by
    intro t₁ t₂ ht1 hprop
    have hev := congr_arg (Polynomial.eval (α₁ / β₁)) hprop
    simp only [hc1, hc2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X] at hev
    have h1 : β₁ * (α₁ / β₁) - α₁ = 0 := by field_simp [hβ1]; ring
    rw [h1, mul_zero, mul_zero] at hev
    have h2 : β₂ * (α₁ / β₁) - α₂ ≠ 0 := by
      intro h0
      apply hcross
      have h0' : β₂ * α₁ - α₂ * β₁ = 0 := by
        have := congr_arg (· * β₁) h0
        field_simp [hβ1] at this
        linear_combination this
      linear_combination -h0'
    have h3 : t₁ * (κ₂ * (α₁ / β₁) * (β₂ * (α₁ / β₁) - α₂)) ≠ 0 :=
      mul_ne_zero ht1 (mul_ne_zero (mul_ne_zero hκ2 (div_ne_zero hα1 hβ1)) h2)
    exact h3 hev
  -- Step 1: Sylvester resultant R = Q₀² + P * (b₁ c₂ - b₂ c₁) vanishes identically.
  let P : Polynomial K := a₂ * b₁ - a₁ * b₂
  let Q₀ : Polynomial K := a₂ * c₁ - a₁ * c₂
  let R : Polynomial K := Q₀ ^ 2 + P * (b₁ * c₂ - b₂ * c₁)
  have hP_deg : P.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  have hQ0_deg : Q₀.natDegree ≤ 3 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  have hbc_deg : (b₁ * c₂ - b₂ * c₁).natDegree ≤ 4 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  have hR_deg : R.natDegree ≤ 7 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_pow_le) (by omega)
    · exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  have hR_eval : ∀ u ∈ S', R.eval (xcoord u) = 0 := by
    intro u hu
    have hu_ne : u ≠ e0 ∧ u ≠ e2 := by
      simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact hu.2
    have hE1 := hf1 u hu_ne.1 hu_ne.2
    have hE2 := hf2 u hu_ne.1 hu_ne.2
    dsimp only at hE1 hE2
    change a₁.eval (xcoord u) * zcoord u ^ 2 + b₁.eval (xcoord u) * zcoord u + c₁.eval (xcoord u) = 0 at hE1
    change a₂.eval (xcoord u) * zcoord u ^ 2 + b₂.eval (xcoord u) * zcoord u + c₂.eval (xcoord u) = 0 at hE2
    have hlin : P.eval (xcoord u) * zcoord u + Q₀.eval (xcoord u) = 0 := by
      simp only [P, Q₀, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination a₂.eval (xcoord u) * hE1 - a₁.eval (xcoord u) * hE2
    have hquad : P.eval (xcoord u) * zcoord u ^ 2 + (b₁ * c₂ - b₂ * c₁).eval (xcoord u) = 0 := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination -b₂.eval (xcoord u) * hE1 + b₁.eval (xcoord u) * hE2
    simp only [R, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul]
    linear_combination (Q₀.eval (xcoord u) - P.eval (xcoord u) * zcoord u) * hlin +
      P.eval (xcoord u) * hquad
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hsub : S'.image xcoord ⊆ R.roots.toFinset := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr (hR_eval u hu))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hx_inj, hS'_card] at hcard
    have hroots : R.roots.toFinset.card ≤ R.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' R)
    omega
  -- Step 2: Exact polynomial identities aᵢ Q₀² - bᵢ P Q₀ + cᵢ P² = 0.
  have hid1 : a₁ * Q₀ ^ 2 - b₁ * P * Q₀ + c₁ * P ^ 2 = 0 := by
    have hring : a₁ * Q₀ ^ 2 - b₁ * P * Q₀ + c₁ * P ^ 2 = a₁ * R := by
      dsimp only [P, Q₀, R]; ring
    rw [hring, hR_zero, mul_zero]
  have hid2 : a₂ * Q₀ ^ 2 - b₂ * P * Q₀ + c₂ * P ^ 2 = 0 := by
    have hring : a₂ * Q₀ ^ 2 - b₂ * P * Q₀ + c₂ * P ^ 2 = a₂ * R := by
      dsimp only [P, Q₀, R]; ring
    rw [hring, hR_zero, mul_zero]
  -- Step 3: Case split on P = 0 vs P ≠ 0.
  by_cases hP0 : P = 0
  · -- Case A: P = 0 ⇒ Q₀ = 0 ⇒ a₂ b₁ = a₁ b₂, a₂ c₁ = a₁ c₂.
    have hQ0_0 : Q₀ = 0 := by
      have hsq : Q₀ ^ 2 = 0 := by
        have := hR_zero
        dsimp only [R] at this
        rw [hP0, zero_mul, add_zero] at this
        exact this
      exact sq_eq_zero_iff.mp hsq
    have hab : a₂ * b₁ = a₁ * b₂ := sub_eq_zero.mp hP0
    have hac : a₂ * c₁ = a₁ * c₂ := sub_eq_zero.mp hQ0_0
    -- Show a₁ and a₂ are coprime (gcd has degree 0).
    let d := EuclideanDomain.gcd a₁ a₂
    have hd_ne : d ≠ 0 := by
      intro h0
      exact ha1_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left a₁ a₂))
    obtain ⟨at1, ha1_d⟩ := EuclideanDomain.gcd_dvd_left a₁ a₂
    obtain ⟨at2, ha2_d⟩ := EuclideanDomain.gcd_dvd_right a₁ a₂
    have hã1_ne : at1 ≠ 0 := right_ne_zero_of_mul (ha1_d ▸ ha1_ne)
    have hã2_ne : at2 ≠ 0 := right_ne_zero_of_mul (ha2_d ▸ ha2_ne)
    have hd_deg0 : d.natDegree = 0 := by
      by_contra hd_pos
      have hd_ge1 : 1 ≤ d.natDegree := Nat.one_le_iff_ne_zero.mpr hd_pos
      have h1_sum : a₁.natDegree = d.natDegree + at1.natDegree := by
        rw [ha1_d, Polynomial.natDegree_mul hd_ne hã1_ne]
      have h2_sum : a₂.natDegree = d.natDegree + at2.natDegree := by
        rw [ha2_d, Polynomial.natDegree_mul hd_ne hã2_ne]
      have hã1_deg0 : at1.natDegree = 0 := by omega
      have hã2_deg0 : at2.natDegree = 0 := by omega
      have hã1_C : at1 = Polynomial.C (at1.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hã1_deg0
      have hã2_C : at2 = Polynomial.C (at2.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hã2_deg0
      have hu1_ne : at1.coeff 0 ≠ 0 := fun h => hã1_ne (by rw [hã1_C, h, map_zero])
      have hrel : d * (at1 * c₂) = d * (at2 * c₁) := by
        calc d * (at1 * c₂) = (d * at1) * c₂ := by ring
          _ = a₁ * c₂ := by rw [← ha1_d]
          _ = a₂ * c₁ := hac.symm
          _ = (d * at2) * c₁ := by rw [ha2_d]
          _ = d * (at2 * c₁) := by ring
      have hrel' := mul_left_cancel₀ hd_ne hrel
      rw [hã1_C, hã2_C] at hrel'
      exact hc_not_prop (at1.coeff 0) (at2.coeff 0) hu1_ne hrel'
    -- Bezout: u * a₁ + v * a₂ = 1.
    have hd_C : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd_deg0
    have hd0_ne : d.coeff 0 ≠ 0 := fun h => hd_ne (by rw [hd_C, h, map_zero])
    let uB := EuclideanDomain.gcdA a₁ a₂ * Polynomial.C (d.coeff 0)⁻¹
    let vB := EuclideanDomain.gcdB a₁ a₂ * Polynomial.C (d.coeff 0)⁻¹
    have hbez : uB * a₁ + vB * a₂ = 1 := by
      have hg := EuclideanDomain.gcd_eq_gcd_ab a₁ a₂
      have h1 : d * Polynomial.C (d.coeff 0)⁻¹ = 1 := by
        conv_lhs => arg 1; rw [hd_C]
        rw [← map_mul, mul_inv_cancel₀ hd0_ne, map_one]
      calc uB * a₁ + vB * a₂
          = (a₁ * EuclideanDomain.gcdA a₁ a₂ + a₂ * EuclideanDomain.gcdB a₁ a₂) *
              Polynomial.C (d.coeff 0)⁻¹ := by dsimp only [uB, vB]; ring
        _ = d * Polynomial.C (d.coeff 0)⁻¹ := by rw [← hg]
        _ = 1 := h1
    -- Therefore a₁ ∣ b₁ and a₁ ∣ c₁.
    let B₁ : Polynomial K := uB * b₁ + vB * b₂
    have hb1_eq : b₁ = a₁ * B₁ := by
      calc b₁ = (uB * a₁ + vB * a₂) * b₁ := by rw [hbez, one_mul]
        _ = uB * a₁ * b₁ + vB * (a₂ * b₁) := by ring
        _ = uB * a₁ * b₁ + vB * (a₁ * b₂) := by rw [hab]
        _ = a₁ * B₁ := by dsimp only [B₁]; ring
    let C₁ : Polynomial K := uB * c₁ + vB * c₂
    have hc1_eq : c₁ = a₁ * C₁ := by
      calc c₁ = (uB * a₁ + vB * a₂) * c₁ := by rw [hbez, one_mul]
        _ = uB * a₁ * c₁ + vB * (a₂ * c₁) := by ring
        _ = uB * a₁ * c₁ + vB * (a₁ * c₂) := by rw [hac]
        _ = a₁ * C₁ := by dsimp only [C₁]; ring
    -- Also a₁.natDegree = 1 (otherwise a₁ is a nonzero constant, so a₂ is a nonzero constant too?
    -- Wait: if a₁.natDegree = 0, then a₂.natDegree ≤ 1, and a₁ * c₂ = a₂ * c₁ with deg c₁ = deg c₂ = 2
    -- forces a₂.natDegree = 0, contradicting hc_not_prop!).
    have ha1_deg1 : a₁.natDegree = 1 := by
      by_contra hne1
      have ha1_deg0 : a₁.natDegree = 0 := by omega
      have ha1_C : a₁ = Polynomial.C (a₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha1_deg0
      have ha10_ne : a₁.coeff 0 ≠ 0 := fun h => ha1_ne (by rw [ha1_C, h, map_zero])
      have ha2_deg0 : a₂.natDegree = 0 := by
        have h1 : (a₂ * c₁).natDegree = a₂.natDegree + 2 := by
          rw [Polynomial.natDegree_mul ha2_ne hc1_ne, hc1_deg]
        have h2 : (a₁ * c₂).natDegree = 2 := by
          rw [Polynomial.natDegree_mul ha1_ne hc2_ne, ha1_deg0, hc2_deg, zero_add]
        rw [hac] at h1; omega
      have ha2_C : a₂ = Polynomial.C (a₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha2_deg0
      rw [ha1_C, ha2_C] at hac
      exact hc_not_prop (a₁.coeff 0) (a₂.coeff 0) ha10_ne hac.symm
    have hB1_deg : B₁.natDegree ≤ 1 := by
      by_cases hB : B₁ = 0
      · simp [hB]
      · have h := Polynomial.natDegree_mul ha1_ne hB
        rw [← hb1_eq, ha1_deg1] at h; omega
    have hC1_deg : C₁.natDegree ≤ 1 := by
      have hC_ne : C₁ ≠ 0 := right_ne_zero_of_mul (hc1_eq ▸ hc1_ne)
      have h := Polynomial.natDegree_mul ha1_ne hC_ne
      rw [← hc1_eq, ha1_deg1, hc1_deg] at h; omega
    have hC1_0 : C₁.coeff 0 = 0 := by
      have hev := congr_arg (Polynomial.eval 0) hc1_eq
      simp only [hc1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero,
        zero_mul] at hev
      have h0 : C₁.eval 0 = 0 := (mul_eq_zero.mp hev.symm).resolve_left ha1_0
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    -- Homogenize z² + B₁(x) z + C₁(x) = 0 into Q(X, Y, Z) = Z² + (B₁.1 X + B₁.0 Y) Z + C₁.1 X Y.
    let Q : QuadForm3 K :=
      { cXX := 0, cYY := 0, cZZ := 1, cYZ := B₁.coeff 0, cXZ := B₁.coeff 1, cXY := C₁.coeff 1 }
    have hQ_nz : ¬ Q.IsZero := by
      intro h; exact one_ne_zero h.2.2.1
    have hQ_e0 : Q.eval (p e0) = 0 := by simp [Q, QuadForm3.eval, hpe0]
    have hQ_e1 : Q.eval (p e1) = 0 := by simp [Q, QuadForm3.eval, hpe1]
    have hB1_form := poly_eq_of_natDegree_le_one B₁ hB1_deg
    have hC1_form := poly_eq_of_natDegree_le_one C₁ hC1_deg
    have hQ_of_a1_ne : ∀ u ∈ S', a₁.eval (xcoord u) ≠ 0 → Q.eval (p u) = 0 := by
      intro u hu ha1u
      have hu_ne : u ≠ e0 ∧ u ≠ e2 := by
        simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        exact hu.2
      have h1 := hf1 u hu_ne.1 hu_ne.2
      dsimp only at h1
      change a₁.eval (xcoord u) * zcoord u ^ 2 + b₁.eval (xcoord u) * zcoord u +
        c₁.eval (xcoord u) = 0 at h1
      rw [hb1_eq, hc1_eq, Polynomial.eval_mul, Polynomial.eval_mul] at h1
      have hfac : a₁.eval (xcoord u) * (zcoord u ^ 2 + B₁.eval (xcoord u) * zcoord u +
          C₁.eval (xcoord u)) = 0 := by linear_combination h1
      have hquad := (mul_eq_zero.mp hfac).resolve_left ha1u
      have hB1u : B₁.eval (xcoord u) = B₁.coeff 0 + B₁.coeff 1 * xcoord u := by
        conv_lhs => rw [hB1_form]
        simp
      have hC1u : C₁.eval (xcoord u) = C₁.coeff 1 * xcoord u := by
        conv_lhs => rw [hC1_form]
        simp [hC1_0]
      rw [hB1u, hC1u] at hquad
      have hp1 := hp1_ne u hu
      have hrel : Q.eval (p u) = p u 1 ^ 2 *
          (zcoord u ^ 2 + (B₁.coeff 0 + B₁.coeff 1 * xcoord u) * zcoord u +
            C₁.coeff 1 * xcoord u) := by
        simp only [Q, QuadForm3.eval, xcoord, zcoord]
        field_simp [hp1]
        ring
      rw [hrel, hquad, mul_zero]
    -- At most 1 u ∈ S' has a₁.eval (xcoord u) = 0.
    let Bad : Finset α := S'.filter fun u => a₁.eval (xcoord u) = 0
    have hBad_card : Bad.card ≤ 1 := by
      have hsub : Bad.image xcoord ⊆ a₁.roots.toFinset := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        exact Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots ha1_ne).mpr (Finset.mem_filter.mp hu).2)
      have hle := Finset.card_le_card hsub
      have hx_inj_bad : Set.InjOn xcoord Bad :=
        hx_inj.mono (by intro u hu; exact (Finset.mem_filter.mp hu).1)
      rw [Finset.card_image_of_injOn hx_inj_bad] at hle
      exact le_trans hle (le_trans (Multiset.toFinset_card_le _)
        (le_trans (Polynomial.card_roots' a₁) (by omega)))
    let Good : Finset α := insert e0 (S' \ Bad)
    have he0_not : e0 ∉ S' \ Bad := by simp [S']
    have hGood_card : Fintype.card α - 2 ≤ Good.card := by
      have hsub : Bad ⊆ S' := Finset.filter_subset _ _
      rw [Finset.card_insert_of_notMem he0_not, Finset.card_sdiff_of_subset hsub, hS'_card]
      omega
    refine ⟨Q, hQ_nz, hQ_e1, Good, hGood_card, ?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hQ_e0
    · obtain ⟨huS', huNB⟩ := Finset.mem_sdiff.mp hu'
      have ha1u : a₁.eval (xcoord u) ≠ 0 := by
        intro h0; exact huNB (Finset.mem_filter.mpr ⟨huS', h0⟩)
      exact hQ_of_a1_ne u huS' ha1u
  · -- Case B: P ≠ 0. Factor out g = gcd(P, Q₀).
    let g := EuclideanDomain.gcd P Q₀
    have hg_ne : g ≠ 0 := by
      intro h0
      exact hP0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left P Q₀))
    obtain ⟨pt, hP_eq⟩ := EuclideanDomain.gcd_dvd_left P Q₀
    obtain ⟨qt, hQ0_eq⟩ := EuclideanDomain.gcd_dvd_right P Q₀
    have hpt_ne : pt ≠ 0 := right_ne_zero_of_mul (hP_eq ▸ hP0)
    -- Bezout for pt, qt: uG * pt + vG * qt = 1.
    let uG := EuclideanDomain.gcdA P Q₀
    let vG := EuclideanDomain.gcdB P Q₀
    have hbez : uG * pt + vG * qt = 1 := by
      have hg := EuclideanDomain.gcd_eq_gcd_ab P Q₀
      have h1 : g * (uG * pt + vG * qt) = g * 1 := by
        calc g * (uG * pt + vG * qt)
            = (g * pt) * uG + (g * qt) * vG := by ring
          _ = P * uG + Q₀ * vG := by rw [← hP_eq, ← hQ0_eq]
          _ = g := hg.symm
          _ = g * 1 := (mul_one g).symm
      exact mul_left_cancel₀ hg_ne h1
    -- Reduced identities: aᵢ qt² - bᵢ pt qt + cᵢ pt² = 0.
    have hred1 : a₁ * qt ^ 2 - b₁ * pt * qt + c₁ * pt ^ 2 = 0 := by
      have hmul : g ^ 2 * (a₁ * qt ^ 2 - b₁ * pt * qt + c₁ * pt ^ 2) = 0 := by
        calc g ^ 2 * (a₁ * qt ^ 2 - b₁ * pt * qt + c₁ * pt ^ 2)
            = a₁ * (g * qt) ^ 2 - b₁ * (g * pt) * (g * qt) + c₁ * (g * pt) ^ 2 := by ring
          _ = a₁ * Q₀ ^ 2 - b₁ * P * Q₀ + c₁ * P ^ 2 := by rw [← hP_eq, ← hQ0_eq]
          _ = 0 := hid1
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne)
    have hred2 : a₂ * qt ^ 2 - b₂ * pt * qt + c₂ * pt ^ 2 = 0 := by
      have hmul : g ^ 2 * (a₂ * qt ^ 2 - b₂ * pt * qt + c₂ * pt ^ 2) = 0 := by
        calc g ^ 2 * (a₂ * qt ^ 2 - b₂ * pt * qt + c₂ * pt ^ 2)
            = a₂ * (g * qt) ^ 2 - b₂ * (g * pt) * (g * qt) + c₂ * (g * pt) ^ 2 := by ring
          _ = a₂ * Q₀ ^ 2 - b₂ * P * Q₀ + c₂ * P ^ 2 := by rw [← hP_eq, ← hQ0_eq]
          _ = 0 := hid2
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hg_ne)
    have hqt_ne : qt ≠ 0 := by
      intro h0
      rw [h0] at hred1
      have : c₁ * pt ^ 2 = 0 := by linear_combination hred1
      exact hc1_ne ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hpt_ne))
    -- pt ∣ a₁ and pt ∣ a₂; qt ∣ c₁ and qt ∣ c₂.
    have hpt_dvd_a1 : pt ∣ a₁ := by
      have hdvd : pt ∣ a₁ * qt ^ 2 := ⟨b₁ * qt - c₁ * pt, by linear_combination hred1⟩
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨a₁ * (uG ^ 2 * pt + 2 * uG * vG * qt) + w * vG ^ 2, ?_⟩
      calc a₁ = a₁ * (uG * pt + vG * qt) ^ 2 := by rw [hbez, one_pow, mul_one]
        _ = pt * (a₁ * (uG ^ 2 * pt + 2 * uG * vG * qt)) + (a₁ * qt ^ 2) * vG ^ 2 := by ring
        _ = pt * (a₁ * (uG ^ 2 * pt + 2 * uG * vG * qt)) + (pt * w) * vG ^ 2 := by rw [hw]
        _ = pt * (a₁ * (uG ^ 2 * pt + 2 * uG * vG * qt) + w * vG ^ 2) := by ring
    have hpt_dvd_a2 : pt ∣ a₂ := by
      have hdvd : pt ∣ a₂ * qt ^ 2 := ⟨b₂ * qt - c₂ * pt, by linear_combination hred2⟩
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨a₂ * (uG ^ 2 * pt + 2 * uG * vG * qt) + w * vG ^ 2, ?_⟩
      calc a₂ = a₂ * (uG * pt + vG * qt) ^ 2 := by rw [hbez, one_pow, mul_one]
        _ = pt * (a₂ * (uG ^ 2 * pt + 2 * uG * vG * qt)) + (a₂ * qt ^ 2) * vG ^ 2 := by ring
        _ = pt * (a₂ * (uG ^ 2 * pt + 2 * uG * vG * qt)) + (pt * w) * vG ^ 2 := by rw [hw]
        _ = pt * (a₂ * (uG ^ 2 * pt + 2 * uG * vG * qt) + w * vG ^ 2) := by ring
    have hqt_dvd_c1 : qt ∣ c₁ := by
      have hdvd : qt ∣ c₁ * pt ^ 2 := ⟨b₁ * pt - a₁ * qt, by linear_combination hred1⟩
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨c₁ * (vG ^ 2 * qt + 2 * uG * vG * pt) + w * uG ^ 2, ?_⟩
      calc c₁ = c₁ * (uG * pt + vG * qt) ^ 2 := by rw [hbez, one_pow, mul_one]
        _ = qt * (c₁ * (vG ^ 2 * qt + 2 * uG * vG * pt)) + (c₁ * pt ^ 2) * uG ^ 2 := by ring
        _ = qt * (c₁ * (vG ^ 2 * qt + 2 * uG * vG * pt)) + (qt * w) * uG ^ 2 := by rw [hw]
        _ = qt * (c₁ * (vG ^ 2 * qt + 2 * uG * vG * pt) + w * uG ^ 2) := by ring
    have hqt_dvd_c2 : qt ∣ c₂ := by
      have hdvd : qt ∣ c₂ * pt ^ 2 := ⟨b₂ * pt - a₂ * qt, by linear_combination hred2⟩
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨c₂ * (vG ^ 2 * qt + 2 * uG * vG * pt) + w * uG ^ 2, ?_⟩
      calc c₂ = c₂ * (uG * pt + vG * qt) ^ 2 := by rw [hbez, one_pow, mul_one]
        _ = qt * (c₂ * (vG ^ 2 * qt + 2 * uG * vG * pt)) + (c₂ * pt ^ 2) * uG ^ 2 := by ring
        _ = qt * (c₂ * (vG ^ 2 * qt + 2 * uG * vG * pt)) + (qt * w) * uG ^ 2 := by rw [hw]
        _ = qt * (c₂ * (vG ^ 2 * qt + 2 * uG * vG * pt) + w * uG ^ 2) := by ring
    -- Consequently qt ∣ X!
    have hqt_dvd_X : qt ∣ Polynomial.X := by
      have hlin : Polynomial.C (β₁ * α₂ - α₁ * β₂) * Polynomial.X =
          Polynomial.C (β₂ / κ₁) * c₁ - Polynomial.C (β₁ / κ₂) * c₂ := by
        rw [hc1, hc2]
        have h1 : Polynomial.C (β₂ / κ₁) * Polynomial.C κ₁ = Polynomial.C β₂ := by
          rw [← map_mul, div_mul_cancel₀ _ hκ1]
        have h2 : Polynomial.C (β₁ / κ₂) * Polynomial.C κ₂ = Polynomial.C β₁ := by
          rw [← map_mul, div_mul_cancel₀ _ hκ2]
        calc Polynomial.C (β₁ * α₂ - α₁ * β₂) * Polynomial.X
            = (Polynomial.C β₂ * Polynomial.C (-α₁) - Polynomial.C β₁ * Polynomial.C (-α₂)) *
                Polynomial.X := by simp only [← map_mul, ← map_sub]; congr 2; ring
          _ = Polynomial.C β₂ * Polynomial.X * (Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁) -
              Polynomial.C β₁ * Polynomial.X * (Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂) := by
              simp only [map_neg]; ring
          _ = (Polynomial.C (β₂ / κ₁) * Polynomial.C κ₁) * Polynomial.X *
                (Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁) -
              (Polynomial.C (β₁ / κ₂) * Polynomial.C κ₂) * Polynomial.X *
                (Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂) := by rw [h1, h2]
          _ = Polynomial.C (β₂ / κ₁) * (Polynomial.C κ₁ * Polynomial.X *
                (Polynomial.C β₁ * Polynomial.X - Polynomial.C α₁)) -
              Polynomial.C (β₁ / κ₂) * (Polynomial.C κ₂ * Polynomial.X *
                (Polynomial.C β₂ * Polynomial.X - Polynomial.C α₂)) := by ring
      have hdvd : qt ∣ Polynomial.C (β₁ * α₂ - α₁ * β₂) * Polynomial.X := by
        rw [hlin]
        exact dvd_sub (dvd_mul_of_dvd_right hqt_dvd_c1 _) (dvd_mul_of_dvd_right hqt_dvd_c2 _)
      obtain ⟨w, hw⟩ := hdvd
      refine ⟨Polynomial.C (β₁ * α₂ - α₁ * β₂)⁻¹ * w, ?_⟩
      calc Polynomial.X
          = Polynomial.C (β₁ * α₂ - α₁ * β₂)⁻¹ *
              (Polynomial.C (β₁ * α₂ - α₁ * β₂) * Polynomial.X) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcross, map_one, one_mul]
        _ = Polynomial.C (β₁ * α₂ - α₁ * β₂)⁻¹ * (qt * w) := by rw [hw]
        _ = qt * (Polynomial.C (β₁ * α₂ - α₁ * β₂)⁻¹ * w) := by ring
    obtain ⟨α₁p, ha1_fac⟩ := hpt_dvd_a1
    obtain ⟨α₂p, ha2_fac⟩ := hpt_dvd_a2
    obtain ⟨γ₁p, hc1_fac⟩ := hqt_dvd_c1
    obtain ⟨γ₂p, hc2_fac⟩ := hqt_dvd_c2
    have hα1p_ne : α₁p ≠ 0 := right_ne_zero_of_mul (ha1_fac ▸ ha1_ne)
    have hα2p_ne : α₂p ≠ 0 := right_ne_zero_of_mul (ha2_fac ▸ ha2_ne)
    have hγ1p_ne : γ₁p ≠ 0 := right_ne_zero_of_mul (hc1_fac ▸ hc1_ne)
    have hγ2p_ne : γ₂p ≠ 0 := right_ne_zero_of_mul (hc2_fac ▸ hc2_ne)
    -- Factorization: bᵢ = αᵢp * qt + γᵢp * pt.
    have hb1_fac : b₁ = α₁p * qt + γ₁p * pt := by
      have h0 : pt * qt * (α₁p * qt + γ₁p * pt - b₁) = 0 := by
        calc pt * qt * (α₁p * qt + γ₁p * pt - b₁)
            = (pt * α₁p) * qt ^ 2 - b₁ * pt * qt + (qt * γ₁p) * pt ^ 2 := by ring
          _ = a₁ * qt ^ 2 - b₁ * pt * qt + c₁ * pt ^ 2 := by rw [← ha1_fac, ← hc1_fac]
          _ = 0 := hred1
      have h1 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hpt_ne hqt_ne)
      exact (sub_eq_zero.mp h1).symm
    have hb2_fac : b₂ = α₂p * qt + γ₂p * pt := by
      have h0 : pt * qt * (α₂p * qt + γ₂p * pt - b₂) = 0 := by
        calc pt * qt * (α₂p * qt + γ₂p * pt - b₂)
            = (pt * α₂p) * qt ^ 2 - b₂ * pt * qt + (qt * γ₂p) * pt ^ 2 := by ring
          _ = a₂ * qt ^ 2 - b₂ * pt * qt + c₂ * pt ^ 2 := by rw [← ha2_fac, ← hc2_fac]
          _ = 0 := hred2
      have h1 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hpt_ne hqt_ne)
      exact (sub_eq_zero.mp h1).symm
    have hpt_deg : pt.natDegree ≤ 1 := by
      have h := Polynomial.natDegree_mul hpt_ne hα1p_ne
      rw [← ha1_fac] at h; omega
    have hqt_deg : qt.natDegree ≤ 1 := by
      obtain ⟨w, hw⟩ := hqt_dvd_X
      have hw_ne : w ≠ 0 := right_ne_zero_of_mul (hw ▸ Polynomial.X_ne_zero)
      have h := Polynomial.natDegree_mul hqt_ne hw_ne
      rw [← hw, Polynomial.natDegree_X] at h; omega
    -- Subcase split on pt.natDegree = 0 vs pt.natDegree = 1.
    by_cases hpt_deg0 : pt.natDegree = 0
    · -- Subcase B1: pt is a nonzero constant ⇒ pt z + qt is a line (meets S' in ≤ 2 points),
      -- leaving ≥ N - 4 ≥ 6 ≥ 5 points on TWO non-proportional conics αᵢp z + γᵢp, impossible!
      exfalso
      have hpt_C : pt = Polynomial.C (pt.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hpt_deg0
      have hpt0_ne : pt.coeff 0 ≠ 0 := fun h => hpt_ne (by rw [hpt_C, h, map_zero])
      have hqt_form := poly_eq_of_natDegree_le_one qt hqt_deg
      -- Count points in S' where pt(x) z + qt(x) = 0: at most 2!
      let OnLine : Finset α := S'.filter fun u => pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u) = 0
      have hOnLine_le : OnLine.card ≤ 2 := by
        have hsub : OnLine ⊆ S'.filter fun u =>
            qt.coeff 1 * p u 0 + qt.coeff 0 * p u 1 + pt.coeff 0 * p u 2 = 0 := by
          intro u hu
          obtain ⟨huS', hlin⟩ := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨huS', ?_⟩
          have hp1 := hp1_ne u huS'
          have hptu : pt.eval (xcoord u) = pt.coeff 0 := by conv_lhs => rw [hpt_C]; simp
          have hqtu : qt.eval (xcoord u) = qt.coeff 0 + qt.coeff 1 * xcoord u := by
            conv_lhs => rw [hqt_form]; simp
          rw [hptu, hqtu] at hlin
          have hmul := congr_arg (· * p u 1) hlin
          dsimp only [xcoord, zcoord] at hmul
          field_simp [hp1] at hmul
          linear_combination hmul
        exact le_trans (Finset.card_le_card hsub)
          (planar_arc_line_meets_at_most_two hp _ _ _ (Or.inr (Or.inr hpt0_ne)) S')
      let OffLine : Finset α := S' \ OnLine
      have hOff_card : 5 ≤ OffLine.card := by
        have hsub : OnLine ⊆ S' := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub, hS'_card]
        omega
      -- Degree bounds on αᵢp (≤ 1) and γᵢp (≤ 2).
      have hα1p_deg : α₁p.natDegree ≤ 1 := by
        have h := Polynomial.natDegree_mul hpt_ne hα1p_ne
        rw [← ha1_fac, hpt_deg0, zero_add] at h; omega
      have hα2p_deg : α₂p.natDegree ≤ 1 := by
        have h := Polynomial.natDegree_mul hpt_ne hα2p_ne
        rw [← ha2_fac, hpt_deg0, zero_add] at h; omega
      have hγ1p_deg : γ₁p.natDegree ≤ 2 := by
        have h := Polynomial.natDegree_mul hqt_ne hγ1p_ne
        rw [← hc1_fac, hc1_deg] at h; omega
      have hγ2p_deg : γ₂p.natDegree ≤ 2 := by
        have h := Polynomial.natDegree_mul hqt_ne hγ2p_ne
        rw [← hc2_fac, hc2_deg] at h; omega
      -- Build the two nonzero conics Q₁, Q₂ from αᵢp(X/Y) Z/Y + γᵢp(X/Y) = 0.
      let Q₁ : QuadForm3 K :=
        { cXX := γ₁p.coeff 2, cYY := γ₁p.coeff 0, cZZ := 0,
          cYZ := α₁p.coeff 0, cXZ := α₁p.coeff 1, cXY := γ₁p.coeff 1 }
      let Q₂ : QuadForm3 K :=
        { cXX := γ₂p.coeff 2, cYY := γ₂p.coeff 0, cZZ := 0,
          cYZ := α₂p.coeff 0, cXZ := α₂p.coeff 1, cXY := γ₂p.coeff 1 }
      have hQ1_nz : ¬ Q₁.IsZero := by
        intro h0
        dsimp only [Q₁, QuadForm3.IsZero] at h0
        apply hγ1p_ne
        rw [poly_eq_of_natDegree_le_two γ₁p hγ1p_deg, h0.1, h0.2.1, h0.2.2.2.2.2]
        simp
      have hQ2_nz : ¬ Q₂.IsZero := by
        intro h0
        dsimp only [Q₂, QuadForm3.IsZero] at h0
        apply hγ2p_ne
        rw [poly_eq_of_natDegree_le_two γ₂p hγ2p_deg, h0.1, h0.2.1, h0.2.2.2.2.2]
        simp
      have hQ1_van : ∀ u ∈ OffLine, Q₁.eval (p u) = 0 := by
        intro u hu
        obtain ⟨huS', huNL⟩ := Finset.mem_sdiff.mp hu
        have hlin_ne : pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u) ≠ 0 :=
          fun h => huNL (Finset.mem_filter.mpr ⟨huS', h⟩)
        have hu_ne : u ≠ e0 ∧ u ≠ e2 := by
          simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at huS'
          exact huS'.2
        have h1 := hf1 u hu_ne.1 hu_ne.2
        dsimp only at h1
        change a₁.eval (xcoord u) * zcoord u ^ 2 + b₁.eval (xcoord u) * zcoord u +
          c₁.eval (xcoord u) = 0 at h1
        rw [ha1_fac, hb1_fac, hc1_fac] at h1
        simp only [Polynomial.eval_mul, Polynomial.eval_add] at h1
        have hprod : (pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u)) *
            (α₁p.eval (xcoord u) * zcoord u + γ₁p.eval (xcoord u)) = 0 := by
          linear_combination h1
        have hfac := (mul_eq_zero.mp hprod).resolve_left hlin_ne
        have hαu : α₁p.eval (xcoord u) = α₁p.coeff 0 + α₁p.coeff 1 * xcoord u := by
          conv_lhs => rw [poly_eq_of_natDegree_le_one α₁p hα1p_deg]; simp
        have hγu : γ₁p.eval (xcoord u) =
            γ₁p.coeff 0 + γ₁p.coeff 1 * xcoord u + γ₁p.coeff 2 * xcoord u ^ 2 := by
          conv_lhs => rw [poly_eq_of_natDegree_le_two γ₁p hγ1p_deg]; simp
        rw [hαu, hγu] at hfac
        have hp1 := hp1_ne u huS'
        have hrel : Q₁.eval (p u) = p u 1 ^ 2 *
            ((α₁p.coeff 0 + α₁p.coeff 1 * xcoord u) * zcoord u +
              (γ₁p.coeff 0 + γ₁p.coeff 1 * xcoord u + γ₁p.coeff 2 * xcoord u ^ 2)) := by
          simp only [Q₁, QuadForm3.eval, xcoord, zcoord]
          field_simp [hp1]
          ring
        rw [hrel, hfac, mul_zero]
      have hQ2_van : ∀ u ∈ OffLine, Q₂.eval (p u) = 0 := by
        intro u hu
        obtain ⟨huS', huNL⟩ := Finset.mem_sdiff.mp hu
        have hlin_ne : pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u) ≠ 0 :=
          fun h => huNL (Finset.mem_filter.mpr ⟨huS', h⟩)
        have hu_ne : u ≠ e0 ∧ u ≠ e2 := by
          simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at huS'
          exact huS'.2
        have h2 := hf2 u hu_ne.1 hu_ne.2
        dsimp only at h2
        change a₂.eval (xcoord u) * zcoord u ^ 2 + b₂.eval (xcoord u) * zcoord u +
          c₂.eval (xcoord u) = 0 at h2
        rw [ha2_fac, hb2_fac, hc2_fac] at h2
        simp only [Polynomial.eval_mul, Polynomial.eval_add] at h2
        have hprod : (pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u)) *
            (α₂p.eval (xcoord u) * zcoord u + γ₂p.eval (xcoord u)) = 0 := by
          linear_combination h2
        have hfac := (mul_eq_zero.mp hprod).resolve_left hlin_ne
        have hαu : α₂p.eval (xcoord u) = α₂p.coeff 0 + α₂p.coeff 1 * xcoord u := by
          conv_lhs => rw [poly_eq_of_natDegree_le_one α₂p hα2p_deg]; simp
        have hγu : γ₂p.eval (xcoord u) =
            γ₂p.coeff 0 + γ₂p.coeff 1 * xcoord u + γ₂p.coeff 2 * xcoord u ^ 2 := by
          conv_lhs => rw [poly_eq_of_natDegree_le_two γ₂p hγ2p_deg]; simp
        rw [hαu, hγu] at hfac
        have hp1 := hp1_ne u huS'
        have hrel : Q₂.eval (p u) = p u 1 ^ 2 *
            ((α₂p.coeff 0 + α₂p.coeff 1 * xcoord u) * zcoord u +
              (γ₂p.coeff 0 + γ₂p.coeff 1 * xcoord u + γ₂p.coeff 2 * xcoord u ^ 2)) := by
          simp only [Q₂, QuadForm3.eval, xcoord, zcoord]
          field_simp [hp1]
          ring
        rw [hrel, hfac, mul_zero]
      -- By 5-point conic uniqueness, Q₁ = t • Q₂ ⇒ γ₁p = C t * γ₂p ⇒ c₁ = C t * c₂, contradiction!
      obtain ⟨t, ht_ne, hQt⟩ :=
        planar_arc_conic_unique_of_five hp hQ1_nz hQ2_nz hOff_card hQ1_van hQ2_van
      have hγ_eq : γ₁p = Polynomial.C t * γ₂p := by
        have h0 : γ₁p.coeff 0 = t * γ₂p.coeff 0 := congr_arg QuadForm3.cYY hQt
        have h1 : γ₁p.coeff 1 = t * γ₂p.coeff 1 := congr_arg QuadForm3.cXY hQt
        have h2 : γ₁p.coeff 2 = t * γ₂p.coeff 2 := congr_arg QuadForm3.cXX hQt
        rw [poly_eq_of_natDegree_le_two γ₁p hγ1p_deg, poly_eq_of_natDegree_le_two γ₂p hγ2p_deg,
          h0, h1, h2]
        simp only [map_mul]; ring
      have hc_eq : Polynomial.C (1 : K) * c₂ = Polynomial.C t⁻¹ * c₁ := by
        rw [hc1_fac, hc2_fac, hγ_eq]
        calc Polynomial.C 1 * (qt * γ₂p)
            = Polynomial.C t⁻¹ * Polynomial.C t * (qt * γ₂p) := by
              rw [← map_mul, inv_mul_cancel₀ ht_ne]
          _ = Polynomial.C t⁻¹ * (qt * (Polynomial.C t * γ₂p)) := by ring
      exact hc_not_prop 1 t⁻¹ one_ne_zero hc_eq
    · -- Subcase B2: pt.natDegree = 1.
      have hpt_deg1 : pt.natDegree = 1 := by omega
      have hα1p_deg0 : α₁p.natDegree = 0 := by
        have h := Polynomial.natDegree_mul hpt_ne hα1p_ne
        rw [← ha1_fac, hpt_deg1] at h; omega
      have hα2p_deg0 : α₂p.natDegree = 0 := by
        have h := Polynomial.natDegree_mul hpt_ne hα2p_ne
        rw [← ha2_fac, hpt_deg1] at h; omega
      have hα1p_C : α₁p = Polynomial.C (α₁p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hα1p_deg0
      have hα2p_C : α₂p = Polynomial.C (α₂p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hα2p_deg0
      have hα10_ne : α₁p.coeff 0 ≠ 0 := fun h => hα1p_ne (by rw [hα1p_C, h, map_zero])
      have hα20_ne : α₂p.coeff 0 ≠ 0 := fun h => hα2p_ne (by rw [hα2p_C, h, map_zero])
      -- Show qt.natDegree = 1 (if 0, then deg(γ₁p * pt) = 3 while deg(α₁p * qt) = 0, contradicting deg b₁ ≤ 2).
      have hqt_deg1 : qt.natDegree = 1 := by
        by_contra hne1
        have hqt_deg0 : qt.natDegree = 0 := by omega
        have hγ1_deg2 : γ₁p.natDegree = 2 := by
          have h := Polynomial.natDegree_mul hqt_ne hγ1p_ne
          rw [← hc1_fac, hc1_deg, hqt_deg0, zero_add] at h; omega
        have hterm1 : (α₁p * qt).natDegree = 0 := by
          rw [Polynomial.natDegree_mul hα1p_ne hqt_ne, hα1p_deg0, hqt_deg0]
        have hterm2 : (γ₁p * pt).natDegree = 3 := by
          rw [Polynomial.natDegree_mul hγ1p_ne hpt_ne, hγ1_deg2, hpt_deg1]
        have hb1_deg3 : b₁.natDegree = 3 := by
          rw [hb1_fac, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hterm2]
        omega
      -- Since qt ∣ X and qt.natDegree = 1, qt = C λ * X with λ ≠ 0.
      obtain ⟨wq, hwq⟩ := hqt_dvd_X
      have hwq_ne : wq ≠ 0 := right_ne_zero_of_mul (hwq ▸ Polynomial.X_ne_zero)
      have hwq_deg0 : wq.natDegree = 0 := by
        have h := Polynomial.natDegree_mul hqt_ne hwq_ne
        rw [← hwq, Polynomial.natDegree_X, hqt_deg1] at h; omega
      have hqt_0 : qt.coeff 0 = 0 := by
        have hev := congr_arg (Polynomial.eval 0) hwq
        simp only [Polynomial.eval_X, Polynomial.eval_mul] at hev
        have hwq_C : wq = Polynomial.C (wq.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hwq_deg0
        have hwq0_ne : wq.coeff 0 ≠ 0 := fun h => hwq_ne (by rw [hwq_C, h, map_zero])
        have h0 : qt.eval 0 = 0 := (mul_eq_zero.mp hev.symm).resolve_right (by
          rw [hwq_C, Polynomial.eval_C]; exact hwq0_ne)
        rwa [Polynomial.coeff_zero_eq_eval_zero]
      have hqt_1_ne : qt.coeff 1 ≠ 0 := by
        intro h0
        have hform := poly_eq_of_natDegree_le_one qt hqt_deg
        rw [hqt_0, h0, map_zero, zero_mul, add_zero] at hform
        exact hqt_ne hform
      -- Build the conic Q(X, Y, Z) = pt.1 * X Z + pt.0 * Y Z + qt.1 * X Y!
      let Q : QuadForm3 K :=
        { cXX := 0, cYY := 0, cZZ := 0,
          cYZ := pt.coeff 0, cXZ := pt.coeff 1, cXY := qt.coeff 1 }
      have hQ_nz : ¬ Q.IsZero := fun h => hqt_1_ne h.2.2.2.2.2
      have hQ_e0 : Q.eval (p e0) = 0 := by simp [Q, QuadForm3.eval, hpe0]
      have hQ_e1 : Q.eval (p e1) = 0 := by simp [Q, QuadForm3.eval, hpe1]
      have hQ_e2 : Q.eval (p e2) = 0 := by simp [Q, QuadForm3.eval, hpe2]
      have hpt_form := poly_eq_of_natDegree_le_one pt hpt_deg
      have hqt_form := poly_eq_of_natDegree_le_one qt hqt_deg
      -- For any u ∈ S', if Q(p u) ≠ 0 then the linear polynomial L = α₂0 * γ₁p - α₁0 * γ₂p vanishes at xcoord u.
      let L : Polynomial K := Polynomial.C (α₂p.coeff 0) * γ₁p - Polynomial.C (α₁p.coeff 0) * γ₂p
      have hγ1_deg1 : γ₁p.natDegree = 1 := by
        have h := Polynomial.natDegree_mul hqt_ne hγ1p_ne
        rw [← hc1_fac, hc1_deg, hqt_deg1] at h; omega
      have hγ2_deg1 : γ₂p.natDegree = 1 := by
        have h := Polynomial.natDegree_mul hqt_ne hγ2p_ne
        rw [← hc2_fac, hc2_deg, hqt_deg1] at h; omega
      have hL_deg : L.natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hL_ne : L ≠ 0 := by
        intro h0
        have heq : Polynomial.C (α₁p.coeff 0) * γ₂p = Polynomial.C (α₂p.coeff 0) * γ₁p :=
          (sub_eq_zero.mp h0).symm
        have hc_eq : Polynomial.C (α₁p.coeff 0) * c₂ = Polynomial.C (α₂p.coeff 0) * c₁ := by
          rw [hc1_fac, hc2_fac]
          calc Polynomial.C (α₁p.coeff 0) * (qt * γ₂p)
              = qt * (Polynomial.C (α₁p.coeff 0) * γ₂p) := by ring
            _ = qt * (Polynomial.C (α₂p.coeff 0) * γ₁p) := by rw [heq]
            _ = Polynomial.C (α₂p.coeff 0) * (qt * γ₁p) := by ring
        exact hc_not_prop (α₁p.coeff 0) (α₂p.coeff 0) hα10_ne hc_eq
      have hQ_or_L : ∀ u ∈ S', Q.eval (p u) = 0 ∨ L.eval (xcoord u) = 0 := by
        intro u hu
        by_cases hQu : Q.eval (p u) = 0
        · exact Or.inl hQu
        · right
          have hp1 := hp1_ne u hu
          have hlin_ne : pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u) ≠ 0 := by
            intro h0
            apply hQu
            have hptu : pt.eval (xcoord u) = pt.coeff 0 + pt.coeff 1 * xcoord u := by
              conv_lhs => rw [hpt_form]; simp
            have hqtu : qt.eval (xcoord u) = qt.coeff 1 * xcoord u := by
              conv_lhs => rw [hqt_form]; simp [hqt_0]
            rw [hptu, hqtu] at h0
            have hrel : Q.eval (p u) = p u 1 ^ 2 *
                ((pt.coeff 0 + pt.coeff 1 * xcoord u) * zcoord u + qt.coeff 1 * xcoord u) := by
              simp only [Q, QuadForm3.eval, xcoord, zcoord]
              field_simp [hp1]
              ring
            rw [hrel, h0, mul_zero]
          have hu_ne : u ≠ e0 ∧ u ≠ e2 := by
            simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact hu.2
          have h1 := hf1 u hu_ne.1 hu_ne.2
          have h2 := hf2 u hu_ne.1 hu_ne.2
          dsimp only at h1 h2
          change a₁.eval (xcoord u) * zcoord u ^ 2 + b₁.eval (xcoord u) * zcoord u +
            c₁.eval (xcoord u) = 0 at h1
          change a₂.eval (xcoord u) * zcoord u ^ 2 + b₂.eval (xcoord u) * zcoord u +
            c₂.eval (xcoord u) = 0 at h2
          rw [ha1_fac, hb1_fac, hc1_fac] at h1
          rw [ha2_fac, hb2_fac, hc2_fac] at h2
          simp only [Polynomial.eval_mul, Polynomial.eval_add] at h1 h2
          have hfac1 : α₁p.eval (xcoord u) * zcoord u + γ₁p.eval (xcoord u) = 0 :=
            (mul_eq_zero.mp (by linear_combination h1 :
              (pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u)) *
                (α₁p.eval (xcoord u) * zcoord u + γ₁p.eval (xcoord u)) = 0)).resolve_left hlin_ne
          have hfac2 : α₂p.eval (xcoord u) * zcoord u + γ₂p.eval (xcoord u) = 0 :=
            (mul_eq_zero.mp (by linear_combination h2 :
              (pt.eval (xcoord u) * zcoord u + qt.eval (xcoord u)) *
                (α₂p.eval (xcoord u) * zcoord u + γ₂p.eval (xcoord u)) = 0)).resolve_left hlin_ne
          rw [hα1p_C, Polynomial.eval_C] at hfac1
          rw [hα2p_C, Polynomial.eval_C] at hfac2
          simp only [L, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
          linear_combination α₂p.coeff 0 * hfac1 - α₁p.coeff 0 * hfac2
      -- At most 1 u ∈ S' has L.eval (xcoord u) = 0.
      let Bad : Finset α := S'.filter fun u => L.eval (xcoord u) = 0
      have hBad_card : Bad.card ≤ 1 := by
        have hsub : Bad.image xcoord ⊆ L.roots.toFinset := by
          intro y hy
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          exact Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hL_ne).mpr (Finset.mem_filter.mp hu).2)
        have hle := Finset.card_le_card hsub
        have hx_inj_bad : Set.InjOn xcoord Bad :=
          hx_inj.mono (by intro u hu; exact (Finset.mem_filter.mp hu).1)
        rw [Finset.card_image_of_injOn hx_inj_bad] at hle
        exact le_trans hle (le_trans (Multiset.toFinset_card_le _)
          (le_trans (Polynomial.card_roots' L) hL_deg))
      let Good : Finset α := insert e0 (insert e2 (S' \ Bad))
      have he2_not : e2 ∉ S' \ Bad := by simp [S']
      have he0_not : e0 ∉ insert e2 (S' \ Bad) := by simp [S', he02]
      have hGood_card : Fintype.card α - 2 ≤ Good.card := by
        have hsub : Bad ⊆ S' := Finset.filter_subset _ _
        rw [Finset.card_insert_of_notMem he0_not, Finset.card_insert_of_notMem he2_not,
          Finset.card_sdiff_of_subset hsub, hS'_card]
        omega
      refine ⟨Q, hQ_nz, hQ_e1, Good, hGood_card, ?_⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact hQ_e0
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact hQ_e2
        · obtain ⟨huS', huNB⟩ := Finset.mem_sdiff.mp hu2
          have hLu : L.eval (xcoord u) ≠ 0 :=
            fun h0 => huNB (Finset.mem_filter.mpr ⟨huS', h0⟩)
          exact (hQ_or_L u huS').resolve_right hLu

/-- **5-Point Universal Conic Upgrade**:
If for every point `w : α` of a planar arc of size `N ≥ 9`, there is a nonzero conic `Q_w`
vanishing at `w` and on at least `N - 2` points of `α`, then a SINGLE nonzero conic vanishes
on ALL points of `α`. -/
theorem planar_arc_universal_conic_of_pointwise_almost_conic {K α : Type*} [Field K]
    [Fintype α] [DecidableEq α]
    {p : α → Fin 3 → K} (hp : IsPlanarArc p)
    (hN : 9 ≤ Fintype.card α)
    (hall : ∀ w : α, ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ Q.eval (p w) = 0 ∧
      ∃ S : Finset α, Fintype.card α - 2 ≤ S.card ∧ ∀ u ∈ S, Q.eval (p u) = 0) :
    ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ ∀ u : α, Q.eval (p u) = 0 := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w₀⟩ := hne
  obtain ⟨Q₀, hQ₀_nz, _, S₀, hS₀_card, hS₀_van⟩ := hall w₀
  refine ⟨Q₀, hQ₀_nz, fun w => ?_⟩
  obtain ⟨Qw, hQw_nz, hQw_w, Sw, hSw_card, hSw_van⟩ := hall w
  have hinter : 5 ≤ (S₀ ∩ Sw).card := by
    have hu := Finset.card_union_add_card_inter S₀ Sw
    have hle : (S₀ ∪ Sw).card ≤ Fintype.card α := Finset.card_le_univ _
    omega
  obtain ⟨t, _, hQt⟩ := planar_arc_conic_unique_of_five hp hQ₀_nz hQw_nz hinter
    (fun u hu => hS₀_van u (Finset.mem_inter.mp hu).1)
    (fun u hu => hSw_van u (Finset.mem_inter.mp hu).2)
  rw [hQt]; simp only [QuadForm3.smul, QuadForm3.eval] at hQw_w ⊢; linear_combination t * hQw_w

/-!
## Section 3: Characteristic-3 Dimension-5 Ball–De Beule Cubic Pencil & Universal Conic Extraction

For a `[q + 2, 5]_q` MDS generator matrix `G : Matrix (Fin 5) ι K` over a finite field `K` with
`ringChar K = 3` and `10 ≤ |K|`, we apply `BallDeBeuleMDS.ball_de_beule_alternating_sum` at
`k = 5, p = 3, r = 2` (`A = ∅`, `|L| = 2`, `|Ω| = 1`, `|X| = |Y| = 2`) to build a cubic pencil
on the 2-point projection `π_L(ι \ L) ⊆ K³`, extract a universal conic via Section 2, and derive
a contradiction via Section 1.
-/

/-- Helper: determinant of a `5 × 5` matrix whose first two columns are `e₀, e₁` equals the
determinant of its bottom-right `3 × 3` submatrix. -/
private lemma det_fin5_of_first_two_cols_basis {K : Type*} [CommRing K]
    (N : Matrix (Fin 5) (Fin 5) K)
    (hcol0 : ∀ r : Fin 5, N r 0 = if r = 0 then 1 else 0)
    (hcol1 : ∀ r : Fin 5, N r 1 = if r = 1 then 1 else 0) :
    N.det = (Matrix.of fun i j : Fin 3 => N ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩).det := by
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin 5)]
  · simp only [Fin.val_zero, pow_zero, one_mul, hcol0 0, ↓reduceIte]
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, hcol1 1, ↓reduceIte]
      congr 1
    · intro i _ hi
      have hne1 : (Fin.succ i : Fin 5) ≠ 1 := by
        intro h; apply hi; ext
        have := congr_arg Fin.val h; simp at this; omega
      simp [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, hcol1, hne1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    simp [hcol0 i, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: given a `5`-column basis `e : Fin 5 → ι` of an MDS generator matrix `G`,
the projected map `p u = ![x u 2, x u 3, x u 4]` on `{u : ι // u ∉ {e 0, e 1}}` is a planar arc. -/
private lemma projected_isPlanarArc {K ι : Type*} [Field K] [DecidableEq ι]
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0)
    (e : Fin 5 → ι) (he : Function.Injective e) :
    let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
    let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
    let L : Finset ι := {e 0, e 1}
    IsPlanarArc (fun u : {u : ι // u ∉ L} => ![x u.1 2, x u.1 3, x u.1 4]) := by
  intro M x L a b c hab hac hbc
  have hM_det : M.det ≠ 0 := hG e he
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hx_e : ∀ j : Fin 5, x (e j) = Pi.single j 1 := by
    intro j
    have hMe : M.mulVec (Pi.single j 1) = fun r => G r (e j) := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [x]
    rw [← hMe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  let f : Fin 5 → ι := ![e 0, e 1, a.1, b.1, c.1]
  have ha0 : a.1 ≠ e 0 := fun h => a.2 (by simp [L, h])
  have ha1 : a.1 ≠ e 1 := fun h => a.2 (by simp [L, h])
  have hb0 : b.1 ≠ e 0 := fun h => b.2 (by simp [L, h])
  have hb1 : b.1 ≠ e 1 := fun h => b.2 (by simp [L, h])
  have hc0 : c.1 ≠ e 0 := fun h => c.2 (by simp [L, h])
  have hc1 : c.1 ≠ e 1 := fun h => c.2 (by simp [L, h])
  have he01 : e 0 ≠ e 1 := he.ne (by decide)
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  have hbc' : b.1 ≠ c.1 := fun h => hbc (Subtype.ext h)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals dsimp only [f] at hij
    all_goals first
      | exact absurd hij he01 | exact absurd hij.symm he01
      | exact absurd hij ha0 | exact absurd hij.symm ha0
      | exact absurd hij ha1 | exact absurd hij.symm ha1
      | exact absurd hij hb0 | exact absurd hij.symm hb0
      | exact absurd hij hb1 | exact absurd hij.symm hb1
      | exact absurd hij hc0 | exact absurd hij.symm hc0
      | exact absurd hij hc1 | exact absurd hij.symm hc1
      | exact absurd hij hab' | exact absurd hij.symm hab'
      | exact absurd hij hac' | exact absurd hij.symm hac'
      | exact absurd hij hbc' | exact absurd hij.symm hbc'
  have hdet_f : detCols G f ≠ 0 := hG f hf_inj
  let N : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r j => x (f j) r
  have hmul : (Matrix.of fun r j => G r (f j)) = M * N := by
    ext r j
    have h1 := congr_fun (hMx (f j)) r
    simpa [N, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm
  have hdet_eq : detCols G f = M.det * N.det := by
    change (Matrix.of fun r j => G r (f j)).det = M.det * N.det
    rw [hmul, Matrix.det_mul]
  have hN_det : N.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet_eq; exact hdet_f hdet_eq
  have hN_red : N.det = (Matrix.of fun i j : Fin 3 =>
      (![x (![a, b, c] j).1 2, x (![a, b, c] j).1 3, x (![a, b, c] j).1 4]) i).det := by
    rw [det_fin5_of_first_two_cols_basis N]
    · congr 1; ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro r; simp [N, f, hx_e 0, Pi.single_apply]
    · intro r; simp [N, f, hx_e 1, Pi.single_apply]
  rw [← hN_red]
  exact hN_det

/-- Helper: for a `[q + 2, 5]_q` MDS generator matrix `G` in characteristic `3` (`|K| ≥ 10`),
5 distinct columns `e : Fin 5 → ι`, and any `y1 ∉ {e 0, e 1, e 2, e 3, e 4}`, Ball–De Beule's
alternating-sum identity at `k = 5, p = 3, r = 2` yields a cubic `a(x) z² + b(x) z + c(x) = 0`
vanishing on all affine points of `α \ {e 2, e 4}`. -/
private lemma char3_dim5_single_cubic {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0)
    (e : Fin 5 → ι) (he : Function.Injective e) :
    let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
    let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
    let L : Finset ι := {e 0, e 1}
    let α := {u : ι // u ∉ L}
    let p : α → Fin 3 → K := fun u => ![x u.1 2, x u.1 3, x u.1 4]
    let x0a : α := ⟨e 2, by simp [L, he.ne (by decide : (2 : Fin 5) ≠ 0), he.ne (by decide : (2 : Fin 5) ≠ 1)]⟩
    let x1a : α := ⟨e 3, by simp [L, he.ne (by decide : (3 : Fin 5) ≠ 0), he.ne (by decide : (3 : Fin 5) ≠ 1)]⟩
    let y0a : α := ⟨e 4, by simp [L, he.ne (by decide : (4 : Fin 5) ≠ 0), he.ne (by decide : (4 : Fin 5) ≠ 1)]⟩
    ∀ (y1 : α), y1 ≠ x0a → y1 ≠ x1a → y1 ≠ y0a →
      let av := p y1 0
      let bv := p y1 1
      let cv := p y1 2
      av ≠ 0 ∧ bv ≠ 0 ∧ cv ≠ 0 ∧
      ∃ (aP bP cP : Polynomial K) (κ : K),
        aP.natDegree ≤ 1 ∧ aP.eval 0 ≠ 0 ∧ bP.natDegree ≤ 2 ∧ κ ≠ 0 ∧
        cP = Polynomial.C κ * Polynomial.X * (Polynomial.C bv * Polynomial.X - Polynomial.C av) ∧
        ∀ u : α, u ≠ x0a → u ≠ y0a →
          let xv := p u 0 / p u 1
          let zv := p u 2 / p u 1
          aP.eval xv * zv ^ 2 + bP.eval xv * zv + cP.eval xv = 0 := by
  intro M x L α p x0a x1a y0a y1 hy1_x0 hy1_x1 hy1_y0 av bv cv
  have hM_det : M.det ≠ 0 := hG e he
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hx_e : ∀ j : Fin 5, x (e j) = Pi.single j 1 := by
    intro j
    have hMe : M.mulVec (Pi.single j 1) = fun r => G r (e j) := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [x]
    rw [← hMe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  have hp_arc : IsPlanarArc p := projected_isPlanarArc G hG e he
  have hL_card : L.card = 2 := Finset.card_pair (he.ne (by decide))
  have hα_card : Fintype.card α = Fintype.card K := by
    have h1 : Fintype.card α = (Finset.univ \ L).card := by
      rw [Fintype.card_subtype]
      congr 1; ext u; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hL_card]
    omega
  have hα_ge10 : 10 ≤ Fintype.card α := by omega
  have hx01 : x0a ≠ x1a := fun h => he.ne (by decide : (2 : Fin 5) ≠ 3) (congr_arg Subtype.val h)
  have hx0y0 : x0a ≠ y0a := fun h => he.ne (by decide : (2 : Fin 5) ≠ 4) (congr_arg Subtype.val h)
  have hx1y0 : x1a ≠ y0a := fun h => he.ne (by decide : (3 : Fin 5) ≠ 4) (congr_arg Subtype.val h)
  have hpx0 : p x0a = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [p, x0a, hx_e 2]
  have hpx1 : p x1a = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [p, x1a, hx_e 3]
  have hpy0 : p y0a = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [p, y0a, hx_e 4]
  -- Helper: detH expansion in the e-basis.
  have hdetH_exp : ∀ (H : Finset ι) (hH : H.card = 4) (u : ι),
      detH G H hH u = ∑ j : Fin 5, x u j * detH G H hH (e j) := by
    intro H hH u
    let S5 : Finset ι := Finset.univ.image e
    let αe : ι → K := fun w => if h : ∃ j : Fin 5, e j = w then x u (Classical.choose h) else 0
    have hαe_e : ∀ j : Fin 5, αe (e j) = x u j := by
      intro j
      have hex : ∃ j' : Fin 5, e j' = e j := ⟨j, rfl⟩
      simp only [αe, hex, ↓reduceDIte]
      have hch := he (Classical.choose_spec hex)
      rw [hch]
    have hexp : ∀ i : Fin 5, G i u = ∑ w ∈ S5, αe w * G i w := by
      intro i
      rw [Finset.sum_image (fun a _ b _ hab => he hab)]
      have h1 := congr_fun (hMx u) i
      rw [← h1]
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hαe_e j, mul_comm]
    rw [detH_eq_sum_of_col_expansion (by decide : 2 ≤ 5) G H hH u S5 αe hexp,
      Finset.sum_image (fun a _ b _ hab => he hab)]
    refine Finset.sum_congr rfl fun j _ => by rw [hαe_e j]
  have hav : av ≠ 0 := by
    intro h0
    have hdet := hp_arc y1 x1a y0a hy1_x1 hy1_y0 hx1y0
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![y1, x1a, y0a] j) i).det = av := by
      rw [Matrix.det_fin_three]; simp [hpx1, hpy0, av]
    exact hdet (hcalc.trans h0)
  have hbv : bv ≠ 0 := by
    intro h0
    have hdet := hp_arc x0a y1 y0a hy1_x0.symm hx0y0 hy1_y0
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![x0a, y1, y0a] j) i).det = bv := by
      rw [Matrix.det_fin_three]; simp [hpx0, hpy0, bv]
    exact hdet (hcalc.trans h0)
  have hcv : cv ≠ 0 := by
    intro h0
    have hdet := hp_arc x0a x1a y1 hx01 hy1_x0.symm hy1_x1.symm
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![x0a, x1a, y1] j) i).det = cv := by
      rw [Matrix.det_fin_three]; simp [hpx0, hpx1, cv]
    exact hdet (hcalc.trans h0)
  refine ⟨hav, hbv, hcv, ?_⟩
  -- Define the 4 hyperplanes H00, H10, H01, H11 of size 4.
  let xf : ℕ → ι := fun i => if i = 0 then e 2 else e 3
  let yf : ℕ → ι := fun i => if i = 0 then e 4 else y1.1
  let Xset : Finset ι := {e 2, e 3}
  let Yset : Finset ι := {e 4, y1.1}
  have hy1_e0 : y1.1 ≠ e 0 := fun h => y1.2 (by simp [L, h])
  have hy1_e1 : y1.1 ≠ e 1 := fun h => y1.2 (by simp [L, h])
  have hy1_e2 : y1.1 ≠ e 2 := fun h => hy1_x0 (Subtype.ext h)
  have hy1_e3 : y1.1 ≠ e 3 := fun h => hy1_x1 (Subtype.ext h)
  have hy1_e4 : y1.1 ≠ e 4 := fun h => hy1_y0 (Subtype.ext h)
  have hX_img : (Finset.range 2).image xf = Xset := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range, Xset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [xf]
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  have hY_img : (Finset.range 2).image yf = Yset := by
    ext w
    simp only [Finset.mem_image, Finset.mem_range, Yset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp [yf]
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
  have hxf_inj : Set.InjOn xf (Finset.range 2 : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp [xf, hi0, hj0] at hij; exact absurd hij (he.ne (by decide))
    · simp [xf, hi0, hj0] at hij; exact absurd hij.symm (he.ne (by decide))
    · omega
  have hyf_inj : Set.InjOn yf (Finset.range 2 : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp [yf, hi0, hj0] at hij; exact absurd hij.symm hy1_e4
    · simp [yf, hi0, hj0] at hij; exact absurd hij hy1_e4
    · omega
  let H00 : Finset ι := L ∪ {e 2, e 3}
  let H10 : Finset ι := L ∪ {e 4, e 3}
  let H01 : Finset ι := L ∪ {e 2, y1.1}
  let H11 : Finset ι := L ∪ {e 4, y1.1}
  have hH00_card : H00.card = 4 := by
    rw [Finset.card_union_of_disjoint]
    · rw [hL_card, Finset.card_pair (he.ne (by decide))]
    · simp [L, Finset.disjoint_left, he.ne (by decide : (0 : Fin 5) ≠ 2),
        he.ne (by decide : (0 : Fin 5) ≠ 3), he.ne (by decide : (1 : Fin 5) ≠ 2),
        he.ne (by decide : (1 : Fin 5) ≠ 3)]
  have hH10_card : H10.card = 4 := by
    rw [Finset.card_union_of_disjoint]
    · rw [hL_card, Finset.card_pair (he.ne (by decide))]
    · simp [L, Finset.disjoint_left, he.ne (by decide : (0 : Fin 5) ≠ 4),
        he.ne (by decide : (0 : Fin 5) ≠ 3), he.ne (by decide : (1 : Fin 5) ≠ 4),
        he.ne (by decide : (1 : Fin 5) ≠ 3)]
  have hH01_card : H01.card = 4 := by
    rw [Finset.card_union_of_disjoint]
    · rw [hL_card, Finset.card_pair hy1_e2.symm]
    · simp [L, Finset.disjoint_left, he.ne (by decide : (0 : Fin 5) ≠ 2),
        he.ne (by decide : (1 : Fin 5) ≠ 2), hy1_e0.symm, hy1_e1.symm]
  have hH11_card : H11.card = 4 := by
    rw [Finset.card_union_of_disjoint]
    · rw [hL_card, Finset.card_pair hy1_e4.symm]
    · simp [L, Finset.disjoint_left, he.ne (by decide : (0 : Fin 5) ≠ 4),
        he.ne (by decide : (1 : Fin 5) ≠ 4), hy1_e0.symm, hy1_e1.symm]
  -- Linear formulas for detH on H00, H10, H01, H11!
  let μ00 : K := detH G H00 hH00_card (e 4)
  let μ10 : K := detH G H10 hH10_card (e 2)
  let μ01 : K := detH G H01 hH01_card (e 3) / cv
  let μ11 : K := detH G H11 hH11_card (e 2) / bv
  have hμ00_ne : μ00 ≠ 0 := hG _ (colsH_injective H00 hH00_card (e 4) (by
    simp [H00, L, he.ne (by decide : (4 : Fin 5) ≠ 0), he.ne (by decide : (4 : Fin 5) ≠ 1),
      he.ne (by decide : (4 : Fin 5) ≠ 2), he.ne (by decide : (4 : Fin 5) ≠ 3)]))
  have hμ10_ne : μ10 ≠ 0 := hG _ (colsH_injective H10 hH10_card (e 2) (by
    simp [H10, L, he.ne (by decide : (2 : Fin 5) ≠ 0), he.ne (by decide : (2 : Fin 5) ≠ 1),
      he.ne (by decide : (2 : Fin 5) ≠ 4), he.ne (by decide : (2 : Fin 5) ≠ 3)]))
  have hμ01_ne : μ01 ≠ 0 := div_ne_zero (hG _ (colsH_injective H01 hH01_card (e 3) (by
    simp [H01, L, he.ne (by decide : (3 : Fin 5) ≠ 0), he.ne (by decide : (3 : Fin 5) ≠ 1),
      he.ne (by decide : (3 : Fin 5) ≠ 2), hy1_e3.symm]))) hcv
  have hμ11_ne : μ11 ≠ 0 := div_ne_zero (hG _ (colsH_injective H11 hH11_card (e 2) (by
    simp [H11, L, he.ne (by decide : (2 : Fin 5) ≠ 0), he.ne (by decide : (2 : Fin 5) ≠ 1),
      he.ne (by decide : (2 : Fin 5) ≠ 4), hy1_e2.symm]))) hbv
  have hdet00 : ∀ u : α, detH G H00 hH00_card u.1 = μ00 * p u 2 := by
    intro u
    rw [hdetH_exp H00 hH00_card u.1, Fin.sum_univ_five]
    have h0 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H00 hH00_card (e 0) (by simp [H00, L])
    have h1 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H00 hH00_card (e 1) (by simp [H00, L])
    have h2 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H00 hH00_card (e 2) (by simp [H00])
    have h3 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H00 hH00_card (e 3) (by simp [H00])
    simp [h0, h1, h2, h3, μ00, p, mul_comm]
  have hdet10 : ∀ u : α, detH G H10 hH10_card u.1 = μ10 * p u 0 := by
    intro u
    rw [hdetH_exp H10 hH10_card u.1, Fin.sum_univ_five]
    have h0 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H10 hH10_card (e 0) (by simp [H10, L])
    have h1 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H10 hH10_card (e 1) (by simp [H10, L])
    have h3 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H10 hH10_card (e 3) (by simp [H10])
    have h4 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H10 hH10_card (e 4) (by simp [H10])
    simp [h0, h1, h3, h4, μ10, p, mul_comm]
  have hdet01 : ∀ u : α, detH G H01 hH01_card u.1 = μ01 * (cv * p u 1 - bv * p u 2) := by
    intro u
    have h0 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H01 hH01_card (e 0) (by simp [H01, L])
    have h1 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H01 hH01_card (e 1) (by simp [H01, L])
    have h2 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H01 hH01_card (e 2) (by simp [H01])
    have hy1_zero : detH G H01 hH01_card y1.1 = 0 :=
      detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H01 hH01_card y1.1 (by simp [H01])
    have hy1_exp := hdetH_exp H01 hH01_card y1.1
    rw [hy1_zero, Fin.sum_univ_five, h0, h1, h2] at hy1_exp
    have hrel_y1 : bv * detH G H01 hH01_card (e 3) + cv * detH G H01 hH01_card (e 4) = 0 := by
      simpa [bv, cv, p] using hy1_exp.symm
    rw [hdetH_exp H01 hH01_card u.1, Fin.sum_univ_five, h0, h1, h2]
    have hu_exp : x u.1 3 * detH G H01 hH01_card (e 3) + x u.1 4 * detH G H01 hH01_card (e 4) =
        μ01 * (cv * p u 1 - bv * p u 2) := by
      have hp1 : p u 1 = x u.1 3 := rfl
      have hp2 : p u 2 = x u.1 4 := rfl
      rw [hp1, hp2]
      dsimp only [μ01]
      field_simp [hcv]
      linear_combination x u.1 4 * hrel_y1
    simpa using hu_exp
  have hdet11 : ∀ u : α, detH G H11 hH11_card u.1 = μ11 * (bv * p u 0 - av * p u 1) := by
    intro u
    have h0 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H11 hH11_card (e 0) (by simp [H11, L])
    have h1 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H11 hH11_card (e 1) (by simp [H11, L])
    have h4 := detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H11 hH11_card (e 4) (by simp [H11])
    have hy1_zero : detH G H11 hH11_card y1.1 = 0 :=
      detH_eq_zero_of_mem (by decide : 2 ≤ 5) G H11 hH11_card y1.1 (by simp [H11])
    have hy1_exp := hdetH_exp H11 hH11_card y1.1
    rw [hy1_zero, Fin.sum_univ_five, h0, h1, h4] at hy1_exp
    have hrel_y1 : av * detH G H11 hH11_card (e 2) + bv * detH G H11 hH11_card (e 3) = 0 := by
      simpa [av, bv, p] using hy1_exp.symm
    rw [hdetH_exp H11 hH11_card u.1, Fin.sum_univ_five, h0, h1, h4]
    have hu_exp : x u.1 2 * detH G H11 hH11_card (e 2) + x u.1 3 * detH G H11 hH11_card (e 3) =
        μ11 * (bv * p u 0 - av * p u 1) := by
      simp only [μ11, p, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hbv]
      linear_combination x u.1 3 * hrel_y1
    simpa using hu_exp
  -- Define the 4 nonzero Ball–De Beule coefficients C_ij (independent of u) and D_ij = C_ij / μ_ij.
  let U0 : Finset ι := L ∪ Xset ∪ Yset
  let C00 : K := ballWeight G U0 H00
  let C10 : K := ballWeight G U0 H10
  let C01 : K := ballWeight G U0 H01
  let C11 : K := ballWeight G U0 H11
  have hC00_ne : C00 ≠ 0 := ballWeight_ne_zero G hG U0 H00 hH00_card
  have hC10_ne : C10 ≠ 0 := ballWeight_ne_zero G hG U0 H10 hH10_card
  have hC01_ne : C01 ≠ 0 := ballWeight_ne_zero G hG U0 H01 hH01_card
  have hC11_ne : C11 ≠ 0 := ballWeight_ne_zero G hG U0 H11 hH11_card
  let D00 : K := C00 * μ00⁻¹
  let D10 : K := C10 * μ10⁻¹
  let D01 : K := C01 * μ01⁻¹
  let D11 : K := C11 * μ11⁻¹
  have hD00_ne : D00 ≠ 0 := mul_ne_zero hC00_ne (inv_ne_zero hμ00_ne)
  have hD10_ne : D10 ≠ 0 := mul_ne_zero hC10_ne (inv_ne_zero hμ10_ne)
  -- Helper: for any H ∈ {H00, H10, H01, H11} and u ∉ U0,
  -- ballWeight G (L ∪ {u} ∪ Xset ∪ Yset) H = ballWeight G U0 H * (detH G H hH u)⁻¹.
  have hbw_split : ∀ (H : Finset ι) (hH : H.card = 4) (u : ι),
      H ⊆ U0 → u ∉ U0 →
      ballWeight G (L ∪ {u} ∪ Xset ∪ Yset) H = ballWeight G U0 H * (detH G H hH u)⁻¹ := by
    intro H hH u hHU0 huU0
    have huH : u ∉ H := fun h => huU0 (hHU0 h)
    have hsdiff : (L ∪ {u} ∪ Xset ∪ Yset) \ H = insert u (U0 \ H) := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, U0]
      constructor
      · rintro ⟨(((h | rfl) | h) | h), hnw⟩
        · exact Or.inr ⟨Or.inl (Or.inl h), hnw⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Or.inl (Or.inr h), hnw⟩
        · exact Or.inr ⟨Or.inr h, hnw⟩
      · rintro (rfl | ⟨((h | h) | h), hnw⟩)
        · exact ⟨Or.inl (Or.inl (Or.inr rfl)), huH⟩
        · exact ⟨Or.inl (Or.inl (Or.inl h)), hnw⟩
        · exact ⟨Or.inl (Or.inr h), hnw⟩
        · exact ⟨Or.inr h, hnw⟩
    have hu_not_sdiff : u ∉ U0 \ H := fun h => huU0 (Finset.mem_sdiff.mp h).1
    simp only [ballWeight, hH, ↓reduceDIte]
    rw [hsdiff, Finset.prod_insert hu_not_sdiff]
    simp only [mul_inv]
    ring
  -- Homogeneous cubic relation for ALL u : α with u ≠ x0a and u ≠ y0a!
  have hhom_van : ∀ u : α, u ≠ x0a → u ≠ y0a →
      let Xv := p u 0; let Yv := p u 1; let Zv := p u 2
      D00 * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) -
      D10 * Zv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) -
      D01 * Zv * Xv * (bv * Xv - av * Yv) +
      D11 * Zv * Xv * (cv * Yv - bv * Zv) = 0 := by
    intro u hu_x0 hu_y0 Xv Yv Zv
    by_cases hu_x1 : u = x1a
    · subst hu_x1
      have hX0 : Xv = 0 := by simp [Xv, hpx1]
      have hZ0 : Zv = 0 := by simp [Zv, hpx1]
      rw [hX0, hZ0]; ring
    · by_cases hu_y1 : u = y1
      · subst hu_y1
        have h1 : cv * Yv - bv * Zv = 0 := by dsimp only [Yv, Zv, bv, cv]; ring
        have h2 : bv * Xv - av * Yv = 0 := by dsimp only [Xv, Yv, av, bv]; ring
        rw [h1, h2]; ring
      · -- Generic u ∉ U0: apply ball_de_beule_alternating_sum at k = 5, p = 3, r = 2!
        have huU0 : u.1 ∉ U0 := by
          simp only [U0, Xset, Yset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          refine ⟨⟨u.2, fun h => hu_x0 (Subtype.ext h), fun h => hu_x1 (Subtype.ext h)⟩,
            fun h => hu_y0 (Subtype.ext h), fun h => hu_y1 (Subtype.ext h)⟩
        have h41 := ball_de_beule_alternating_sum G hG hN (by rw [hchar]; omega) (by omega)
          xf yf 2 (by rw [hchar])
          ∅ L {u.1} hxf_inj hyf_inj
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
          (Finset.disjoint_singleton_right.mpr u.2)
          (by rw [hX_img]; simp [L, Xset, Finset.disjoint_left,
            he.ne (by decide : (0 : Fin 5) ≠ 2), he.ne (by decide : (0 : Fin 5) ≠ 3),
            he.ne (by decide : (1 : Fin 5) ≠ 2), he.ne (by decide : (1 : Fin 5) ≠ 3)])
          (by rw [hY_img]; simp [L, Yset, Finset.disjoint_left,
            he.ne (by decide : (0 : Fin 5) ≠ 4), he.ne (by decide : (1 : Fin 5) ≠ 4),
            hy1_e0.symm, hy1_e1.symm])
          (by rw [hX_img]; exact Finset.disjoint_singleton_left.mpr (by
            simp only [Xset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hu_x0 (Subtype.ext h), fun h => hu_x1 (Subtype.ext h)⟩))
          (by rw [hY_img]; exact Finset.disjoint_singleton_left.mpr (by
            simp only [Yset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hu_y0 (Subtype.ext h), fun h => hu_y1 (Subtype.ext h)⟩))
          (by rw [hX_img, hY_img]; simp [Xset, Yset, Finset.disjoint_left,
            he.ne (by decide : (2 : Fin 5) ≠ 4), he.ne (by decide : (3 : Fin 5) ≠ 4),
            hy1_e2.symm, hy1_e3.symm])
          (by rw [hchar]; simp) (by rw [hL_card]) (by rw [hchar]; simp)
        rw [show 5 - ringChar K - 2 = 0 from by rw [hchar], Finset.powersetCard_zero,
          Finset.sum_singleton, Finset.sdiff_empty, Finset.empty_union, hX_img, hY_img] at h41
        -- Expand the 4-element sum over τ ∈ (Finset.range 2).powerset!
        have hpow2 : (Finset.range 2).powerset = {∅, {0}, {1}, {0, 1}} := by decide
        rw [hpow2] at h41
        have hsum4 : (∑ τ ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)),
            (-1 : K) ^ τ.card *
              ballWeight G (L ∪ {u.1} ∪ Xset ∪ Yset)
                (L ∪ ((Finset.range 2 \ τ).image xf) ∪ (τ.image yf))) =
            ballWeight G (L ∪ {u.1} ∪ Xset ∪ Yset) H00 -
            ballWeight G (L ∪ {u.1} ∪ Xset ∪ Yset) H10 -
            ballWeight G (L ∪ {u.1} ∪ Xset ∪ Yset) H01 +
            ballWeight G (L ∪ {u.1} ∪ Xset ∪ Yset) H11 := by
          have h1 : (L ∪ ((Finset.range 2 \ ∅).image xf) ∪ ((∅ : Finset ℕ).image yf)) = H00 := by
            rw [Finset.sdiff_empty, hX_img, Finset.image_empty, Finset.union_empty]
          have h2 : (L ∪ ((Finset.range 2 \ {0}).image xf) ∪ (({0} : Finset ℕ).image yf)) = H10 := by
            ext w; simp only [H10, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
              Finset.mem_range, Finset.mem_singleton, Finset.mem_insert, xf, yf]
            constructor
            · rintro ((h | ⟨i, ⟨hi, hi0⟩, rfl⟩) | ⟨i, rfl, rfl⟩)
              · exact Or.inl h
              · have : i = 1 := by omega
                subst this; simp
              · simp
            · rintro (h | (rfl | rfl))
              · exact Or.inl (Or.inl h)
              · exact Or.inr ⟨0, rfl, rfl⟩
              · exact Or.inl (Or.inr ⟨1, ⟨by omega, by omega⟩, rfl⟩)
          have h3 : (L ∪ ((Finset.range 2 \ {1}).image xf) ∪ (({1} : Finset ℕ).image yf)) = H01 := by
            ext w; simp only [H01, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
              Finset.mem_range, Finset.mem_singleton, Finset.mem_insert, xf, yf]
            constructor
            · rintro ((h | ⟨i, ⟨hi, hi1⟩, rfl⟩) | ⟨i, rfl, rfl⟩)
              · exact Or.inl h
              · have : i = 0 := by omega
                subst this; simp
              · simp
            · rintro (h | (rfl | rfl))
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨0, ⟨by omega, by omega⟩, rfl⟩)
              · exact Or.inr ⟨1, rfl, rfl⟩
          have h4 : (L ∪ ((Finset.range 2 \ {0, 1}).image xf) ∪ (({0, 1} : Finset ℕ).image yf)) = H11 := by
            ext w; simp only [H11, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
              Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, xf, yf]
            constructor
            · rintro ((h | ⟨i, ⟨hi, hi01⟩, rfl⟩) | ⟨i, (rfl | rfl), rfl⟩)
              · exact Or.inl h
              · omega
              · simp
              · simp
            · rintro (h | (rfl | rfl))
              · exact Or.inl (Or.inl h)
              · exact Or.inr ⟨0, Or.inl rfl, rfl⟩
              · exact Or.inr ⟨1, Or.inr rfl, rfl⟩
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
              Finset.sum_insert (by decide), Finset.sum_singleton,
              h1, h2, h3, h4]
          have hc0 : (∅ : Finset ℕ).card = 0 := rfl
          have hc1 : ({0} : Finset ℕ).card = 1 := rfl
          have hc2 : ({1} : Finset ℕ).card = 1 := rfl
          have hc3 : ({0, 1} : Finset ℕ).card = 2 := by decide
          rw [hc0, hc1, hc2, hc3]
          ring
        rw [hsum4] at h41
        have hH00_sub : H00 ⊆ U0 := fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        have hH10_sub : H10 ⊆ U0 := fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · rcases Finset.mem_insert.mp h with rfl | h3
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp h3]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hH01_sub : H01 ⊆ U0 := fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · rcases Finset.mem_insert.mp h with rfl | hy
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            · rw [Finset.mem_singleton.mp hy]
              exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hH11_sub : H11 ⊆ U0 := fun w hw => by
          rcases Finset.mem_union.mp hw with h | h
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
          · exact Finset.mem_union_right _ h
        rw [hbw_split H00 hH00_card u.1 hH00_sub huU0,
            hbw_split H10 hH10_card u.1 hH10_sub huU0,
            hbw_split H01 hH01_card u.1 hH01_sub huU0,
            hbw_split H11 hH11_card u.1 hH11_sub huU0] at h41
        rw [hdet00 u, hdet10 u, hdet01 u, hdet11 u] at h41
        -- Each of the 4 denominators Zv, Xv, cv*Yv - bv*Zv, bv*Xv - av*Yv is nonzero for generic u!
        have hZv_ne : Zv ≠ 0 := by
          have h : detH G H00 hH00_card u.1 ≠ 0 := hG _ (colsH_injective H00 hH00_card u.1 (fun h => huU0 (hH00_sub h)))
          rw [hdet00 u] at h; exact right_ne_zero_of_mul h
        have hXv_ne : Xv ≠ 0 := by
          have h : detH G H10 hH10_card u.1 ≠ 0 := hG _ (colsH_injective H10 hH10_card u.1 (fun h => huU0 (hH10_sub h)))
          rw [hdet10 u] at h; exact right_ne_zero_of_mul h
        have hF01_ne : cv * Yv - bv * Zv ≠ 0 := by
          have h : detH G H01 hH01_card u.1 ≠ 0 := hG _ (colsH_injective H01 hH01_card u.1 (fun h => huU0 (hH01_sub h)))
          rw [hdet01 u] at h; exact right_ne_zero_of_mul h
        have hF11_ne : bv * Xv - av * Yv ≠ 0 := by
          have h : detH G H11 hH11_card u.1 ≠ 0 := hG _ (colsH_injective H11 hH11_card u.1 (fun h => huU0 (hH11_sub h)))
          rw [hdet11 u] at h; exact right_ne_zero_of_mul h
        have hclear : (D00 * Zv⁻¹ - D10 * Xv⁻¹ - D01 * (cv * Yv - bv * Zv)⁻¹ +
            D11 * (bv * Xv - av * Yv)⁻¹) = 0 := by
          dsimp only [D00, D10, D01, D11, C00, C10, C01, C11, Xv, Yv, Zv] at h41 ⊢
          simp only [mul_inv] at h41
          linear_combination h41
        have hmul := congr_arg (· * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv))) hclear
        rw [zero_mul] at hmul
        have h1 : D00 * Zv⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv)) =
            D00 * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by
          calc D00 * Zv⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv))
              = D00 * (Zv⁻¹ * Zv) * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by ring
            _ = D00 * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by
              rw [inv_mul_cancel₀ hZv_ne, mul_one]
        have h2 : D10 * Xv⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv)) =
            D10 * Zv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by
          calc D10 * Xv⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv))
              = D10 * (Xv⁻¹ * Xv) * Zv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by ring
            _ = D10 * Zv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv) := by
              rw [inv_mul_cancel₀ hXv_ne, mul_one]
        have h3 : D01 * (cv * Yv - bv * Zv)⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv)) =
            D01 * Zv * Xv * (bv * Xv - av * Yv) := by
          calc D01 * (cv * Yv - bv * Zv)⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv))
              = D01 * ((cv * Yv - bv * Zv)⁻¹ * (cv * Yv - bv * Zv)) * Zv * Xv * (bv * Xv - av * Yv) := by ring
            _ = D01 * Zv * Xv * (bv * Xv - av * Yv) := by
              rw [inv_mul_cancel₀ hF01_ne, mul_one]
        have h4 : D11 * (bv * Xv - av * Yv)⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv)) =
            D11 * Zv * Xv * (cv * Yv - bv * Zv) := by
          calc D11 * (bv * Xv - av * Yv)⁻¹ * (Zv * Xv * (cv * Yv - bv * Zv) * (bv * Xv - av * Yv))
              = D11 * ((bv * Xv - av * Yv)⁻¹ * (bv * Xv - av * Yv)) * Zv * Xv * (cv * Yv - bv * Zv) := by ring
            _ = D11 * Zv * Xv * (cv * Yv - bv * Zv) := by
              rw [inv_mul_cancel₀ hF11_ne, mul_one]
        linear_combination hmul - h1 + h2 + h3 - h4
  -- Package as polynomials aP, bP, cP in Polynomial K!
  let aP : Polynomial K :=
    Polynomial.C (D10 * bv ^ 2 - D11 * bv) * Polynomial.X - Polynomial.C (D10 * av * bv)
  let bP : Polynomial K :=
    Polynomial.C (-D00 * bv ^ 2 - D01 * bv) * Polynomial.X ^ 2 +
    Polynomial.C (D00 * av * bv - D10 * cv * bv + D01 * av + D11 * cv) * Polynomial.X +
    Polynomial.C (D10 * cv * av)
  let cP : Polynomial K :=
    Polynomial.C (D00 * cv) * Polynomial.X * (Polynomial.C bv * Polynomial.X - Polynomial.C av)
  refine ⟨aP, bP, cP, D00 * cv, ?_, ?_, ?_, mul_ne_zero hD00_ne hcv, rfl, ?_⟩
  · -- aP.natDegree ≤ 1
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · -- aP.eval 0 ≠ 0
    simp only [aP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hD10_ne hav) hbv
  · -- bP.natDegree ≤ 2
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · -- Vanishing on all u ∈ α \ {x0a, y0a}
    intro u hu_x0 hu_y0
    have hp1 : p u 1 ≠ 0 := by
      intro h0
      have hdet := hp_arc x0a y0a u hx0y0 hu_x0.symm hu_y0.symm
      have hcalc : (Matrix.of fun i j : Fin 3 => p (![x0a, y0a, u] j) i).det = -p u 1 := by
        rw [Matrix.det_fin_three]; simp [hpx0, hpy0]
      rw [hcalc, h0, neg_zero] at hdet; exact hdet rfl
    have hh := hhom_van u hu_x0 hu_y0
    dsimp only at hh ⊢
    simp only [aP, bP, cP, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hdiv := congr_arg (· / p u 1 ^ 3) hh
    rw [zero_div] at hdiv
    rw [← hdiv]
    field_simp [hp1]
    ring

/-- **Pointwise Almost-Conic Extraction in Characteristic 3, Dimension 5**:
Given a `[q + 2, 5]_q` MDS generator matrix `G` over `K` (`ringChar K = 3`, `10 ≤ |K|`) and
any 5 distinct columns `e : Fin 5 → ι`, in the projected coordinates `p u = ![x u 2, x u 3, x u 4]`
on `α = {u : ι // u ∉ {e 0, e 1}}`, there is a nonzero conic `Q` vanishing at `e 3` and on at
least `q - 2` points of `α`. -/
private theorem char3_dim5_pointwise_almost_conic {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0)
    (e : Fin 5 → ι) (he : Function.Injective e) :
    let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
    let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
    let L : Finset ι := {e 0, e 1}
    let α := {u : ι // u ∉ L}
    let p : α → Fin 3 → K := fun u => ![x u.1 2, x u.1 3, x u.1 4]
    ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ Q.eval ![x (e 3) 2, x (e 3) 3, x (e 3) 4] = 0 ∧
      ∃ S : Finset α, Fintype.card α - 2 ≤ S.card ∧ ∀ u ∈ S, Q.eval (p u) = 0 := by
  intro M x L α p
  have hM_det : M.det ≠ 0 := hG e he
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hx_e : ∀ j : Fin 5, x (e j) = Pi.single j 1 := by
    intro j
    have hMe : M.mulVec (Pi.single j 1) = fun r => G r (e j) := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [x]
    rw [← hMe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  have hp_arc : IsPlanarArc p := projected_isPlanarArc G hG e he
  have hL_card : L.card = 2 := Finset.card_pair (he.ne (by decide))
  have hα_card : Fintype.card α = Fintype.card K := by
    have h1 : Fintype.card α = (Finset.univ \ L).card := by
      rw [Fintype.card_subtype]
      congr 1; ext u; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hL_card]
    omega
  have hα_ge10 : 10 ≤ Fintype.card α := by omega
  let x0a : α := ⟨e 2, by simp [L, he.ne (by decide : (2 : Fin 5) ≠ 0), he.ne (by decide : (2 : Fin 5) ≠ 1)]⟩
  let x1a : α := ⟨e 3, by simp [L, he.ne (by decide : (3 : Fin 5) ≠ 0), he.ne (by decide : (3 : Fin 5) ≠ 1)]⟩
  let y0a : α := ⟨e 4, by simp [L, he.ne (by decide : (4 : Fin 5) ≠ 0), he.ne (by decide : (4 : Fin 5) ≠ 1)]⟩
  have hx01 : x0a ≠ x1a := fun h => he.ne (by decide : (2 : Fin 5) ≠ 3) (congr_arg Subtype.val h)
  have hx0y0 : x0a ≠ y0a := fun h => he.ne (by decide : (2 : Fin 5) ≠ 4) (congr_arg Subtype.val h)
  have hx1y0 : x1a ≠ y0a := fun h => he.ne (by decide : (3 : Fin 5) ≠ 4) (congr_arg Subtype.val h)
  have hpx0 : p x0a = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [p, x0a, hx_e 2]
  have hpx1 : p x1a = ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [p, x1a, hx_e 3]
  have hpy0 : p y0a = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [p, y0a, hx_e 4]
  have hcubic := char3_dim5_single_cubic hchar hq10 hN G hG e he
  -- Pick two distinct y1_1, y1_2 ∈ α \ {x0a, x1a, y0a}.
  have hrem_card : 2 ≤ (Finset.univ \ ({x0a, x1a, y0a} : Finset α)).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have h3 : ({x0a, x1a, y0a} : Finset α).card ≤ 3 := by
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
    omega
  obtain ⟨Y2, hY2_sub, hY2_card⟩ := Finset.exists_subset_card_eq hrem_card
  obtain ⟨y1_1, y1_2, hy12_ne, hY2_eq⟩ := Finset.card_eq_two.mp hY2_card
  have hy1_1_mem : y1_1 ∈ Finset.univ \ ({x0a, x1a, y0a} : Finset α) :=
    hY2_sub (hY2_eq ▸ Finset.mem_insert_self _ _)
  have hy1_2_mem : y1_2 ∈ Finset.univ \ ({x0a, x1a, y0a} : Finset α) :=
    hY2_sub (hY2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hy1_1_mem hy1_2_mem
  obtain ⟨ha1, hb1, hc1_nz, a₁, b₁, c₁, κ₁, ha1_deg, ha1_0, hb1_deg, hκ1, hc1_eq, hf1⟩ :=
    hcubic y1_1 hy1_1_mem.1 hy1_1_mem.2.1 hy1_1_mem.2.2
  obtain ⟨ha2, hb2, hc2_nz, a₂, b₂, c₂, κ₂, ha2_deg, ha2_0, hb2_deg, hκ2, hc2_eq, hf2⟩ :=
    hcubic y1_2 hy1_2_mem.1 hy1_2_mem.2.1 hy1_2_mem.2.2
  -- Cross product p y1_1 1 * p y1_2 0 - p y1_1 0 * p y1_2 1 ≠ 0 from IsPlanarArc on {y1_1, y1_2, y0a}.
  have hcross : p y1_1 1 * p y1_2 0 - p y1_1 0 * p y1_2 1 ≠ 0 := by
    intro h0
    have hdet := hp_arc y1_1 y1_2 y0a hy12_ne hy1_1_mem.2.2 hy1_2_mem.2.2
    have hcalc : (Matrix.of fun i j : Fin 3 => p (![y1_1, y1_2, y0a] j) i).det =
        -(p y1_1 1 * p y1_2 0 - p y1_1 0 * p y1_2 1) := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hpy0]
      ring
    rw [hcalc, h0, neg_zero] at hdet; exact hdet rfl
  -- Extract the conic via Section 2!
  obtain ⟨Q, hQ_nz, hQ_x1, S, hS_card, hS_van⟩ :=
    planar_arc_two_cubics_extract_conic hp_arc hα_ge10 hx01 hx0y0 hx1y0 hpx0 hpx1 hpy0
      a₁ b₁ c₁ a₂ b₂ c₂ ha1_deg ha2_deg ha1_0 ha2_0 hb1_deg hb2_deg
      hκ1 ha1 hb1 hκ2 ha2 hb2 hcross hc1_eq hc2_eq hf1 hf2
  exact ⟨Q, hQ_nz, hQ_x1, S, hS_card, hS_van⟩

/-- **Universal 2-Point Projection Conic Theorem in Characteristic 3, Dimension 5**:
For ANY `[q + 2, 5]_q` MDS generator matrix `G` over a finite field `K` with `ringChar K = 3`
and `10 ≤ |K|`, and ANY 5 distinct columns `e : Fin 5 → ι`, the projected `q`-arc in
`K⁵ / span(e₀, e₁)` lies on a SINGLE nonzero conic `Q` in `ℙ²`. -/
theorem char3_dim5_two_point_projection_conic {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0)
    (e : Fin 5 → ι) (he : Function.Injective e) :
    let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
    let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
    ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ ∀ u : ι, Q.eval ![x u 2, x u 3, x u 4] = 0 := by
  intro M x
  let L : Finset ι := {e 0, e 1}
  let α := {u : ι // u ∉ L}
  let p : α → Fin 3 → K := fun u => ![x u.1 2, x u.1 3, x u.1 4]
  have hM_det : M.det ≠ 0 := hG e he
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hx_e : ∀ j : Fin 5, x (e j) = Pi.single j 1 := by
    intro j
    have hMe : M.mulVec (Pi.single j 1) = fun r => G r (e j) := by
      ext r
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [x]
    rw [← hMe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec]
  have hp_arc : IsPlanarArc p := projected_isPlanarArc G hG e he
  have hL_card : L.card = 2 := Finset.card_pair (he.ne (by decide))
  have hα_card : Fintype.card α = Fintype.card K := by
    have h1 : Fintype.card α = (Finset.univ \ L).card := by
      rw [Fintype.card_subtype]; congr 1; ext u; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hN, hL_card]; omega
  -- For EVERY w : α, get a nonzero conic in the FIXED coordinates p vanishing at w and ≥ |α| - 2 points.
  have hall : ∀ w : α, ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧ Q.eval (p w) = 0 ∧
      ∃ S : Finset α, Fintype.card α - 2 ≤ S.card ∧ ∀ u ∈ S, Q.eval (p u) = 0 := by
    intro w
    have hrem : 2 ≤ (Finset.univ \ ({w} : Finset α)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_singleton]; omega
    obtain ⟨B2, hB2_sub, hB2_card⟩ := Finset.exists_subset_card_eq hrem
    obtain ⟨a, b, hab_ne, hB2_eq⟩ := Finset.card_eq_two.mp hB2_card
    have ha_ne_w : a ≠ w := by
      have := hB2_sub (hB2_eq ▸ Finset.mem_insert_self _ _); simp at this; exact this
    have hb_ne_w : b ≠ w := by
      have := hB2_sub (hB2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); simp at this; exact this
    let e' : Fin 5 → ι := ![e 0, e 1, a.1, w.1, b.1]
    have he01 : e 0 ≠ e 1 := he.ne (by decide)
    have ha0 : a.1 ≠ e 0 := fun h => a.2 (by simp [L, h])
    have ha1 : a.1 ≠ e 1 := fun h => a.2 (by simp [L, h])
    have hw0 : w.1 ≠ e 0 := fun h => w.2 (by simp [L, h])
    have hw1 : w.1 ≠ e 1 := fun h => w.2 (by simp [L, h])
    have hb0 : b.1 ≠ e 0 := fun h => b.2 (by simp [L, h])
    have hb1 : b.1 ≠ e 1 := fun h => b.2 (by simp [L, h])
    have haw' : a.1 ≠ w.1 := fun h => ha_ne_w (Subtype.ext h)
    have hab' : a.1 ≠ b.1 := fun h => hab_ne (Subtype.ext h)
    have hwb' : w.1 ≠ b.1 := fun h => hb_ne_w.symm (Subtype.ext h)
    have he'_inj : Function.Injective e' := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try rfl
      all_goals dsimp only [e'] at hij
      all_goals first
        | exact absurd hij he01 | exact absurd hij.symm he01
        | exact absurd hij ha0 | exact absurd hij.symm ha0
        | exact absurd hij ha1 | exact absurd hij.symm ha1
        | exact absurd hij hw0 | exact absurd hij.symm hw0
        | exact absurd hij hw1 | exact absurd hij.symm hw1
        | exact absurd hij hb0 | exact absurd hij.symm hb0
        | exact absurd hij hb1 | exact absurd hij.symm hb1
        | exact absurd hij haw' | exact absurd hij.symm haw'
        | exact absurd hij hab' | exact absurd hij.symm hab'
        | exact absurd hij hwb' | exact absurd hij.symm hwb'
    obtain ⟨Q', hQ'_nz, hQ'_w, S', hS'_card, hS'_van⟩ :=
      char3_dim5_pointwise_almost_conic hchar hq10 hN G hG e' he'_inj
    -- Change coordinates back from p' to p via T = [p a | p w | p b]!
    let M' : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e' c)
    have hM'_det : M'.det ≠ 0 := hG e' he'_inj
    have hM'_unit : IsUnit M'.det := isUnit_iff_ne_zero.mpr hM'_det
    let x' : ι → Fin 5 → K := fun u => M'⁻¹.mulVec (fun r => G r u)
    let p' : α → Fin 3 → K := fun u => ![x' u.1 2, x' u.1 3, x' u.1 4]
    let T : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r c => p (![a, w, b] c) r
    have hT_det : T.det ≠ 0 := hp_arc a w b ha_ne_w hab_ne hb_ne_w.symm
    have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hT_det
    have hp_rel : ∀ u : α, T.mulVec (p' u) = p u := by
      intro u
      have hM'x' : M'.mulVec (x' u.1) = fun r => G r u.1 := by
        simp [x', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M' hM'_unit]
      have hx_eq : x u.1 = (M⁻¹ * M').mulVec (x' u.1) := by
        dsimp only [x]
        rw [← hM'x', Matrix.mulVec_mulVec]
      have hcol_M : ∀ c : Fin 5, (fun r => (M⁻¹ * M') r c) = x (e' c) := by
        intro c
        ext r
        have h1 : (M⁻¹.mulVec (fun r' => G r' (e' c))) r = x (e' c) r := rfl
        rw [← h1]
        simp [M', Matrix.mul_apply, Matrix.mulVec, dotProduct]
      ext i
      have hi : x u.1 ⟨i.1 + 2, by omega⟩ =
          ∑ c : Fin 5, x (e' c) ⟨i.1 + 2, by omega⟩ * x' u.1 c := by
        have h := congr_fun hx_eq ⟨i.1 + 2, by omega⟩
        rw [h]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [congr_fun (hcol_M c) ⟨i.1 + 2, by omega⟩]
      rw [Fin.sum_univ_five] at hi
      have h0 : x (e' 0) ⟨i.1 + 2, by omega⟩ = 0 := by
        change x (e 0) ⟨i.1 + 2, by omega⟩ = 0
        rw [hx_e 0, Pi.single_eq_of_ne (by intro h; have := congr_arg Fin.val h; simp at this)]
      have h1 : x (e' 1) ⟨i.1 + 2, by omega⟩ = 0 := by
        change x (e 1) ⟨i.1 + 2, by omega⟩ = 0
        rw [hx_e 1, Pi.single_eq_of_ne (by intro h; have := congr_arg Fin.val h; simp at this)]
      rw [h0, h1, zero_mul, zero_mul, zero_add, zero_add] at hi
      fin_cases i <;>
        simpa [T, p, p', e', Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi.symm
    have hp'_rel : ∀ u : α, T⁻¹.mulVec (p u) = p' u := by
      intro u
      rw [← hp_rel u, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mulVec]
    refine ⟨Q'.pullback T⁻¹,
      QuadForm3.pullback_ne_zero (isUnit_iff_ne_zero.mpr (by
        intro h0
        have := congr_arg Matrix.det (Matrix.nonsing_inv_mul T hT_unit)
        rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
        exact zero_ne_one this)) hQ'_nz, ?_, S', hS'_card, ?_⟩
    · rw [QuadForm3.eval_pullback, hp'_rel w]
      exact hQ'_w
    · intro u hu
      rw [QuadForm3.eval_pullback, hp'_rel u]
      exact hS'_van u hu
  obtain ⟨Q, hQ_nz, hQ_α⟩ :=
    planar_arc_universal_conic_of_pointwise_almost_conic hp_arc (by omega) hall
  refine ⟨Q, hQ_nz, fun u => ?_⟩
  by_cases huL : u ∈ L
  · rcases Finset.mem_insert.mp huL with rfl | hu1
    · simp [hx_e 0, QuadForm3.eval]
    · rw [Finset.mem_singleton.mp hu1]
      simp [hx_e 1, QuadForm3.eval]
  · exact hQ_α ⟨u, huL⟩

/-- **Matrix-Level No-Go Theorem in Characteristic 3, Dimension 5 (`|K| ≥ 10`)**:
No `[q + 2, 5]_q` MDS generator matrix exists over ANY finite field `K` with `ringChar K = 3`
and `10 ≤ |K|`. -/
theorem no_mds_q_plus_2_char3_dim5_matrix {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (G : Matrix (Fin 5) ι K)
    (hG : ∀ f : Fin 5 → ι, Function.Injective f → detCols G f ≠ 0) :
    False := by
  refine no_mds_q_plus_2_dim5_of_three_coord_conics (by omega) hN G hG fun e he => ?_
  dsimp only
  let M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e c)
  let x : ι → Fin 5 → K := fun u => M⁻¹.mulVec (fun r => G r u)
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hG e he)
  have hMx : ∀ u : ι, M.mulVec (x u) = fun r => G r u := by
    intro u; simp [x, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit]
  have hperm_conic : ∀ σ : Equiv.Perm (Fin 5),
      ∃ Q : QuadForm3 K, ¬ Q.IsZero ∧
        ∀ u : ι, Q.eval ![x u (σ 2), x u (σ 3), x u (σ 4)] = 0 := by
    intro σ
    let e' : Fin 5 → ι := e ∘ σ
    have he' : Function.Injective e' := he.comp σ.injective
    obtain ⟨Q, hQ_nz, hQ_van⟩ :=
      char3_dim5_two_point_projection_conic hchar hq10 hN G hG e' he'
    let M' : Matrix (Fin 5) (Fin 5) K := Matrix.of fun r c => G r (e' c)
    have hM'_unit : IsUnit M'.det := isUnit_iff_ne_zero.mpr (hG e' he')
    refine ⟨Q, hQ_nz, fun u => ?_⟩
    have hx'_eq : M'⁻¹.mulVec (fun r => G r u) = fun j => x u (σ j) := by
      have h1 : M'.mulVec (fun j => x u (σ j)) = fun r => G r u := by
        rw [← hMx u]
        ext r
        simp only [M, M', e', Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Equiv.sum_comp σ (fun c => G r (e c) * x u c)
      rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M' hM'_unit, Matrix.one_mulVec]
    have h := hQ_van u
    change Q.eval ![M'⁻¹.mulVec (fun r => G r u) 2, M'⁻¹.mulVec (fun r => G r u) 3,
      M'⁻¹.mulVec (fun r => G r u) 4] = 0 at h
    rw [hx'_eq] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · simpa using hperm_conic 1
  · let σ02 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    have h2 : σ02 2 = 1 := by decide
    have h3 : σ02 3 = 3 := by decide
    have h4 : σ02 4 = 4 := by decide
    simpa [h2, h3, h4] using hperm_conic σ02
  · let σ12 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h2 : σ12 2 = 0 := by decide
    have h3 : σ12 3 = 3 := by decide
    have h4 : σ12 4 = 4 := by decide
    simpa [h2, h3, h4] using hperm_conic σ12

/-!
## Section 4: Master MDS Conjecture Closures in Characteristic 3 (`k = 5` & `k = q - 3`)
-/

/-- **No `[q + 2, 5]_q` MDS Code in Characteristic 3 (`|K| ≥ 10`)**:
Over ANY finite field `K` of characteristic `3` with `|K| ≥ 10`, there is NO `[q + 2, 5]_q` MDS code. -/
theorem no_mds_q_plus_2_char3_dim5 {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (hN : Fintype.card ι = Fintype.card K + 2)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 5) (hmds : IsMDS C) :
    False := by
  let linOrd : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C 5 hC_dim hmds
  exact @no_mds_q_plus_2_char3_dim5_matrix K ι _ _ _ _ linOrd hchar hq10 hN G hG

/-- **MDS Conjecture for `k = 5` in Characteristic 3 (`|K| ≥ 10`)**:
Every `5`-dimensional MDS code over ANY finite field `K` of characteristic `3` with `|K| ≥ 10`
satisfies `n ≤ q + 1`. -/
theorem mds_conjecture_char3_dim5 {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 5) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
  rw [hC_dim] at hdim_S
  exact no_mds_q_plus_2_char3_dim5 hchar hq10 (by simp [hS_card])
    (C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))) hdim_S hmds_S

/-- **Dual MDS Conjecture for `k = q - 3` in Characteristic 3 (`|K| ≥ 10`)**:
Every `(q - 3)`-dimensional MDS code over ANY finite field `K` of characteristic `3` with
`|K| ≥ 10` satisfies `n ≤ q + 1`. -/
theorem mds_conjecture_char3_codim5 {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hchar : ringChar K = 3) (hq10 : 10 ≤ Fintype.card K)
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = Fintype.card K - 3) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
  rw [hC_dim] at hdim_S
  let CS := C.map (PermSlices.WeightedFermatBounds.restrictLM (Subtype.val : S → ι))
  have hdual_dim : Module.finrank K (dualCode CS) = 5 := by
    rw [dualCode_finrank_of_isMDS CS hmds_S, hdim_S]
    simp only [Fintype.card_coe, hS_card]
    omega
  exact no_mds_q_plus_2_char3_dim5 hchar hq10 (by simp [hS_card])
    (dualCode CS) hdual_dim (dualCode_isMDS CS hmds_S)

/-- **Full Prime-Power Form (`q = 3^h`, `h ≥ 3`)**:
For EVERY cubic or higher extension `K` of `𝔽₃` (`|K| = 3^h, h ≥ 3`, e.g., `𝔽₂₇, 𝔽₈₁, 𝔽₂₄₃, ...`),
every MDS code of dimension `5` or `q - 3` over `K` has length `n ≤ q + 1`. -/
theorem mds_conjecture_char3_dim5_of_pow_ge_three {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (h : ℕ) (hh : 3 ≤ h) (hcard : Fintype.card K = 3 ^ h)
    (C : Submodule K (ι → K))
    (hC_dim : Module.finrank K C = 5 ∨ Module.finrank K C = Fintype.card K - 3)
    (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  have hchar : ringChar K = 3 := by
    obtain ⟨hp_prime, m, hpm⟩ := finite_field_char_prime_and_card K
    have hdvd : ringChar K ∣ 3 ^ h := by
      rw [← hcard, hpm]; exact dvd_pow_self _ m.ne_zero
    have hp3 : ringChar K ∣ 3 := hp_prime.dvd_of_dvd_pow hdvd
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ hp3).resolve_left hp_prime.ne_one
  have hq10 : 10 ≤ Fintype.card K := by
    rw [hcard]
    exact le_trans (by decide : 10 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) hh)
  rcases hC_dim with h5 | hcodim5
  · exact mds_conjecture_char3_dim5 hchar hq10 C h5 hmds
  · exact mds_conjecture_char3_codim5 hchar hq10 C hcodim5 hmds

end FiniteFieldFermat.Stage48
