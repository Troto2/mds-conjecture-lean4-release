import FiniteFieldFermat.SegreConicMDS
import FiniteFieldFermat.Stage13ElementaryMDSAndPoset

/-!
# `FiniteFieldFermat.Stage14OddQP3MDSClosure`: Unconditional Odd-`q` `P^3(F_q)` MDS Closure via E4 + Segre

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom axioms, zero warnings).

This module bridges the code-theoretic Segre Conic Theorem (`SegreConicMDS`) directly to
the projective `IsArcOn` / `OnRNCOn` framework and the arbitrary-dimension E4 two-projection
Cremona gluing induction step (`Stage13ElementaryMDSAndPoset`):

1. **Section 1 — Universal Arc ↔ MDS Code Bridge & Coordinate Projection**:
   - `onRNCOn_mono`: Restriction of `OnRNCOn` to any subarc.
   - `isArcOn_left_mul`: `GL_D(F)`-invariance of `IsArcOn`.
   - `dropCoord_isArcOn_erase`: Projecting a simplex-normalized arc `v` on `S ⊂ P^(r+1)(F)`
     away from a basis vertex `e_k` (`v e_k = c • e_k`) produces an arc on `S.erase e_k`
     in `P^r(F)`.
   - `arcRowCode_finrank_and_isMDS`: The row space `arcRowCode S v` of any `D`-dimensional
     arc `S` (`D ≤ |S|`) is an `[|S|, D]` MDS code.
   - `extendedGrsSpace_implies_onRNCOn`: For arbitrary `r`, if `arcRowCode S v` equals an
     extended GRS code `extendedGrsSpace (r + 1) u α z` with nowhere-zero `u`, then
     `OnRNCOn S v` holds.

2. **Section 2 — Segre's 1955 Conic Theorem in Projective `OnRNCOn` Form (Odd `q`)**:
   - `segre_conic_onRNC_of_isArc_odd_q`: Over any odd-order finite field `F` (`2 ≠ 0`),
     every `(q + 1)`-arc in `P^2(F)` lies on a conic (`OnRNCOn S v`).
   - `p2_arc_card_le_q_plus_1_odd_q`: Over any odd-order finite field `F`, every arc `S`
     in `P^2(F)` satisfies `S.card ≤ Fintype.card F + 1`.

3. **Section 3 — E4 Dimension-Lifting Engine & Unconditional Odd-`q` `P^3(F_q)` MDS Closure**:
   - `rnc_classification_implies_next_dim_mds_bound`: For any `r ≥ 2` and any finite field `F`
     with `r + 3 ≤ |F|`, if every `(q + 1)`-arc in `P^r(F)` lies on `RNC_r`, then every arc
     in `P^(r+1)(F)` has size `≤ q + 1`.
   - `p3_arc_card_le_q_plus_1_odd_q`: One-line unconditional odd-`q` (`q ≥ 5`) MDS closure
     in `P^3(F_q)` obtained by wiring `segre_conic_onRNC_of_isArc_odd_q` into
     `rnc_classification_implies_next_dim_mds_bound`.
-/

noncomputable section

namespace FiniteFieldFermat.Stage14

open Finset Matrix
open FiniteFieldFermat
open FiniteFieldFermat.GluingObstructions
open FiniteFieldFermat.SegreConicMDS
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage5
open FiniteFieldFermat.Stage13

variable {F : Type*} [Field F]

/-! ## Section 1: Universal Arc ↔ MDS Code Bridge & Coordinate Projection -/

section ArcCodeBridge

/-- `OnRNCOn` is hereditary under taking subarcs. -/
theorem onRNCOn_mono {X : Type*} {r : ℕ} {T S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hTS : T ⊆ S) (hrnc : OnRNCOn S v) : OnRNCOn T v := by
  rcases hrnc with ⟨M, hM, hpts⟩
  exact ⟨M, hM, fun x hx => hpts x (hTS hx)⟩

/-- `IsArcOn` is invariant under left multiplication by any invertible matrix `A ∈ GL_D(F)`. -/
theorem isArcOn_left_mul {X : Type*} [LinearOrder X] {D : ℕ} {S : Finset X}
    {v : X → (Fin D → F)} (hv : IsArcOn S v)
    {A : Matrix (Fin D) (Fin D) F} (hA : IsUnit A.det) :
    IsArcOn S (fun x => A.mulVec (v x)) := by
  intro B hB hBS
  have hmat : arcCols (fun x => A.mulVec (v x)) B hB = A * arcCols v B hB := by
    ext i j
    simp [arcCols, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hmat, Matrix.det_mul]
  exact hA.mul (hv B hB hBS)

/-- Any `D` distinct points of a `D`-dimensional arc `S` are linearly independent. -/
private lemma isArcOn_linearIndependent' {X : Type*} [LinearOrder X] {D : ℕ}
    {S : Finset X} {v : X → (Fin D → F)} (hv : IsArcOn S v)
    (f : Fin D → X) (hf_inj : Function.Injective f) (hf_mem : ∀ k, f k ∈ S) :
    LinearIndependent F (fun k => v (f k)) := by
  let A : Finset X := Finset.univ.image f
  have hAcard : A.card = D := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hAS : A ⊆ S := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hf_mem k
  have hunit : IsUnit (arcCols v A hAcard).det := hv A hAcard hAS
  have hunitT : IsUnit (arcCols v A hAcard).transpose.det := by
    rwa [Matrix.det_transpose]
  have hli_ord : LinearIndependent F (fun j => v (A.orderEmbOfFin hAcard j)) := by
    have hrows := Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hunitT)
    simpa [arcCols, Matrix.transpose_apply] using hrows
  let g : Fin D → Fin D := fun k =>
    (A.orderIsoOfFin hAcard).symm ⟨f k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have hsub := (A.orderIsoOfFin hAcard).symm.injective h
    exact hf_inj (congr_arg Subtype.val hsub)
  have hfun : (fun k => v (f k)) = (fun j => v (A.orderEmbOfFin hAcard j)) ∘ g := by
    ext k i
    have hval : A.orderEmbOfFin hAcard (g k) = f k := by
      change (A.orderIsoOfFin hAcard (g k)).1 = f k
      simp [g]
    simp [Function.comp, hval]
  rw [hfun]
  exact hli_ord.comp g hg_inj

/-- **Simplex Coordinate Projection Preserves `IsArcOn`**:
    If `v` is an arc on `S ⊂ P^(r+1)(F)` and `v x₀ = c • stdBasisVec (r + 1) k` (`c ≠ 0`),
    then dropping coordinate `k` produces an arc `dropCoord k ∘ v` on `S.erase x₀` in `P^r(F)`. -/
theorem dropCoord_isArcOn_erase {X : Type*} [LinearOrder X] {r : ℕ}
    {S : Finset X} {v : X → (Fin (r + 2) → F)} (hv : IsArcOn S v)
    {x₀ : X} (hx₀ : x₀ ∈ S) {k : Fin (r + 2)} {c : F} (hc : c ≠ 0)
    (hv₀ : v x₀ = c • stdBasisVec (r + 1) k) :
    IsArcOn (S.erase x₀) (fun x => dropCoord k (v x)) := by
  intro B hB hBS
  let emb := B.orderEmbOfFin hB
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) F := arcCols (fun x => dropCoord k (v x)) B hB
  have hli_cols : LinearIndependent F (fun j : Fin (r + 1) => dropCoord k (v (emb j))) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let f : Fin (r + 2) → X := Fin.cases x₀ (fun j => emb j)
    have hf_inj : Function.Injective f := by
      intro t₁ t₂
      refine Fin.cases ?_ (fun j₁ => ?_) t₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) t₂ <;> intro ht
      · rfl
      · exfalso
        have hmem : emb j₂ ∈ S.erase x₀ := hBS (B.orderEmbOfFin_mem hB j₂)
        exact (Finset.mem_erase.mp hmem).1 (by simpa [f] using ht.symm)
      · exfalso
        have hmem : emb j₁ ∈ S.erase x₀ := hBS (B.orderEmbOfFin_mem hB j₁)
        exact (Finset.mem_erase.mp hmem).1 (by simpa [f] using ht)
      · exact congr_arg Fin.succ (emb.injective (by simpa [f] using ht))
    have hf_mem : ∀ t : Fin (r + 2), f t ∈ S := by
      intro t
      refine Fin.cases hx₀ (fun j => ?_) t
      exact Finset.erase_subset x₀ S (hBS (B.orderEmbOfFin_mem hB j))
    have hli_f : LinearIndependent F (fun t : Fin (r + 2) => v (f t)) :=
      isArcOn_linearIndependent' hv f hf_inj hf_mem
    let coeff : Fin (r + 2) → F :=
      Fin.cases (-(c⁻¹ * ∑ j : Fin (r + 1), a j * v (emb j) k)) a
    have hcomb : ∑ t : Fin (r + 2), coeff t • v (f t) = 0 := by
      rw [Fin.sum_univ_succ]
      ext u
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        coeff, f, Fin.cases_zero, Fin.cases_succ, hv₀, stdBasisVec, Pi.single_apply]
      by_cases huk : u = k
      · subst huk
        simp only [↓reduceIte, mul_one]
        have hcancel : c⁻¹ * (∑ j : Fin (r + 1), a j * v (emb j) u) * c =
            ∑ j : Fin (r + 1), a j * v (emb j) u := by
          calc c⁻¹ * (∑ j : Fin (r + 1), a j * v (emb j) u) * c
              = (c⁻¹ * c) * (∑ j : Fin (r + 1), a j * v (emb j) u) := by ring
            _ = ∑ j : Fin (r + 1), a j * v (emb j) u := by rw [inv_mul_cancel₀ hc, one_mul]
        rw [neg_mul, hcancel, neg_add_cancel]
      · simp only [huk, ↓reduceIte, mul_zero, zero_add]
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq huk
        have hu' := congr_fun ha u'
        simpa [Finset.sum_apply, dropCoord] using hu'
    have hzero := Fintype.linearIndependent_iff.mp hli_f coeff hcomb
    intro j
    simpa [coeff] using hzero j.succ
  have hrows : LinearIndependent F (fun j => M.transpose j) := by
    have hEq : (fun j => M.transpose j) = (fun j => dropCoord k (v (emb j))) := by
      ext j i; rfl
    rw [hEq]; exact hli_cols
  have hunitT : IsUnit M.transpose.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrows)
  rwa [Matrix.det_transpose] at hunitT

/-- The linear map from coefficient vectors `a : Fin D → F` to codewords on `S`
    given by `x ↦ ∑ i, a i * v x.1 i`. -/
def arcRowMap {X : Type*} {D : ℕ} (S : Finset X) (v : X → (Fin D → F)) :
    (Fin D → F) →ₗ[F] (S → F) where
  toFun a x := ∑ i : Fin D, a i * v x.1 i
  map_add' a b := by
    ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x; simp [mul_assoc, Finset.mul_sum]

/-- The linear code spanned by the `D` coordinate rows of `v` restricted to `S`. -/
def arcRowCode {X : Type*} {D : ℕ} (S : Finset X) (v : X → (Fin D → F)) :
    Submodule F (S → F) :=
  LinearMap.range (arcRowMap S v)

/-- If `a` is orthogonal to `v` on a `D`-subarc `B ⊆ S`, then `a = 0`. -/
lemma arcRowMap_eq_zero_of_vanishes_on_subarc {X : Type*} [LinearOrder X] {D : ℕ}
    {S : Finset X} {v : X → (Fin D → F)} (hv : IsArcOn S v)
    {B : Finset X} (hB : B.card = D) (hBS : B ⊆ S)
    {a : Fin D → F} (ha : ∀ x ∈ B, ∑ i : Fin D, a i * v x i = 0) :
    a = 0 := by
  have hunit : IsUnit (arcCols v B hB).det := hv B hB hBS
  have hvecMul : Matrix.vecMul a (arcCols v B hB) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
    exact ha _ (B.orderEmbOfFin_mem hB j)
  calc a = Matrix.vecMul a (1 : Matrix (Fin D) (Fin D) F) := by simp
    _ = Matrix.vecMul a (arcCols v B hB * (arcCols v B hB)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hunit]
    _ = Matrix.vecMul (Matrix.vecMul a (arcCols v B hB)) (arcCols v B hB)⁻¹ := by
        rw [Matrix.vecMul_vecMul]
    _ = 0 := by rw [hvecMul, Matrix.zero_vecMul]

/-- For any arc `v` on `S` with `D ≤ |S|`, `arcRowMap S v` is injective. -/
theorem arcRowMap_injective_of_isArcOn {X : Type*} [LinearOrder X] {D : ℕ}
    {S : Finset X} {v : X → (Fin D → F)} (hv : IsArcOn S v) (hD : D ≤ S.card) :
    Function.Injective (arcRowMap S v) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨B, hBS, hBcard⟩ := Finset.exists_subset_card_eq hD
  refine arcRowMap_eq_zero_of_vanishes_on_subarc hv hBcard hBS fun x hx => ?_
  have := congr_fun ha ⟨x, hBS hx⟩
  simpa [arcRowMap] using this

/-- **Arc → MDS Code Theorem**:
    The row space `arcRowCode S v` of any `D`-dimensional arc `S` (`D ≤ |S|`) is an
    `[|S|, D]` MDS code. -/
theorem arcRowCode_finrank_and_isMDS {X : Type*} [LinearOrder X] [DecidableEq F] {D : ℕ}
    {S : Finset X} {v : X → (Fin D → F)} (hv : IsArcOn S v) (hD : D ≤ S.card) :
    Module.finrank F (arcRowCode S v) = D ∧ IsMDS (arcRowCode S v) := by
  have hinj := arcRowMap_injective_of_isArcOn hv hD
  have hdim : Module.finrank F (arcRowCode S v) = D := by
    rw [arcRowCode, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  refine ⟨hdim, ?_⟩
  intro w hw hwne
  rw [hdim]
  rcases LinearMap.mem_range.mp hw with ⟨a, rfl⟩
  have ha_ne : a ≠ 0 := fun h => hwne (by rw [h, map_zero])
  by_contra hgt
  push Not at hgt
  let Z : Finset S := Finset.univ.filter (fun x : S => arcRowMap S v a x = 0)
  have hZ_ge : D ≤ Z.card := by
    change D ≤ (Finset.univ.filter (fun x : S => arcRowMap S v a x = 0)).card
    omega
  obtain ⟨Z₀, hZ₀Z, hZ₀card⟩ := Finset.exists_subset_card_eq hZ_ge
  let B : Finset X := Z₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hBcard : B.card = D := by rw [Finset.card_map, hZ₀card]
  have hBS : B ⊆ S := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have ha0 : a = 0 := arcRowMap_eq_zero_of_vanishes_on_subarc hv hBcard hBS fun x hx => by
    rcases Finset.mem_map.mp hx with ⟨y, hyZ₀, rfl⟩
    have hyZ := (Finset.mem_filter.mp (hZ₀Z hyZ₀)).2
    simpa [arcRowMap] using hyZ
  exact ha_ne ha0

/-- **Extended GRS Code → `OnRNCOn` Bridge (Arbitrary `r`)**:
    If the row space `arcRowCode S v` of an arc `v` on `S ⊂ P^r(F)` (`r + 1 ≤ |S|`) equals
    `extendedGrsSpace (r + 1) u α z` with nowhere-zero column multipliers `u`, then `S`
    lies on a rational normal curve `RNC_r` (`OnRNCOn S v`). -/
theorem extendedGrsSpace_implies_onRNCOn {X : Type*} [LinearOrder X] {r : ℕ}
    {S : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn S v) (hS : r + 1 ≤ S.card)
    {u α : S → F} {z : S} (hu_nz : ∀ x : S, u x ≠ 0)
    (heq : arcRowCode S v = extendedGrsSpace (r + 1) u α z) :
    OnRNCOn S v := by
  let g : Fin (r + 1) → (S → F) := fun m x =>
    if x = z then (if m.1 = r then u z else 0) else u x * (α x) ^ m.1
  have hrow_mem : ∀ i : Fin (r + 1),
      (fun x : S => v x.1 i) ∈ Submodule.span F (Set.range g) := by
    intro i
    have hmemC : (fun x : S => v x.1 i) ∈ arcRowCode S v := by
      refine ⟨stdBasisVec r i, ?_⟩
      ext x
      simp [arcRowMap, stdBasisVec, Pi.single_apply]
    rw [heq] at hmemC
    simpa [extendedGrsSpace, g] using hmemC
  have hex_row : ∀ i : Fin (r + 1),
      ∃ row : Fin (r + 1) → F, (fun x : S => v x.1 i) = ∑ m : Fin (r + 1), row m • g m := by
    intro i
    have h := (Submodule.mem_span_range_iff_exists_fun F).mp (hrow_mem i)
    rcases h with ⟨row, hrow⟩
    exact ⟨row, hrow.symm⟩
  choose M hM_eq using hex_row
  let Mmat : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of M
  have hM_rows_li : LinearIndependent F (fun i : Fin (r + 1) => Mmat i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap0 : arcRowMap S v c = 0 := by
      ext x
      have h1 : ∑ i : Fin (r + 1), c i * v x.1 i =
          ∑ m : Fin (r + 1), (∑ i : Fin (r + 1), c i * M i m) * g m x := by
        calc ∑ i : Fin (r + 1), c i * v x.1 i
            = ∑ i : Fin (r + 1), c i * (∑ m : Fin (r + 1), M i m * g m x) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hx := congr_fun (hM_eq i) x
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_arg (c i * ·) hx
          _ = ∑ i : Fin (r + 1), ∑ m : Fin (r + 1), c i * M i m * g m x := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ m : Fin (r + 1), ∑ i : Fin (r + 1), c i * M i m * g m x := Finset.sum_comm
          _ = ∑ m : Fin (r + 1), (∑ i : Fin (r + 1), c i * M i m) * g m x := by
                refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
      simp only [arcRowMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [h1]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hcm := congr_fun hc m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Mmat,
        Matrix.of_apply] at hcm
      rw [hcm, zero_mul]
    have hc0 : c = 0 := arcRowMap_injective_of_isArcOn hv hS (by rw [hmap0, map_zero])
    intro i; exact congr_fun hc0 i
  have hM_unit : IsUnit Mmat.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hM_rows_li)
  refine ⟨Mmat, hM_unit, fun x hx => ?_⟩
  let xs : S := ⟨x, hx⟩
  by_cases hxz : xs = z
  · refine ⟨(0, 1), u xs, by simp, hu_nz xs, ?_⟩
    ext i
    have hix := congr_fun (hM_eq i) xs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hix
    rw [hix]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Mmat, Matrix.of_apply,
      veroneseVec, g, hxz, ↓reduceIte, one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmr : m.1 = r
    · simp [hmr]; ring
    · have hsub : r - m.1 ≠ 0 := by omega
      simp [hmr, zero_pow hsub]
  · refine ⟨(1, α xs), u xs, by simp, hu_nz xs, ?_⟩
    ext i
    have hix := congr_fun (hM_eq i) xs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hix
    rw [hix]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Mmat, Matrix.of_apply,
      veroneseVec, g, hxz, ↓reduceIte, one_pow, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring

end ArcCodeBridge

/-! ## Section 2: Segre's 1955 Conic Theorem in Projective `OnRNCOn` Form (Odd `q`) -/

section SegreConicProjective

/-- **Segre's 1955 Conic Theorem in Projective `OnRNCOn` Form (Odd `q`)**:
    Over any odd-order finite field `F` (`2 ≠ 0`), every `(q + 1)`-arc `S` in `P^2(F)`
    lies on a rational normal curve of degree `2` (a conic, `OnRNCOn S v`). -/
theorem segre_conic_onRNC_of_isArc_odd_q {X : Type*} [LinearOrder X] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {S : Finset X} {v : X → (Fin 3 → F)}
    (hv : IsArcOn S v) (hScard : S.card = Fintype.card F + 1) :
    OnRNCOn S v := by
  have hq3 : 3 ≤ Fintype.card F := card_ge_three_of_two_ne_zero F h2
  have hS3 : 3 ≤ S.card := by omega
  obtain ⟨hdim, hmds⟩ := arcRowCode_finrank_and_isMDS hv hS3
  have hcardS : Fintype.card S = Fintype.card F + 1 := by rw [Fintype.card_coe, hScard]
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let z : S := ⟨x₀, hx₀⟩
  obtain ⟨u, α, hu_nz, _, _, heq⟩ := segre_conic_theorem_odd_q h2 (arcRowCode S v) hdim hmds hcardS z
  exact extendedGrsSpace_implies_onRNCOn hv hS3 hu_nz heq

/-- **Odd-`q` `P^2(F_q)` MDS Bound (Projective Arc Form)**:
    Over any odd-order finite field `F` (`2 ≠ 0`), every arc `S` in `P^2(F)` satisfies
    `S.card ≤ Fintype.card F + 1`. -/
theorem p2_arc_card_le_q_plus_1_odd_q {X : Type*} [LinearOrder X] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {S : Finset X} {v : X → (Fin 3 → F)} (hv : IsArcOn S v) :
    S.card ≤ Fintype.card F + 1 := by
  by_contra hgt
  push Not at hgt
  have hle : Fintype.card F + 2 ≤ S.card := by omega
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hle
  have hv' : IsArcOn S' v := fun B hB hBS' => hv B hB (hBS'.trans hS'S)
  have hq3 : 3 ≤ Fintype.card F := card_ge_three_of_two_ne_zero F h2
  obtain ⟨hdim, hmds⟩ := arcRowCode_finrank_and_isMDS hv' (by omega : 3 ≤ S'.card)
  have hcardS' : Fintype.card S' = Fintype.card F + 2 := by rw [Fintype.card_coe, hS'card]
  exact no_mds_q_plus_2_dim_3_odd_q h2 (arcRowCode S' v) hdim hmds hcardS'

end SegreConicProjective

/-! ## Section 3: E4 Dimension-Lifting Engine & Unconditional Odd-`q` `P^3(F_q)` MDS Closure -/

section E4DimensionLiftingAndP3Closure

/-- **E4 General Dimension-Lifting Theorem (`RNC_r` Classification ⟹ `P^(r+1)` MDS Bound)**:
    For any `r ≥ 2` and any finite field `F` with `r + 3 ≤ |F|`, if every `(q + 1)`-arc in
    `P^r(F)` lies on `RNC_r`, then every arc `S` in `P^(r+1)(F)` satisfies
    `S.card ≤ Fintype.card F + 1`. -/
theorem rnc_classification_implies_next_dim_mds_bound {X : Type*} [LinearOrder X] [Fintype F]
    {r : ℕ} (hr2 : 2 ≤ r) (hq : r + 3 ≤ Fintype.card F)
    (hRNC_r : ∀ (Y : Finset X) (w : X → (Fin (r + 1) → F)),
      IsArcOn Y w → Y.card = Fintype.card F + 1 → OnRNCOn Y w)
    {S : Finset X} {v : X → (Fin (r + 2) → F)} (hv : IsArcOn S v) :
    S.card ≤ Fintype.card F + 1 := by
  by_contra hgt
  push Not at hgt
  have hle : Fintype.card F + 2 ≤ S.card := by omega
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq hle
  have hv' : IsArcOn S' v := fun B hB hBS' => hv B hB (hBS'.trans hS'S)
  have hS'_bound : S'.card ≤ Fintype.card F + 1 := by
    refine two_projection_mds_induction_step hr2 hv' (by omega : (r + 1) + 4 ≤ S'.card)
      (fun T hTS' hTcard => ?_)
    let emb := T.orderEmbOfFin hTcard
    let e : Fin (r + 2) → X := fun k => emb ⟨k.1, by omega⟩
    let p₀ : X := emb ⟨r + 2, by omega⟩
    let p₁ : X := emb ⟨r + 3, by omega⟩
    let p₂ : X := emb ⟨r + 4, by omega⟩
    have he_memT : ∀ k, e k ∈ T := fun k => T.orderEmbOfFin_mem hTcard ⟨k.1, by omega⟩
    have hp₀_memT : p₀ ∈ T := T.orderEmbOfFin_mem hTcard ⟨r + 2, by omega⟩
    have hp₁_memT : p₁ ∈ T := T.orderEmbOfFin_mem hTcard ⟨r + 3, by omega⟩
    have hp₂_memT : p₂ ∈ T := T.orderEmbOfFin_mem hTcard ⟨r + 4, by omega⟩
    have he_inj : Function.Injective e := by
      intro k₁ k₂ h
      have hidx := emb.injective h
      exact Fin.ext (by simpa using congr_arg Fin.val hidx)
    have hp₀_ne_e : ∀ k, p₀ ≠ e k := by
      intro k h
      have := congr_arg Fin.val (emb.injective h)
      simp at this; omega
    have hp₁_ne_e : ∀ k, p₁ ≠ e k := by
      intro k h
      have := congr_arg Fin.val (emb.injective h)
      simp at this; omega
    have hp₂_ne_e : ∀ k, p₂ ≠ e k := by
      intro k h
      have := congr_arg Fin.val (emb.injective h)
      simp at this; omega
    have hp₁_ne_p₀ : p₁ ≠ p₀ := by
      intro h
      have := congr_arg Fin.val (emb.injective h)
      simp at this
    obtain ⟨M, hM, he_std, hp₀_ones, hcoord_nz, hcoord_inj⟩ :=
      exists_simplex_normalization_of_isArc hv' e he_inj (fun k => hTS' (he_memT k))
        p₀ (hTS' hp₀_memT) hp₀_ne_e
    have hT_sub : ∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂ := by
      intro x hx
      have hrange : x ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hrange with ⟨j, rfl⟩
      by_cases hj : j.1 < r + 2
      · left; exact ⟨⟨j.1, hj⟩, rfl⟩
      · by_cases hj2 : j.1 = r + 2
        · right; left; exact congr_arg emb (Fin.ext hj2)
        · by_cases hj3 : j.1 = r + 3
          · right; right; left; exact congr_arg emb (Fin.ext hj3)
          · right; right; right
            have hj_lt : j.1 < (r + 1) + 4 := j.2
            exact congr_arg emb (Fin.ext (by dsimp only; omega))
    have hvM : IsArcOn S' (fun x => M.mulVec (v x)) := isArcOn_left_mul hv' hM
    have hproj_rnc : ∀ k : Fin (r + 2),
        OnRNCOn (T.erase (e k)) (fun x => dropCoord k (M.mulVec (v x))) := by
      intro k
      rcases he_std k with ⟨ck, hck, hvk⟩
      have hproj_arc : IsArcOn (S'.erase (e k)) (fun x => dropCoord k (M.mulVec (v x))) :=
        dropCoord_isArcOn_erase hvM (hTS' (he_memT k)) hck hvk
      have hcard_er : (S'.erase (e k)).card = Fintype.card F + 1 := by
        rw [Finset.card_erase_of_mem (hTS' (he_memT k)), hS'card]; omega
      have hrnc_big := hRNC_r (S'.erase (e k)) (fun x => dropCoord k (M.mulVec (v x)))
        hproj_arc hcard_er
      exact onRNCOn_mono (Finset.erase_subset_erase (e k) hTS') hrnc_big
    let k₀ : Fin (r + 2) := ⟨0, by omega⟩
    let k₁ : Fin (r + 2) := ⟨1, by omega⟩
    have hk01 : k₀ ≠ k₁ := by
      intro h; have := congr_arg Fin.val h; simp [k₀, k₁] at this
    exact ⟨M, hM, e, p₀, p₁, p₂, he_memT, hp₀_memT, hp₁_memT, hp₂_memT, he_inj,
      hp₀_ne_e, hp₁_ne_e, hp₂_ne_e, he_std, hp₀_ones,
      hcoord_nz p₁ (hTS' hp₁_memT) hp₁_ne_e,
      hcoord_nz p₂ (hTS' hp₂_memT) hp₂_ne_e,
      hcoord_inj p₁ (hTS' hp₁_memT) hp₁_ne_e hp₁_ne_p₀,
      hT_sub, k₀, k₁, hk01, hproj_rnc k₀, hproj_rnc k₁⟩
  omega

/-- **Unconditional Odd-`q` `P^3(F_q)` MDS Closure (`q ≥ 5`, via E4 + Segre)**:
    Over any odd-order finite field `F` with `5 ≤ |F|`, every arc `S` in `P^3(F)`
    satisfies `S.card ≤ Fintype.card F + 1`. -/
theorem p3_arc_card_le_q_plus_1_odd_q {X : Type*} [LinearOrder X] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (hq5 : 5 ≤ Fintype.card F)
    {S : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn S v) :
    S.card ≤ Fintype.card F + 1 :=
  rnc_classification_implies_next_dim_mds_bound (r := 2) le_rfl hq5
    (fun _ _ hw hcard => segre_conic_onRNC_of_isArc_odd_q h2 hw hcard) hv

end E4DimensionLiftingAndP3Closure

end FiniteFieldFermat.Stage14
