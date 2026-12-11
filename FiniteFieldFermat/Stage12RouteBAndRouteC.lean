import FiniteFieldFermat.Stage11C4C6Theorems

/-!
# Stage 12: Route B (Universal Veronese-2 → `S_2` Lifting & Variety Quadric Lower Bound)
# and Route C (Gale ↔ Veronese-2 Equivalence & Universal Hereditary Gale → RNC → MDS Bound)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Section 1 — Route B: Universal Veronese-2 → `S_2` Lifting (`Veronese2ToArcStarS2`)**:
   - `veronese2Dep_bilinear_vanish`: Any `lam ∈ veronese2Dep p` annihilates `L₁(p_j) * L₂(p_j)`
     for ALL linear forms `L₁, L₂ : (Fin (r + 1) → F) →ₗ[F] F` (all fields `F`, all `r, N`).
   - `veronese2Dep_support_card_ge_r_add_two`: On any arc `p : Fin N → Fin (r + 1) → F`, every
     nonzero `lam ∈ veronese2Dep p` has support size `≥ r + 2` (in particular `≥ r`).
   - `veronese2Dep_lift_mem_ker_arcStar_d2`: Over ANY field `F` (all characteristics) and ANY
     `r ≥ 1`, any `lam ∈ veronese2Dep (v ∘ e)` lifts via the explicit `r`-subset product weight
     `y_lam(C) := ∏ x ∈ C, lam (e.symm x)` into `S_2 = ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂)`.
   - `variety_quadIdeal_implies_arcStar_d2_nontrivial`: **End-to-End Route B Theorem** — ANY arc
     `X₀` of size `N` on a variety `V ⊂ P^r(F)` with `C(r + 2, 2) + 1 ≤ N + dim I_V(2)`
     unconditionally satisfies `1 ≤ finrank F (ker (arcStarConstraintMap 2 ...))`.

2. **Section 2 — Route B ↔ Route C Exact Equivalence (`GaleVeronese2Equivalence`)**:
   - `simplexUnion p`: The `(2r + 2)`-point configuration `E ∪ {p_0, ..., p_r}` in `F^(r+1)`.
   - `galeSelfDualGen_iff_veronese2Dep_nowhere_zero`: For ANY `r` and ANY invertible `(r + 1) × (r + 1)`
     point matrix `P`, `GaleSelfDualGen r p` holds if and only if `simplexUnion p` admits a
     nowhere-zero Veronese-2 dependence `lam ∈ veronese2Dep (simplexUnion p)`.

3. **Section 3 — Route C: Universal Hereditary Gale Rigidity → RNC → MDS Bound (`HereditaryGaleMDS`)**:
   - `hereditary_gale_weights_linearIndependent`: Over ANY field `F` (arbitrary characteristic)
     and ANY `r ≥ 3`, if `{p₀, p₁, p₂, q_0, ..., q_{r-2}}` satisfies the arc independence
     conditions and each `(2r + 2)`-subarc omitting `q_j` has a nowhere-zero Gale weight `c_j`,
     then `c_0, ..., c_{r-2}` are **linearly independent** in `ker (hadamardMat3 p₀ p₁ p₂).mulVecLin`.
   - `hereditary_gale_implies_hadamardKer_dim_ge`: Concludes
     `r - 1 ≤ finrank F (ker (hadamardMat3 p₀ p₁ p₂).mulVecLin)`.
   - `hereditary_gale_implies_r_plus_4_onRNC`: Feeds directly into Stage 10's
     `hadamardKer_dim_ge_implies_r_plus_4_onRNC` to place the `(r + 4)`-core on an `RNC_r`.
   - `hereditary_gale_implies_mds_bound`: Feeds directly into Stage 10's
     `local_gale_hadamardKer_implies_mds_bound` to prove `S.card ≤ Fintype.card F + 1` in
     arbitrary `P^r(F)` (`r ≥ 3`, ANY finite field `F`).
-/

namespace FiniteFieldFermat.Stage12

open scoped BigOperators Matrix
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4T2Rigidity
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage5
open FiniteFieldFermat.Stage6
open FiniteFieldFermat.Stage7

section ArcDetFormCore

variable {X : Type*} [LinearOrder X]
variable {F : Type*} [Field F]

/-- The `(r + 1) × (r + 1)` matrix whose first `r` rows are `v (e i)` for `e = C.orderEmbOfFin hC`
    and whose last row is `w`. -/
def arcDetMatrix {r : ℕ} (v : X → (Fin (r + 1) → F)) (C : Finset X) (hC : C.card = r)
    (w : Fin (r + 1) → F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of (Fin.snoc (fun i : Fin r => v (C.orderEmbOfFin hC i)) w)

/-- **Canonical Determinant Hyperplane Form (`arcDetForm`)**:
    For an `r`-subset `C`, `arcDetForm v C w = det [v(e_0), ..., v(e_{r-1}), w]`;
    for `C.card ≠ r`, `arcDetForm v C = 0`. Constructed purely from `v` with no external choice! -/
noncomputable def arcDetForm {r : ℕ} (v : X → (Fin (r + 1) → F)) (C : Finset X) :
    (Fin (r + 1) → F) →ₗ[F] F :=
  if hC : C.card = r then
    { toFun := fun w => (arcDetMatrix v C hC w).det
      map_add' := fun w₁ w₂ => by
        let M₀ := arcDetMatrix v C hC 0
        have hupd : ∀ w, arcDetMatrix v C hC w = Matrix.updateRow M₀ (Fin.last r) w := by
          intro w; ext i j
          refine Fin.lastCases ?_ ?_ i
          · simp [arcDetMatrix, M₀]
          · intro k; simp [arcDetMatrix, M₀]
        rw [hupd (w₁ + w₂), hupd w₁, hupd w₂, Matrix.det_updateRow_add]
      map_smul' := fun c w => by
        let M₀ := arcDetMatrix v C hC 0
        have hupd : ∀ u, arcDetMatrix v C hC u = Matrix.updateRow M₀ (Fin.last r) u := by
          intro u; ext i j
          refine Fin.lastCases ?_ ?_ i
          · simp [arcDetMatrix, M₀]
          · intro k; simp [arcDetMatrix, M₀]
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hupd (c • w), hupd w, Matrix.det_updateRow_smul] }
  else 0

lemma arcDetForm_apply_of_card {r : ℕ} (v : X → (Fin (r + 1) → F)) {C : Finset X}
    (hC : C.card = r) (w : Fin (r + 1) → F) :
    arcDetForm v C w = (arcDetMatrix v C hC w).det := by
  simp [arcDetForm, hC]


end ArcDetFormCore
open FiniteFieldFermat.Stage10
open FiniteFieldFermat.Stage11

/-! ## Section 1: Route B — Universal Veronese-2 → `S_2` Lifting -/

section Veronese2ToArcStarS2

variable {F : Type*} [Field F]

/-- Every `lam ∈ veronese2Dep p` annihilates `p j a * p j b` for ALL coordinate pairs `a, b`
    (not just `a ≤ b`, by symmetry of multiplication). -/
lemma veronese2Dep_coord_mul_eq_zero {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    {lam : Fin N → F} (hlam : lam ∈ veronese2Dep p) (a b : Fin (r + 1)) :
    ∑ j : Fin N, lam j * (p j a * p j b) = 0 := by
  have hmem : (veronese2Mat p).mulVec lam = 0 := hlam
  by_cases hab : a ≤ b
  · have hq := congr_fun hmem ⟨(a, b), hab⟩
    simp only [Matrix.mulVec, dotProduct, veronese2Mat, Matrix.of_apply, Pi.zero_apply] at hq
    convert hq using 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · have hba : b ≤ a := le_of_not_ge hab
    have hq := congr_fun hmem ⟨(b, a), hba⟩
    simp only [Matrix.mulVec, dotProduct, veronese2Mat, Matrix.of_apply, Pi.zero_apply] at hq
    convert hq using 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Universal Bilinear Vanishing for Veronese-2 Dependencies**:
    For ANY `lam ∈ veronese2Dep p` and ANY two linear forms `L₁, L₂ : (Fin (r + 1) → F) →ₗ[F] F`,
    `∑ j, lam j * L₁ (p j) * L₂ (p j) = 0`. -/
theorem veronese2Dep_bilinear_vanish {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    {lam : Fin N → F} (hlam : lam ∈ veronese2Dep p)
    (L₁ L₂ : (Fin (r + 1) → F) →ₗ[F] F) :
    ∑ j : Fin N, lam j * L₁ (p j) * L₂ (p j) = 0 := by
  have hexp : ∀ (L : (Fin (r + 1) → F) →ₗ[F] F) (v : Fin (r + 1) → F),
      L v = ∑ a : Fin (r + 1), v a * L (Pi.single a 1) := by
    intro L v
    have hv : v = ∑ a : Fin (r + 1), v a • Pi.single a (1 : F) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul]
  have hrew : ∑ j : Fin N, lam j * L₁ (p j) * L₂ (p j) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (L₁ (Pi.single a 1) * L₂ (Pi.single b 1)) *
          (∑ j : Fin N, lam j * (p j a * p j b)) := by
    calc ∑ j : Fin N, lam j * L₁ (p j) * L₂ (p j)
        = ∑ j : Fin N, ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (L₁ (Pi.single a 1) * L₂ (Pi.single b 1)) * (lam j * (p j a * p j b)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hexp L₁ (p j), hexp L₂ (p j)]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin (r + 1), ∑ j : Fin N, ∑ b : Fin (r + 1),
            (L₁ (Pi.single a 1) * L₂ (Pi.single b 1)) * (lam j * (p j a * p j b)) := by
          rw [Finset.sum_comm]
      _ = ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ j : Fin N,
            (L₁ (Pi.single a 1) * L₂ (Pi.single b 1)) * (lam j * (p j a * p j b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (L₁ (Pi.single a 1) * L₂ (Pi.single b 1)) *
              (∑ j : Fin N, lam j * (p j a * p j b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
  rw [hrew]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [veronese2Dep_coord_mul_eq_zero hlam a b, mul_zero]

/-- **Universal Arc Support Lower Bound for Veronese-2 Dependencies**:
    If `p : Fin N → Fin (r + 1) → F` is an arc (every `≤ r + 1` points are linearly independent),
    then any nonzero `lam ∈ veronese2Dep p` has support size `≥ r + 2`. -/
theorem veronese2Dep_support_card_ge_r_add_two [DecidableEq F] {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin N → F} (hlam : lam ∈ veronese2Dep p) (hne : lam ≠ 0) :
    r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card := by
  set supp := Finset.univ.filter (fun j : Fin N => lam j ≠ 0)
  by_contra hlt
  have hle : supp.card ≤ r + 1 := by omega
  have hli : LinearIndependent F (fun j : supp => p j.1) := harc supp hle
  have hne_exists : ∃ j₀ : Fin N, lam j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hne_exists with ⟨j₀, hj₀⟩
  have hj₀_mem : j₀ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  -- Build a linear form `L` with `L (p j₀) = 1` and `L (p j) = 0` for all `j ∈ supp.erase j₀`
  let W : Submodule F (Fin (r + 1) → F) :=
    Submodule.span F ((fun j : supp => p j.1) '' ({⟨j₀, hj₀_mem⟩}ᶜ : Set supp))
  have hnotmem : p j₀ ∉ W := by
    have h := hli.notMem_span_image (x := (⟨j₀, hj₀_mem⟩ : supp))
      (s := ({⟨j₀, hj₀_mem⟩}ᶜ : Set supp)) (by simp)
    exact h
  obtain ⟨L, hLj₀, hLW⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  have hvan : ∑ j : Fin N, lam j * L (p j) * L (p j) = 0 :=
    veronese2Dep_bilinear_vanish hlam L L
  have hsum_single : ∑ j : Fin N, lam j * L (p j) * L (p j) =
      lam j₀ * L (p j₀) * L (p j₀) := by
    refine Finset.sum_eq_single j₀ ?_ (fun h => absurd (Finset.mem_univ j₀) h)
    intro j _ hjj₀
    by_cases hjs : lam j = 0
    · simp [hjs]
    · have hj_mem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩
      have hpjW : p j ∈ W := by
        apply Submodule.subset_span
        refine ⟨⟨j, hj_mem⟩, ?_, rfl⟩
        simp [Subtype.ext_iff, hjj₀]
      have hLj0 : L (p j) = 0 := LinearMap.mem_ker.mp (hLW hpjW)
      simp [hLj0]
  rw [hsum_single] at hvan
  have hsq : L (p j₀) * L (p j₀) ≠ 0 := mul_ne_zero hLj₀ hLj₀
  have hmul_ne : lam j₀ * L (p j₀) * L (p j₀) ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero hj₀ hsq
  exact hmul_ne hvan

/-- Matrix placing the sorted elements of an `(r - 1)`-subset `A` in rows `0 .. r - 2`,
    an arbitrary vector `z` in row `r - 1`, and an arbitrary vector `w` in row `r`. -/
noncomputable def detInsertMatrix {X : Type*} [LinearOrder X] {r : ℕ}
    (v : X → (Fin (r + 1) → F)) (A : Finset X) (hA : A.card = r - 1)
    (z w : Fin (r + 1) → F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun i j =>
    if hi : i.val < r - 1 then
      v (A.orderEmbOfFin hA ⟨i.val, hi⟩) j
    else if i.val = r - 1 then z j
    else w j

/-- Linear functional `z ↦ det(detInsertMatrix v A hA z w)`. -/
noncomputable def detInsertForm {X : Type*} [LinearOrder X] {r : ℕ} (hr1 : 1 ≤ r)
    (v : X → (Fin (r + 1) → F)) (A : Finset X) (hA : A.card = r - 1)
    (w : Fin (r + 1) → F) : (Fin (r + 1) → F) →ₗ[F] F where
  toFun z := (detInsertMatrix v A hA z w).det
  map_add' z₁ z₂ := by
    let idx : Fin (r + 1) := ⟨r - 1, by omega⟩
    let M₀ := detInsertMatrix v A hA 0 w
    have hupd : ∀ z, detInsertMatrix v A hA z w = Matrix.updateRow M₀ idx z := by
      intro z; ext i j
      by_cases hi : i = idx
      · subst hi
        simp [detInsertMatrix, M₀, idx, Matrix.updateRow_self]
      · have hne : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
        simp [detInsertMatrix, M₀, idx, Matrix.updateRow_ne hi, hne]
    rw [hupd (z₁ + z₂), hupd z₁, hupd z₂, Matrix.det_updateRow_add]
  map_smul' c z := by
    let idx : Fin (r + 1) := ⟨r - 1, by omega⟩
    let M₀ := detInsertMatrix v A hA 0 w
    have hupd : ∀ u, detInsertMatrix v A hA u w = Matrix.updateRow M₀ idx u := by
      intro u; ext i j
      by_cases hi : i = idx
      · subst hi
        simp [detInsertMatrix, M₀, idx, Matrix.updateRow_self]
      · have hne : i.val ≠ r - 1 := fun h => hi (Fin.ext h)
        simp [detInsertMatrix, M₀, idx, Matrix.updateRow_ne hi, hne]
    rw [hupd (c • z), hupd z, Matrix.det_updateRow_smul, RingHom.id_apply, smul_eq_mul]

/-- `detInsertForm hr1 v A hA w (v a) = 0` for every `a ∈ A` (duplicate row). -/
lemma detInsertForm_vanish_of_mem {X : Type*} [LinearOrder X] {r : ℕ} (hr1 : 1 ≤ r)
    (v : X → (Fin (r + 1) → F)) (A : Finset X) (hA : A.card = r - 1)
    (w : Fin (r + 1) → F) {a : X} (ha : a ∈ A) :
    detInsertForm hr1 v A hA w (v a) = 0 := by
  have ha_range : a ∈ Set.range (A.orderEmbOfFin hA) := by
    rw [Finset.range_orderEmbOfFin]; exact ha
  obtain ⟨k, hk⟩ := ha_range
  let i₁ : Fin (r + 1) := ⟨k.val, by omega⟩
  let i₂ : Fin (r + 1) := ⟨r - 1, by omega⟩
  have hne : i₁ ≠ i₂ := by
    intro h
    have := congr_arg Fin.val h
    simp [i₁, i₂] at this
    omega
  apply Matrix.det_zero_of_row_eq hne
  ext j
  simp only [detInsertMatrix, Matrix.of_apply, i₁, i₂, k.isLt, ↓reduceDIte, lt_irrefl,
    ↓reduceIte, hk]

/-- **Sign-Cancellation Identity for `d = 2` (`arcDetForm` vs `detInsertForm`)**:
    For any `(r - 1)`-subset `A` and `u ∉ A`, `arcDetForm v (insert u A)` and
    `detInsertForm hr1 v A hA` differ by a fixed row-permutation sign `ε ∈ {1, -1}` independent
    of `w`, so their **products of pairs** coincide identically in ALL characteristics! -/
lemma arcDetForm_insert_mul_eq {X : Type*} [LinearOrder X] {r : ℕ} (hr1 : 1 ≤ r)
    (v : X → (Fin (r + 1) → F)) (A : Finset X) (hA : A.card = r - 1)
    {u : X} (hu : u ∉ A) (w₁ w₂ : Fin (r + 1) → F) :
    arcDetForm v (insert u A) w₁ * arcDetForm v (insert u A) w₂ =
      detInsertForm hr1 v A hA w₁ (v u) * detInsertForm hr1 v A hA w₂ (v u) := by
  have hC : (insert u A).card = r := by
    rw [Finset.card_insert_of_notMem hu, hA]; omega
  let eA := A.orderEmbOfFin hA
  let eC := (insert u A).orderEmbOfFin hC
  let rowElem : Fin (r + 1) → Option X := fun i =>
    if hi : i.val < r - 1 then some (eA ⟨i.val, hi⟩)
    else if i.val = r - 1 then some u
    else none
  let rowElemC : Fin (r + 1) → Option X := fun i =>
    if hi : i.val < r then some (eC ⟨i.val, hi⟩)
    else none
  have hbij : ∀ i : Fin (r + 1), ∃! j : Fin (r + 1), rowElemC j = rowElem i := by
    intro i
    by_cases hi1 : i.val < r - 1
    · have hxA : eA ⟨i.val, hi1⟩ ∈ A := Finset.orderEmbOfFin_mem A hA ⟨i.val, hi1⟩
      have hxC : eA ⟨i.val, hi1⟩ ∈ Set.range eC := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hxA
      obtain ⟨k, hk⟩ := hxC
      refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
      · simp only [rowElem, rowElemC, hi1, k.isLt, ↓reduceDIte, hk]
      · intro j hj
        by_cases hjr : j.val < r
        · simp only [rowElem, rowElemC, hi1, hjr, ↓reduceDIte, Option.some.injEq] at hj
          have hidx : (⟨j.val, hjr⟩ : Fin r) = k := eC.injective (hj.trans hk.symm)
          exact Fin.ext (by simpa using congr_arg Fin.val hidx)
        · simp [rowElem, rowElemC, hi1, hjr] at hj
    · by_cases hi2 : i.val = r - 1
      · have huC : u ∈ Set.range eC := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self u A
        obtain ⟨k, hk⟩ := huC
        refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
        · simp only [rowElem, rowElemC, hi2, lt_irrefl, k.isLt, ↓reduceDIte, ↓reduceIte, hk]
        · intro j hj
          by_cases hjr : j.val < r
          · simp only [rowElem, rowElemC, hi2, lt_irrefl, hjr, ↓reduceDIte, ↓reduceIte,
              Option.some.injEq] at hj
            have hidx : (⟨j.val, hjr⟩ : Fin r) = k := eC.injective (hj.trans hk.symm)
            exact Fin.ext (by simpa using congr_arg Fin.val hidx)
          · simp [rowElem, rowElemC, hi2, hjr] at hj
      · refine ⟨Fin.last r, ?_, ?_⟩
        · simp [rowElem, rowElemC, hi1, hi2]
        · intro j hj
          by_cases hjr : j.val < r
          · simp [rowElem, rowElemC, hi1, hi2, hjr] at hj
          · exact Fin.ext (by simp [Fin.last]; omega)
  let f : Fin (r + 1) → Fin (r + 1) := fun i => Classical.choose (hbij i)
  have hf_spec : ∀ i, rowElemC (f i) = rowElem i :=
    fun i => (Classical.choose_spec (hbij i)).1
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hre : rowElem i₁ = rowElem i₂ := by
      rw [← hf_spec i₁, ← hf_spec i₂, hEq]
    by_cases h1 : i₁.val < r - 1
    · by_cases h2 : i₂.val < r - 1
      · simp only [rowElem, h1, h2, ↓reduceDIte, Option.some.injEq] at hre
        have hidx : (⟨i₁.val, h1⟩ : Fin (r - 1)) = ⟨i₂.val, h2⟩ := eA.injective hre
        exact Fin.ext (by simpa using congr_arg Fin.val hidx)
      · by_cases h2' : i₂.val = r - 1
        · simp only [rowElem, h1, h2', lt_irrefl, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hre
          have hxA : eA ⟨i₁.val, h1⟩ ∈ A := Finset.orderEmbOfFin_mem A hA ⟨i₁.val, h1⟩
          rw [hre] at hxA
          exact absurd hxA hu
        · simp [rowElem, h1, h2, h2'] at hre
    · by_cases h1' : i₁.val = r - 1
      · by_cases h2 : i₂.val < r - 1
        · simp only [rowElem, h1', lt_irrefl, h2, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hre
          have hxA : eA ⟨i₂.val, h2⟩ ∈ A := Finset.orderEmbOfFin_mem A hA ⟨i₂.val, h2⟩
          rw [← hre] at hxA
          exact absurd hxA hu
        · by_cases h2' : i₂.val = r - 1
          · exact Fin.ext (by omega)
          · simp [rowElem, h1', h2, h2'] at hre
      · by_cases h2 : i₂.val < r - 1
        · simp [rowElem, h1, h1', h2] at hre
        · by_cases h2' : i₂.val = r - 1
          · simp [rowElem, h1, h1', h2'] at hre
          · exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hdet_eq : ∀ w : Fin (r + 1) → F,
      detInsertForm hr1 v A hA w (v u) = (Equiv.Perm.sign σ : F) * arcDetForm v (insert u A) w := by
    intro w
    rw [arcDetForm_apply_of_card v hC w]
    change (detInsertMatrix v A hA (v u) w).det =
      (Equiv.Perm.sign σ : F) * (arcDetMatrix v (insert u A) hC w).det
    have hmat : detInsertMatrix v A hA (v u) w =
        (arcDetMatrix v (insert u A) hC w).submatrix σ id := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq]
      have hspec : rowElemC (σ i) = rowElem i := hf_spec i
      by_cases hi1 : i.val < r - 1
      · have hσlt : (σ i).val < r := by
          by_contra hge
          simp [rowElem, rowElemC, hi1, hge] at hspec
        simp only [rowElem, rowElemC, hi1, hσlt, ↓reduceDIte, Option.some.injEq] at hspec
        have hσeq : σ i = Fin.castSucc ⟨(σ i).val, hσlt⟩ := Fin.ext rfl
        simp only [detInsertMatrix, arcDetMatrix, Matrix.of_apply, hi1, ↓reduceDIte]
        rw [hσeq, Fin.snoc_castSucc]
        exact congr_fun (congr_arg v hspec.symm) j
      · by_cases hi2 : i.val = r - 1
        · have hσlt : (σ i).val < r := by
            by_contra hge
            simp [rowElem, rowElemC, hi2, hge] at hspec
          simp only [rowElem, rowElemC, hi2, lt_irrefl, hσlt, ↓reduceDIte, ↓reduceIte,
            Option.some.injEq] at hspec
          have hσeq : σ i = Fin.castSucc ⟨(σ i).val, hσlt⟩ := Fin.ext rfl
          simp only [detInsertMatrix, arcDetMatrix, Matrix.of_apply, hi2, lt_irrefl,
            ↓reduceDIte, ↓reduceIte]
          rw [hσeq, Fin.snoc_castSucc]
          exact congr_fun (congr_arg v hspec.symm) j
        · have hσge : ¬ (σ i).val < r := by
            intro hlt
            simp [rowElem, rowElemC, hi1, hi2, hlt] at hspec
          have hσlast : σ i = Fin.last r := Fin.ext (by simp [Fin.last]; omega)
          simp only [detInsertMatrix, arcDetMatrix, Matrix.of_apply, hi1, hi2,
            ↓reduceDIte, ↓reduceIte]
          rw [hσlast, Fin.snoc_last]
    rw [hmat, Matrix.det_permute]
  rw [hdet_eq w₁, hdet_eq w₂]
  have hsq : ((Equiv.Perm.sign σ : ℤ) : F) * ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc arcDetForm v (insert u A) w₁ * arcDetForm v (insert u A) w₂
      = 1 * (arcDetForm v (insert u A) w₁ * arcDetForm v (insert u A) w₂) := (one_mul _).symm
    _ = (((Equiv.Perm.sign σ : ℤ) : F) * ((Equiv.Perm.sign σ : ℤ) : F)) *
          (arcDetForm v (insert u A) w₁ * arcDetForm v (insert u A) w₂) := by rw [hsq]
    _ = ((Equiv.Perm.sign σ : F) * arcDetForm v (insert u A) w₁) *
          ((Equiv.Perm.sign σ : F) * arcDetForm v (insert u A) w₂) := by ring

/-- The explicit `r`-subset product weight `y_lam(C) := ∏ x ∈ C, lam (e.symm x)` lifted from
    a Veronese-2 dependence `lam : Fin N → F`. -/
def veronese2Lift {X : Type*} {r N : ℕ} {X₀ : Finset X}
    (e : Fin N ≃ {x // x ∈ X₀}) (lam : Fin N → F) : RSubsetOn X₀ r → F :=
  fun C => ∏ x ∈ C.1.attach, lam (e.symm ⟨x.1, (Finset.mem_powersetCard.mp C.2).1 x.2⟩)

/-- **Universal Veronese-2 → `S_2` Lifting Theorem (All `r ≥ 1`, All Fields `F`)**:
    For ANY field `F` (arbitrary characteristic) and ANY `r ≥ 1`, if `lam ∈ veronese2Dep (v ∘ e)`,
    then the explicit product weight `veronese2Lift e lam` lies in
    `S_2 = ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂)`. -/
theorem veronese2Dep_lift_mem_ker_arcStar_d2 {X : Type*} [LinearOrder X]
    {r N : ℕ} (hr1 : 1 ≤ r) {X₀ : Finset X}
    (e : Fin N ≃ {x // x ∈ X₀})
    (v : X → (Fin (r + 1) → F))
    (j₁ j₂ : Rm1SubsetOn X₀ r → X)
    {lam : Fin N → F}
    (hlam : lam ∈ veronese2Dep (fun k : Fin N => v (e k).1)) :
    veronese2Lift e lam ∈
      LinearMap.ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂) := by
  rw [LinearMap.mem_ker]
  ext A t
  simp only [arcStarConstraintMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hA_sub : A.1 ⊆ X₀ := (Finset.mem_powersetCard.mp A.2).1
  have hA_card : A.1.card = r - 1 := (Finset.mem_powersetCard.mp A.2).2
  -- Define the two linear forms `L₁, L₂` for the given `t ∈ {0, 1, 2}`
  let w₁ : Fin (r + 1) → F :=
    match t with
    | ⟨0, _⟩ => v (j₂ A)
    | ⟨1, _⟩ => v (j₁ A)
    | ⟨2, _⟩ => v (j₁ A)
  let w₂ : Fin (r + 1) → F :=
    match t with
    | ⟨0, _⟩ => v (j₂ A)
    | ⟨1, _⟩ => v (j₂ A)
    | ⟨2, _⟩ => v (j₁ A)
  have ht_eq : ∀ u ∈ X₀ \ A.1,
      (arcDetForm v (insert u A.1) (v (j₁ A))) ^ t.val *
        (arcDetForm v (insert u A.1) (v (j₂ A))) ^ (2 - t.val) =
      arcDetForm v (insert u A.1) w₁ * arcDetForm v (insert u A.1) w₂ := by
    intro u _
    fin_cases t <;> simp [w₁, w₂, pow_two]
  -- Factor `∏_{a ∈ A} lam(e.symm a)` out of every term in the sum
  let prodA : F := ∏ a ∈ A.1.attach, lam (e.symm ⟨a.1, hA_sub a.2⟩)
  let F_term : X → F := fun u =>
    if hu : u ∈ X₀ then
      lam (e.symm ⟨u, hu⟩) *
        detInsertForm hr1 v A.1 hA_card w₁ (v u) *
        detInsertForm hr1 v A.1 hA_card w₂ (v u)
    else 0
  have hterm : ∀ u ∈ X₀ \ A.1,
      evalRSubsetOn (veronese2Lift (r := r) e lam) (insert u A.1) *
        (arcDetForm v (insert u A.1) (v (j₁ A))) ^ t.val *
        (arcDetForm v (insert u A.1) (v (j₂ A))) ^ (2 - t.val) =
      prodA * F_term u := by
    intro u hu
    have huX₀ : u ∈ X₀ := (Finset.mem_sdiff.mp hu).1
    have huA : u ∉ A.1 := (Finset.mem_sdiff.mp hu).2
    have hCmem : insert u A.1 ∈ X₀.powersetCard r := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset_iff.mpr ⟨huX₀, hA_sub⟩,
        by rw [Finset.card_insert_of_notMem huA, hA_card]; omega⟩
    have heval : evalRSubsetOn (veronese2Lift (r := r) e lam) (insert u A.1) =
        prodA * lam (e.symm ⟨u, huX₀⟩) := by
      simp only [evalRSubsetOn, hCmem, ↓reduceDIte, veronese2Lift]
      let g : X → F := fun x => if hx : x ∈ X₀ then lam (e.symm ⟨x, hx⟩) else 0
      have h1 : (∏ x ∈ (insert u A.1).attach,
          lam (e.symm ⟨x.1, (Finset.mem_powersetCard.mp hCmem).1 x.2⟩)) =
          ∏ x ∈ insert u A.1, g x := by
        rw [← Finset.prod_attach (insert u A.1) g]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hxX₀ : x.1 ∈ X₀ := (Finset.mem_powersetCard.mp hCmem).1 x.2
        simp [g, hxX₀]
      have h2 : prodA = ∏ x ∈ A.1, g x := by
        rw [← Finset.prod_attach A.1 g]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hxX₀ : x.1 ∈ X₀ := hA_sub x.2
        simp [g, hxX₀]
      rw [h1, h2, Finset.prod_insert huA]
      simp [g, huX₀, mul_comm]
    rw [mul_assoc, ht_eq u hu, arcDetForm_insert_mul_eq hr1 v A.1 hA_card huA w₁ w₂, heval]
    simp only [F_term, huX₀, ↓reduceDIte]
    ring
  have hsum_eq :
      ∑ u ∈ X₀ \ A.1,
        evalRSubsetOn (veronese2Lift (r := r) e lam) (insert u A.1) *
          (arcDetForm v (insert u A.1) (v (j₁ A))) ^ t.val *
          (arcDetForm v (insert u A.1) (v (j₂ A))) ^ (2 - t.val) =
      prodA * ∑ k : Fin N,
        lam k *
          detInsertForm hr1 v A.1 hA_card w₁ (v (e k).1) *
          detInsertForm hr1 v A.1 hA_card w₂ (v (e k).1) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    -- Extend the sum from `X₀ \ A.1` to all of `X₀`, since `detInsertForm` vanishes on `A.1`
    have hsum_X₀ :
        ∑ u ∈ X₀ \ A.1, F_term u =
        ∑ x ∈ X₀.attach,
          lam (e.symm x) *
            detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
            detInsertForm hr1 v A.1 hA_card w₂ (v x.1) := by
      have hrhs :
          (∑ x ∈ X₀.attach,
            lam (e.symm x) *
              detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
              detInsertForm hr1 v A.1 hA_card w₂ (v x.1)) =
          ∑ u ∈ X₀, F_term u := by
        rw [← Finset.sum_attach X₀ F_term]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [F_term, x.2]
      rw [hrhs]
      refine Finset.sum_subset Finset.sdiff_subset fun u huX₀ hu_not_sdiff => ?_
      have huA : u ∈ A.1 := by
        by_contra hnotA
        exact hu_not_sdiff (Finset.mem_sdiff.mpr ⟨huX₀, hnotA⟩)
      simp [F_term, huX₀, detInsertForm_vanish_of_mem hr1 v A.1 hA_card w₁ huA]
    -- Reindex `X₀.attach` via `e : Fin N ≃ {x // x ∈ X₀}`
    have hreindex :
        (∑ x ∈ X₀.attach,
          lam (e.symm x) *
            detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
            detInsertForm hr1 v A.1 hA_card w₂ (v x.1)) =
        ∑ k : Fin N,
          lam k *
            detInsertForm hr1 v A.1 hA_card w₁ (v (e k).1) *
            detInsertForm hr1 v A.1 hA_card w₂ (v (e k).1) := by
      have h1 : (∑ x ∈ X₀.attach,
          lam (e.symm x) *
            detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
            detInsertForm hr1 v A.1 hA_card w₂ (v x.1)) =
        ∑ x : {x // x ∈ X₀},
          lam (e.symm x) *
            detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
            detInsertForm hr1 v A.1 hA_card w₂ (v x.1) := by
        rfl
      rw [h1]
      exact (Equiv.sum_comp e (fun x : {x // x ∈ X₀} =>
        lam (e.symm x) *
          detInsertForm hr1 v A.1 hA_card w₁ (v x.1) *
          detInsertForm hr1 v A.1 hA_card w₂ (v x.1))).symm.trans (by
            refine Finset.sum_congr rfl fun k _ => by simp)
    rw [hsum_X₀, hreindex]
  rw [hsum_eq, veronese2Dep_bilinear_vanish hlam
    (detInsertForm hr1 v A.1 hA_card w₁)
    (detInsertForm hr1 v A.1 hA_card w₂), mul_zero]

/-- **End-to-End Route B Theorem (Variety Quadric Ideal → `dim S_2 ≥ 1`, All `r ≥ 1`, All Fields `F`)**:
    If an arc `X₀` of size `N` in `P^r(F)` lies on a variety `V` with vanishing quadratic ideal
    `I_V` satisfying `C(r + 2, 2) + 1 ≤ N + dim I_V`, then the `d = 2` star-constraint syzygy
    space `S_2 = ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂)` is **nontrivial**
    (`1 ≤ finrank F S_2`), unconditionally in ALL characteristics! -/
theorem variety_quadIdeal_implies_arcStar_d2_nontrivial {X : Type*} [LinearOrder X]
    {r N : ℕ} (hr1 : 1 ≤ r) {X₀ : Finset X}
    (e : Fin N ≃ {x // x ∈ X₀})
    (v : X → (Fin (r + 1) → F))
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => v (e j.1).1))
    (j₁ j₂ : Rm1SubsetOn X₀ r → X)
    (I_V : Submodule F (QuadIdx r → F))
    (hvanish : ∀ Q ∈ I_V, ∀ k : Fin N,
      ∑ q : QuadIdx r, Q q * (v (e k).1 q.1.1 * v (e k).1 q.1.2) = 0)
    (hN : Nat.choose (r + 2) 2 + 1 ≤ N + Module.finrank F I_V) :
    1 ≤ Module.finrank F
      (LinearMap.ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂)) := by
  classical
  obtain ⟨lam, hlam_mem, hlam_ne⟩ :=
    exists_nonzero_veronese2Dep_on_variety (fun k : Fin N => v (e k).1) I_V hvanish hN
  have hsupp_ge : r + 2 ≤ (Finset.univ.filter (fun k : Fin N => lam k ≠ 0)).card :=
    veronese2Dep_support_card_ge_r_add_two harc hlam_mem hlam_ne
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega :
    r ≤ (Finset.univ.filter (fun k : Fin N => lam k ≠ 0)).card)
  let C : Finset X := S.image (fun k => (e k).1)
  have hC_sub : C ⊆ X₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact (e k).2
  have hC_card : C.card = r := by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => e.injective (Subtype.ext h)), hS_card]
  have hC_mem : C ∈ X₀.powersetCard r := Finset.mem_powersetCard.mpr ⟨hC_sub, hC_card⟩
  have hy_mem : veronese2Lift e lam ∈
      LinearMap.ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂) :=
    veronese2Dep_lift_mem_ker_arcStar_d2 hr1 e v j₁ j₂ hlam_mem
  have hy_ne : veronese2Lift (r := r) e lam ≠ 0 := by
    intro h0
    have hC0 : veronese2Lift e lam ⟨C, hC_mem⟩ = 0 := congr_fun h0 ⟨C, hC_mem⟩
    have hprod_ne : veronese2Lift e lam ⟨C, hC_mem⟩ ≠ 0 := by
      simp only [veronese2Lift]
      refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
      rcases Finset.mem_image.mp x.2 with ⟨k, hkS, hkx⟩
      have hk_nz : lam k ≠ 0 := (Finset.mem_filter.mp (hS_sub hkS)).2
      have hsymm : e.symm ⟨x.1, (Finset.mem_powersetCard.mp hC_mem).1 x.2⟩ = k := by
        apply e.injective
        apply Subtype.ext
        simpa using hkx.symm
      rwa [hsymm]
    exact hprod_ne hC0
  have hpos : 0 < Module.finrank F
      (LinearMap.ker (arcStarConstraintMap 2 r X₀ v (arcDetForm v) j₁ j₂)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨veronese2Lift e lam, hy_mem⟩, fun h =>
      hy_ne (congr_arg Subtype.val h)⟩
  omega

end Veronese2ToArcStarS2

/-! ## Section 2: Route B ↔ Route C Exact Equivalence (`GaleSelfDualGen` ↔ `veronese2Dep`) -/

section GaleVeronese2Equivalence

variable {F : Type*} [Field F]

/-- The `(2r + 2)`-point configuration `E ∪ {p_0, ..., p_r}` in `F^(r+1)` formed by the
    standard simplex `stdBasisVec r u` (indices `0 .. r`) followed by `p m` (indices `r+1 .. 2r+1`). -/
def simplexUnion {r : ℕ} (p : Fin (r + 1) → Fin (r + 1) → F) :
    Fin ((r + 1) + (r + 1)) → Fin (r + 1) → F :=
  Fin.addCases (fun u => stdBasisVec r u) p

/-- **Route B → Route C**: If `P` is invertible and `simplexUnion p` admits a nowhere-zero
    Veronese-2 dependence `lam ∈ veronese2Dep (simplexUnion p)`, then `GaleSelfDualGen r p`
    holds with explicit Gale weight `c u = (-lam (castAdd (r + 1) u))⁻¹`. -/
theorem galeSelfDualGen_of_veronese2Dep_nowhere_zero {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    {lam : Fin ((r + 1) + (r + 1)) → F}
    (hlam : lam ∈ veronese2Dep (simplexUnion p))
    (hlam_nz : ∀ k, lam k ≠ 0) :
    GaleSelfDualGen r p := by
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of (fun u j => p j u)
  let μ : Fin (r + 1) → F := fun u => lam (Fin.castAdd (r + 1) u)
  let w : Fin (r + 1) → F := fun m => lam (Fin.natAdd (r + 1) m)
  have hμ_nz : ∀ u, μ u ≠ 0 := fun u => hlam_nz _
  have hw_nz : ∀ m, w m ≠ 0 := fun m => hlam_nz _
  -- Step 1: `P * diagonal w * Pᵀ = diagonal (-μ)`
  have hPDPt : P * Matrix.diagonal w * Pᵀ = Matrix.diagonal (fun u => -μ u) := by
    ext a b
    have hcoord := veronese2Dep_coord_mul_eq_zero hlam a b
    rw [Fin.sum_univ_add] at hcoord
    have hleft :
        (∑ u : Fin (r + 1), μ u * (stdBasisVec r u a * stdBasisVec r u b)) =
          if a = b then μ a else 0 := by
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp [stdBasisVec]
        · intro u _ hua
          simp [stdBasisVec, hua.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hua : a = u
        · subst hua; simp [stdBasisVec, Ne.symm hab]
        · simp [stdBasisVec, hua]
    have hsimp : (∑ u : Fin (r + 1),
        lam (Fin.castAdd (r + 1) u) * (simplexUnion p (Fin.castAdd (r + 1) u) a *
          simplexUnion p (Fin.castAdd (r + 1) u) b)) =
        if a = b then μ a else 0 := by
      simpa [simplexUnion, μ] using hleft
    have hright : (∑ m : Fin (r + 1),
        lam (Fin.natAdd (r + 1) m) * (simplexUnion p (Fin.natAdd (r + 1) m) a *
          simplexUnion p (Fin.natAdd (r + 1) m) b)) =
        (P * Matrix.diagonal w * Pᵀ) a b := by
      simp only [simplexUnion, Fin.addCases_right, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, P, Matrix.of_apply, w]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · simp; ring
      · intro k _ hkm; simp [hkm]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hsimp, hright] at hcoord
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      simp only [↓reduceIte] at hcoord
      exact eq_neg_of_add_eq_zero_right hcoord
    · simp only [Matrix.diagonal_apply_ne _ hab]
      simp only [hab, ↓reduceIte, zero_add] at hcoord
      exact hcoord
  -- Step 2: Invert `P * diagonal w * Pᵀ = diagonal (-μ)` to get `Pᵀ * diagonal (-μ)⁻¹ * P = diagonal w⁻¹`
  let c : Fin (r + 1) → F := fun u => (-μ u)⁻¹
  have hc_nz : ∀ u, c u ≠ 0 := fun u => inv_ne_zero (neg_ne_zero.mpr (hμ_nz u))
  have hdiag_inv_left : Matrix.diagonal c * Matrix.diagonal (fun u => -μ u) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [c, inv_mul_cancel₀ (hμ_nz a)]
    · simp [hab]
  have hPtCP : Pᵀ * Matrix.diagonal c * P = Matrix.diagonal (fun m => (w m)⁻¹) := by
    have hmul : (P * Matrix.diagonal w) * (Pᵀ * Matrix.diagonal c * P) =
        (P * Matrix.diagonal w) * Matrix.diagonal (fun m => (w m)⁻¹) := by
      calc (P * Matrix.diagonal w) * (Pᵀ * Matrix.diagonal c * P)
          = (P * Matrix.diagonal w * Pᵀ) * Matrix.diagonal c * P := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun u => -μ u) * Matrix.diagonal c * P := by rw [hPDPt]
        _ = 1 * P := by
            congr 1
            ext a b
            by_cases hab : a = b
            · subst hab; simp [c, mul_inv_cancel₀ (hμ_nz a)]
            · simp [hab]
        _ = P := Matrix.one_mul P
        _ = P * 1 := (Matrix.mul_one P).symm
        _ = P * (Matrix.diagonal w * Matrix.diagonal (fun m => (w m)⁻¹)) := by
            congr 1
            ext a b
            by_cases hab : a = b
            · subst hab; simp [mul_inv_cancel₀ (hw_nz a)]
            · simp [hab]
        _ = (P * Matrix.diagonal w) * Matrix.diagonal (fun m => (w m)⁻¹) := by
            simp [Matrix.mul_assoc]
    have hW_unit : IsUnit (Matrix.diagonal w).det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun m _ => hw_nz m)
    have hPW_unit : IsUnit (P * Matrix.diagonal w).det := by
      rw [Matrix.det_mul]; exact hP.mul hW_unit
    have hinv := congr_arg ((P * Matrix.diagonal w)⁻¹ * ·) hmul
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPW_unit, Matrix.one_mul] at hinv
    exact hinv
  rw [galeSelfDualGen_iff_matrix_diag]
  refine ⟨c, hc_nz, fun m n hmn => ?_⟩
  change (Pᵀ * Matrix.diagonal c * P) m n = 0
  rw [hPtCP, Matrix.diagonal_apply_ne _ hmn]

/-- **Route C → Route B**: Conversely, if `P` is invertible and `GaleSelfDualGen r p` holds,
    then `simplexUnion p` admits a nowhere-zero Veronese-2 dependence `lam ∈ veronese2Dep (simplexUnion p)`. -/
theorem veronese2Dep_nowhere_zero_of_galeSelfDualGen {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (hgale : GaleSelfDualGen r p) :
    ∃ lam ∈ veronese2Dep (simplexUnion p), ∀ k, lam k ≠ 0 := by
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of (fun u j => p j u)
  rw [galeSelfDualGen_iff_matrix_diag] at hgale
  rcases hgale with ⟨c, hc_nz, hoff⟩
  let d : Fin (r + 1) → F := fun m => (Pᵀ * Matrix.diagonal c * P) m m
  have hPtCP : Pᵀ * Matrix.diagonal c * P = Matrix.diagonal d := by
    ext m n
    by_cases hmn : m = n
    · subst hmn; simp [d]
    · simp only [Matrix.diagonal_apply_ne _ hmn]; exact hoff m n hmn
  have hc_unit : IsUnit (Matrix.diagonal c).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ => hc_nz u)
  have hd_unit : IsUnit (Matrix.diagonal d).det := by
    rw [← hPtCP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hP.mul hc_unit).mul hP
  have hd_nz : ∀ m, d m ≠ 0 := by
    intro m
    have hprod : ∏ k : Fin (r + 1), d k ≠ 0 := by
      rw [← Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mp hd_unit
    exact Finset.prod_ne_zero_iff.mp hprod m (Finset.mem_univ m)
  -- Invert to get `P * diagonal d⁻¹ * Pᵀ = diagonal c⁻¹`
  have hPDPt : P * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ = Matrix.diagonal (fun u => (c u)⁻¹) := by
    have hmul : (Pᵀ * Matrix.diagonal c) * (P * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ) =
        (Pᵀ * Matrix.diagonal c) * Matrix.diagonal (fun u => (c u)⁻¹) := by
      calc (Pᵀ * Matrix.diagonal c) * (P * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ)
          = (Pᵀ * Matrix.diagonal c * P) * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal d * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ := by rw [hPtCP]
        _ = 1 * Pᵀ := by
            congr 1
            ext a b
            by_cases hab : a = b
            · subst hab; simp [mul_inv_cancel₀ (hd_nz a)]
            · simp [hab]
        _ = Pᵀ := Matrix.one_mul Pᵀ
        _ = Pᵀ * 1 := (Matrix.mul_one Pᵀ).symm
        _ = Pᵀ * (Matrix.diagonal c * Matrix.diagonal (fun u => (c u)⁻¹)) := by
            congr 1
            ext a b
            by_cases hab : a = b
            · subst hab; simp [mul_inv_cancel₀ (hc_nz a)]
            · simp [hab]
        _ = (Pᵀ * Matrix.diagonal c) * Matrix.diagonal (fun u => (c u)⁻¹) := by
            simp [Matrix.mul_assoc]
    have hPtC_unit : IsUnit (Pᵀ * Matrix.diagonal c).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]; exact hP.mul hc_unit
    have hinv := congr_arg ((Pᵀ * Matrix.diagonal c)⁻¹ * ·) hmul
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPtC_unit, Matrix.one_mul] at hinv
    exact hinv
  let lam : Fin ((r + 1) + (r + 1)) → F :=
    Fin.addCases (fun u => -(c u)⁻¹) (fun m => (d m)⁻¹)
  refine ⟨lam, ?_, ?_⟩
  · change (veronese2Mat (simplexUnion p)).mulVec lam = 0
    ext q
    simp only [Matrix.mulVec, dotProduct, veronese2Mat, Matrix.of_apply, Pi.zero_apply]
    rw [Fin.sum_univ_add]
    have hleft :
        (∑ u : Fin (r + 1), (stdBasisVec r u q.1.1 * stdBasisVec r u q.1.2) * (-(c u)⁻¹)) =
          if q.1.1 = q.1.2 then -(c q.1.1)⁻¹ else 0 := by
      by_cases hab : q.1.1 = q.1.2
      · simp only [hab, ↓reduceIte]
        rw [← hab]
        rw [Finset.sum_eq_single q.1.1]
        · simp [stdBasisVec]
        · intro u _ hua; simp [stdBasisVec, hua.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hua : q.1.1 = u
        · subst hua; simp [stdBasisVec, Ne.symm hab]
        · simp [stdBasisVec, hua]
    have hright :
        (∑ m : Fin (r + 1), (p m q.1.1 * p m q.1.2) * (d m)⁻¹) =
          (P * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ) q.1.1 q.1.2 := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, P, Matrix.of_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · simp; ring
      · intro k _ hkm; simp [hkm]
      · intro h; exact absurd (Finset.mem_univ m) h
    have h1 : (∑ u : Fin (r + 1),
        simplexUnion p (Fin.castAdd (r + 1) u) q.1.1 *
          simplexUnion p (Fin.castAdd (r + 1) u) q.1.2 * lam (Fin.castAdd (r + 1) u)) =
        if q.1.1 = q.1.2 then -(c q.1.1)⁻¹ else 0 := by
      simpa [simplexUnion, lam] using hleft
    have h2 : (∑ m : Fin (r + 1),
        simplexUnion p (Fin.natAdd (r + 1) m) q.1.1 *
          simplexUnion p (Fin.natAdd (r + 1) m) q.1.2 * lam (Fin.natAdd (r + 1) m)) =
        (P * Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ) q.1.1 q.1.2 := by
      simp only [simplexUnion, lam, Fin.addCases_right]; exact hright
    rw [h1, h2, hPDPt]
    by_cases hab : q.1.1 = q.1.2
    · simp only [hab, ↓reduceIte, Matrix.diagonal_apply_eq]; ring
    · simp only [hab, ↓reduceIte, Matrix.diagonal_apply_ne _ hab, add_zero]
  · intro k
    refine Fin.addCases (fun u => ?_) (fun m => ?_) k
    · simp only [lam, Fin.addCases_left]
      exact neg_ne_zero.mpr (inv_ne_zero (hc_nz u))
    · simp only [lam, Fin.addCases_right]
      exact inv_ne_zero (hd_nz m)

/-- **Exact Route B ↔ Route C Equivalence (`GaleSelfDualGen` ↔ Nowhere-Zero `veronese2Dep`)**. -/
theorem galeSelfDualGen_iff_veronese2Dep_nowhere_zero {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det) :
    GaleSelfDualGen r p ↔
      ∃ lam ∈ veronese2Dep (simplexUnion p), ∀ k, lam k ≠ 0 :=
  ⟨veronese2Dep_nowhere_zero_of_galeSelfDualGen hP,
   fun ⟨_, hlam, hnz⟩ => galeSelfDualGen_of_veronese2Dep_nowhere_zero hP hlam hnz⟩

end GaleVeronese2Equivalence

/-! ## Section 3: Route C — Universal Hereditary Gale Rigidity → RNC → MDS Bound -/

section HereditaryGaleMDS

variable {F : Type*} [Field F]

/-- Weighted diagonal bilinear pairing `⟨x, y⟩_c = ∑ u, c u * x u * y u`. -/
def diagPair {r : ℕ} (c x y : Fin (r + 1) → F) : F :=
  ∑ u : Fin (r + 1), c u * x u * y u

/-- **Universal Hereditary Gale Weight Linear Independence (All `r ≥ 3`, All Fields `F`)**:
    Given three core points `p₀, p₁, p₂` and `r - 1` auxiliary points `q : Fin (r - 1) → F^(r+1)`
    such that:
    - `q` is linearly independent (`LinearIndependent F q`),
    - for every `j : Fin (r - 1)`, the `(r + 1)` vectors `{p₀, p₁, p₂} ∪ {q k | k ≠ j}` form a
      basis of `F^(r+1)` (arc condition),
    - for every `j : Fin (r - 1)`, `c j : Fin (r + 1) → F` is a nowhere-zero Gale weight making
      `{p₀, p₁, p₂} ∪ {q k | k ≠ j}` pairwise `⟨·, ·⟩_{c j}`-orthogonal,
    THEN the `r - 1` weights `c 0, ..., c (r - 2)` are **linearly independent**! -/
theorem hereditary_gale_weights_linearIndependent {r : ℕ} (hr3 : 3 ≤ r)
    (p₀ p₁ p₂ : Fin (r + 1) → F)
    (q : Fin (r - 1) → Fin (r + 1) → F)
    (hq_li : LinearIndependent F q)
    (c : Fin (r - 1) → Fin (r + 1) → F)
    (hc_nz : ∀ j u, c j u ≠ 0)
    -- Every `c j` is orthogonal on `{p₀, p₁, p₂}`
    (h01 : ∀ j, diagPair (c j) p₀ p₁ = 0)
    (h02 : ∀ j, diagPair (c j) p₀ p₂ = 0)
    (h12 : ∀ j, diagPair (c j) p₁ p₂ = 0)
    -- Every `c j` makes `q k` (`k ≠ j`) orthogonal to `p₀, p₁, p₂` and to `q l` (`l ≠ j, l ≠ k`)
    (hqp0 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₀ = 0)
    (hqp1 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₁ = 0)
    (hqp2 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₂ = 0)
    (hqq : ∀ j k l, k ≠ j → l ≠ j → k ≠ l → diagPair (c j) (q k) (q l) = 0)
    -- Arc condition: for each `j`, `{p₀, p₁, p₂} ∪ {q k | k ≠ j}` is linearly independent
    (hbasis : ∀ j : Fin (r - 1),
      let B : Fin 3 ⊕ {k : Fin (r - 1) // k ≠ j} → (Fin (r + 1) → F) :=
        Sum.elim (fun m => match m with | ⟨0, _⟩ => p₀ | ⟨1, _⟩ => p₁ | ⟨2, _⟩ => p₂)
          (fun k => q k.1)
      LinearIndependent F B) :
    LinearIndependent F c := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum j
  by_contra hαj
  -- Step 1: Show `diagPair (c j) (q j) p_m = 0` for `m ∈ {0, 1, 2}`
  have hqj_p : ∀ (v : Fin (r + 1) → F),
      (∀ i, i ≠ j → diagPair (c i) (q j) v = 0) →
      diagPair (c j) (q j) v = 0 := by
    intro v hv
    have h0 : ∑ u : Fin (r + 1), (∑ i : Fin (r - 1), α i • c i) u * q j u * v u = 0 := by
      rw [hsum]; simp
    have hswap :
        (∑ u : Fin (r + 1), (∑ i : Fin (r - 1), α i • c i) u * q j u * v u) =
        ∑ i : Fin (r - 1), α i * diagPair (c i) (q j) v := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagPair, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hswap] at h0
    have hsingle : (∑ i : Fin (r - 1), α i * diagPair (c i) (q j) v) =
        α j * diagPair (c j) (q j) v := by
      refine Finset.sum_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h)
      intro i _ hij
      rw [hv i hij, mul_zero]
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_left hαj
  have hqj0 : diagPair (c j) (q j) p₀ = 0 := hqj_p p₀ (fun i hij => hqp0 i j hij.symm)
  have hqj1 : diagPair (c j) (q j) p₁ = 0 := hqj_p p₁ (fun i hij => hqp1 i j hij.symm)
  have hqj2 : diagPair (c j) (q j) p₂ = 0 := hqj_p p₂ (fun i hij => hqp2 i j hij.symm)
  -- Step 2: Build the basis `B` of `F^(r+1)` from `{p₀, p₁, p₂} ∪ {q k | k ≠ j}`
  let ι := Fin 3 ⊕ {k : Fin (r - 1) // k ≠ j}
  let B : ι → (Fin (r + 1) → F) :=
    Sum.elim (fun m => match m with | ⟨0, _⟩ => p₀ | ⟨1, _⟩ => p₁ | ⟨2, _⟩ => p₂)
      (fun k => q k.1)
  have hB_li : LinearIndependent F B := hbasis j
  have hι_card : Fintype.card ι = r + 1 := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_unique]
    omega
  -- `B` is a basis of `Fin (r + 1) → F`, so its matrix is invertible and `⟨B x, B x⟩_{c j} ≠ 0`
  let eι : ι ≃ Fin (r + 1) := Fintype.equivOfCardEq (by rw [hι_card, Fintype.card_fin])
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun u col => B (eι.symm col) u
  have hM_li : LinearIndependent F (fun col : Fin (r + 1) => B (eι.symm col)) :=
    hB_li.comp eι.symm eι.symm.injective
  have hM_det : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hcomb : ∑ col : Fin (r + 1), v col • B (eι.symm col) = 0 := by
      ext u
      have hu := congr_fun hv_mul u
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hu
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hu
    have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.mp hM_li v hcomb)
    exact hv_ne hv0
  have hD_det : IsUnit (Matrix.diagonal (c j)).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ => hc_nz j u)
  -- Pairwise `⟨·, ·⟩_{c j}`-orthogonality of `B`
  have hB_orth : ∀ x y : ι, x ≠ y → diagPair (c j) (B x) (B y) = 0 := by
    have hsymm : ∀ a b, diagPair (c j) a b = diagPair (c j) b a := by
      intro a b; simp only [diagPair]
      refine Finset.sum_congr rfl fun u _ => by ring
    intro x y hxy
    rcases x with m₁ | k₁ <;> rcases y with m₂ | k₂
    · fin_cases m₁ <;> fin_cases m₂
      · exact absurd rfl hxy
      · exact h01 j
      · exact h02 j
      · rw [hsymm]; exact h01 j
      · exact absurd rfl hxy
      · exact h12 j
      · rw [hsymm]; exact h02 j
      · rw [hsymm]; exact h12 j
      · exact absurd rfl hxy
    · fin_cases m₁
      · rw [hsymm]; exact hqp0 j k₂.1 k₂.2
      · rw [hsymm]; exact hqp1 j k₂.1 k₂.2
      · rw [hsymm]; exact hqp2 j k₂.1 k₂.2
    · fin_cases m₂
      · exact hqp0 j k₁.1 k₁.2
      · exact hqp1 j k₁.1 k₁.2
      · exact hqp2 j k₁.1 k₁.2
    · exact hqq j k₁.1 k₂.1 k₁.2 k₂.2 (fun h => hxy (congr_arg Sum.inr (Subtype.ext h)))
  -- Therefore `Mᵀ * diagonal (c j) * M` is diagonal AND invertible, so `diagPair (c j) (B x) (B x) ≠ 0`!
  have hB_diag_nz : ∀ x : ι, diagPair (c j) (B x) (B x) ≠ 0 := by
    have hGram_diag : Mᵀ * Matrix.diagonal (c j) * M =
        Matrix.diagonal (fun col => diagPair (c j) (B (eι.symm col)) (B (eι.symm col))) := by
      ext col₁ col₂
      have hentry : (Mᵀ * Matrix.diagonal (c j) * M) col₁ col₂ =
          diagPair (c j) (B (eι.symm col₁)) (B (eι.symm col₂)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, M,
          Matrix.of_apply, diagPair]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]; ring
        · intro w _ hwu; simp [hwu]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hentry]
      by_cases h12 : col₁ = col₂
      · subst h12; simp
      · simp only [Matrix.diagonal_apply_ne _ h12]
        exact hB_orth _ _ (fun h => h12 (eι.symm.injective h))
    have hGram_det : IsUnit (Mᵀ * Matrix.diagonal (c j) * M).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      exact (hM_det.mul hD_det).mul hM_det
    rw [hGram_diag, Matrix.det_diagonal] at hGram_det
    have hprod_nz := isUnit_iff_ne_zero.mp hGram_det
    intro x
    have h := Finset.prod_ne_zero_iff.mp hprod_nz (eι x) (Finset.mem_univ _)
    simpa using h
  -- Step 3: Expand `q j` in the basis `B`
  let bas : Module.Basis ι F (Fin (r + 1) → F) :=
    basisOfLinearIndependentOfCardEqFinrank hB_li (by rw [hι_card, Module.finrank_fin_fun])
  have hbas_apply : ∀ x : ι, bas x = B x := fun x => by
    simp [bas]
  let coeff : ι → F := fun x => bas.repr (q j) x
  have hqj_exp : q j = ∑ x : ι, coeff x • B x := by
    have h := (bas.sum_repr (q j)).symm
    simpa [coeff, hbas_apply] using h
  -- Step 4: Every `Sum.inl m` coefficient vanishes since `⟨q j, p_m⟩_{c j} = 0` and `⟨p_m, p_m⟩_{c j} ≠ 0`
  have hcoeff_inl : ∀ m : Fin 3, coeff (Sum.inl m) = 0 := by
    intro m
    have hpair_zero : diagPair (c j) (q j) (B (Sum.inl m)) = 0 := by
      fin_cases m
      · exact hqj0
      · exact hqj1
      · exact hqj2
    have hpair_exp : diagPair (c j) (q j) (B (Sum.inl m)) =
        coeff (Sum.inl m) * diagPair (c j) (B (Sum.inl m)) (B (Sum.inl m)) := by
      conv_lhs =>
        rw [hqj_exp]
        simp only [diagPair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
      have hrewrite :
          (∑ x : ι, ∑ u : Fin (r + 1), c j u * (coeff x * B x u) * B (Sum.inl m) u) =
          ∑ x : ι, coeff x * diagPair (c j) (B x) (B (Sum.inl m)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [diagPair, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hrewrite]
      refine Finset.sum_eq_single (Sum.inl m) ?_ (fun h => absurd (Finset.mem_univ _) h)
      intro x _ hxm
      rw [hB_orth x (Sum.inl m) hxm, mul_zero]
    rw [hpair_exp] at hpair_zero
    exact (mul_eq_zero.mp hpair_zero).resolve_right (hB_diag_nz (Sum.inl m))
  -- Step 5: Thus `q j` is a linear combination of `{q k | k ≠ j}`, contradicting `hq_li`!
  have hqj_span : q j = ∑ k : {k : Fin (r - 1) // k ≠ j}, coeff (Sum.inr k) • q k.1 := by
    rw [hqj_exp, Fintype.sum_sum_type]
    have hzero : (∑ m : Fin 3, coeff (Sum.inl m) • B (Sum.inl m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hcoeff_inl m, zero_smul]
    rw [hzero, zero_add]
    rfl
  let β : Fin (r - 1) → F := fun k =>
    if hk : k = j then -1 else coeff (Sum.inr ⟨k, hk⟩)
  have hdep : ∑ k : Fin (r - 1), β k • q k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h1 : β j • q j = -(q j) := by simp [β]
    have h2 : (∑ k ∈ Finset.univ.erase j, β k • q k) =
        ∑ k : {k : Fin (r - 1) // k ≠ j}, coeff (Sum.inr k) • q k.1 := by
      rw [Finset.sum_subtype (Finset.univ.erase j) (p := fun k => k ≠ j) (fun k => by simp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [β, k.2]
    rw [h1, h2, ← hqj_span, neg_add_cancel]
  have hβj : β j = 0 := Fintype.linearIndependent_iff.mp hq_li β hdep j
  simp [β] at hβj

/-- **Universal Hereditary Gale → `(r - 1)`-Dimensional Hadamard Kernel (All `r ≥ 3`, All Fields `F`)**:
    Under the hypotheses of `hereditary_gale_weights_linearIndependent`,
    `r - 1 ≤ finrank F (ker (hadamardMat3 p₀ p₁ p₂).mulVecLin)`. -/
theorem hereditary_gale_implies_hadamardKer_dim_ge {r : ℕ} (hr3 : 3 ≤ r)
    (p₀ p₁ p₂ : Fin (r + 1) → F)
    (q : Fin (r - 1) → Fin (r + 1) → F)
    (hq_li : LinearIndependent F q)
    (c : Fin (r - 1) → Fin (r + 1) → F)
    (hc_nz : ∀ j u, c j u ≠ 0)
    (h01 : ∀ j, diagPair (c j) p₀ p₁ = 0)
    (h02 : ∀ j, diagPair (c j) p₀ p₂ = 0)
    (h12 : ∀ j, diagPair (c j) p₁ p₂ = 0)
    (hqp0 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₀ = 0)
    (hqp1 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₁ = 0)
    (hqp2 : ∀ j k, k ≠ j → diagPair (c j) (q k) p₂ = 0)
    (hqq : ∀ j k l, k ≠ j → l ≠ j → k ≠ l → diagPair (c j) (q k) (q l) = 0)
    (hbasis : ∀ j : Fin (r - 1),
      let B : Fin 3 ⊕ {k : Fin (r - 1) // k ≠ j} → (Fin (r + 1) → F) :=
        Sum.elim (fun m => match m with | ⟨0, _⟩ => p₀ | ⟨1, _⟩ => p₁ | ⟨2, _⟩ => p₂)
          (fun k => q k.1)
      LinearIndependent F B) :
    r - 1 ≤ Module.finrank F (LinearMap.ker (hadamardMat3 p₀ p₁ p₂).mulVecLin) := by
  have hc_li : LinearIndependent F c :=
    hereditary_gale_weights_linearIndependent hr3 p₀ p₁ p₂ q hq_li c hc_nz
      h01 h02 h12 hqp0 hqp1 hqp2 hqq hbasis
  let cKer : Fin (r - 1) → LinearMap.ker (hadamardMat3 p₀ p₁ p₂).mulVecLin := fun j =>
    ⟨c j, gale_weight_mem_ker_hadamardMat3 (h01 j) (h02 j) (h12 j)⟩
  have hcKer_li : LinearIndependent F cKer := by
    refine LinearIndependent.of_comp (LinearMap.ker (hadamardMat3 p₀ p₁ p₂).mulVecLin).subtype ?_
    exact hc_li
  have hle := hcKer_li.fintype_card_le_finrank
  simpa using hle

/-- **End-to-End Route C Theorem 1 (Hereditary Gale → `RNC_r` Rigidity, All `r ≥ 3`, All Fields `F`)**:
    Over ANY field `F` and ANY `r ≥ 3`, if a simplex-normalized `(r + 4)`-arc `E ∪ {p₀, p₁, p₂}`
    extends to a `(2r + 3)`-arc with hereditary `(2r + 2)`-Gale self-duality on the `r - 1`
    subarcs omitting `q_j`, then `E ∪ {p₀, p₁, p₂}` lies on an `RNC_r` (`OnRNCOn`). -/
theorem hereditary_gale_implies_r_plus_4_onRNC {X : Type*} {r : ℕ} (hr3 : 3 ≤ r)
    {T : Finset X} {v : X → (Fin (r + 1) → F)}
    (e : Fin (r + 1) → X) (p₀ p₁ p₂ : X)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec r k)
    (hp₀ : v p₀ = allOnesVec r)
    (hp₁_nz : ∀ u, v p₁ u ≠ 0) (hp₂_nz : ∀ u, v p₂ u ≠ 0)
    (hp₁_inj : Function.Injective (v p₁))
    (hT_sub : ∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂)
    (q : Fin (r - 1) → Fin (r + 1) → F)
    (hq_li : LinearIndependent F q)
    (c : Fin (r - 1) → Fin (r + 1) → F)
    (hc_nz : ∀ j u, c j u ≠ 0)
    (h01 : ∀ j, diagPair (c j) (allOnesVec r) (v p₁) = 0)
    (h02 : ∀ j, diagPair (c j) (allOnesVec r) (v p₂) = 0)
    (h12 : ∀ j, diagPair (c j) (v p₁) (v p₂) = 0)
    (hqp0 : ∀ j k, k ≠ j → diagPair (c j) (q k) (allOnesVec r) = 0)
    (hqp1 : ∀ j k, k ≠ j → diagPair (c j) (q k) (v p₁) = 0)
    (hqp2 : ∀ j k, k ≠ j → diagPair (c j) (q k) (v p₂) = 0)
    (hqq : ∀ j k l, k ≠ j → l ≠ j → k ≠ l → diagPair (c j) (q k) (q l) = 0)
    (hbasis : ∀ j : Fin (r - 1),
      let B : Fin 3 ⊕ {k : Fin (r - 1) // k ≠ j} → (Fin (r + 1) → F) :=
        Sum.elim (fun m => match m with
          | ⟨0, _⟩ => allOnesVec r | ⟨1, _⟩ => v p₁ | ⟨2, _⟩ => v p₂)
          (fun k => q k.1)
      LinearIndependent F B) :
    OnRNCOn T v := by
  have hker : r - 1 ≤ Module.finrank F
      (LinearMap.ker (hadamardMat3 (allOnesVec r) (v p₁) (v p₂)).mulVecLin) :=
    hereditary_gale_implies_hadamardKer_dim_ge hr3 (allOnesVec r) (v p₁) (v p₂)
      q hq_li c hc_nz h01 h02 h12 hqp0 hqp1 hqp2 hqq hbasis
  exact hadamardKer_dim_ge_implies_r_plus_4_onRNC (by omega) e p₀ p₁ p₂
    he_std hp₀ hp₁_nz hp₂_nz hp₁_inj hT_sub hker

/-- **End-to-End Route C Theorem 2 (Hereditary Gale → MDS Conjecture Bound `|S| ≤ |F| + 1`)**:
    Over ANY finite field `F` and ANY `r ≥ 3`, if an arc `S` of size `≥ r + 4` has the property
    that every `(r + 4)`-subarc extends (in simplex-normalized coordinates) to a hereditary
    `(2r + 2)`-Gale self-dual configuration of `r - 1` auxiliary points, then
    `S.card ≤ Fintype.card F + 1`. -/
theorem hereditary_gale_implies_mds_bound {X : Type*} [LinearOrder X] [Fintype F]
    {r : ℕ} (hr3 : 3 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hScard : r + 4 ≤ S.card)
    (hlocal : ∀ T : Finset X, T ⊆ S → T.card = r + 4 →
      ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) F, IsUnit M.det ∧
        ∃ (e : Fin (r + 1) → X) (p₀ p₁ p₂ : X),
          (∀ k, ∃ c : F, c ≠ 0 ∧ M.mulVec (v (e k)) = c • stdBasisVec r k) ∧
          M.mulVec (v p₀) = allOnesVec r ∧
          (∀ u, M.mulVec (v p₁) u ≠ 0) ∧
          (∀ u, M.mulVec (v p₂) u ≠ 0) ∧
          Function.Injective (M.mulVec (v p₁)) ∧
          (∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂) ∧
          ∃ (q : Fin (r - 1) → Fin (r + 1) → F) (c : Fin (r - 1) → Fin (r + 1) → F),
            LinearIndependent F q ∧
            (∀ j u, c j u ≠ 0) ∧
            (∀ j, diagPair (c j) (allOnesVec r) (M.mulVec (v p₁)) = 0) ∧
            (∀ j, diagPair (c j) (allOnesVec r) (M.mulVec (v p₂)) = 0) ∧
            (∀ j, diagPair (c j) (M.mulVec (v p₁)) (M.mulVec (v p₂)) = 0) ∧
            (∀ j k, k ≠ j → diagPair (c j) (q k) (allOnesVec r) = 0) ∧
            (∀ j k, k ≠ j → diagPair (c j) (q k) (M.mulVec (v p₁)) = 0) ∧
            (∀ j k, k ≠ j → diagPair (c j) (q k) (M.mulVec (v p₂)) = 0) ∧
            (∀ j k l, k ≠ j → l ≠ j → k ≠ l → diagPair (c j) (q k) (q l) = 0) ∧
            (∀ j : Fin (r - 1),
              let B : Fin 3 ⊕ {k : Fin (r - 1) // k ≠ j} → (Fin (r + 1) → F) :=
                Sum.elim (fun m => match m with
                  | ⟨0, _⟩ => allOnesVec r
                  | ⟨1, _⟩ => M.mulVec (v p₁)
                  | ⟨2, _⟩ => M.mulVec (v p₂))
                  (fun k => q k.1)
              LinearIndependent F B)) :
    S.card ≤ Fintype.card F + 1 := by
  refine local_gale_hadamardKer_implies_mds_bound (by omega) hv hScard (fun T hTS hTcard => ?_)
  rcases hlocal T hTS hTcard with
    ⟨M, hM, e, p₀, p₁, p₂, he_std, hp₀, hp₁_nz, hp₂_nz, hp₁_inj, hT_sub,
      q, c, hq_li, hc_nz, h01, h02, h12, hqp0, hqp1, hqp2, hqq, hbasis⟩
  exact ⟨M, hM, e, p₀, p₁, p₂, he_std, hp₀, hp₁_nz, hp₂_nz, hp₁_inj, hT_sub,
    hereditary_gale_implies_hadamardKer_dim_ge hr3 (allOnesVec r) (M.mulVec (v p₁))
      (M.mulVec (v p₂)) q hq_li c hc_nz h01 h02 h12 hqp0 hqp1 hqp2 hqq hbasis⟩

end HereditaryGaleMDS

end FiniteFieldFermat.Stage12
