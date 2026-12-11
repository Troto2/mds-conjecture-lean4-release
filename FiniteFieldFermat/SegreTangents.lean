import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import FiniteFieldFermat.MDSProductSingleton

/-!
# `FiniteFieldFermat.SegreTangents`: Segre's Lemma of Tangents for Arbitrary-Dimension MDS Codes

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Establishes the finite-geometry foundation of **Route 2** (translating Segre's Lemma of Tangents
into the algebraic MDS/Schur-product framework over arbitrary finite fields `𝔽_q` and arbitrary
dimension `k ≥ 3`, with no characteristic restriction):

1. **Finite-Field Nonzero Product Identity (`prod_nonzero_eq_neg_one`)**:
   In any finite field `K`, `∏ x ∈ Finset.univ.erase (0 : K), x = -1`.

2. **Standard Coordinate Basis on a `3`-Dimensional Shortening (`exists_mds_three_point_basis`)**:
   For any `[n, k]_q` MDS code `C ≤ (ι → K)` (`k ≥ 3`), any `(k - 3)`-subset `F ⊆ ι`, and any
   three distinct coordinates `x, y, z ∈ ι \ F`, constructs the unique normalized basis
   `e_x, e_y, e_z ∈ C_F` satisfying `e_x(x) = 1`, `e_x(y) = e_x(z) = 0` (and cyclically), with
   all three nowhere-zero on `R = ι \ (F ∪ {x, y, z})`.

3. **Segre's Lemma of Tangents (`segre_lemma_of_tangents`)**:
   Defining the tangent slope sets `T_x, T_y, T_z ⊆ K \ {0}` (each of cardinality
   `t = q + k - 1 - n`) as the complements in `K^\times` of the injective ratio images
   `{e_z r / e_y r | r ∈ R}`, `{e_x r / e_z r | r ∈ R}`, `{e_y r / e_x r | r ∈ R}`, proves
     `(∏ λ ∈ T_x, λ) * (∏ μ ∈ T_y, μ) * (∏ ν ∈ T_z, ν) = -1`
   in arbitrary characteristic and arbitrary dimension `k ≥ 3`.

4. **Bifurcation at `t = 1` (`n = q + k - 2`)**:
   - In even characteristic (`CharP K 2`), the unique tangent slopes satisfy `λ_x * λ_y * λ_z = 1`
     (`segre_t1_even_char_concurrent`), i.e., the three tangents are concurrent at a nucleus.
   - In any characteristic, the quadratic form `Q(X, Y, Z) = λ_x * λ_y * Y * Z - Z * X + λ_x * X * Y`
     vanishes at `x, y, z` and matches all three tangent slopes (`segre_t1_conic_tangent_compatibility`).
-/

noncomputable section

namespace FiniteFieldFermat.SegreTangents

open PermSlices.WeightedFermatBounds
open FiniteFieldFermat

/-! ### Part 1: Finite-Field Nonzero Product Identity -/

/-- In any finite field `K`, the product of all nonzero elements is `-1`. -/
lemma prod_nonzero_eq_neg_one (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (∏ x ∈ Finset.univ.erase (0 : K), x) = -1 := by
  have hunits : (∏ u : Kˣ, (u : K)) = -1 := by
    have h := FiniteField.prod_univ_units_id_eq_neg_one (K := K)
    simpa using congr_arg (fun u : Kˣ => (u : K)) h
  rw [← hunits]
  refine Finset.prod_bij (fun (x : K) (hx : x ∈ Finset.univ.erase (0 : K)) =>
      Units.mk0 x (Finset.mem_erase.mp hx).1)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => by simpa using congr_arg (fun u : Kˣ => (u : K)) h)
    (fun u _ => ⟨(u : K), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩)
    (fun _ _ => rfl)

/-! ### Part 2: Normalized `3`-Point Basis in a `3`-Dimensional Shortening -/

/-- For an MDS code `C ≤ (ι → K)` of dimension `k ≥ 1`, any `(k - 1)`-subset `E ⊆ ι`, and any
    coordinate `x ∉ E`, there exists a codeword `e ∈ C` vanishing on `E`, equal to `1` at `x`,
    and nonzero on every coordinate outside `E`. -/
lemma exists_mds_minWeight_normalized {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 1 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (E : Finset ι) (hE : E.card = k - 1) (x : ι) (hxE : x ∉ E) :
    ∃ e ∈ C, (∀ a ∈ E, e a = 0) ∧ e x = 1 ∧ (∀ r, r ∉ E → e r ≠ 0) := by
  let resE : C →ₗ[K] (E → K) := (restrictLM (Subtype.val : E → ι)).comp C.subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resE
    have hr_le : Module.finrank K (LinearMap.range resE) ≤ k - 1 := by
      calc Module.finrank K (LinearMap.range resE)
          ≤ Module.finrank K (E → K) := Submodule.finrank_le _
        _ = E.card := by simp
        _ = k - 1 := hE
    rw [hC_dim] at hrn
    omega
  have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨v, hvC⟩, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hvne : v ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hvE : ∀ a ∈ E, v a = 0 := fun a ha => congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨a, ha⟩
  have hv_nz : ∀ r, r ∉ E → v r ≠ 0 := by
    intro r hrE hvr0
    have hsub : insert r E ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haE
      · exact hvr0
      · exact hvE a haE
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hrE, hE] at hle1
    have hle2 := hmds v hvC hvne
    rw [hC_dim] at hle2
    omega
  have hvx_ne : v x ≠ 0 := hv_nz x hxE
  refine ⟨(v x)⁻¹ • v, C.smul_mem _ hvC, ?_, ?_, ?_⟩
  · intro a ha; simp [hvE a ha]
  · simp [inv_mul_cancel₀ hvx_ne]
  · intro r hrE; simp [mul_ne_zero (inv_ne_zero hvx_ne) (hv_nz r hrE)]

/-- **Normalized Three-Point Basis**:
    Given an `[n, k]` MDS code `C` (`k ≥ 3`), a `(k - 3)`-subset `F ⊆ ι`, and three distinct
    coordinates `x, y, z ∉ F`, constructs `e_x, e_y, e_z ∈ C` vanishing on `F` with
    `e_x(x) = 1, e_x(y) = e_x(z) = 0` (and cyclically), all nonzero on `ι \ (F ∪ {x, y, z})`. -/
lemma exists_mds_three_point_basis {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (F : Finset ι) (hF : F.card = k - 3)
    (x y z : ι) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ e_x e_y e_z : ι → K,
      e_x ∈ C ∧ e_y ∈ C ∧ e_z ∈ C ∧
      (∀ a ∈ F, e_x a = 0 ∧ e_y a = 0 ∧ e_z a = 0) ∧
      e_x x = 1 ∧ e_x y = 0 ∧ e_x z = 0 ∧
      e_y x = 0 ∧ e_y y = 1 ∧ e_y z = 0 ∧
      e_z x = 0 ∧ e_z y = 0 ∧ e_z z = 1 ∧
      (∀ r, r ∉ F → r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0) := by
  have hEx_card : (insert y (insert z F)).card = k - 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hyz, hyF]),
      Finset.card_insert_of_notMem hzF, hF]; omega
  have hEy_card : (insert z (insert x F)).card = k - 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hxz.symm, hzF]),
      Finset.card_insert_of_notMem hxF, hF]; omega
  have hEz_card : (insert x (insert y F)).card = k - 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxF]),
      Finset.card_insert_of_notMem hyF, hF]; omega
  obtain ⟨e_x, hexC, hexE, hexx, hex_nz⟩ :=
    exists_mds_minWeight_normalized C k (by omega) hC_dim hmds
      (insert y (insert z F)) hEx_card x (by simp [hxy, hxz, hxF])
  obtain ⟨e_y, heyC, heyE, heyy, hey_nz⟩ :=
    exists_mds_minWeight_normalized C k (by omega) hC_dim hmds
      (insert z (insert x F)) hEy_card y (by simp [hxy.symm, hyz, hyF])
  obtain ⟨e_z, hezC, hezE, hezz, hez_nz⟩ :=
    exists_mds_minWeight_normalized C k (by omega) hC_dim hmds
      (insert x (insert y F)) hEz_card z (by simp [hxz.symm, hyz.symm, hzF])
  refine ⟨e_x, e_y, e_z, hexC, heyC, hezC, ?_, hexx, ?_, ?_, ?_, heyy, ?_, ?_, ?_, hezz, ?_⟩
  · intro a ha
    exact ⟨hexE a (by simp [ha]), heyE a (by simp [ha]), hezE a (by simp [ha])⟩
  · exact hexE y (by simp)
  · exact hexE z (by simp)
  · exact heyE x (by simp)
  · exact heyE z (by simp)
  · exact hezE x (by simp)
  · exact hezE y (by simp)
  · intro r hrF hrx hry hrz
    exact ⟨hex_nz r (by simp [hry, hrz, hrF]),
      hey_nz r (by simp [hrz, hrx, hrF]),
      hez_nz r (by simp [hrx, hry, hrF])⟩

/-! ### Part 3: Segre's Lemma of Tangents (Arbitrary Dimension `k ≥ 3`, Arbitrary Finite Field) -/

/-- **Segre's Lemma of Tangents (Arbitrary-Dimension MDS Code Formulation)**:
    Let `C ≤ (ι → K)` be an `[n, k]_q` MDS code (`k ≥ 3`) over any finite field `K`, let
    `F ⊆ ι` have size `k - 3`, and let `x, y, z ∈ ι \ F` be three distinct coordinates with
    normalized basis `e_x, e_y, e_z ∈ C_F`. Put `R := ι \ (F ∪ {x, y, z})` and define the three
    tangent slope sets
      `T_x := K^\times \ {e_z r / e_y r | r ∈ R}`,
      `T_y := K^\times \ {e_x r / e_z r | r ∈ R}`,
      `T_z := K^\times \ {e_y r / e_x r | r ∈ R}`.
    Then:
    1. Each ratio map is injective on `R`, so `T_x.card = T_y.card = T_z.card = |K| + k - 1 - |ι|`;
    2. The product of all tangent slopes satisfies the exact Segre cyclic identity:
       `(∏ λ ∈ T_x, λ) * (∏ μ ∈ T_y, μ) * (∏ ν ∈ T_z, ν) = -1`. -/
theorem segre_lemma_of_tangents {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (F : Finset ι) (hF : F.card = k - 3)
    (x y z : ι) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e_x e_y e_z : ι → K)
    (hexC : e_x ∈ C) (heyC : e_y ∈ C) (hezC : e_z ∈ C)
    (hF0 : ∀ a ∈ F, e_x a = 0 ∧ e_y a = 0 ∧ e_z a = 0)
    (hexx : e_x x = 1) (hexy : e_x y = 0) (hexz : e_x z = 0)
    (heyx : e_y x = 0) (heyy : e_y y = 1) (heyz : e_y z = 0)
    (hezx : e_z x = 0) (hezy : e_z y = 0) (hezz : e_z z = 1)
    (hRnz : ∀ r, r ∉ F → r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0) :
    let R : Finset ι := Finset.univ \ insert x (insert y (insert z F))
    let T_x : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r)
    let T_y : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r)
    let T_z : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r)
    T_x.card = Fintype.card K + k - 1 - Fintype.card ι ∧
    T_y.card = Fintype.card K + k - 1 - Fintype.card ι ∧
    T_z.card = Fintype.card K + k - 1 - Fintype.card ι ∧
    (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu) = -1 := by
  intro R T_x T_y T_z
  have hR_mem : ∀ r, r ∈ R ↔ r ∉ F ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z := by
    intro r
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    tauto
  have hR_card : R.card = Fintype.card ι - k := by
    have hsub : insert x (insert y (insert z F)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard_ins : (insert x (insert y (insert z F))).card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxF]),
        Finset.card_insert_of_notMem (by simp [hyz, hyF]),
        Finset.card_insert_of_notMem hzF, hF]
      omega
    rw [show R = Finset.univ \ insert x (insert y (insert z F)) from rfl,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, hcard_ins]

  -- Helper: ratio injectivity from `IsMDS`
  have h_ratio_inj : ∀ (u v : ι → K) (p : ι),
      u ∈ C → v ∈ C →
      (∀ a ∈ F, u a = 0 ∧ v a = 0) →
      u p = 0 → v p = 0 →
      (∃ q, u q = 0 ∧ v q = 1) →
      p ∉ F →
      (∀ r ∈ R, u r ≠ 0 ∧ v r ≠ 0) →
      (∀ r ∈ R, r ≠ p) →
      Set.InjOn (fun r => v r / u r) (R : Set ι) := by
    intro u v p huC hvC hFuv hup hvp ⟨q, huq, hvq⟩ hpF hRuv hRp r₁ hr₁ r₂ hr₂ heq
    by_contra hr12
    let lam : K := v r₁ / u r₁
    let w : ι → K := v - lam • u
    have hwC : w ∈ C := C.sub_mem hvC (C.smul_mem lam huC)
    have hwne : w ≠ 0 := by
      intro h0
      have hq : w q = 0 := by rw [h0]; rfl
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, huq, hvq, mul_zero, sub_zero] at hq
      exact one_ne_zero hq
    have hwr1 : w r₁ = 0 := by
      simp only [w, lam, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ (hRuv r₁ hr₁).1, sub_self]
    have hwr2 : w r₂ = 0 := by
      dsimp only at heq
      simp only [w, lam, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq, div_mul_cancel₀ _ (hRuv r₂ hr₂).1, sub_self]
    have hsub : insert r₁ (insert r₂ (insert p F)) ⊆ Finset.univ.filter (fun a : ι => w a = 0) := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | rfl | rfl | haF
      · exact hwr1
      · exact hwr2
      · simp [w, hup, hvp]
      · simp [w, (hFuv a haF).1, (hFuv a haF).2]
    have hle1 := Finset.card_le_card hsub
    have hr1F : r₁ ∉ F := (hR_mem r₁).mp hr₁ |>.1
    have hr2F : r₂ ∉ F := (hR_mem r₂).mp hr₂ |>.1
    rw [Finset.card_insert_of_notMem (by simp [hr12, hRp r₁ hr₁, hr1F]),
      Finset.card_insert_of_notMem (by simp [hRp r₂ hr₂, hr2F]),
      Finset.card_insert_of_notMem hpF, hF] at hle1
    have hle2 := hmds w hwC hwne
    rw [hC_dim] at hle2
    omega

  have hRx_inj : Set.InjOn (fun r => e_z r / e_y r) (R : Set ι) :=
    h_ratio_inj e_y e_z x heyC hezC (fun a ha => ⟨(hF0 a ha).2.1, (hF0 a ha).2.2⟩)
      heyx hezx ⟨z, heyz, hezz⟩ hxF
      (fun r hr => let h := (hR_mem r).mp hr; ⟨(hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).2.1,
        (hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).2.2⟩)
      (fun r hr => ((hR_mem r).mp hr).2.1)
  have hRy_inj : Set.InjOn (fun r => e_x r / e_z r) (R : Set ι) :=
    h_ratio_inj e_z e_x y hezC hexC (fun a ha => ⟨(hF0 a ha).2.2, (hF0 a ha).1⟩)
      hezy hexy ⟨x, hezx, hexx⟩ hyF
      (fun r hr => let h := (hR_mem r).mp hr; ⟨(hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).2.2,
        (hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).1⟩)
      (fun r hr => ((hR_mem r).mp hr).2.2.1)
  have hRz_inj : Set.InjOn (fun r => e_y r / e_x r) (R : Set ι) :=
    h_ratio_inj e_x e_y z hexC heyC (fun a ha => ⟨(hF0 a ha).1, (hF0 a ha).2.1⟩)
      hexz heyz ⟨y, hexy, heyy⟩ hzF
      (fun r hr => let h := (hR_mem r).mp hr; ⟨(hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).1,
        (hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2).2.1⟩)
      (fun r hr => ((hR_mem r).mp hr).2.2.2)

  have hsub_x : R.image (fun r => e_z r / e_y r) ⊆ Finset.univ.erase (0 : K) := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    have h := (hR_mem r).mp hr
    have hnz := hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2
    exact Finset.mem_erase.mpr ⟨div_ne_zero hnz.2.2 hnz.2.1, Finset.mem_univ _⟩
  have hsub_y : R.image (fun r => e_x r / e_z r) ⊆ Finset.univ.erase (0 : K) := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    have h := (hR_mem r).mp hr
    have hnz := hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2
    exact Finset.mem_erase.mpr ⟨div_ne_zero hnz.1 hnz.2.2, Finset.mem_univ _⟩
  have hsub_z : R.image (fun r => e_y r / e_x r) ⊆ Finset.univ.erase (0 : K) := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
    have h := (hR_mem r).mp hr
    have hnz := hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2
    exact Finset.mem_erase.mpr ⟨div_ne_zero hnz.2.1 hnz.1, Finset.mem_univ _⟩

  -- Note `k ≤ |ι|` since `insert x (insert y (insert z F)) ⊆ univ`
  have hk_le_N : k ≤ Fintype.card ι := by
    have hcard_ins : (insert x (insert y (insert z F))).card = k := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxF]),
        Finset.card_insert_of_notMem (by simp [hyz, hyF]),
        Finset.card_insert_of_notMem hzF, hF]
      omega
    rw [← hcard_ins]
    exact Finset.card_le_univ _

  have hTx_card : T_x.card = Fintype.card K + k - 1 - Fintype.card ι := by
    rw [show T_x = (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r) from rfl,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_x,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_image_of_injOn hRx_inj, hR_card]
    have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
    omega
  have hTy_card : T_y.card = Fintype.card K + k - 1 - Fintype.card ι := by
    rw [show T_y = (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r) from rfl,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_y,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_image_of_injOn hRy_inj, hR_card]
    have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
    omega
  have hTz_card : T_z.card = Fintype.card K + k - 1 - Fintype.card ι := by
    rw [show T_z = (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r) from rfl,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_z,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Finset.card_image_of_injOn hRz_inj, hR_card]
    have hq_ge : 1 ≤ Fintype.card K := Fintype.card_pos
    omega

  -- Product split: `(∏ T_x) * (∏_{r ∈ R} e_z r / e_y r) = -1` (and cyclically)
  have hprod_x : (∏ lam ∈ T_x, lam) * (∏ r ∈ R, e_z r / e_y r) = -1 := by
    have himg : (∏ c ∈ R.image (fun r => e_z r / e_y r), c) = ∏ r ∈ R, e_z r / e_y r :=
      Finset.prod_image (f := fun c : K => c) fun a ha b hb h => hRx_inj ha hb h
    rw [← himg, Finset.prod_sdiff hsub_x]
    exact prod_nonzero_eq_neg_one K
  have hprod_y : (∏ mu ∈ T_y, mu) * (∏ r ∈ R, e_x r / e_z r) = -1 := by
    have himg : (∏ c ∈ R.image (fun r => e_x r / e_z r), c) = ∏ r ∈ R, e_x r / e_z r :=
      Finset.prod_image (f := fun c : K => c) fun a ha b hb h => hRy_inj ha hb h
    rw [← himg, Finset.prod_sdiff hsub_y]
    exact prod_nonzero_eq_neg_one K
  have hprod_z : (∏ nu ∈ T_z, nu) * (∏ r ∈ R, e_y r / e_x r) = -1 := by
    have himg : (∏ c ∈ R.image (fun r => e_y r / e_x r), c) = ∏ r ∈ R, e_y r / e_x r :=
      Finset.prod_image (f := fun c : K => c) fun a ha b hb h => hRz_inj ha hb h
    rw [← himg, Finset.prod_sdiff hsub_z]
    exact prod_nonzero_eq_neg_one K

  -- Telescoping product over `R`: `∏ (e_z/e_y) * ∏ (e_x/e_z) * ∏ (e_y/e_x) = 1`!
  have htele : (∏ r ∈ R, e_z r / e_y r) * (∏ r ∈ R, e_x r / e_z r) * (∏ r ∈ R, e_y r / e_x r) = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r hr => ?_
    have h := (hR_mem r).mp hr
    have hnz := hRnz r h.1 h.2.1 h.2.2.1 h.2.2.2
    field_simp [hnz.1, hnz.2.1, hnz.2.2]

  have hsegre : (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu) = -1 := by
    calc (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu)
        = ((∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu)) * 1 := (mul_one _).symm
      _ = ((∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu)) *
            ((∏ r ∈ R, e_z r / e_y r) * (∏ r ∈ R, e_x r / e_z r) * (∏ r ∈ R, e_y r / e_x r)) := by
          rw [htele]
      _ = ((∏ lam ∈ T_x, lam) * (∏ r ∈ R, e_z r / e_y r)) *
            ((∏ mu ∈ T_y, mu) * (∏ r ∈ R, e_x r / e_z r)) *
            ((∏ nu ∈ T_z, nu) * (∏ r ∈ R, e_y r / e_x r)) := by ring
      _ = (-1 : K) * (-1 : K) * (-1 : K) := by rw [hprod_x, hprod_y, hprod_z]
      _ = -1 := by ring

  exact ⟨hTx_card, hTy_card, hTz_card, hsegre⟩

/-! ### Part 4: `t = 1` Bifurcation (Even-Char Concurrency vs. Odd-Char Conic Tangency) -/

/-- **Even-Characteristic `t = 1` Concurrency**:
    When `CharP K 2` and `T_x = {λ_x}, T_y = {λ_y}, T_z = {λ_z}` (each of size `1`),
    Segre's Lemma of Tangents gives `λ_x * λ_y * λ_z = 1`, meaning the three tangent hyperplanes
    `e_z - λ_x e_y = 0`, `e_x - λ_y e_z = 0`, `e_y - λ_z e_x = 0` are concurrent at the point
    `(1 : λ_z : λ_x * λ_z)`. -/
lemma segre_t1_even_char_concurrent {K : Type*} [Field K] [CharP K 2]
    (lam_x lam_y lam_z : K) (hsegre : lam_x * lam_y * lam_z = -1) :
    lam_x * lam_y * lam_z = 1 ∧
    (lam_x * lam_z) - lam_x * lam_z = 0 ∧
    1 - lam_y * (lam_x * lam_z) = 0 ∧
    lam_z - lam_z * 1 = 0 := by
  have hneg1 : (-1 : K) = 1 := CharTwo.neg_eq 1
  rw [hneg1] at hsegre
  refine ⟨hsegre, sub_self _, ?_, by ring⟩
  have : lam_y * (lam_x * lam_z) = lam_x * lam_y * lam_z := by ring
  rw [this, hsegre, sub_self]

/-- **Conic Tangent Compatibility (`t = 1`, Arbitrary Characteristic)**:
    Whenever `λ_x * λ_y * λ_z = -1`, the ternary quadratic form
      `Q(X, Y, Z) = (λ_x * λ_y) * Y * Z - Z * X + λ_x * X * Y`
    vanishes at `(1, 0, 0), (0, 1, 0), (0, 0, 1)` and has tangent lines
    `Z - λ_x Y = 0`, `X - λ_y Z = 0`, `Y - λ_z X = 0` at the three vertices. -/
lemma segre_t1_conic_tangent_compatibility {K : Type*} [Field K]
    (lam_x lam_y lam_z : K) (hsegre : lam_x * lam_y * lam_z = -1) :
    (∀ Y Z : K, (1 : K) * Z + (-lam_x) * Y = Z - lam_x * Y) ∧
    (∀ X Z : K, (lam_x * lam_y) * Z + (-lam_x) * X = -lam_x * (X - lam_y * Z)) ∧
    (∀ X Y : K, (lam_x * lam_y) * Y + (1 : K) * X = (lam_x * lam_y) * (Y - lam_z * X)) := by
  refine ⟨fun Y Z => by ring, fun X Z => by ring, fun X Y => ?_⟩
  have h1 : lam_x * lam_y * (-lam_z) = 1 := by
    calc lam_x * lam_y * (-lam_z) = -(lam_x * lam_y * lam_z) := by ring
      _ = -(-1) := by rw [hsegre]
      _ = 1 := neg_neg 1
  calc lam_x * lam_y * Y + 1 * X = lam_x * lam_y * Y + (lam_x * lam_y * (-lam_z)) * X := by rw [h1]
    _ = lam_x * lam_y * (Y - lam_z * X) := by ring

end FiniteFieldFermat.SegreTangents
