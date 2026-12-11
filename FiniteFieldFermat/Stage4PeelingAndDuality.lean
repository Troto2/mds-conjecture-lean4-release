import FiniteFieldFermat.Stage4FanBoundary

/-!
# Stage 4 Link 1 & Coordinate-Free Duality: Peeling, Theorem A, and Theorem B

Pure-kernel Lean 4 formalization of the Stage 4 structural reductions connecting
`ker D_r^{(e)}` to `ker D_r^{(1)}` and the coordinate-free dual-code coboundary
characterization (all `r ≥ 1`, zero coordinates, zero `sorry`, zero `native_decide`):

1. **Link 1 (`PeelingReduction`)**:
   - `peeling_Dr_e_to_Dr_1`: Peeling any `(e - 1)`-subset `P ⊆ X₀` maps any
     `x ∈ ker D_r^{(e)}(X₀)` to `z_P(C) = x(C) * ∏ p ∈ P, α C (v p) ∈ ker D_r^{(1)}(X₀ \ P)`,
     preserving everywhere-nonzeroness.
   - `peeling_cross_subset_compatibility` & `peeling_single_point_swap_compatibility`:
     Exact compatibility across any two peeled subsets `P, Q`.
   - `boundary_mds_code_peels_to_Dr_1_family`: Direct bridge from
     `Stage4FanBoundary.extension_obstruction_boundary_ker_witness` producing a compatible
     family of everywhere-nonzero `ker D_r^{(1)}` witnesses on every peeled subset.

2. **Theorem A (`DualCodeCharacterization`)**:
   - `theorem_A_ker_Dr_1_iff_dual_code_annihilator`: Over ANY field `F` and for ANY `r`,
     an arc family `g_u(C)` satisfies `∑ u ∈ Y \ C, a u * g u C = 0` for all dual codewords `a`
     iff there exists a unique `x` such that `g u C = x C * α C (v u)` for all `u ∈ Y \ C`.
     Consequently, `ker D_r^{(1)}(Y)` is canonically isomorphic to the dual-code annihilator
     system inside `⨁_{u ∈ Y} (S^{(r+1, r)}(Y \ {u}))^⊥`, with no determinants or coordinates.

3. **Theorem B (`Char3CoboundaryAndCodewords`)**:
   - `char3_coboundary_sum_over_r_plus_two_eq_zero`: In characteristic 3, for ALL `r ≥ 1`
     and EVERY `(r + 2)`-subset `W`, the indicator `1_{W.powersetCard r}` annihilates
     `im(δ)` because `(r + 2) - (r - 1) = 3 = 0`.
   - `char3_G3_generates_dual_orthogonal_on_W`: Every solution of the G3 dual-code coboundary
     system in characteristic 3 automatically generates a codeword `c_W ∈ (C^⊥)^⊥ = C`
     supported on every `(r + 2)`-subset `W ⊆ Y`.
   - `char3_G3_implies_W_exterior_system`: Every G3 solution in characteristic 3 satisfies
     the `W`-system `∑ C ∈ W.powersetCard r, x C * α C (v u) = 0` for all `|W| = r + 2`
     and `u ∈ Y \ W`.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.LocalMatchingTheorem FiniteFieldFermat.BallMDSConjecture
  FiniteFieldFermat.BallDeBeuleMDS FiniteFieldFermat.MDSDualAndBallLemma
  FiniteFieldFermat.Stage4FanBoundary

namespace FiniteFieldFermat.Stage4PeelingAndDuality

/-! ### Section 1: Link 1 — Unconditional Peeling Reduction `D_r^{(e)} ⟶ D_r^{(1)}` -/

section PeelingReduction

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The peeled weight function obtained from `x : Finset X → F` by multiplying
    each `r`-subset `C` by the product of linear forms `∏ p ∈ P, α C (v p)`. -/
def peeledKernel {r : ℕ} (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x : Finset X → F)
    (P : Finset X) : Finset X → F :=
  fun C => x C * ∏ p ∈ P, α C (v p)

/-- **Link 1A (Unconditional Peeling `D_r^{(e)} ⟶ D_r^{(1)}`)**:
    For every `e ≥ 1`, every `r : ℕ`, and every `x ∈ ker D_r^{(e)}(X₀)`, peeling any
    `(e - 1)`-subset `P ⊆ X₀` yields `z_P := peeledKernel v α x P ∈ ker D_r^{(1)}(X₀ \ P)`.
    Moreover, if `x` is everywhere nonzero on `r`-subsets of `X₀`, then `z_P` is
    everywhere nonzero on `r`-subsets of `X₀ \ P`. -/
theorem peeling_Dr_e_to_Dr_1 {e r : ℕ} (he1 : 1 ≤ e)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = e →
      ∀ P_m : Fin r → X × X, IsPresentedMatching P_m → matchingSupport P_m ⊆ X₀ \ U →
        matchingDiff P_m (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    {P : Finset X} (hPsub : P ⊆ X₀) (hPcard : P.card = e - 1) :
    (∀ u ∈ X₀ \ P, ∀ P_m : Fin r → X × X, IsPresentedMatching P_m →
        matchingSupport P_m ⊆ (X₀ \ P).erase u →
        matchingDiff P_m (fun C => peeledKernel v α x P C * α C (v u)) = 0) ∧
    ((∀ C, C ⊆ X₀ → C.card = r → x C ≠ 0) →
      ∀ C, C ⊆ X₀ \ P → C.card = r → peeledKernel v α x P C ≠ 0) := by
  constructor
  · intro u hu P_m hPm hPm_sub
    have huX₀ : u ∈ X₀ := (mem_sdiff.mp hu).1
    have huP : u ∉ P := (mem_sdiff.mp hu).2
    let U : Finset X := insert u P
    have hUsub : U ⊆ X₀ := insert_subset huX₀ hPsub
    have hUcard : U.card = e := by
      rw [card_insert_of_notMem huP, hPcard]; omega
    have hPm_U : matchingSupport P_m ⊆ X₀ \ U := by
      intro y hy
      have hy' := hPm_sub hy
      rw [mem_erase, mem_sdiff] at hy'
      exact mem_sdiff.mpr ⟨hy'.2.1, fun h => by
        rcases mem_insert.mp h with rfl | hP
        · exact hy'.1 rfl
        · exact hy'.2.2 hP⟩
    have h0 := hker U hUsub hUcard P_m hPm hPm_U
    have hfun : (fun C => peeledKernel v α x P C * α C (v u)) =
        (fun C => x C * ∏ w ∈ U, α C (v w)) := by
      funext C
      dsimp only [peeledKernel, U]
      rw [prod_insert huP]
      ring
    rw [hfun]
    exact h0
  · intro hx_nz C hCsub hCcard
    dsimp only [peeledKernel]
    have hCX₀ : C ⊆ X₀ := hCsub.trans sdiff_subset
    refine mul_ne_zero (hx_nz C hCX₀ hCcard) (prod_ne_zero_iff.mpr fun p hp => ?_)
    have hpC : p ∉ C := fun h => (mem_sdiff.mp (hCsub h)).2 hp
    exact hα_ne C hCX₀ hCcard p (mem_sdiff.mpr ⟨hPsub hp, hpC⟩)

omit [LinearOrder X] in
/-- **Link 1B (General Cross-Subset Compatibility)**:
    For any two peeled subsets `P, Q ⊆ X₀` and any `C`, the peeled kernels satisfy
    `z_P(C) * ∏ q ∈ Q, α C (v q) = z_Q(C) * ∏ p ∈ P, α C (v p)`. -/
theorem peeling_cross_subset_compatibility {r : ℕ}
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (P Q C : Finset X) :
    peeledKernel v α x P C * ∏ q ∈ Q, α C (v q) =
      peeledKernel v α x Q C * ∏ p ∈ P, α C (v p) := by
  dsimp only [peeledKernel]
  ring

/-- **Link 1C (Single-Point Swap Compatibility)**:
    When `P = insert p S` and `Q = insert q S` (`p, q ∉ S`), the peeled kernels satisfy
    `z_P(C) * α C (v q) = z_Q(C) * α C (v p)` and (when nonzero)
    `z_P(C) / α C (v p) = z_Q(C) / α C (v q)`. -/
theorem peeling_single_point_swap_compatibility {r : ℕ}
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) {S C : Finset X} {p q : X} (hpS : p ∉ S) (hqS : q ∉ S) :
    peeledKernel v α x (insert p S) C * α C (v q) =
      peeledKernel v α x (insert q S) C * α C (v p) := by
  dsimp only [peeledKernel]
  rw [prod_insert hpS, prod_insert hqS]
  ring

theorem peeling_single_point_swap_div {r : ℕ}
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) {S C : Finset X} {p q : X} (hpS : p ∉ S) (hqS : q ∉ S)
    (hp_ne : α C (v p) ≠ 0) (hq_ne : α C (v q) ≠ 0) :
    peeledKernel v α x (insert p S) C / α C (v p) =
      peeledKernel v α x (insert q S) C / α C (v q) := by
  rw [div_eq_div_iff hp_ne hq_ne]
  exact peeling_single_point_swap_compatibility v α x hpS hqS

/-- **Link 1D (Bridge to `Stage4FanBoundary`)**:
    Every odd-characteristic `[q + 2, k]_q` MDS code with `2p - 1 ≤ k ≤ (q + 3) / 2`
    yields an arc `w` on `X₁` (`|X₁| = 2r + e + (p - 2)`) such that EVERY `(e - 1)`-peeled
    subset `Y = X₁ \ P` (of size `2r + p - 1`; in char 3, `|Y| = 2r + 2`) carries an
    everywhere-nonzero `z_P ∈ ker D_r^{(1)}(Y)` satisfying cross-subset compatibility. -/
theorem boundary_mds_code_peels_to_Dr_1_family {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [LinearOrder ι]
    (hodd : 3 ≤ ringChar K) (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 * ringChar K - 1 ≤ k) (h2k_le : 2 * k ≤ Fintype.card K + 3)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) :
    let p := ringChar K
    let r := k - p
    let e := Fintype.card K + 5 - 2 * k
    ∃ (X₁ : Finset ι) (w : ι → (Fin (r + 1) → K))
      (α : Finset ι → (Fin (r + 1) → K) →ₗ[K] K) (x : Finset ι → K),
      X₁.card = 2 * r + e + (p - 2) ∧
      IsArcOn X₁ w ∧
      (∀ P : Finset ι, P ⊆ X₁ → P.card = e - 1 →
        (∀ C₀, C₀ ⊆ X₁ \ P → C₀.card = r → peeledKernel w α x P C₀ ≠ 0) ∧
        (∀ u ∈ X₁ \ P, ∀ P_m : Fin r → ι × ι, IsPresentedMatching P_m →
          matchingSupport P_m ⊆ (X₁ \ P).erase u →
          matchingDiff P_m (fun C₀ => peeledKernel w α x P C₀ * α C₀ (w u)) = 0)) ∧
      (∀ P Q C₀ : Finset ι,
        peeledKernel w α x P C₀ * ∏ q ∈ Q, α C₀ (w q) =
          peeledKernel w α x Q C₀ * ∏ p' ∈ P, α C₀ (w p')) := by
  intro p r e
  have he1 : 1 ≤ e := by omega
  obtain ⟨X₁, w, α, x, hX₁card, hw, _hα_van, hα_ne, hx_nz, hker⟩ :=
    extension_obstruction_boundary_ker_witness hodd C k hk_lo h2k_le hC_dim hmds hN
  refine ⟨X₁, w, α, x, hX₁card, hw, ?_, fun P Q C₀ =>
    peeling_cross_subset_compatibility w α x P Q C₀⟩
  intro P hPsub hPcard
  have hpeel := peeling_Dr_e_to_Dr_1 he1 α hα_ne x hker hPsub hPcard
  exact ⟨hpeel.2 hx_nz, hpeel.1⟩

end PeelingReduction

/-! ### Section 2: Theorem A — Coordinate-Free Dual-Code Characterization of `ker D_r^{(1)}` -/

section DualCodeCharacterization

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- A dual codeword of the point configuration `v : X → F^{r+1}` on `Y`:
    a linear dependency `∑ u ∈ Y, a u • v u = 0`. -/
def IsDualCodeword {r : ℕ} (Y : Finset X) (v : X → (Fin (r + 1) → F)) (a : X → F) : Prop :=
  ∑ u ∈ Y, a u • v u = 0

/-- Every `(r + 1)`-subset `S ⊆ Y` of an arc `v` spans `F^{r+1}`: any vector `ξ`
    is an explicit linear combination `∑ s ∈ S, c s • v s`. -/
lemma arc_span_repr {r : ℕ} {Y S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hSsub : S ⊆ Y) (hScard : S.card = r + 1) (ξ : Fin (r + 1) → F) :
    ∃ c : X → F, ∑ s ∈ S, c s • v s = ξ := by
  classical
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F := arcCols v S hScard
  have hAunit : IsUnit A.det := hv S hScard hSsub
  let y : Fin (r + 1) → F := A⁻¹.mulVec ξ
  have hAy : A.mulVec y = ξ := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit, Matrix.one_mulVec]
  let e := S.orderEmbOfFin hScard
  let equiv : Fin (r + 1) ≃ {s // s ∈ S} :=
    Equiv.ofBijective (fun k => ⟨e k, S.orderEmbOfFin_mem hScard k⟩)
      ⟨fun a b hab => e.injective (congrArg Subtype.val hab),
       fun ⟨s, hs⟩ => by
         have hr : s ∈ Set.range e := by rw [S.range_orderEmbOfFin hScard]; exact hs
         obtain ⟨k, hk⟩ := hr
         exact ⟨k, Subtype.ext hk⟩⟩
  refine ⟨fun s => if hs : s ∈ S then y (equiv.symm ⟨s, hs⟩) else 0, ?_⟩
  ext i
  have hAi : (A.mulVec y) i = ξ i := congrFun hAy i
  rw [← hAi, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply]
  rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp equiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hval : (equiv k).1 = e k := rfl
  have hmem : (equiv k).1 ∈ S := (equiv k).2
  rw [dite_eq_left_of_eq_true (eq_true hmem), show (⟨(equiv k).1, hmem⟩ : {s // s ∈ S}) = equiv k from rfl,
      Equiv.symm_apply_apply equiv k, hval, mul_comm]

/-- **Theorem A (Forward)**: For any `x : Finset X → F`, the family `g u C := x C * α C (v u)`
    is automatically annihilated on `Y \ C` by every dual codeword `a` of `(Y, v)`. -/
theorem ker_Dr_1_implies_dual_code_annihilator {r : ℕ}
    {Y : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    {C : Finset X} (hCsub : C ⊆ Y) (hCcard : C.card = r)
    {a : X → F} (ha : IsDualCodeword Y v a) :
    ∑ u ∈ Y \ C, a u * (x C * α C (v u)) = 0 := by
  have hsum_split : ∑ u ∈ Y \ C, a u • v u + ∑ c ∈ C, a c • v c = 0 := by
    rw [Finset.sum_sdiff hCsub]
    exact ha
  have hα_sdiff : α C (∑ u ∈ Y \ C, a u • v u) = 0 := by
    have h0 : α C (∑ u ∈ Y \ C, a u • v u + ∑ c ∈ C, a c • v c) = 0 := by
      rw [hsum_split, map_zero]
    rw [map_add] at h0
    have hC0 : α C (∑ c ∈ C, a c • v c) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun c hc => by rw [map_smul, hα_van C hCsub hCcard c hc, smul_zero]
    rw [hC0, add_zero] at h0
    exact h0
  calc
    ∑ u ∈ Y \ C, a u * (x C * α C (v u))
        = x C * ∑ u ∈ Y \ C, a u * α C (v u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    _ = x C * α C (∑ u ∈ Y \ C, a u • v u) := by
          congr 1; rw [map_sum]; exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
    _ = 0 := by rw [hα_sdiff, mul_zero]

/-- **Theorem A (Converse — Exact Factorization from Dual-Code Annihilation)**:
    Over ANY field `F` and for ANY `r`, if `v` is an arc on `Y` (`r + 1 ≤ Y.card`) and
    a family `g : X → Finset X → F` satisfies `∑ u ∈ Y \ C, a u * g u C = 0` for every
    `r`-subset `C ⊆ Y` and every dual codeword `a`, then there exists `x : Finset X → F`
    such that `g u C = x C * α C (v u)` for ALL `C ⊆ Y` (`|C| = r`) and ALL `u ∈ Y \ C`. -/
theorem dual_code_annihilator_implies_factorization {r : ℕ}
    {Y : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn Y v)
    (hYcard : r + 1 ≤ Y.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    (g : X → Finset X → F)
    (hann : ∀ C, C ⊆ Y → C.card = r → ∀ a : X → F, IsDualCodeword Y v a →
      ∑ u ∈ Y \ C, a u * g u C = 0) :
    ∃ x : Finset X → F, ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C,
      g u C = x C * α C (v u) := by
  classical
  have hne_sdiff : ∀ C : Finset X, C ⊆ Y → C.card = r → (Y \ C).Nonempty := by
    intro C hCsub hCcard
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard0 : (Y \ C).card = 0 := by rw [hemp, card_empty]
    rw [card_sdiff_of_subset hCsub, hCcard] at hcard0
    omega
  let x : Finset X → F := fun C =>
    if hC : C ⊆ Y ∧ C.card = r then
      let u₀ := (hne_sdiff C hC.1 hC.2).choose
      g u₀ C / α C (v u₀)
    else 0
  refine ⟨x, ?_⟩
  intro C hCsub hCcard u hu
  have hC : C ⊆ Y ∧ C.card = r := ⟨hCsub, hCcard⟩
  let u₀ : X := (hne_sdiff C hCsub hCcard).choose
  have hu₀ : u₀ ∈ Y \ C := (hne_sdiff C hCsub hCcard).choose_spec
  have hu₀Y : u₀ ∈ Y := (mem_sdiff.mp hu₀).1
  have hu₀C : u₀ ∉ C := (mem_sdiff.mp hu₀).2
  have hαu₀ : α C (v u₀) ≠ 0 := hα_ne C hCsub hCcard u₀ hu₀
  have hxC : x C = g u₀ C / α C (v u₀) := by dsimp only [x]; exact dite_eq_left_of_eq_true (eq_true hC)
  by_cases hu_eq : u = u₀
  · subst hu_eq; rw [hxC, div_mul_cancel₀ _ hαu₀]
  · let S : Finset X := insert u₀ C
    have hSsub : S ⊆ Y := insert_subset hu₀Y hCsub
    have hScard : S.card = r + 1 := by rw [card_insert_of_notMem hu₀C, hCcard]
    obtain ⟨c, hc⟩ := arc_span_repr hv hSsub hScard (v u)
    have huY : u ∈ Y := (mem_sdiff.mp hu).1
    have huC : u ∉ C := (mem_sdiff.mp hu).2
    have huS : u ∉ S := fun h => by
      rcases mem_insert.mp h with rfl | h'
      · exact hu_eq rfl
      · exact huC h'
    let a : X → F := fun w =>
      if w = u then -1 else if w ∈ S then c w else 0
    have ha_dual : IsDualCodeword Y v a := by
      dsimp only [IsDualCodeword]
      have hsub_uS : insert u S ⊆ Y := insert_subset huY hSsub
      have hzero_out : ∀ w ∈ Y, w ∉ insert u S → a w • v w = 0 := by
        intro w _ hw
        have hwu : w ≠ u := fun h => hw (h ▸ mem_insert_self u S)
        have hwS : w ∉ S := fun h => hw (mem_insert_of_mem h)
        simp only [a, hwu, hwS, ↓reduceIte, zero_smul]
      rw [← Finset.sum_subset hsub_uS hzero_out, Finset.sum_insert huS]
      have hau : a u = -1 := by simp only [a, ↓reduceIte]
      have haS : ∀ s ∈ S, a s = c s := fun s hs => by
        have hsu : s ≠ u := fun h => huS (h ▸ hs)
        simp only [a, hsu, hs, ↓reduceIte]
      rw [hau, neg_one_smul, Finset.sum_congr rfl fun s hs => by rw [haS s hs], hc, neg_add_cancel]
    have h0 := hann C hCsub hCcard a ha_dual
    have hpair_sub : ({u, u₀} : Finset X) ⊆ Y \ C := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact hu
      · rw [mem_singleton.mp hw']; exact hu₀
    have hzero_sdiff : ∀ w ∈ Y \ C, w ∉ ({u, u₀} : Finset X) → a w * g w C = 0 := by
      intro w hw hwnot
      have hwu : w ≠ u := fun h => hwnot (by simp [h])
      have hwu₀ : w ≠ u₀ := fun h => hwnot (by simp [h])
      have hwS : w ∉ S := fun h => by
        rcases mem_insert.mp h with rfl | hC'
        · exact hwu₀ rfl
        · exact (mem_sdiff.mp hw).2 hC'
      simp only [a, hwu, hwS, ↓reduceIte, zero_mul]
    rw [← Finset.sum_subset hpair_sub hzero_sdiff, Finset.sum_pair hu_eq] at h0
    have hau : a u = -1 := by simp only [a, ↓reduceIte]
    have hu₀_ne : u₀ ≠ u := Ne.symm hu_eq
    have hu₀S : u₀ ∈ S := mem_insert_self u₀ C
    have hau₀ : a u₀ = c u₀ := by simp only [a, hu₀_ne, hu₀S, ↓reduceIte]
    rw [hau, hau₀] at h0
    have hgu : g u C = c u₀ * g u₀ C := by linear_combination -h0
    have hαu : α C (v u) = c u₀ * α C (v u₀) := by
      rw [← hc, map_sum, Finset.sum_insert hu₀C]
      have hC0 : ∑ s ∈ C, α C (c s • v s) = 0 :=
        Finset.sum_eq_zero fun s hs => by rw [map_smul, hα_van C hCsub hCcard s hs, smul_zero]
      rw [hC0, add_zero, map_smul, smul_eq_mul]
    rw [hgu, hxC, hαu]
    field_simp [hαu₀]

/-- Uniqueness of the factor `x C` in Theorem A (on every `r`-subset `C ⊆ Y`). -/
theorem dual_code_annihilator_factorization_unique {r : ℕ}
    {Y : Finset X} {v : X → (Fin (r + 1) → F)} (hYcard : r + 1 ≤ Y.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_ne : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    {g : X → Finset X → F} {x₁ x₂ : Finset X → F}
    (h₁ : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, g u C = x₁ C * α C (v u))
    (h₂ : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, g u C = x₂ C * α C (v u)) :
    ∀ C, C ⊆ Y → C.card = r → x₁ C = x₂ C := by
  intro C hCsub hCcard
  have hne : (Y \ C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (Y \ C).card = 0 := by rw [hemp, card_empty]
    rw [card_sdiff_of_subset hCsub, hCcard] at h0; omega
  obtain ⟨u, hu⟩ := hne
  have heq : x₁ C * α C (v u) = x₂ C * α C (v u) := by
    rw [← h₁ C hCsub hCcard u hu, ← h₂ C hCsub hCcard u hu]
  exact mul_right_cancel₀ (hα_ne C hCsub hCcard u hu) heq

/-- **Theorem A (Master Coordinate-Free Equivalence for `ker D_r^{(1)}`)**:
    Over ANY field `F` and for ANY `r`, a family `g : X → Finset X → F` satisfies both
    (i) Specht orthogonality on `Y \ {u}` for all `u ∈ Y` and
    (ii) dual-code annihilation `∑ u ∈ Y \ C, a u * g u C = 0` for all `|C| = r` and `a ∈ C^⊥`,
    **if and only if** there exists `x ∈ ker D_r^{(1)}(Y)` with `g u C = x C * α C (v u)`
    for all `C ⊆ Y` (`|C| = r`) and `u ∈ Y \ C`. -/
theorem theorem_A_ker_Dr_1_iff_dual_code_annihilator {r : ℕ}
    {Y : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn Y v)
    (hYcard : r + 1 ≤ Y.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, α C (v u) ≠ 0)
    (g : X → Finset X → F) :
    ((∀ u ∈ Y, ∀ P_m : Fin r → X × X, IsPresentedMatching P_m →
        matchingSupport P_m ⊆ Y.erase u → matchingDiff P_m (g u) = 0) ∧
     (∀ C, C ⊆ Y → C.card = r → ∀ a : X → F, IsDualCodeword Y v a →
        ∑ u ∈ Y \ C, a u * g u C = 0)) ↔
    ∃ x : Finset X → F,
      (∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, g u C = x C * α C (v u)) ∧
      (∀ u ∈ Y, ∀ P_m : Fin r → X × X, IsPresentedMatching P_m →
        matchingSupport P_m ⊆ Y.erase u →
        matchingDiff P_m (fun C => x C * α C (v u)) = 0) := by
  constructor
  · rintro ⟨hspecht, hann⟩
    obtain ⟨x, hx⟩ := dual_code_annihilator_implies_factorization hv hYcard α hα_van hα_ne g hann
    refine ⟨x, hx, ?_⟩
    intro u hu P_m hPm hPm_sub
    have hcongr : matchingDiff P_m (fun C => x C * α C (v u)) = matchingDiff P_m (g u) := by
      unfold matchingDiff
      refine Finset.sum_congr rfl fun ε _ => ?_
      congr 1
      have hCcard : (transversal P_m ε).card = r := transversal_card hPm ε
      have hCsub_er : transversal P_m ε ⊆ Y.erase u :=
        (transversal_subset_support P_m ε).trans hPm_sub
      have hCsub : transversal P_m ε ⊆ Y := hCsub_er.trans (erase_subset u Y)
      have huC : u ∉ transversal P_m ε := fun h => (mem_erase.mp (hCsub_er h)).1 rfl
      exact (hx (transversal P_m ε) hCsub hCcard u (mem_sdiff.mpr ⟨hu, huC⟩)).symm
    rw [hcongr]
    exact hspecht u hu P_m hPm hPm_sub
  · rintro ⟨x, hx, hker⟩
    refine ⟨?_, ?_⟩
    · intro u hu P_m hPm hPm_sub
      have hcongr : matchingDiff P_m (g u) = matchingDiff P_m (fun C => x C * α C (v u)) := by
        unfold matchingDiff
        refine Finset.sum_congr rfl fun ε _ => ?_
        congr 1
        have hCcard : (transversal P_m ε).card = r := transversal_card hPm ε
        have hCsub_er : transversal P_m ε ⊆ Y.erase u :=
          (transversal_subset_support P_m ε).trans hPm_sub
        have hCsub : transversal P_m ε ⊆ Y := hCsub_er.trans (erase_subset u Y)
        have huC : u ∉ transversal P_m ε := fun h => (mem_erase.mp (hCsub_er h)).1 rfl
        exact hx (transversal P_m ε) hCsub hCcard u (mem_sdiff.mpr ⟨hu, huC⟩)
      rw [hcongr]
      exact hker u hu P_m hPm hPm_sub
    · intro C hCsub hCcard a ha
      have hcongr : ∑ u ∈ Y \ C, a u * g u C = ∑ u ∈ Y \ C, a u * (x C * α C (v u)) :=
        Finset.sum_congr rfl fun u hu => by rw [hx C hCsub hCcard u hu]
      rw [hcongr]
      exact ker_Dr_1_implies_dual_code_annihilator α hα_van x hCsub hCcard ha

end DualCodeCharacterization

/-! ### Section 3: Theorem B — Characteristic-3 Coboundary Indicator & Minimum-Weight Codewords -/

section Char3CoboundaryAndCodewords

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Unweighted subset coboundary operator `(δ f)(C) = ∑ b ∈ C, f (C.erase b)`. -/
def coboundary (f : Finset X → F) (C : Finset X) : F :=
  ∑ b ∈ C, f (C.erase b)

/-- **Theorem B1 (`ϕ_W ∈ ker(δ^T)` in Characteristic 3, ALL `r ≥ 1`)**:
    Over ANY field `F` of characteristic 3, for EVERY `r ≥ 1`, EVERY `(r + 2)`-subset `W`,
    and EVERY function `f : Finset X → F`,
    `∑ C ∈ W.powersetCard r, coboundary f C = 0`,
    because each `(r - 1)`-subset `B ⊆ W` has exactly `(r + 2) - (r - 1) = 3 = 0`
    extensions `C ∈ W.powersetCard r`. -/
theorem char3_coboundary_sum_over_r_plus_two_eq_zero [CharP F 3]
    {r : ℕ} (hr1 : 1 ≤ r) {W : Finset X} (hWcard : W.card = r + 2)
    (f : Finset X → F) :
    ∑ C ∈ W.powersetCard r, coboundary f C = 0 := by
  classical
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have hbij : ∑ C ∈ W.powersetCard r, ∑ b ∈ C, f (C.erase b) =
      ∑ B ∈ W.powersetCard (r - 1), ∑ _b ∈ W \ B, f B := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.1.erase p.2, p.2⟩)
      (fun q => ⟨insert q.2 q.1, q.2⟩)
      ?hi ?hj ?hl ?hr ?hval
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hC, hbC⟩
      rcases Finset.mem_powersetCard.mp hC with ⟨hCW, hCcard⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨(erase_subset p.2 p.1).trans hCW, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hbC, hCcard]
      · exact mem_sdiff.mpr ⟨hCW hbC, notMem_erase p.2 p.1⟩
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hB, hbq⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBW, hBcard⟩
      rcases mem_sdiff.mp hbq with ⟨hbW, hbB⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨insert_subset hbW hBW, ?_⟩,
        mem_insert_self q.2 q.1⟩
      rw [card_insert_of_notMem hbB, hBcard]; omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hbC⟩
      exact Sigma.ext (insert_erase hbC) (heq_of_eq rfl)
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨_, hbq⟩
      exact Sigma.ext (erase_insert (mem_sdiff.mp hbq).2) (heq_of_eq rfl)
    · intro p _
      rfl
  dsimp only [coboundary]
  rw [hbij]
  refine Finset.sum_eq_zero fun B hB => ?_
  rcases Finset.mem_powersetCard.mp hB with ⟨hBW, hBcard⟩
  rw [Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset hBW, hWcard, hBcard]
  have hsub : r + 2 - (r - 1) = 3 := by omega
  rw [hsub, Nat.cast_ofNat, h3, zero_mul]

/-- **Theorem B2 (G3 Generates Codewords Supported on Every `(r + 2)`-Subset `W` in Char 3)**:
    In characteristic 3, if `f : X → Finset X → F` satisfies the G3 dual-code coboundary
    system `∑ u ∈ Y \ C, a u * coboundary (f u) C = 0` for all `|C| = r` and all `a ∈ C^⊥`,
    then for EVERY `(r + 2)`-subset `W ⊆ Y`, the vector
    `c_W b := ∑ B ∈ (W.erase b).powersetCard (r - 1), f b B` (supported on `W`)
    is orthogonal to every dual codeword `a` (i.e. `c_W ∈ (C^⊥)^⊥ = C`). -/
theorem char3_G3_generates_dual_orthogonal_on_W [CharP F 3]
    {r : ℕ} (hr1 : 1 ≤ r) {Y W : Finset X} {v : X → (Fin (r + 1) → F)}
    (hWY : W ⊆ Y) (hWcard : W.card = r + 2)
    (f : X → Finset X → F)
    (hG3 : ∀ C, C ⊆ Y → C.card = r → ∀ a : X → F, IsDualCodeword Y v a →
      ∑ u ∈ Y \ C, a u * coboundary (f u) C = 0)
    {a : X → F} (ha : IsDualCodeword Y v a) :
    ∑ b ∈ W, a b * ∑ B ∈ (W.erase b).powersetCard (r - 1), f b B = 0 := by
  classical
  have hsum_G3 : ∑ C ∈ W.powersetCard r, ∑ u ∈ Y \ C, a u * coboundary (f u) C = 0 :=
    Finset.sum_eq_zero fun C hC => by
      rcases Finset.mem_powersetCard.mp hC with ⟨hCW, hCcard⟩
      exact hG3 C (hCW.trans hWY) hCcard a ha
  let S : Finset X → F := fun B => ∑ u ∈ Y \ B, a u * f u B
  have hrewrite : ∀ C ∈ W.powersetCard r,
      ∑ u ∈ Y \ C, a u * coboundary (f u) C =
        coboundary S C - ∑ b ∈ C, a b * f b (C.erase b) := by
    intro C hC
    rcases Finset.mem_powersetCard.mp hC with ⟨hCW, _⟩
    have hCY : C ⊆ Y := hCW.trans hWY
    dsimp only [coboundary, S]
    calc
      ∑ u ∈ Y \ C, a u * ∑ b ∈ C, f u (C.erase b)
          = ∑ u ∈ Y \ C, ∑ b ∈ C, a u * f u (C.erase b) :=
            Finset.sum_congr rfl fun u _ => Finset.mul_sum C _ _
      _ = ∑ b ∈ C, ∑ u ∈ Y \ C, a u * f u (C.erase b) := Finset.sum_comm
      _ = ∑ b ∈ C, ((∑ u ∈ Y \ C.erase b, a u * f u (C.erase b)) - a b * f b (C.erase b)) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hsdiff_eq : Y \ C.erase b = insert b (Y \ C) := by
              ext u
              simp only [mem_sdiff, mem_erase, mem_insert]
              constructor
              · rintro ⟨huY, hnot⟩
                by_cases hbu : u = b
                · exact Or.inl hbu
                · exact Or.inr ⟨huY, fun huC => hnot ⟨hbu, huC⟩⟩
              · rintro (rfl | ⟨huY, huC⟩)
                · exact ⟨hCY hb, fun h => h.1 rfl⟩
                · exact ⟨huY, fun h => huC h.2⟩
            have hb_not : b ∉ Y \ C := fun h => (mem_sdiff.mp h).2 hb
            rw [hsdiff_eq, Finset.sum_insert hb_not, add_sub_cancel_left]
      _ = (∑ b ∈ C, ∑ u ∈ Y \ C.erase b, a u * f u (C.erase b)) -
            ∑ b ∈ C, a b * f b (C.erase b) := by
            rw [Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib,
      char3_coboundary_sum_over_r_plus_two_eq_zero hr1 hWcard S, zero_sub, neg_eq_zero] at hsum_G3
  have hreindex : ∑ C ∈ W.powersetCard r, ∑ b ∈ C, a b * f b (C.erase b) =
      ∑ b ∈ W, ∑ B ∈ (W.erase b).powersetCard (r - 1), a b * f b B := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.2, p.1.erase p.2⟩)
      (fun q => ⟨insert q.1 q.2, q.1⟩)
      ?hi ?hj ?hl ?hr ?hval
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hC, hbC⟩
      rcases Finset.mem_powersetCard.mp hC with ⟨hCW, hCcard⟩
      refine Finset.mem_sigma.mpr ⟨hCW hbC, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hCW (mem_erase.mp hx).2⟩
      · rw [card_erase_of_mem hbC, hCcard]
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hbW, hB⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBW, hBcard⟩
      have hbB : q.1 ∉ q.2 := fun h => (mem_erase.mp (hBW h)).1 rfl
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨insert_subset hbW
        (hBW.trans (erase_subset q.1 W)), ?_⟩, mem_insert_self q.1 q.2⟩
      rw [card_insert_of_notMem hbB, hBcard]; omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hbC⟩
      exact Sigma.ext (insert_erase hbC) (heq_of_eq rfl)
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨_, hB⟩
      have hbB : q.1 ∉ q.2 := fun h => (mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 h)).1 rfl
      exact Sigma.ext rfl (heq_of_eq (erase_insert hbB))
    · intro p _
      rfl
  rw [hreindex] at hsum_G3
  calc
    ∑ b ∈ W, a b * ∑ B ∈ (W.erase b).powersetCard (r - 1), f b B
        = ∑ b ∈ W, ∑ B ∈ (W.erase b).powersetCard (r - 1), a b * f b B :=
          Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    _ = 0 := hsum_G3

/-- **Theorem B3 (Every Characteristic-3 G3 Solution Satisfies the `W`-System)**:
    In characteristic 3, if `x : Finset X → F` and `f : X → Finset X → F` satisfy
    `coboundary (f u) C = x C * α C (v u)` for all `|C| = r` and `u ∈ Y \ C`,
    then for EVERY `(r + 2)`-subset `W ⊆ Y` and EVERY `u ∈ Y \ W`,
    `∑ C ∈ W.powersetCard r, x C * α C (v u) = 0`. -/
theorem char3_G3_implies_W_exterior_system [CharP F 3]
    {r : ℕ} (hr1 : 1 ≤ r) {Y W : Finset X} {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hWY : W ⊆ Y) (hWcard : W.card = r + 2)
    (x : Finset X → F) (f : X → Finset X → F)
    (hfac : ∀ C, C ⊆ Y → C.card = r → ∀ u ∈ Y \ C, coboundary (f u) C = x C * α C (v u))
    {u : X} (hu : u ∈ Y \ W) :
    ∑ C ∈ W.powersetCard r, x C * α C (v u) = 0 := by
  have hcongr : ∑ C ∈ W.powersetCard r, x C * α C (v u) =
      ∑ C ∈ W.powersetCard r, coboundary (f u) C := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases Finset.mem_powersetCard.mp hC with ⟨hCW, hCcard⟩
    have huC : u ∉ C := fun h => (mem_sdiff.mp hu).2 (hCW h)
    exact (hfac C (hCW.trans hWY) hCcard u (mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1, huC⟩)).symm
  rw [hcongr]
  exact char3_coboundary_sum_over_r_plus_two_eq_zero hr1 hWcard (f u)

end Char3CoboundaryAndCodewords

end FiniteFieldFermat.Stage4PeelingAndDuality
