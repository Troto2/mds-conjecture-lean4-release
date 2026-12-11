import FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity
import FiniteFieldFermat.Stage56CrossTrackFusionTheorems

/-!
# Stage 57: Characteristic-3 `9`-Arc `D_3^{(2)}` Matching Collapse, `supp ≤ 8` Exclusion, and Master Route 2 Bridge

This module advances **Route 2** (`ROUTE2_9ARC_S2_SPAN` + `ROUTE2_RHO8_D32_EXCL`) for Link 2 (`T2`)
at `r = 3` (`ℙ^3`) in characteristic `3`, bypassing the `8`-arc `D_3^{(1)}` bottleneck (Interface (i))
entirely and fusing `Stage49`, `Stage52`, `Stage55`, and `Stage56`.

## Main Theorems

1. `char3_9arc_S2_D32_pair_eq_pm`, `char3_9arc_S2_D32_collapse_to_36_pairs`, &
   `char3_9arc_S2_D32_all_matchings_nonzero_of_one` (**Theorem 57.1 — `3,780 → 36` Collapse**):
   In `CharP F 3`, on any `9`-subset `X₀ ⊂ ℙ^3`, for any `x ∈ StarTensorSystem 2 X₀ α x` and any
   `2`-subset `U ⊆ X₀`, the function `C ↦ x(C) * ∏_{u ∈ U} α_C(v_u)` has zero `2`-subset sums on
   the `7`-set `X₀ \ U`. By `Stage55::char3_matchingDiff_eq_pm_of_zero_pairSum`, all `105`
   presented `3`-matchings in `X₀ \ U` agree up to sign `±1`. Consequently, ALL `36 × 105 = 3,780`
   matching-difference equations of `D_3^{(2)}(X₀)(x) = 0` collapse to just `36` scalar equations
   (one arbitrary `3`-matching per pair `U ⊆ X₀`), and every nonzero pair fires on all `105` of its
   matchings simultaneously.

2. `char3_9arc_ver2_dep_vanish_point_excluded_from_D32` &
   `char3_9arc_rho8_supp_le_8_excluded` (**Theorem 57.2 — Unconditional `supp ≤ 8` Exclusion**):
   In `CharP F 3`, on any `9`-arc `X₀ ⊂ ℙ^3`, if `x(C) = s * ∏_{y ∈ C} c(y)` for a function
   `c : X → F` that vanishes at some point `p₀ ∈ X₀` (equivalently, `|supp(c) ∩ X₀| ≤ 8`), then
   `x` CANNOT be a nonzero element of `ker D_3^{(2)}(X₀)`. This unconditionally closes the entire
   `supp(c) ≤ 8` branch of `ROUTE2_RHO8_D32_EXCL`.

3. `char3_dim3_9arc_onRNC_from_Route2` & `char3_dim3_T2_from_Route2`
   (**Theorem 57.3 — Master Route 2 Reduction for `r = 3` MDS Closure**):
   Fuses `Stage49`, `Stage52`, `Stage55`, `Stage56`, and Theorems 57.1–57.2 to reduce both `9`-arc
   twisted-cubic rigidity (`OnRNCOn X₀ v`) and the global finite-field `r = 3` arc bound
   `|X₀| ≤ q + 1` directly to two atomic non-RNC `9`-arc lemmas:
   - **Route 2a (`ROUTE2_9ARC_S2_SPAN`)**: `rk(Ver_2) = 9 ⟹ S_2(X₀) = 0`, and
     `rk(Ver_2) = 8 ⟹ S_2(X₀) ⊆ span{C ↦ ∏_{y ∈ C} c(y)}`.
   - **Route 2b (`ROUTE2_RHO8_D32_EXCL`, strictly `supp = 9`)**: for a nowhere-zero Veronese-`2`
     dependence `c` on a `rk(Ver_2) = 8` `9`-arc, at least ONE of the `36` collapsed pair scalars
     `Φ(U) = matchingDiff P_U (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u))` is nonzero.
-/

namespace FiniteFieldFermat.Stage57Char3NineArcCollapseAndRoute2Bridge

open Finset Matrix
open FiniteFieldFermat.InclusionBallot
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage49Char3T1Closure
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity
open FiniteFieldFermat.Stage56CrossTrackFusionTheorems

/-! ### Section 1: Theorem 57.1 — Characteristic-3 `D_3^{(2)}` `3,780 → 36` Matching Collapse -/

section Theorem57_1

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Auxiliary lemma: if `x ∈ StarTensorSystem 2 X₀ α x` on a `9`-subset `X₀`, then for every
    `2`-subset `U ⊆ X₀`, the function `C ↦ x(C) * ∏_{u ∈ U} α_C(v_u)` has zero `2`-subset sums
    on the `7`-set `X₀ \ U`. -/
lemma starTensor2_pair_prod_zero_pairSum
    {X₀ : Finset X} {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 X₀ α x)
    {U : Finset X} (hUsub : U ⊆ X₀) (hUcard : U.card = 2)
    {A : Finset X} (hAsub : A ⊆ X₀ \ U) (hAcard : A.card = 2) :
    ∑ C ∈ ((X₀ \ U).powersetCard 3).filter (fun C => A ⊆ C),
      (x C * ∏ u ∈ U, α C (v u)) = 0 := by
  rcases Finset.card_eq_two.mp hUcard with ⟨u₁, u₂, hu₁₂, rfl⟩
  have hu₁X₀ : u₁ ∈ X₀ := hUsub (by simp)
  have hu₂X₀ : u₂ ∈ X₀ := hUsub (by simp)
  have hAX₀ : A ⊆ X₀ := hAsub.trans sdiff_subset
  have hu₁A : u₁ ∉ A := fun h => (mem_sdiff.mp (hAsub h)).2 (by simp)
  have hu₂A : u₂ ∉ A := fun h => (mem_sdiff.mp (hAsub h)).2 (by simp)
  -- Reindex the filtered 3-subsets of `X₀ \ {u₁, u₂}` containing `A` by `w ∈ (X₀ \ {u₁, u₂}) \ A`.
  have hbij :
      ∑ C ∈ ((X₀ \ {u₁, u₂}).powersetCard 3).filter (fun C => A ⊆ C),
        (x C * ∏ u ∈ ({u₁, u₂} : Finset X), α C (v u)) =
      ∑ w ∈ (X₀ \ {u₁, u₂}) \ A,
        (x (insert w A) * ∏ u ∈ ({u₁, u₂} : Finset X), α (insert w A) (v u)) := by
    symm
    refine Finset.sum_bij (fun w _ => insert w A) ?_ ?_ ?_ ?_
    · intro w hw
      have hwS : w ∈ X₀ \ {u₁, u₂} := (mem_sdiff.mp hw).1
      have hwA : w ∉ A := (mem_sdiff.mp hw).2
      simp only [mem_filter, mem_powersetCard]
      exact ⟨⟨insert_subset hwS hAsub, by rw [card_insert_of_notMem hwA, hAcard]⟩,
        subset_insert w A⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hw₁A : w₁ ∉ A := (mem_sdiff.mp hw₁).2
      have : w₁ ∈ insert w₂ A := heq ▸ mem_insert_self w₁ A
      exact (mem_insert.mp this).resolve_right hw₁A
    · intro C hC
      simp only [mem_filter, mem_powersetCard] at hC
      rcases hC with ⟨⟨hCS, hCcard⟩, hAC⟩
      have hdc : (C \ A).card = 1 := by
        rw [card_sdiff_of_subset hAC, hCcard, hAcard]
      rcases Finset.card_eq_one.mp hdc with ⟨w, hw⟩
      have hwCA : w ∈ C \ A := hw ▸ mem_singleton_self w
      refine ⟨w, mem_sdiff.mpr ⟨hCS (mem_sdiff.mp hwCA).1, (mem_sdiff.mp hwCA).2⟩, ?_⟩
      ext z
      by_cases hz : z ∈ A
      · simp [hz, hAC hz]
      · have : z ∈ C \ A ↔ z = w := by rw [hw, mem_singleton]
        simpa [mem_sdiff, hz] using this.symm
    · intro _ _; rfl
  rw [hbij]
  -- Evaluate `StarTensorSystem 2 X₀ α x` at `A` and `ξ = ![v u₁, v u₂]`.
  let ξ : Fin 2 → (Fin 4 → F) := ![v u₁, v u₂]
  have hS2A := hS2 A hAX₀ hAcard ξ
  have hprod_eq : ∀ C : Finset X,
      (∏ m : Fin 2, α C (ξ m)) = ∏ u ∈ ({u₁, u₂} : Finset X), α C (v u) := by
    intro C
    rw [Fin.prod_univ_two, Finset.prod_pair hu₁₂]
    rfl
  simp_rw [hprod_eq] at hS2A
  -- Split `X₀ \ A = insert u₁ (insert u₂ ((X₀ \ {u₁, u₂}) \ A))`.
  have hsplit : X₀ \ A = insert u₁ (insert u₂ ((X₀ \ {u₁, u₂}) \ A)) := by
    ext w
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    by_cases hw₁ : w = u₁
    · subst hw₁; simp [hu₁X₀, hu₁A]
    · by_cases hw₂ : w = u₂
      · subst hw₂; simp [hu₂X₀, hu₂A]
      · simp [hw₁, hw₂]
  have hu₁_not_in : u₁ ∉ insert u₂ ((X₀ \ {u₁, u₂}) \ A) := by
    simp [hu₁₂]
  have hu₂_not_in : u₂ ∉ (X₀ \ {u₁, u₂}) \ A := by
    simp
  rw [hsplit, Finset.sum_insert hu₁_not_in, Finset.sum_insert hu₂_not_in] at hS2A
  -- Both boundary terms `w = u₁` and `w = u₂` vanish by `hα_van`.
  have hvan₁ : α (insert u₁ A) (v u₁) = 0 :=
    hα_van (insert u₁ A) (insert_subset hu₁X₀ hAX₀)
      (by rw [card_insert_of_notMem hu₁A, hAcard]) u₁ (mem_insert_self u₁ A)
  have hvan₂ : α (insert u₂ A) (v u₂) = 0 :=
    hα_van (insert u₂ A) (insert_subset hu₂X₀ hAX₀)
      (by rw [card_insert_of_notMem hu₂A, hAcard]) u₂ (mem_insert_self u₂ A)
  have ht₁ : x (insert u₁ A) * ∏ u ∈ ({u₁, u₂} : Finset X), α (insert u₁ A) (v u) = 0 := by
    rw [Finset.prod_pair hu₁₂, hvan₁]; ring
  have ht₂ : x (insert u₂ A) * ∏ u ∈ ({u₁, u₂} : Finset X), α (insert u₂ A) (v u) = 0 := by
    rw [Finset.prod_pair hu₁₂, hvan₂]; ring
  rw [ht₁, ht₂, zero_add, zero_add] at hS2A
  exact hS2A

/-- **Theorem 57.1a (Pairwise Sign-Rigidity on `9`-Arcs in Characteristic `3`)**:
    In `CharP F 3`, on any `9`-subset `X₀ ⊂ ℙ^3`, for any `x ∈ StarTensorSystem 2 X₀ α x` and
    any `2`-subset `U ⊆ X₀`, ALL `105` presented `3`-matchings `P, Q` supported in `X₀ \ U`
    evaluate `matchingDiff · (fun C => x C * ∏ u ∈ U, α C (v u))` to the same scalar up to `±1`. -/
theorem char3_9arc_S2_D32_pair_eq_pm [CharP F 3]
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 X₀ α x)
    {U : Finset X} (hUsub : U ⊆ X₀) (hUcard : U.card = 2)
    {P Q : Fin 3 → X × X} (hP : IsPresentedMatching P) (hPsub : matchingSupport P ⊆ X₀ \ U)
    (hQ : IsPresentedMatching Q) (hQsub : matchingSupport Q ⊆ X₀ \ U) :
    matchingDiff Q (fun C => x C * ∏ u ∈ U, α C (v u)) =
      matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) ∨
    matchingDiff Q (fun C => x C * ∏ u ∈ U, α C (v u)) =
      -matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) := by
  have hScard : (X₀ \ U).card = 7 := by
    rw [card_sdiff_of_subset hUsub, hX₀card, hUcard]
  have hf : ∀ A, A ⊆ X₀ \ U → A.card = 2 →
      ∑ C ∈ ((X₀ \ U).powersetCard 3).filter (fun C => A ⊆ C),
        (x C * ∏ u ∈ U, α C (v u)) = 0 :=
    fun A hAsub hAcard => starTensor2_pair_prod_zero_pairSum α hα_van x hS2 hUsub hUcard hAsub hAcard
  exact char3_matchingDiff_eq_pm_of_zero_pairSum hScard
    (fun C => x C * ∏ u ∈ U, α C (v u)) hf hP hPsub hQ hQsub

/-- **Theorem 57.1b (Char-3 `D_3^{(2)}` `3,780 → 36` Collapse on `9`-Arcs in `ℙ^3`)**:
    In `CharP F 3`, on any `9`-subset `X₀ ⊂ ℙ^3`, if `x ∈ StarTensorSystem 2 X₀ α x` and for each
    of the `36` `2`-subsets `U ⊆ X₀` there exists ONE presented `3`-matching `P_U` in `X₀ \ U`
    with `matchingDiff P_U (fun C => x C * ∏ u ∈ U, α C (v u)) = 0`, then
    `matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0` holds for ALL `36` pairs `U` and
    ALL `105` presented `3`-matchings `P` in `X₀ \ U` (`3,780` equations in total). -/
theorem char3_9arc_S2_D32_collapse_to_36_pairs [CharP F 3]
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 X₀ α x)
    (h36 : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ X₀ \ U ∧
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0 := by
  intro U hUsub hUcard P hP hPsub
  rcases h36 U hUsub hUcard with ⟨P₀, hP₀, hP₀sub, hP₀zero⟩
  rcases char3_9arc_S2_D32_pair_eq_pm hX₀card α hα_van x hS2 hUsub hUcard
    hP₀ hP₀sub hP hPsub with h | h
  · rw [h, hP₀zero]
  · rw [h, hP₀zero, neg_zero]

/-- **Theorem 57.1c (`105`-Multiplicity Law for Nonzero Pair Witnesses)**:
    Under the hypotheses of Theorem 57.1a, if ONE presented `3`-matching `P₀` in `X₀ \ U` is
    nonzero on `C ↦ x(C) * ∏_{u ∈ U} α_C(v_u)`, then EVERY presented `3`-matching `Q` in `X₀ \ U`
    is nonzero. -/
theorem char3_9arc_S2_D32_all_matchings_nonzero_of_one [CharP F 3]
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 X₀ α x)
    {U : Finset X} (hUsub : U ⊆ X₀) (hUcard : U.card = 2)
    {P₀ : Fin 3 → X × X} (hP₀ : IsPresentedMatching P₀) (hP₀sub : matchingSupport P₀ ⊆ X₀ \ U)
    (hP₀nz : matchingDiff P₀ (fun C => x C * ∏ u ∈ U, α C (v u)) ≠ 0) :
    ∀ Q : Fin 3 → X × X, IsPresentedMatching Q → matchingSupport Q ⊆ X₀ \ U →
      matchingDiff Q (fun C => x C * ∏ u ∈ U, α C (v u)) ≠ 0 := by
  intro Q hQ hQsub hQzero
  rcases char3_9arc_S2_D32_pair_eq_pm hX₀card α hα_van x hS2 hUsub hUcard
    hP₀ hP₀sub hQ hQsub with h | h
  · exact hP₀nz (h.symm.trans hQzero)
  · exact hP₀nz (neg_eq_zero.mp (h.symm.trans hQzero))

end Theorem57_1

/-! ### Section 2: Theorem 57.2 — Unconditional Exclusion of `supp(c) ≤ 8` Veronese-2 Witnesses -/

section Theorem57_2

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 57.2a (Unconditional Vanishing-Point Exclusion from `ker D_3^{(2)}`)**:
    In `CharP F 3`, on ANY `9`-arc `X₀ ⊂ ℙ^3`, suppose `x ∈ ker D_3^{(2)}(X₀)` agrees on all
    `3`-subsets of `X₀` with a product weight `x(C) = s * ∏_{y ∈ C} c(y)`. If `c(p₀) = 0` for
    some `p₀ ∈ X₀`, then `x(C) = 0` for EVERY `3`-subset `C ⊆ X₀`.

    *Proof*: Suppose `x(C₀) ≠ 0` for some `3`-subset `C₀ ⊆ X₀`. Pick any `p₁ ∈ X₀ \ {p₀}`.
    By `Stage52::char3_ker_D3_2_peeled_no_point_vanishing` at `p₁`, there exists a `3`-subset
    `C ⊆ X₀.erase p₁` containing `p₀` with `x(C) * α_C(v_{p₁}) ≠ 0`, hence `x(C) ≠ 0`.
    Yet `p₀ ∈ C` and `c(p₀) = 0` force `x(C) = s * ∏_{y ∈ C} c(y) = 0`, contradiction. -/
theorem char3_9arc_ver2_dep_vanish_point_excluded_from_D32 [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (c : X → F) (s : F)
    (hx_eq : ∀ C, C ⊆ X₀ → C.card = 3 → x C = s * ∏ y ∈ C, c y)
    {p₀ : X} (hp₀ : p₀ ∈ X₀) (hcp₀ : c p₀ = 0) :
    ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0 := by
  intro C₀ hC₀sub hC₀card
  by_contra hC₀nz
  have hne : (X₀.erase p₀).Nonempty := by
    rw [← card_pos, card_erase_of_mem hp₀, hX₀card]
    omega
  rcases hne with ⟨p₁, hp₁_erase⟩
  have hp₁_ne : p₁ ≠ p₀ := (mem_erase.mp hp₁_erase).1
  have hp₁ : p₁ ∈ X₀ := (mem_erase.mp hp₁_erase).2
  have hpeel := (char3_ker_D3_2_peeled_no_point_vanishing hv hX₀card α hα_van hα_ne x
    hC₀sub hC₀card hC₀nz hker hp₁).2
  have hp₀_in : p₀ ∈ X₀.erase p₁ := mem_erase.mpr ⟨hp₁_ne.symm, hp₀⟩
  rcases hpeel p₀ hp₀_in with ⟨C, hCsub_erase, hCcard, hp₀C, hprod_nz⟩
  have hCsub : C ⊆ X₀ := hCsub_erase.trans (erase_subset p₁ X₀)
  have hxC_nz : x C ≠ 0 := left_ne_zero_of_mul hprod_nz
  have hxC_zero : x C = 0 := by
    rw [hx_eq C hCsub hCcard, Finset.prod_eq_zero hp₀C hcp₀, mul_zero]
  exact hxC_nz hxC_zero

/-- **Theorem 57.2b (Support-Cardinality Form of `supp ≤ 8` Exclusion)**:
    Equivalently, if `c : X → F` has support `(X₀.filter (fun y => c y ≠ 0)).card ≤ 8` on a
    `9`-arc `X₀ ⊂ ℙ^3` in `CharP F 3`, then `x(C) = s * ∏_{y ∈ C} c(y)` cannot be a nonzero
    element of `ker D_3^{(2)}(X₀)`. -/
theorem char3_9arc_rho8_supp_le_8_excluded [CharP F 3] [DecidableEq F]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (c : X → F) (s : F)
    (hx_eq : ∀ C, C ⊆ X₀ → C.card = 3 → x C = s * ∏ y ∈ C, c y)
    (hsupp : (X₀.filter (fun y => c y ≠ 0)).card ≤ 8) :
    ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0 := by
  have hex : ∃ p₀ ∈ X₀, c p₀ = 0 := by
    by_contra hall
    push Not at hall
    have hfilt : X₀.filter (fun y => c y ≠ 0) = X₀ :=
      Finset.filter_true_of_mem hall
    rw [hfilt, hX₀card] at hsupp
    omega
  rcases hex with ⟨p₀, hp₀, hcp₀⟩
  exact char3_9arc_ver2_dep_vanish_point_excluded_from_D32 hv hX₀card α hα_van hα_ne x hker
    c s hx_eq hp₀ hcp₀

end Theorem57_2

/-! ### Section 3: Theorem 57.3 — Master Route 2 Reduction for `r = 3` (`LINK2_R3_T2`) -/

section Theorem57_3

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 57.3a (Master Route 2 Reduction for `9`-Arc Twisted-Cubic Rigidity in `CharP F 3`)**:
    On any `9`-arc `X₀ ⊂ ℙ^3` in `CharP F 3` carrying a nonzero `x ∈ ker D_3^{(2)}(X₀)`,
    `OnRNCOn X₀ v` holds unconditionally from the two atomic non-RNC `9`-arc Route 2 interfaces:
    - `hR2a_rk9`: if `finrank (ver2Span X₀ v) = 9`, then `S_2(X₀) = 0`;
    - `hR2a_rk8`: if `finrank (ver2Span X₀ v) = 8`, then every `x ∈ S_2(X₀)` has the form
      `x(C) = s * ∏_{y ∈ C} c(y)` for a nonzero Veronese-`2` dependence `c` on `X₀`;
    - `hR2b_supp9`: if `finrank (ver2Span X₀ v) = 8` and `c` is a **nowhere-zero** (`supp = 9`)
      Veronese-`2` dependence on `X₀`, then at least ONE pair `U ⊆ X₀` (`|U| = 2`) and ONE
      presented `3`-matching `P` in `X₀ \ U` give `matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0`. -/
theorem char3_dim3_9arc_onRNC_from_Route2 [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hR2a_rk9 : Module.finrank F (ver2Span X₀ v) = 9 →
      StarTensorSystem 2 X₀ α x → ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0)
    (hR2a_rk8 : Module.finrank F (ver2Span X₀ v) = 8 →
      StarTensorSystem 2 X₀ α x →
      ∃ (c : X → F) (s : F),
        (∃ y ∈ X₀, c y ≠ 0) ∧
        (∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0) ∧
        (∀ C, C ⊆ X₀ → C.card = 3 → x C = s * ∏ y ∈ C, c y))
    (hR2b_supp9 : Module.finrank F (ver2Span X₀ v) = 8 →
      ∀ c : X → F, (∀ y ∈ X₀, c y ≠ 0) →
        (∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0) →
        ∃ U, U ⊆ X₀ ∧ U.card = 2 ∧
          ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ X₀ \ U ∧
            matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0) :
    OnRNCOn X₀ v := by
  by_contra hnotRNC
  -- Step 1: Unconditional Stage 49 boundary lift `ker D_3^{(2)}(X₀) ⊆ S_2(X₀)`.
  have hS2 : StarTensorSystem 2 X₀ α x :=
    char3_ker_D3_2_implies_S2 hv hX₀card α hα_van hα_ne x hker
  -- Step 2: Unconditional Stage 56 exact Veronese-2 rank dichotomy `rk ∈ {8, 9}` for non-RNC 9-arcs.
  have hcard_coe : Fintype.card {y // y ∈ X₀} = 9 := by
    rw [Fintype.card_coe, hX₀card]
  let e : Fin 9 ≃ {y // y ∈ X₀} := (Fintype.equivFinOfCardEq hcard_coe).symm
  rcases nine_arc_not_onRNCOn_ver2Span_dichotomy hX₀card e hv hnotRNC with ⟨hrk9, _⟩ | ⟨hrk8, _⟩
  · -- Case `rk(Ver_2) = 9`: `S_2(X₀) = 0` contradicts `x C₀ ≠ 0`.
    exact hC₀nz (hR2a_rk9 hrk9 hS2 C₀ hC₀sub hC₀card)
  · -- Case `rk(Ver_2) = 8`: `x(C) = s * ∏_{y ∈ C} c(y)` on all 3-subsets of `X₀`.
    rcases hR2a_rk8 hrk8 hS2 with ⟨c, s, _, hver2, hx_eq⟩
    -- Subcase A: `c` vanishes at some point `p₀ ∈ X₀` (`supp ≤ 8`) — unconditionally excluded by Theorem 57.2a.
    by_cases hvan : ∃ p₀ ∈ X₀, c p₀ = 0
    · rcases hvan with ⟨p₀, hp₀, hcp₀⟩
      exact hC₀nz (char3_9arc_ver2_dep_vanish_point_excluded_from_D32 hv hX₀card α hα_van hα_ne
        x hker c s hx_eq hp₀ hcp₀ C₀ hC₀sub hC₀card)
    · -- Subcase B: `c` is nowhere zero on `X₀` (`supp = 9`) — excluded by Route 2b.
      push Not at hvan
      have hs_nz : s ≠ 0 := by
        intro hs0
        have : x C₀ = 0 := by rw [hx_eq C₀ hC₀sub hC₀card, hs0, zero_mul]
        exact hC₀nz this
      rcases hR2b_supp9 hrk8 c hvan hver2 with ⟨U, hUsub, hUcard, P, hP, hPsub, hPnz⟩
      have hkerP := hker U hUsub hUcard P hP hPsub
      -- On every 3-subset `C` visited by `matchingDiff P`, `C ⊆ matchingSupport P ⊆ X₀ \ U ⊆ X₀`,
      -- so `x C = s * ∏ y ∈ C, c y`.
      have hcongr :
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) =
            matchingDiff P (fun C => s * ((∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u))) := by
        unfold matchingDiff
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hCsub : transversal P σ ⊆ X₀ := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          have hzP : (if σ i then (P i).2 else (P i).1) ∈ matchingSupport P :=
            Finset.mem_image.mpr ⟨(i, σ i), Finset.mem_univ _, rfl⟩
          exact (mem_sdiff.mp (hPsub hzP)).1
        have hCcard : (transversal P σ).card = 3 := by
          unfold transversal
          rw [Finset.card_image_of_injective]
          · simp
          · intro i j hij
            have := hP (a₁ := (i, σ i)) (a₂ := (j, σ j)) hij
            exact congrArg Prod.fst this
        dsimp only
        rw [hx_eq (transversal P σ) hCsub hCcard, mul_assoc]
      rw [hcongr] at hkerP
      have hsmul :
          matchingDiff P (fun C => s * ((∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u))) =
            s * matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) := by
        unfold matchingDiff
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [zsmul_eq_mul]
        ring
      rw [hsmul] at hkerP
      exact hPnz ((mul_eq_zero.mp hkerP).resolve_left hs_nz)

/-- **Theorem 57.3b (Global Finite-Field `r = 3` MDS Closure from Route 2)**:
    Over ANY finite field `F` of characteristic `3`, any arc `X₀ ⊂ ℙ^3(F)` (`|X₀| ≥ 9`) carrying
    a nonzero `D_3^{(2)}`-kernel witness lies on a single twisted cubic and satisfies
    `|X₀| ≤ |F| + 1`, assuming only Route 2a (`ROUTE2_9ARC_S2_SPAN`) and the nowhere-zero
    `supp = 9` branch of Route 2b (`ROUTE2_RHO8_D32_EXCL`). -/
theorem char3_dim3_T2_from_Route2 [Fintype F] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀ : 9 ≤ X₀.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 9 → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hR2a_rk9 : ∀ S, S ⊆ X₀ → S.card = 9 →
      Module.finrank F (ver2Span S v) = 9 →
      StarTensorSystem 2 S α x → ∀ C, C ⊆ S → C.card = 3 → x C = 0)
    (hR2a_rk8 : ∀ S, S ⊆ X₀ → S.card = 9 →
      Module.finrank F (ver2Span S v) = 8 →
      StarTensorSystem 2 S α x →
      ∃ (c : X → F) (s : F),
        (∃ y ∈ S, c y ≠ 0) ∧
        (∀ i j : Fin 4, ∑ y ∈ S, c y * (v y i * v y j) = 0) ∧
        (∀ C, C ⊆ S → C.card = 3 → x C = s * ∏ y ∈ C, c y))
    (hR2b_supp9 : ∀ S, S ⊆ X₀ → S.card = 9 →
      Module.finrank F (ver2Span S v) = 8 →
      ∀ c : X → F, (∀ y ∈ S, c y ≠ 0) →
        (∀ i j : Fin 4, ∑ y ∈ S, c y * (v y i * v y j) = 0) →
        ∃ U, U ⊆ S ∧ U.card = 2 ∧
          ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ S \ U ∧
            matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0) :
    OnRNCOn X₀ v ∧ X₀.card ≤ Fintype.card F + 1 := by
  refine arc_card_le_q_plus_one_from_link2_nonzero (r := 3) (by omega) hv (by omega) α x
    hC₀sub hC₀card hC₀nz hker ?_
  intro S hSsub hScard ⟨C', hC'sub, hC'card, hC'nz⟩ hSker
  have hvS : IsArcOn S v := fun T hTc hTs => hv T hTc (hTs.trans hSsub)
  have hα_vanS : ∀ C, C ⊆ S → C.card = 3 → ∀ c ∈ C, α C (v c) = 0 :=
    fun C hC => hα_van C (hC.trans hSsub)
  have hα_neS : ∀ C, C ⊆ S → C.card = 3 → ∀ u ∈ S \ C, α C (v u) ≠ 0 :=
    fun C hC hCc u hu => hα_ne C (hC.trans hSsub) hCc u
      (mem_sdiff.mpr ⟨hSsub (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2⟩)
  exact char3_dim3_9arc_onRNC_from_Route2 hvS hScard α hα_vanS hα_neS x
    hC'sub hC'card hC'nz hSker
    (hR2a_rk9 S hSsub hScard)
    (hR2a_rk8 S hSsub hScard)
    (hR2b_supp9 S hSsub hScard)

end Theorem57_3

end FiniteFieldFermat.Stage57Char3NineArcCollapseAndRoute2Bridge
