import FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge

/-!
# Stage 53: The `W_ext` Linear-Functional Equivalence and Counterexample-Free `r = 3` Link 2 Interface

Following the discovery of an explicit characteristic-`3` counterexample to the standalone `8`-arc
`ker D_3^{(1)}` no-point-vanishing conjecture (`rnc7 ∪ {tangent point}` in `𝔽_27`, which has
`rk(Ver_2) = 8` yet admits a `ker D_3^{(1)}` vector with no point vanishing), this module
formalizes the exact algebraic characterization of the exterior-sum system `W_ext(Y)` and upgrades
the Stage 52 Link 2 (`T2`) reduction to the counterexample-free `ker D_3^{(1)}(Y) ∩ ker W_ext(Y)`
interface.

## Main Theorems

1. `starTensor1_fiveSubset_sum_eq_totalLinearForm` & `starTensor1_Wext_iff_totalLinearForm_eq_zero`
   (**Theorem 53.1**):
   Over ANY field `F` with `(2 : F) ≠ 0`, on ANY `8`-arc (indeed any finite set `Y` with
   `4 ≤ Y.card` and `IsArcOn Y v`), every `z ∈ ker S_1(Y)` satisfies
   `∑ C ∈ (Y \ B).powersetCard 3, z C * α C (v u) = totalLinearForm Y α z (v u)`
   for every `3`-subset `B ⊆ Y` and `u ∈ B`. Consequently,
   `WextSystem Y α v z ↔ totalLinearForm Y α z = 0`.
2. `char_ne_three_starTensor2_implies_totalQuadForm_eq_zero` (**Theorem 53.2a**):
   Over ANY field `F` with `(3 : F) ≠ 0`, `StarTensorSystem 2 X₀ α x` immediately forces the
   symmetric bilinear form `totalQuadForm X₀ α x u w := ∑ C ∈ X₀.powersetCard 3, x C * α C u * α C w`
   to vanish identically (via `3 • totalQuadForm = 0`).
3. `char3_ker_D3_2_peeled_Wext_iff_totalQuadForm_eq_zero` (**Theorem 53.2b**):
   In `CharP F 3`, on any `9`-arc `X₀ ⊂ ℙ^3`, for any `x ∈ ker D_3^{(2)}(X₀)`, the peeled
   `8`-arc vectors `z_p(C) := x C * α C (v p)` lie in `WextSystem (X₀.erase p)` for all `p ∈ X₀`
   if and only if `totalQuadForm X₀ α x = 0`.
4. `char3_dim3_9arc_rigidity_from_Wext_and_Q_zero` & `char3_dim3_T2_from_Wext_and_Q_zero`
   (**Theorem 53.3**):
   Counterexample-free upgrade of Stage 52 Theorems 52.4a–b: reduces `r = 3` Link 2 (`T2`) and
   the full `|X₀| ≤ |F| + 1` arc bound to:
   (i) `totalQuadForm X₀ α x = 0` on `9`-arcs for `x ∈ ker D_3^{(2)}(X₀)`, and
   (ii) the `8`-arc `ker D_3^{(1)}(Y) ∩ ker W_ext(Y) ≠ 0 ⟹ HasVer2Dep Y v` lemma
   (with no point-vanishing side condition needed).
-/

namespace FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge

open Finset Matrix
open FiniteFieldFermat.InclusionBallot
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage4FanBoundary
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage49Char3T1Closure
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge

/-! ### Section 0: Definitions (`WextSystem`, `totalLinearForm`, `totalQuadForm`) -/

section Defs

variable {F : Type*} [Field F] {X : Type*}

/-- The exterior `5`-subset sum system `W_ext(Y)` on `3`-subsets of `Y ⊂ ℙ^3`:
    for every `3`-subset `B ⊆ Y` and every `u ∈ B`,
    `∑_{C ⊆ Y \ B, |C| = 3} z(C) * α_C(v_u) = 0`. -/
def WextSystem [DecidableEq X] (Y : Finset X) (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (v : X → (Fin 4 → F)) (z : Finset X → F) : Prop :=
  ∀ B, B ⊆ Y → B.card = 3 → ∀ u ∈ B,
    ∑ C ∈ (Y \ B).powersetCard 3, z C * α C (v u) = 0

/-- The total linear functional `ℓ_z := ∑_{C ∈ powersetCard 3 Y} z(C) • α_C ∈ (F^4)^*`. -/
def totalLinearForm (Y : Finset X) (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (z : Finset X → F) : (Fin 4 → F) →ₗ[F] F :=
  ∑ C ∈ Y.powersetCard 3, z C • α C

lemma totalLinearForm_apply (Y : Finset X) (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (z : Finset X → F) (u : Fin 4 → F) :
    totalLinearForm Y α z u = ∑ C ∈ Y.powersetCard 3, z C * α C u := by
  simp [totalLinearForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The total symmetric bilinear form `Q_x(u, w) := ∑_{C ∈ powersetCard 3 X₀} x(C) * α_C(u) * α_C(w)`. -/
def totalQuadForm (X₀ : Finset X) (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (x : Finset X → F) (u w : Fin 4 → F) : F :=
  ∑ C ∈ X₀.powersetCard 3, x C * α C u * α C w

end Defs

/-! ### Section 1: Theorem 53.1 — Exact Equivalence `W_ext(Y) ↔ totalLinearForm Y α z = 0` -/

section Theorem53_1

variable {F : Type*} [Field F] {X : Type*}

/-- Pure combinatorial helper: if a function `g : Finset X → F` on `3`-subsets of `Z` has zero sum
    over all `3`-subsets containing any fixed pair `{a, b} ⊆ Z` (`a ≠ b`), and `(2 : F) ≠ 0`,
    then for every single element `a ∈ Z`, the sum of `g` over `3`-subsets containing `a` is `0`. -/
lemma sum_powersetCard3_mem_eq_zero_of_pair_sum_zero [DecidableEq X] (h2 : (2 : F) ≠ 0)
    {Z : Finset X} (g : Finset X → F)
    (hpair : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
      ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C = 0)
    {a : X} (ha : a ∈ Z) :
    ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C), g C = 0 := by
  have hdouble :
      (2 : F) * ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C), g C =
        ∑ b ∈ Z.erase a,
          ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C := by
    rw [Finset.mul_sum]
    have hswap :
        ∑ b ∈ Z.erase a,
          ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C =
        ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C),
          ∑ b ∈ (Z.erase a).filter (fun b => b ∈ C), g C := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases haC : a ∈ C
      · simp [haC]
      · simp [haC]
    rw [hswap]
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases mem_filter.mp hC with ⟨hC3, haC⟩
    rcases mem_powersetCard.mp hC3 with ⟨hCZ, hCcard⟩
    have hfilt : (Z.erase a).filter (fun b => b ∈ C) = C.erase a := by
      ext b
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨hba, _⟩, hbC⟩ => ⟨hba, hbC⟩,
             fun ⟨hba, hbC⟩ => ⟨⟨hba, hCZ hbC⟩, hbC⟩⟩
    rw [hfilt, Finset.sum_const, card_erase_of_mem haC, hCcard]
    simp [nsmul_eq_mul]
  have hzero :
      ∑ b ∈ Z.erase a,
        ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C = 0 :=
    Finset.sum_eq_zero fun b hb =>
      hpair a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm
  rw [hzero] at hdouble
  exact (mul_eq_zero.mp hdouble).resolve_left h2

/-- Pure inclusion-exclusion on `Z \ {p, q}`: if `g` has zero sum over all `3`-subsets containing
    `p`, over all `3`-subsets containing `q`, and over all `3`-subsets containing `{p, q}`, then
    `∑ C ∈ ((Z.erase p).erase q).powersetCard 3, g C = ∑ C ∈ Z.powersetCard 3, g C`. -/
lemma sum_powersetCard3_erase_two_eq_total [DecidableEq X]
    {Z : Finset X} (g : Finset X → F) {p q : X}
    (hp : ∑ C ∈ (Z.powersetCard 3).filter (fun C => p ∈ C), g C = 0)
    (hq : ∑ C ∈ (Z.powersetCard 3).filter (fun C => q ∈ C), g C = 0)
    (hpq : ∑ C ∈ (Z.powersetCard 3).filter (fun C => p ∈ C ∧ q ∈ C), g C = 0) :
    ∑ C ∈ ((Z.erase p).erase q).powersetCard 3, g C = ∑ C ∈ Z.powersetCard 3, g C := by
  have hdom : ((Z.erase p).erase q).powersetCard 3 =
      (Z.powersetCard 3).filter (fun C => p ∉ C ∧ q ∉ C) := by
    ext C
    simp only [mem_powersetCard, mem_filter, subset_iff, mem_erase]
    constructor
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨fun x hx => (hsub hx).2.2, hcard⟩,
              fun hpC => (hsub hpC).2.1 rfl, fun hqC => (hsub hqC).1 rfl⟩
    · rintro ⟨⟨hsub, hcard⟩, hpC, hqC⟩
      refine ⟨fun x hx => ⟨fun hxq => hqC (hxq ▸ hx), fun hxp => hpC (hxp ▸ hx), hsub hx⟩, hcard⟩
  rw [hdom]
  -- Pointwise indicator identity: 1_{p∉C ∧ q∉C} = 1 - 1_{p∈C} - 1_{q∈C} + 1_{p∈C ∧ q∈C}.
  have hpt : ∀ C ∈ Z.powersetCard 3,
      (if p ∉ C ∧ q ∉ C then g C else 0) =
        g C - (if p ∈ C then g C else 0) - (if q ∈ C then g C else 0) +
          (if p ∈ C ∧ q ∈ C then g C else 0) := by
    intro C _
    by_cases h1 : p ∈ C <;> by_cases h2 : q ∈ C <;> simp [h1, h2]
  rw [Finset.sum_filter, Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
  rw [hp, hq, hpq]
  ring

/-- **Theorem 53.1a (`S_1` Implies Every `Y \ B` Sum Equals `totalLinearForm`)**:
    Over ANY field `F` with `(2 : F) ≠ 0`, for any finite set `Y ⊂ X` and `z ∈ ker S_1(Y)`,
    every `3`-subset `B ⊆ Y` and every `u ∈ B` satisfy
    `∑ C ∈ (Y \ B).powersetCard 3, z C * α C (v u) = totalLinearForm Y α z (v u)`. -/
theorem starTensor1_fiveSubset_sum_eq_totalLinearForm [LinearOrder X] (h2 : (2 : F) ≠ 0)
    {Y : Finset X} {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (z : Finset X → F)
    (hS1 : StarTensorSystem 1 Y α z)
    {B : Finset X} (hBY : B ⊆ Y) (hBcard : B.card = 3) {u : X} (huB : u ∈ B) :
    ∑ C ∈ (Y \ B).powersetCard 3, z C * α C (v u) = totalLinearForm Y α z (v u) := by
  have huY : u ∈ Y := hBY huB
  -- Write B \ {u} = {p, q} with p ≠ q.
  have hB_erase_card : (B.erase u).card = 2 := by rw [card_erase_of_mem huB, hBcard]
  rcases Finset.card_eq_two.mp hB_erase_card with ⟨p, q, hpq, hB_eq⟩
  have hpB : p ∈ B := mem_of_mem_erase (hB_eq ▸ mem_insert_self p {q})
  have hqB : q ∈ B := mem_of_mem_erase (hB_eq ▸ mem_insert_of_mem (mem_singleton_self q))
  have hpu : p ≠ u := ne_of_mem_erase (hB_eq ▸ mem_insert_self p {q})
  have hqu : q ≠ u := ne_of_mem_erase (hB_eq ▸ mem_insert_of_mem (mem_singleton_self q))
  set Z := Y.erase u with hZ_def
  have hpZ : p ∈ Z := mem_erase.mpr ⟨hpu, hBY hpB⟩
  have hqZ : q ∈ Z := mem_erase.mpr ⟨hqu, hBY hqB⟩
  have hYB_eq : Y \ B = (Z.erase p).erase q := by
    ext x
    simp only [mem_sdiff, hZ_def, mem_erase]
    have hmemB : x ∈ B ↔ x = u ∨ x = p ∨ x = q := by
      by_cases hxu : x = u
      · simp [hxu, huB]
      · have : x ∈ B ↔ x ∈ B.erase u := by simp [mem_erase, hxu]
        rw [this, hB_eq]
        simp [hxu]
    rw [hmemB]
    tauto
  rw [hYB_eq]
  set g : Finset X → F := fun C => z C * α C (v u)
  -- Pair sums of g on Z vanish from StarTensorSystem 1 Y α z at {a, b} evaluated at v u.
  have hpair : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
      ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C = 0 := by
    intro a haZ b hbZ hab
    have haY : a ∈ Y := mem_of_mem_erase haZ
    have hbY : b ∈ Y := mem_of_mem_erase hbZ
    have hau : a ≠ u := ne_of_mem_erase haZ
    have hbu : b ≠ u := ne_of_mem_erase hbZ
    let A : Finset X := {a, b}
    have hAY : A ⊆ Y := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact haY
      · exact (mem_singleton.mp hx') ▸ hbY
    have hAcard : A.card = 2 := Finset.card_pair hab
    have hS1A := hS1 A hAY hAcard (fun _ => v u)
    simp only [Fin.prod_univ_one] at hS1A
    -- Biject (Z.powersetCard 3).filter (a ∈ C ∧ b ∈ C) with (Z \ A) via w ↦ insert w A.
    have hbij :
        ∑ C ∈ (Z.powersetCard 3).filter (fun C => a ∈ C ∧ b ∈ C), g C =
          ∑ w ∈ Z \ A, g (insert w A) := by
      symm
      refine Finset.sum_bij (fun w _ => insert w A) ?_ ?_ ?_ ?_
      · intro w hw
        rcases mem_sdiff.mp hw with ⟨hwZ, hwA⟩
        have hwa : w ≠ a := fun h => hwA (h ▸ mem_insert_self a {b})
        have hwb : w ≠ b := fun h => hwA (h ▸ mem_insert_of_mem (mem_singleton_self b))
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
          mem_insert_of_mem (mem_insert_self a {b}),
          mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b))⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hxA
          · exact hwZ
          · rcases mem_insert.mp hxA with rfl | hx'
            · exact haZ
            · exact (mem_singleton.mp hx') ▸ hbZ
        · rw [card_insert_of_notMem hwA, hAcard]
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hw₁A : w₁ ∉ A := (mem_sdiff.mp hw₁).2
        have hw₂A : w₂ ∉ A := (mem_sdiff.mp hw₂).2
        have h1 : w₁ ∈ insert w₂ A := hEq ▸ mem_insert_self w₁ A
        exact (mem_insert.mp h1).resolve_right hw₁A
      · intro C hC
        rcases mem_filter.mp hC with ⟨hC3, haC, hbC⟩
        rcases mem_powersetCard.mp hC3 with ⟨hCZ, hCcard⟩
        have hAC : A ⊆ C := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact haC
          · exact (mem_singleton.mp hx') ▸ hbC
        have hdiff_card : (C \ A).card = 1 := by
          rw [card_sdiff_of_subset hAC, hCcard, hAcard]
        rcases Finset.card_eq_one.mp hdiff_card with ⟨w, hw_eq⟩
        have hwCA : w ∈ C \ A := hw_eq ▸ mem_singleton_self w
        refine ⟨w, mem_sdiff.mpr ⟨hCZ (mem_sdiff.mp hwCA).1, (mem_sdiff.mp hwCA).2⟩, ?_⟩
        ext x
        simp only [mem_insert]
        constructor
        · rintro (rfl | hxA)
          · exact (mem_sdiff.mp hwCA).1
          · exact hAC hxA
        · intro hxC
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl (mem_singleton.mp (hw_eq ▸ mem_sdiff.mpr ⟨hxC, hxA⟩))
      · intro _ _; rfl
    rw [hbij]
    -- Extend sum from Z \ A to Y \ A using α (insert u A) (v u) = 0.
    have hsub : Z \ A ⊆ Y \ A := sdiff_subset_sdiff (erase_subset u Y) Subset.rfl
    have hext : ∑ w ∈ Z \ A, g (insert w A) = ∑ w ∈ Y \ A, g (insert w A) := by
      refine Finset.sum_subset hsub fun w hwYA hwZA => ?_
      have hwu : w = u := by
        by_contra hne
        exact hwZA (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, (mem_sdiff.mp hwYA).1⟩, (mem_sdiff.mp hwYA).2⟩)
      subst w
      have hCsub : insert u A ⊆ Y := insert_subset huY hAY
      have huA : u ∉ A := (mem_sdiff.mp hwYA).2
      have hCcard : (insert u A).card = 3 := by rw [card_insert_of_notMem huA, hAcard]
      simp [g, hα_van (insert u A) hCsub hCcard u (mem_insert_self u A)]
    rw [hext]
    exact hS1A
  have hp0 := sum_powersetCard3_mem_eq_zero_of_pair_sum_zero h2 g hpair hpZ
  have hq0 := sum_powersetCard3_mem_eq_zero_of_pair_sum_zero h2 g hpair hqZ
  have hpq0 := hpair p hpZ q hqZ hpq
  rw [sum_powersetCard3_erase_two_eq_total g hp0 hq0 hpq0, totalLinearForm_apply]
  -- Extend sum from Z.powersetCard 3 to Y.powersetCard 3 using α C (v u) = 0 when u ∈ C.
  refine Finset.sum_subset (powersetCard_mono (erase_subset u Y)) fun C hCY hCZ => ?_
  rcases mem_powersetCard.mp hCY with ⟨hCsub, hCcard⟩
  have huC : u ∈ C := by
    by_contra huC
    exact hCZ (mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun h => huC (h ▸ hx), hCsub hx⟩, hCcard⟩)
  simp [g, hα_van C hCsub hCcard u huC]

/-- **Theorem 53.1b (Exact Equivalence `W_ext(Y) ↔ totalLinearForm Y α z = 0`)**:
    Over ANY field `F` with `(2 : F) ≠ 0`, on any arc `Y ⊂ ℙ^3` with `4 ≤ Y.card`
    (in particular any `8`-arc), for every `z ∈ ker S_1(Y)`:
    `WextSystem Y α v z ↔ totalLinearForm Y α z = 0`. -/
theorem starTensor1_Wext_iff_totalLinearForm_eq_zero [LinearOrder X] (h2 : (2 : F) ≠ 0)
    {Y : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn Y v) (hYcard : 4 ≤ Y.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (z : Finset X → F) (hS1 : StarTensorSystem 1 Y α z) :
    WextSystem Y α v z ↔ totalLinearForm Y α z = 0 := by
  constructor
  · intro hWext
    -- Pick a 4-subset S ⊆ Y; for each u ∈ S, choose a 3-subset B ⊆ Y containing u.
    rcases Finset.exists_subset_card_eq hYcard with ⟨S, hSY, hScard⟩
    refine linearForm_eq_zero_of_arc_vanish hv hSY hScard (totalLinearForm Y α z) fun u huS => ?_
    have hS_er_card : (S.erase u).card = 3 := by rw [card_erase_of_mem huS, hScard]
    rcases Finset.exists_subset_card_eq (show 2 ≤ (S.erase u).card by omega) with ⟨T, hTS, hTcard⟩
    have huT : u ∉ T := fun huT => (mem_erase.mp (hTS huT)).1 rfl
    let B := insert u T
    have hBY : B ⊆ Y := insert_subset (hSY huS) (hTS.trans ((erase_subset u S).trans hSY))
    have hBcard : B.card = 3 := by rw [card_insert_of_notMem huT, hTcard]
    have hEq := starTensor1_fiveSubset_sum_eq_totalLinearForm h2 α hα_van z hS1 hBY hBcard
      (mem_insert_self u T)
    rw [← hEq]
    exact hWext B hBY hBcard u (mem_insert_self u T)
  · intro hzero B hBY hBcard u huB
    rw [starTensor1_fiveSubset_sum_eq_totalLinearForm h2 α hα_van z hS1 hBY hBcard huB, hzero]
    rfl

end Theorem53_1

/-! ### Section 2: Theorem 53.2 — `Q_x = 0` in `char ≠ 3` vs. `9`-Arc Peeling in `char = 3` -/

section Theorem53_2

variable {F : Type*} [Field F] {X : Type*}

/-- **Theorem 53.2a (Automatic `Q_x = 0` in `char ≠ 3`)**:
    Over ANY field `F` with `(3 : F) ≠ 0`, `StarTensorSystem 2 X₀ α x` forces
    `totalQuadForm X₀ α x u w = 0` for all `u, w : Fin 4 → F` in one double-counting step. -/
theorem char_ne_three_starTensor2_implies_totalQuadForm_eq_zero [LinearOrder X] (h3 : (3 : F) ≠ 0)
    {X₀ : Finset X} (α : Finset X → (Fin 4 → F) →ₗ[F] F) (x : Finset X → F)
    (hS2 : StarTensorSystem 2 X₀ α x) (u w : Fin 4 → F) :
    totalQuadForm X₀ α x u w = 0 := by
  let ξ : Fin 2 → (Fin 4 → F) := ![u, w]
  have hsumA : ∑ A ∈ X₀.powersetCard 2,
      ∑ y ∈ X₀ \ A, x (insert y A) * (α (insert y A) u * α (insert y A) w) = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    rcases mem_powersetCard.mp hA with ⟨hAX₀, hAcard⟩
    have h := hS2 A hAX₀ hAcard ξ
    simpa [ξ, Fin.prod_univ_two] using h
  -- Rewrite the double sum as 3 * totalQuadForm X₀ α x u w.
  have htriple :
      ∑ A ∈ X₀.powersetCard 2,
        ∑ y ∈ X₀ \ A, x (insert y A) * (α (insert y A) u * α (insert y A) w) =
      (3 : F) * totalQuadForm X₀ α x u w := by
    have hstep :
        ∑ A ∈ X₀.powersetCard 2,
          ∑ y ∈ X₀ \ A, x (insert y A) * (α (insert y A) u * α (insert y A) w) =
        ∑ C ∈ X₀.powersetCard 3,
          ∑ A ∈ C.powersetCard 2, x C * (α C u * α C w) := by
      -- Both sides sum over pairs (A, C) with A ⊆ C ⊆ X₀, |A| = 2, |C| = 3.
      have hlhs :
          ∑ A ∈ X₀.powersetCard 2,
            ∑ y ∈ X₀ \ A, x (insert y A) * (α (insert y A) u * α (insert y A) w) =
          ∑ A ∈ X₀.powersetCard 2,
            ∑ C ∈ (X₀.powersetCard 3).filter (fun C => A ⊆ C), x C * (α C u * α C w) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rcases mem_powersetCard.mp hA with ⟨hAX₀, hAcard⟩
        refine Finset.sum_bij (fun y _ => insert y A) ?_ ?_ ?_ ?_
        · intro y hy
          rcases mem_sdiff.mp hy with ⟨hyX, hyA⟩
          exact mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset hyX hAX₀, by rw [card_insert_of_notMem hyA, hAcard]⟩, subset_insert y A⟩
        · intro y₁ hy₁ y₂ hy₂ hEq
          have hy₁A : y₁ ∉ A := (mem_sdiff.mp hy₁).2
          exact (mem_insert.mp (hEq ▸ mem_insert_self y₁ A)).resolve_right hy₁A
        · intro C hC
          rcases mem_filter.mp hC with ⟨hC3, hAC⟩
          rcases mem_powersetCard.mp hC3 with ⟨hCX, hCcard⟩
          have hdiff : (C \ A).card = 1 := by rw [card_sdiff_of_subset hAC, hCcard, hAcard]
          rcases Finset.card_eq_one.mp hdiff with ⟨y, hy_eq⟩
          have hyCA : y ∈ C \ A := hy_eq ▸ mem_singleton_self y
          refine ⟨y, mem_sdiff.mpr ⟨hCX (mem_sdiff.mp hyCA).1, (mem_sdiff.mp hyCA).2⟩, ?_⟩
          ext z
          simp only [mem_insert]
          constructor
          · rintro (rfl | hzA); exact (mem_sdiff.mp hyCA).1; exact hAC hzA
          · intro hzC
            by_cases hzA : z ∈ A
            · exact Or.inr hzA
            · exact Or.inl (mem_singleton.mp (hy_eq ▸ mem_sdiff.mpr ⟨hzC, hzA⟩))
        · intro _ _; rfl
      rw [hlhs]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C hC => ?_
      rcases mem_powersetCard.mp hC with ⟨hCX, _⟩
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext A
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨⟨_, hAc⟩, hAC⟩ => ⟨hAC, hAc⟩,
             fun ⟨hAC, hAc⟩ => ⟨⟨hAC.trans hCX, hAc⟩, hAC⟩⟩
    rw [hstep, totalQuadForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCcard : C.card = 3 := (mem_powersetCard.mp hC).2
    rw [Finset.sum_const, card_powersetCard, hCcard]
    simp only [Nat.choose, nsmul_eq_mul]
    push_cast
    ring
  rw [htriple] at hsumA
  exact (mul_eq_zero.mp hsumA).resolve_left h3

/-- **Theorem 53.2b (Characteristic-`3` `9`-Arc Peeling into `W_ext` iff `Q_x = 0`)**:
    In `CharP F 3`, on any `9`-arc `X₀ ⊂ ℙ^3`, for any `x ∈ ker D_3^{(2)}(X₀)`, the peeled
    `8`-arc vectors `z_p(C) := x C * α C (v p)` lie in `WextSystem (X₀.erase p)` for all `p ∈ X₀`
    if and only if `totalQuadForm X₀ α x = 0`. -/
theorem char3_ker_D3_2_peeled_Wext_iff_totalQuadForm_eq_zero [LinearOrder X] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) :
    (∀ p ∈ X₀, WextSystem (X₀.erase p) α v (fun C => x C * α C (v p))) ↔
      (∀ u w : Fin 4 → F, totalQuadForm X₀ α x u w = 0) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have h1 : (1 : F) = 0 := by
      have : (1 : F) = (3 : F) - (2 : F) := by norm_num
      rw [this, h3, h, sub_zero]
    exact one_ne_zero h1
  -- For every p ∈ X₀, the peeled function z_p lies in StarTensorSystem 1 (X₀.erase p).
  have hS1_peel : ∀ p ∈ X₀, StarTensorSystem 1 (X₀.erase p) α (fun C => x C * α C (v p)) := by
    intro p hp
    have hv' : IsArcOn (X₀.erase p) v := fun T hTc hTs => hv T hTc (hTs.trans (erase_subset p X₀))
    have hYcard : (X₀.erase p).card = 8 := by rw [card_erase_of_mem hp, hX₀card]
    have hα_van' : ∀ C, C ⊆ X₀.erase p → C.card = 3 → ∀ c ∈ C, α C (v c) = 0 :=
      fun C hC => hα_van C (hC.trans (erase_subset p X₀))
    refine char3_ker_D3_1_implies_S1 hv' hYcard α hα_van' (fun C => x C * α C (v p)) ?_
    intro u hu P hP hPsupp
    have hup : u ≠ p := ne_of_mem_erase hu
    have huX₀ : u ∈ X₀ := mem_of_mem_erase hu
    let U : Finset X := {p, u}
    have hUX₀ : U ⊆ X₀ := insert_subset hp (singleton_subset_iff.mpr huX₀)
    have hUcard : U.card = 2 := Finset.card_pair hup.symm
    have hPsupp' : matchingSupport P ⊆ X₀ \ U := by
      intro y hy
      have hy' := hPsupp hy
      refine mem_sdiff.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hy'), ?_⟩
      intro hyU
      rcases mem_insert.mp hyU with rfl | hyu
      · exact (mem_erase.mp (mem_of_mem_erase hy')).1 rfl
      · exact (mem_erase.mp hy').1 (mem_singleton.mp hyu)
    have hUker := hker U hUX₀ hUcard P hP hPsupp'
    have hfun : (fun C => (x C * α C (v p)) * α C (v u)) =
        (fun C => x C * ∏ q ∈ U, α C (v q)) := by
      ext C
      rw [Finset.prod_pair hup.symm, mul_assoc]
    rw [hfun]
    exact hUker
  -- Relate totalLinearForm (X₀.erase p) α z_p w to totalQuadForm X₀ α x (v p) w.
  have hQ_eq_ell : ∀ p ∈ X₀, ∀ w : Fin 4 → F,
      totalLinearForm (X₀.erase p) α (fun C => x C * α C (v p)) w =
        totalQuadForm X₀ α x (v p) w := by
    intro p hp w
    rw [totalLinearForm_apply, totalQuadForm]
    refine Finset.sum_subset (powersetCard_mono (erase_subset p X₀)) fun C hCX hCer => ?_
    rcases mem_powersetCard.mp hCX with ⟨hCsub, hCcard⟩
    have hpC : p ∈ C := by
      by_contra hpC
      exact hCer (mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr ⟨fun h => hpC (h ▸ hy), hCsub hy⟩, hCcard⟩)
    simp [hα_van C hCsub hCcard p hpC]
  constructor
  · intro hWext u w
    -- Fix w; the linear functional u ↦ totalQuadForm X₀ α x u w vanishes on all v p (p ∈ X₀).
    let L : (Fin 4 → F) →ₗ[F] F :=
      ∑ C ∈ X₀.powersetCard 3, (x C * α C w) • α C
    have hL_apply : ∀ ξ, L ξ = totalQuadForm X₀ α x ξ w := by
      intro ξ
      simp only [L, totalQuadForm, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun C _ => by ring
    rcases Finset.exists_subset_card_eq (show 4 ≤ X₀.card by omega) with ⟨S, hSX₀, hScard⟩
    have hL0 : L = 0 := linearForm_eq_zero_of_arc_vanish hv hSX₀ hScard L fun p hpS => by
      have hpX₀ : p ∈ X₀ := hSX₀ hpS
      rw [hL_apply, ← hQ_eq_ell p hpX₀ w]
      have hv' : IsArcOn (X₀.erase p) v := fun T hTc hTs => hv T hTc (hTs.trans (erase_subset p X₀))
      have hYcard4 : 4 ≤ (X₀.erase p).card := by rw [card_erase_of_mem hpX₀, hX₀card]; omega
      have hα_van' : ∀ C, C ⊆ X₀.erase p → C.card = 3 → ∀ c ∈ C, α C (v c) = 0 :=
        fun C hC => hα_van C (hC.trans (erase_subset p X₀))
      have hell0 := (starTensor1_Wext_iff_totalLinearForm_eq_zero h2 hv' hYcard4 α hα_van'
        (fun C => x C * α C (v p)) (hS1_peel p hpX₀)).mp (hWext p hpX₀)
      rw [hell0]
      rfl
    rw [← hL_apply, hL0]
    rfl
  · intro hQ p hp
    have hv' : IsArcOn (X₀.erase p) v := fun T hTc hTs => hv T hTc (hTs.trans (erase_subset p X₀))
    have hYcard4 : 4 ≤ (X₀.erase p).card := by rw [card_erase_of_mem hp, hX₀card]; omega
    have hα_van' : ∀ C, C ⊆ X₀.erase p → C.card = 3 → ∀ c ∈ C, α C (v c) = 0 :=
      fun C hC => hα_van C (hC.trans (erase_subset p X₀))
    refine (starTensor1_Wext_iff_totalLinearForm_eq_zero h2 hv' hYcard4 α hα_van'
      (fun C => x C * α C (v p)) (hS1_peel p hp)).mpr ?_
    exact LinearMap.ext fun w => by rw [hQ_eq_ell p hp w, hQ (v p) w]; rfl

end Theorem53_2

/-! ### Section 3: Theorem 53.3 — Counterexample-Free `r = 3` Link 2 (`T2`) Reduction -/

section Theorem53_3

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 53.3a (Counterexample-Free Local `9`-Arc Rigidity Reduction in Characteristic `3`)**:
    Upgrades Stage 52 Theorem 52.4a by replacing the falsified standalone `ker D_3^{(1)}`
    no-point-vanishing hypothesis with the counterexample-free `ker D_3^{(1)}(Y) ∩ WextSystem Y`
    interface (requiring only `z ≠ 0` on `Y`, plus `totalQuadForm X₀ α x = 0`). -/
theorem char3_dim3_9arc_rigidity_from_Wext_and_Q_zero [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hQ : ∀ u w : Fin 4 → F, totalQuadForm X₀ α x u w = 0)
    (h8arc_Wext : ∀ Y, Y ⊆ X₀ → Y.card = 8 →
      ∀ z : Finset X → F,
        (∀ u ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
          matchingSupport P ⊆ Y.erase u →
          matchingDiff P (fun C => z C * α C (v u)) = 0) →
        WextSystem Y α v z →
        (∃ C, C ⊆ Y ∧ C.card = 3 ∧ z C ≠ 0) →
        HasVer2Dep Y v) :
    OnRNCOn X₀ v := by
  have hWext_all := (char3_ker_D3_2_peeled_Wext_iff_totalQuadForm_eq_zero hv hX₀card α hα_van x
    hker).mpr hQ
  have hdep : ∀ p ∈ X₀, HasVer2Dep (X₀.erase p) v := by
    intro p hp
    have hpeel := char3_ker_D3_2_peeled_no_point_vanishing hv hX₀card α hα_van hα_ne x
      hC₀sub hC₀card hC₀nz hker hp
    have hYcard : (X₀.erase p).card = 8 := by rw [card_erase_of_mem hp, hX₀card]
    obtain ⟨q, hq⟩ : (X₀.erase p).Nonempty := Finset.card_pos.mp (by omega)
    rcases hpeel.2 q hq with ⟨C, hCY, hCcard, _, hCnz⟩
    exact h8arc_Wext (X₀.erase p) (erase_subset p X₀) hYcard (fun C => x C * α C (v p))
      hpeel.1 (hWext_all p hp) ⟨C, hCY, hCcard, hCnz⟩
  have hrank : Module.finrank F (ver2Span X₀ v) ≤ 7 :=
    ver2_dep_of_all_8subsets_implies_rank_le_7 hX₀card hdep
  exact ver2_rank_le_7_on_9arc_implies_onRNCOn_P3 hv hX₀card hrank

/-- **Theorem 53.3b (Counterexample-Free Global `r = 3` MDS Closure from `W_ext` + `Q_x = 0`)**:
    Upgrades Stage 52 Theorem 52.4b to the counterexample-free `ker D_3^{(1)} ∩ ker W_ext`
    and `totalQuadForm = 0` interface. -/
theorem char3_dim3_T2_from_Wext_and_Q_zero [Fintype F] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀ : 9 ≤ X₀.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 9 → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hQ : ∀ S, S ⊆ X₀ → S.card = 9 →
      (∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) →
      ∀ u w : Fin 4 → F, totalQuadForm S α x u w = 0)
    (h8arc_Wext : ∀ Y, Y ⊆ X₀ → Y.card = 8 →
      ∀ z : Finset X → F,
        (∀ u ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
          matchingSupport P ⊆ Y.erase u →
          matchingDiff P (fun C => z C * α C (v u)) = 0) →
        WextSystem Y α v z →
        (∃ C, C ⊆ Y ∧ C.card = 3 ∧ z C ≠ 0) →
        HasVer2Dep Y v) :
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
  exact char3_dim3_9arc_rigidity_from_Wext_and_Q_zero hvS hScard α hα_vanS hα_neS x
    hC'sub hC'card hC'nz hSker (hQ S hSsub hScard hSker)
    (fun Y hYS => h8arc_Wext Y (hYS.trans hSsub))

end Theorem53_3

end FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge
