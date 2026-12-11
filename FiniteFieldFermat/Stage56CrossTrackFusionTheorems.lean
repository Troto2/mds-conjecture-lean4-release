import FiniteFieldFermat.Stage12RouteBAndRouteC
import FiniteFieldFermat.Stage16TwistedLiftObstruction
import FiniteFieldFermat.Stage17MultiDimTwistedLift
import FiniteFieldFermat.Stage35MultiTwistedVeroneseGluingAndG5
import FiniteFieldFermat.Stage47ModPBallSliceRigidityAndMDSBridge
import FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
import FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero
import FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity

/-!
# Stage 56: Cross-Track Fusion Theorems (`Track A` × `Foundations` × `Track B`)

This module bridges the previously isolated Frobenius-twisted Veronese / Gale /
high-dimensional hypersurface machinery (`Stage10`–`Stage12`, `Stage15`–`Stage17`,
`Stage35`, `Stage45`–`Stage47`) with the Fan-boundary star-tensor `S_2` / `Ver_2`
rigidity track (`Stage4`, `Stage52`–`Stage55`), deriving four new cross-track theorems:

1. **Theorem 56.1 (8-Arc `S_2` ⇔ `dim ker Ver_2 = 1` ⇔ Nowhere-Zero `Ver_2` Dep ⇔ Gale Self-Dual)**:
   Over any field with `2 ≠ 0`, an 8-arc `Y ⊂ ℙ^3(F)` has a nontrivial `S_2(Y)` solution
   if and only if `dim ker Ver_2(Y) = 1`, if and only if it admits a nowhere-zero `Ver_2`
   dependence (and in simplex standard form, iff `Y` is Gale self-dual), with a canonical
   lifted `S_2` solution satisfying `Q_{x_c} = 0`.
2. **Theorem 56.2 (Arbitrary-Characteristic 9-Arc `Ver_2` Rank Trichotomy & Exact RNC Equivalence)**:
   Over ANY field `F` (arbitrary characteristic), every 9-arc `X₀ ⊂ ℙ^3(F)` satisfies
   `7 ≤ finrank (ver2Span X₀ v) ≤ 9` (equivalently `finrank (veronese2Dep p) ≤ 2`), and
   `OnRNCOn X₀ v ↔ finrank (ver2Span X₀ v) = 7 ↔ finrank (veronese2Dep p) = 2`.
   Hence any non-RNC 9-arc has `rk(Ver_2) ∈ {8, 9}` (exact dichotomy for Route 2).
3. **Theorem 56.3 (Three-Projection `S_2 → Ver_2` Inductive Lifting Bridge)**:
   Combines zero-leakage star-tensor projection (`Stage4StarTensorReduction`) with
   `σ = id` three-projection Veronese gluing (`Stage35`) and universal `Ver_2 → S_2`
   lifting (`Stage12`), providing a dimension-lifting pipeline for `r ≥ 4`.
4. **Theorem 56.4 (Joint Classical + Frobenius-Twisted MDS Obstruction Bundle)**:
   For any MDS generator matrix `G` and automorphism `σ`, simultaneously locks both
   the classical (`σ = id`) Veronese-2 support/dimension/rank-nullity laws and
   the Frobenius-twisted (`σ`) determinantal hypersurface and dual-twist pencil cap
   (including the open-frontier `[q + 2, p + 1 + d]_q` bundle in `CharP K p`).
-/

namespace FiniteFieldFermat.Stage56CrossTrackFusionTheorems

open Finset BigOperators Matrix
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage7
open FiniteFieldFermat.Stage10
open FiniteFieldFermat.Stage11
open FiniteFieldFermat.Stage12
open FiniteFieldFermat.Stage13
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage35
open FiniteFieldFermat.Stage45
open FiniteFieldFermat.Stage46
open FiniteFieldFermat.Stage47
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage53Char3Dim3WextAndQZeroBridge
open FiniteFieldFermat.Stage54Char3Dim3PluckerU4AndCauchyBinetQZero
open FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity

/-! ### Section 0: Universal Cross-Track Type & Subspace Bridges (`all_char`) -/

section TypeBridges

variable {F : Type*} [Field F] {X : Type*}

/-- At `σ = RingEquiv.refl F`, the `σ`-twisted Veronese dependence space coincides
    identically with the classical Veronese-2 dependence space `veronese2Dep`. -/
theorem twistedVeroneseDep_refl_eq_veronese2Dep {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    twistedVeroneseDep (RingEquiv.refl F) p = veronese2Dep p := by
  ext lam
  rw [mem_twistedVeroneseDep_iff, veronese2Dep, LinearMap.mem_ker]
  constructor
  · intro h
    ext q
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
      veronese2Mat, Matrix.of_apply]
    have hq := h q.1.1 q.1.2
    simpa [mul_comm, mul_left_comm, mul_assoc] using hq
  · intro h a b
    have hfun : ∀ q : QuadIdx r, ∑ j : Fin N, p j q.1.1 * p j q.1.2 * lam j = 0 := by
      intro q
      have hq := congr_fun h q
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, veronese2Mat,
        Matrix.of_apply] using hq
    by_cases hab : a ≤ b
    · have hq := hfun ⟨(a, b), hab⟩
      simpa [mul_comm, mul_left_comm, mul_assoc] using hq
    · have hba : b ≤ a := le_of_not_ge hab
      have hq := hfun ⟨(b, a), hba⟩
      simpa [mul_comm, mul_left_comm, mul_assoc] using hq

/-- Translates `IsArcOn Y v` (`Finset X`-indexed) into the `Fin N`-indexed arc
    hypothesis required by `Stage16`, `Stage17`, `Stage45`–`Stage47`. -/
lemma isArcOn_to_fin_arc [LinearOrder X] {r N : ℕ} {Y : Finset X}
    (e : Fin N ≃ {y // y ∈ Y}) {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn Y v) (hYcard : r + 1 ≤ Y.card) :
    ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => v (e j.1).1) := by
  intro S hScard
  let T : Finset X := S.image (fun j => (e j).1)
  have hinj : Function.Injective (fun j : Fin N => (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hTsub : T ⊆ Y := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (e j).2
  have hTcard : T.card = S.card := Finset.card_image_of_injective S hinj
  have hcompl : r + 1 - T.card ≤ (Y \ T).card := by
    rw [Finset.card_sdiff_of_subset hTsub]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcompl
  have hdisj : Disjoint T U :=
    Finset.disjoint_left.mpr fun x hxT hxU => (Finset.mem_sdiff.mp (hUsub hxU)).2 hxT
  let W : Finset X := T ∪ U
  have hWsub : W ⊆ Y := Finset.union_subset hTsub (hUsub.trans Finset.sdiff_subset)
  have hWcard : W.card = r + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  have hdet_unit : IsUnit (arcCols v W hWcard).det := hv W hWcard hWsub
  have hcol_li : LinearIndependent F (fun c : Fin (r + 1) => v (W.orderEmbOfFin hWcard c)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have hmv : (arcCols v W hWcard).mulVec g = 0 := by
      ext row
      have hrow := congr_fun hg row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
      simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
      simpa [mul_comm] using hrow
    have hg0 : g = 0 := by
      have hinv := congrArg (fun u => (arcCols v W hWcard)⁻¹.mulVec u) hmv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hinv
    exact congr_fun hg0 c
  let φ : S → Fin (r + 1) := fun j =>
    (W.orderIsoOfFin hWcard).symm
      ⟨(e j.1).1, Finset.mem_union_left U (Finset.mem_image_of_mem _ j.2)⟩
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have h1 := (W.orderIsoOfFin hWcard).symm.injective hab
    have h2 : (e a.1).1 = (e b.1).1 := Subtype.mk.inj h1
    exact Subtype.ext (e.injective (Subtype.ext h2))
  have hcomp : (fun c : Fin (r + 1) => v (W.orderEmbOfFin hWcard c)) ∘ φ =
      (fun j : S => v (e j.1).1) := by
    funext j
    simp only [Function.comp_apply, φ]
    have hcoe : W.orderEmbOfFin hWcard ((W.orderIsoOfFin hWcard).symm
        ⟨(e j.1).1, Finset.mem_union_left U (Finset.mem_image_of_mem _ j.2)⟩) = (e j.1).1 := by
      change ((W.orderIsoOfFin hWcard) ((W.orderIsoOfFin hWcard).symm
        ⟨(e j.1).1, Finset.mem_union_left U (Finset.mem_image_of_mem _ j.2)⟩)).1 = (e j.1).1
      simp
    rw [hcoe]
  rw [← hcomp]
  exact hcol_li.comp φ hφ_inj

/-- `HasVer2Dep Y v` is equivalent to `veronese2Dep (fun k => v (e k).1) ≠ ⊥`. -/
theorem hasVer2Dep_iff_veronese2Dep_ne_bot [DecidableEq X] {N : ℕ}
    {Y : Finset X} (e : Fin N ≃ {y // y ∈ Y}) {v : X → (Fin 4 → F)} :
    HasVer2Dep Y v ↔ veronese2Dep (fun k : Fin N => v (e k).1) ≠ ⊥ := by
  rw [← twistedVeroneseDep_refl_eq_veronese2Dep]
  constructor
  · rintro ⟨c, ⟨y₀, hy₀, hcy₀⟩, hc⟩ hbot
    let lam : Fin N → F := fun k => c (e k).1
    have hlam_mem : lam ∈ twistedVeroneseDep (RingEquiv.refl F) (fun k => v (e k).1) := by
      rw [mem_twistedVeroneseDep_iff]
      intro a b
      have hsum : ∑ k : Fin N, lam k * (v (e k).1 a * v (e k).1 b) =
          ∑ y ∈ Y, c y * (v y a * v y b) := by
        calc
          ∑ k : Fin N, c (e k).1 * (v (e k).1 a * v (e k).1 b)
              = ∑ y : {y // y ∈ Y}, c y.1 * (v y.1 a * v y.1 b) :=
                Fintype.sum_equiv e _ _ (fun _ => rfl)
          _ = ∑ y ∈ Y, c y * (v y a * v y b) :=
                Finset.sum_coe_sort Y (fun y => c y * (v y a * v y b))
      simpa [RingEquiv.refl_apply] using hsum.trans (hc a b)
    rw [hbot, Submodule.mem_bot] at hlam_mem
    have hzero := congr_fun hlam_mem (e.symm ⟨y₀, hy₀⟩)
    simp only [lam, Equiv.apply_symm_apply, Pi.zero_apply] at hzero
    exact hcy₀ hzero
  · intro hne
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨lam, hlam_mem, hlam_ne⟩
    have hmem := (mem_twistedVeroneseDep_iff (RingEquiv.refl F)).mp hlam_mem
    let c : X → F := fun x => if hx : x ∈ Y then lam (e.symm ⟨x, hx⟩) else 0
    have hex : ∃ k : Fin N, lam k ≠ 0 := by
      by_contra h
      push Not at h
      exact hlam_ne (funext h)
    rcases hex with ⟨k₀, hk₀⟩
    refine ⟨c, ⟨(e k₀).1, (e k₀).2, ?_⟩, ?_⟩
    · simp only [c, dite_eq_left (e k₀).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      exact hk₀
    · intro a b
      have hsum : ∑ y ∈ Y, c y * (v y a * v y b) =
          ∑ k : Fin N, lam k * (v (e k).1 a * v (e k).1 b) := by
        calc
          ∑ y ∈ Y, c y * (v y a * v y b)
              = ∑ y : {y // y ∈ Y}, c y.1 * (v y.1 a * v y.1 b) :=
                (Finset.sum_coe_sort Y (fun y => c y * (v y a * v y b))).symm
          _ = ∑ k : Fin N, c (e k).1 * (v (e k).1 a * v (e k).1 b) :=
                (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
          _ = ∑ k : Fin N, lam k * (v (e k).1 a * v (e k).1 b) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [c, dite_eq_left (e k).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      rw [hsum]
      simpa [RingEquiv.refl_apply] using hmem a b

/-- Exact rank-nullity identity linking Track B's `ver2Span S v` to Track A/Foundations'
    `veronese2Dep (fun k => v (e k).1)` for any `S ⊆ X` of size `N`. -/
theorem finrank_ver2Span_add_finrank_veronese2Dep [DecidableEq X] {N : ℕ}
    {S : Finset X} (e : Fin N ≃ {x // x ∈ S}) (v : X → (Fin 4 → F)) :
    Module.finrank F (ver2Span S v) +
      Module.finrank F (veronese2Dep (fun k : Fin N => v (e k).1)) = N := by
  let p : Fin N → Fin 4 → F := fun k => v (e k).1
  have hrange : LinearMap.range (veronese2Mat p).mulVecLin = ver2Span S v := by
    ext w
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨lam, rfl⟩
      have heq : (veronese2Mat p).mulVecLin lam = ∑ k : Fin N, lam k • ver2Vec (p k) := by
        ext q
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, veronese2Mat, Matrix.of_apply, ver2Vec]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨(e k).1, (e k).2, rfl⟩
    · intro hw
      refine Submodule.span_induction (p := fun u _ => ∃ lam : Fin N → F,
        (veronese2Mat p).mulVecLin lam = u) ?_ ?_ ?_ ?_ hw
      · rintro u ⟨x, hx, rfl⟩
        refine ⟨Pi.single (e.symm ⟨x, hx⟩) 1, ?_⟩
        ext q
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, veronese2Mat,
          Matrix.of_apply, ver2Vec, p]
        rw [Finset.sum_eq_single (e.symm ⟨x, hx⟩)]
        · simp [Pi.single_eq_same]
        · intro k _ hk
          simp [Pi.single_eq_of_ne hk]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · exact ⟨0, map_zero _⟩
      · rintro u₁ u₂ _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ + l₂, map_add _ _ _⟩
      · rintro a u _ ⟨l, rfl⟩
        exact ⟨a • l, map_smul _ _ _⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (veronese2Mat p).mulVecLin
  rw [hrange, Module.finrank_pi, Fintype.card_fin] at hrn
  exact hrn

end TypeBridges

/-! ### Section 1: Fusion Theorem 1 — 8-Arc `S_2` ⇔ `dim ker Ver_2 = 1` ⇔ Gale Self-Dual -/

section FusionTheorem1

variable {F : Type*} [Field F] {X : Type*}

/-- **Support Lower Bound for Classical `veronese2Dep` (`all_char`, All `r, N`)**:
    Specialization of `Stage16::twistedVeroneseDep_support_card_ge_two_mul_add_two` at `σ = id`. -/
theorem veronese2Dep_support_card_ge_two_mul_add_two [DecidableEq F] {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {lam : Fin N → F} (hlam : lam ∈ veronese2Dep p) (hne : lam ≠ 0) :
    2 * r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card := by
  rw [← twistedVeroneseDep_refl_eq_veronese2Dep] at hlam
  exact twistedVeroneseDep_support_card_ge_two_mul_add_two (RingEquiv.refl F) harc hlam hne

/-- **Nowhere-Zero & 1-Dimensional Rigidity at Threshold `N = 2r + 2` (`all_char`)**:
    Specialization of `Stage16` at `σ = id`: on a `(2r + 2)`-arc in `ℙ^r`, every nonzero
    `lam ∈ veronese2Dep p` is nowhere zero and `dim(veronese2Dep p) ≤ 1`. -/
theorem veronese2Dep_nowhere_zero_and_dim_le_one {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    (∀ lam ∈ veronese2Dep p, lam ≠ 0 → ∀ j : Fin (2 * r + 2), lam j ≠ 0) ∧
    Module.finrank F (veronese2Dep p) ≤ 1 := by
  rw [← twistedVeroneseDep_refl_eq_veronese2Dep]
  refine ⟨fun lam hlam hne => ?_, ?_⟩
  · exact twistedVeroneseDep_nowhere_zero_of_card_eq (RingEquiv.refl F) harc hlam hne
  · exact finrank_twistedVeroneseDep_le_one_of_card_eq (RingEquiv.refl F) harc

/-- **Fusion Theorem 56.1A (`char_ne_2`, `Stage55 × Stage52 × Stage16`)**:
    On an 8-arc `Y ⊂ ℙ^3(F)` (`2 ≠ 0`) with cofactor/determinant forms `α`, the following
    four conditions are equivalent:
    1. `Y` admits a nontrivial `S_2(Y)` solution;
    2. `HasVer2Dep Y v`;
    3. `Module.finrank F (veronese2Dep p) = 1`;
    4. `∃ lam ∈ veronese2Dep p, ∀ k, lam k ≠ 0`. -/
theorem char_ne_two_8arc_S2_tfae [LinearOrder X]
    (h2 : (2 : F) ≠ 0) {Y : Finset X} (hYcard : Y.card = 8)
    (e : Fin 8 ≃ {y // y ∈ Y}) {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ Y → C.card = 3 → ∀ y ∈ Y, y ∉ C → α C (v y) ≠ 0)
    (hα_cof : ∀ A, A ⊆ Y → A.card = 2 →
      ∃ L : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F,
        (∀ a ∈ A, ∀ ξ, L (v a) ξ = 0) ∧
        (∀ w ∈ Y \ A, ∃ s : F, s ^ 2 = 1 ∧ ∀ ξ, α (insert w A) ξ = s * L (v w) ξ)) :
    let p : Fin 8 → Fin 4 → F := fun k => v (e k).1
    ((∃ x : Finset X → F, StarTensorSystem 2 Y α x ∧
        ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) ↔ HasVer2Dep Y v) ∧
    (HasVer2Dep Y v ↔ Module.finrank F (veronese2Dep p) = 1) ∧
    (Module.finrank F (veronese2Dep p) = 1 ↔
      ∃ lam ∈ veronese2Dep p, ∀ k : Fin 8, lam k ≠ 0) := by
  intro p
  have harc : ∀ S : Finset (Fin 8), S.card ≤ 4 →
      LinearIndependent F (fun j : S => p j.1) :=
    isArcOn_to_fin_arc (r := 3) e hv (by omega)
  have hrig := veronese2Dep_nowhere_zero_and_dim_le_one (r := 3) harc
  have hnz_all := hrig.1
  have hdim_le1 : Module.finrank F (veronese2Dep p) ≤ 1 := hrig.2
  have h12 : (∃ x : Finset X → F, StarTensorSystem 2 Y α x ∧
      ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) ↔ HasVer2Dep Y v := by
    constructor
    · rintro ⟨x, hS2, hsupp⟩
      exact char_ne_two_S2_P3_eight_implies_ver2_dep h2 hYcard hv α hα_van hα_nz x hS2 hsupp
    · intro hdep
      have hne : veronese2Dep p ≠ ⊥ := (hasVer2Dep_iff_veronese2Dep_ne_bot e).mp hdep
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨lam, hlam_mem, hlam_ne⟩
      have hlam_nz : ∀ k : Fin 8, lam k ≠ 0 := hnz_all lam hlam_mem hlam_ne
      let c : X → F := fun y => if hy : y ∈ Y then lam (e.symm ⟨y, hy⟩) else 0
      have hc_ver2 : ∀ i j : Fin 4, ∑ y ∈ Y, c y * (v y i * v y j) = 0 := by
        have hmem := (mem_twistedVeroneseDep_iff (RingEquiv.refl F)).mp
          ((twistedVeroneseDep_refl_eq_veronese2Dep p).symm ▸ hlam_mem)
        intro i j
        have hsum : ∑ y ∈ Y, c y * (v y i * v y j) =
            ∑ k : Fin 8, lam k * (p k i * p k j) := by
          calc
            ∑ y ∈ Y, c y * (v y i * v y j)
                = ∑ y : {y // y ∈ Y}, c y.1 * (v y.1 i * v y.1 j) :=
                  (Finset.sum_coe_sort Y (fun y => c y * (v y i * v y j))).symm
            _ = ∑ k : Fin 8, c (e k).1 * (p k i * p k j) :=
                  (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
            _ = ∑ k : Fin 8, lam k * (p k i * p k j) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp only [c, dite_eq_left (e k).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hsum]
        simpa [RingEquiv.refl_apply] using hmem i j
      have hS2 : StarTensorSystem 2 Y α (fun C => ∏ y ∈ C, c y) :=
        ver2_dep_implies_S2_solution_P3 α hα_cof c hc_ver2
      obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Y.card)
      refine ⟨fun C => ∏ y ∈ C, c y, hS2, C₀, hC₀sub, hC₀card, ?_⟩
      refine Finset.prod_ne_zero_iff.mpr fun y hy => ?_
      have hyY : y ∈ Y := hC₀sub hy
      simp only [c, dite_eq_left hyY]
      exact hlam_nz (e.symm ⟨y, hyY⟩)
  have h23 : HasVer2Dep Y v ↔ Module.finrank F (veronese2Dep p) = 1 := by
    rw [hasVer2Dep_iff_veronese2Dep_ne_bot e]
    constructor
    · intro hne
      have hnz_dim : Module.finrank F (veronese2Dep p) ≠ 0 := by
        intro h0
        exact hne (Submodule.finrank_eq_zero.mp h0)
      omega
    · intro h1 hbot
      rw [hbot, finrank_bot] at h1
      omega
  have h34 : Module.finrank F (veronese2Dep p) = 1 ↔
      ∃ lam ∈ veronese2Dep p, ∀ k : Fin 8, lam k ≠ 0 := by
    constructor
    · intro h1
      have hne : veronese2Dep p ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at h1
        omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨lam, hlam_mem, hlam_ne⟩
      exact ⟨lam, hlam_mem, hnz_all lam hlam_mem hlam_ne⟩
    · rintro ⟨lam, hlam_mem, hlam_nz⟩
      have hlam_ne : lam ≠ 0 := fun h0 => hlam_nz 0 (by simp [h0])
      have hne : veronese2Dep p ≠ ⊥ := by
        intro hbot
        rw [hbot, Submodule.mem_bot] at hlam_mem
        exact hlam_ne hlam_mem
      have hnz_dim : Module.finrank F (veronese2Dep p) ≠ 0 := by
        intro h0
        exact hne (Submodule.finrank_eq_zero.mp h0)
      omega
  exact ⟨h12, h23, h34⟩

/-- **Fusion Theorem 56.1B (`char_ne_2`, `Stage55 × Stage16 × Stage12`)**:
    On an 8-arc in simplex standard form `simplexUnion q` in `ℙ^3(F)` (`2 ≠ 0`),
    existence of a nontrivial `S_2` solution is equivalent to generalized Gale
    self-duality `GaleSelfDualGen 3 q`. -/
theorem char_ne_two_8arc_simplex_S2_iff_galeSelfDual
    (h2 : (2 : F) ≠ 0) {q : Fin 4 → Fin 4 → F}
    (hQ : IsUnit (Matrix.of (fun u j => q j u)).det)
    (hv : IsArcOn (Finset.univ : Finset (Fin 8)) (simplexUnion q))
    (α : Finset (Fin 8) → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Finset.univ → C.card = 3 → ∀ c ∈ C, α C (simplexUnion q c) = 0)
    (hα_nz : ∀ C, C ⊆ Finset.univ → C.card = 3 → ∀ y ∈ Finset.univ, y ∉ C →
      α C (simplexUnion q y) ≠ 0)
    (hα_cof : ∀ A, A ⊆ Finset.univ → A.card = 2 →
      ∃ L : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F,
        (∀ a ∈ A, ∀ ξ, L (simplexUnion q a) ξ = 0) ∧
        (∀ w ∈ Finset.univ \ A, ∃ s : F, s ^ 2 = 1 ∧
          ∀ ξ, α (insert w A) ξ = s * L (simplexUnion q w) ξ)) :
    (∃ x : Finset (Fin 8) → F, StarTensorSystem 2 Finset.univ α x ∧
        ∃ C₀, C₀ ⊆ Finset.univ ∧ C₀.card = 3 ∧ x C₀ ≠ 0) ↔
      GaleSelfDualGen 3 q := by
  let e : Fin 8 ≃ {y : Fin 8 // y ∈ (Finset.univ : Finset (Fin 8))} :=
    { toFun := fun k => ⟨k, Finset.mem_univ k⟩
      invFun := fun y => y.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htfae := char_ne_two_8arc_S2_tfae h2 (Finset.card_fin 8) e hv α hα_van hα_nz hα_cof
  rw [htfae.1, htfae.2.1, htfae.2.2]
  exact (galeSelfDualGen_iff_veronese2Dep_nowhere_zero hQ).symm

/-- **Fusion Theorem 56.1C (`char_ne_2`, `Stage55 × Stage16 × Stage54`)**:
    Any 8-arc `Y ⊂ ℙ^3(F)` (`2 ≠ 0`) with a nontrivial `S_2(Y)` solution admits a
    nowhere-zero weight `c` on `Y` whose lifted `S_2(Y)` solution `x_c(C) = ∏_{y ∈ C} c y`
    simultaneously satisfies `totalQuadForm Y α x_c = 0`. -/
theorem char_ne_two_8arc_S2_implies_canonical_Q_zero [LinearOrder X]
    (h2 : (2 : F) ≠ 0) {Y : Finset X} (hYcard : Y.card = 8)
    {v : X → (Fin 4 → F)} (hv : IsArcOn Y v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ Y → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ Y → C.card = 3 → ∀ y ∈ Y, y ∉ C → α C (v y) ≠ 0)
    (hα_sign : ∀ C ∈ Y.powersetCard 3, ∃ s : F, s ^ 2 = 1 ∧ ∀ u, α C u = s * sortedDet3 v C u)
    (hα_cof : ∀ A, A ⊆ Y → A.card = 2 →
      ∃ L : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F,
        (∀ a ∈ A, ∀ ξ, L (v a) ξ = 0) ∧
        (∀ w ∈ Y \ A, ∃ s : F, s ^ 2 = 1 ∧ ∀ ξ, α (insert w A) ξ = s * L (v w) ξ))
    (x : Finset X → F) (hS2 : StarTensorSystem 2 Y α x)
    (hsupp : ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) :
    ∃ c : X → F, (∀ y ∈ Y, c y ≠ 0) ∧
      StarTensorSystem 2 Y α (fun C => ∏ y ∈ C, c y) ∧
      (∀ u w : Fin 4 → F, totalQuadForm Y α (fun C => ∏ y ∈ C, c y) u w = 0) := by
  have hdep : HasVer2Dep Y v :=
    char_ne_two_S2_P3_eight_implies_ver2_dep h2 hYcard hv α hα_van hα_nz x hS2 hsupp
  let e : Fin 8 ≃ {y // y ∈ Y} :=
    (Fintype.equivFinOfCardEq (by simp [hYcard])).symm
  let p : Fin 8 → Fin 4 → F := fun k => v (e k).1
  have harc : ∀ S : Finset (Fin 8), S.card ≤ 4 →
      LinearIndependent F (fun j : S => p j.1) :=
    isArcOn_to_fin_arc (r := 3) e hv (by omega)
  have hne : veronese2Dep p ≠ ⊥ := (hasVer2Dep_iff_veronese2Dep_ne_bot e).mp hdep
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨lam, hlam_mem, hlam_ne⟩
  have hlam_nz := (veronese2Dep_nowhere_zero_and_dim_le_one (r := 3) harc).1 lam hlam_mem hlam_ne
  let c : X → F := fun y => if hy : y ∈ Y then lam (e.symm ⟨y, hy⟩) else 0
  have hc_nz : ∀ y ∈ Y, c y ≠ 0 := by
    intro y hy
    simp only [c, dite_eq_left hy]
    exact hlam_nz (e.symm ⟨y, hy⟩)
  have hc_ver2 : ∀ i j : Fin 4, ∑ y ∈ Y, c y * (v y i * v y j) = 0 := by
    have hmem := (mem_twistedVeroneseDep_iff (RingEquiv.refl F)).mp
      ((twistedVeroneseDep_refl_eq_veronese2Dep p).symm ▸ hlam_mem)
    intro i j
    have hsum : ∑ y ∈ Y, c y * (v y i * v y j) =
        ∑ k : Fin 8, lam k * (p k i * p k j) := by
      calc
        ∑ y ∈ Y, c y * (v y i * v y j)
            = ∑ y : {y // y ∈ Y}, c y.1 * (v y.1 i * v y.1 j) :=
              (Finset.sum_coe_sort Y (fun y => c y * (v y i * v y j))).symm
        _ = ∑ k : Fin 8, c (e k).1 * (p k i * p k j) :=
              (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
        _ = ∑ k : Fin 8, lam k * (p k i * p k j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [c, dite_eq_left (e k).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [hsum]
    simpa [RingEquiv.refl_apply] using hmem i j
  refine ⟨c, hc_nz, ver2_dep_implies_S2_solution_P3 α hα_cof c hc_ver2, ?_⟩
  exact fun u w => ver2_dep_implies_totalQuadForm_eq_zero_P3 α hα_sign c hc_ver2 u w

/-- **Fusion Theorem 56.1D (`char_ne_2`, `Stage55 × Stage52`)**:
    If every 8-subset of a 9-arc `X₀ ⊂ ℙ^3(F)` (`2 ≠ 0`) admits a nontrivial `S_2`
    solution, then `X₀` lies on a twisted cubic (`OnRNCOn X₀ v`). -/
theorem char_ne_two_9arc_all_8subsets_S2_implies_onRNC [LinearOrder X]
    (h2 : (2 : F) ≠ 0) {X₀ : Finset X} (hX₀card : X₀.card = 9)
    {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ y ∈ X₀, y ∉ C → α C (v y) ≠ 0)
    (hall : ∀ Y, Y ⊆ X₀ → Y.card = 8 →
      ∃ x : Finset X → F, StarTensorSystem 2 Y α x ∧
        ∃ C₀, C₀ ⊆ Y ∧ C₀.card = 3 ∧ x C₀ ≠ 0) :
    OnRNCOn X₀ v := by
  have hall_dep : ∀ p ∈ X₀, HasVer2Dep (X₀.erase p) v := by
    intro p hp
    have hYsub : X₀.erase p ⊆ X₀ := Finset.erase_subset p X₀
    have hYcard : (X₀.erase p).card = 8 := by
      rw [Finset.card_erase_of_mem hp, hX₀card]
    rcases hall (X₀.erase p) hYsub hYcard with ⟨x, hS2, hsupp⟩
    have hvY : IsArcOn (X₀.erase p) v := fun T hTcard hTsub =>
      hv T hTcard (hTsub.trans hYsub)
    exact char_ne_two_S2_P3_eight_implies_ver2_dep h2 hYcard hvY α
      (fun C hCsub hCcard c hc => hα_van C (hCsub.trans hYsub) hCcard c hc)
      (fun C hCsub hCcard y hyY hyC => hα_nz C (hCsub.trans hYsub) hCcard y (hYsub hyY) hyC)
      x hS2 hsupp
  have hrk := ver2_dep_of_all_8subsets_implies_rank_le_7 hX₀card hall_dep
  exact ver2_rank_le_7_on_9arc_implies_onRNCOn_P3 hv hX₀card hrk

end FusionTheorem1

/-! ### Section 2: Fusion Theorem 2 — 9-Arc `Ver_2` Rank Trichotomy & Exact RNC Equivalence (`all_char`) -/

section FusionTheorem2

variable {F : Type*} [Field F] {X : Type*}

/-- **Upper Bound on `veronese2Dep` & Lower Bound on `ver2Span` for 9-Arcs (`all_char`)**:
    Specialization of `Stage17::finrank_twistedVeroneseDep_le_sub` (`σ = id, r = 3, N = 9`):
    every 9-arc `X₀ ⊂ ℙ^3(F)` has `finrank (veronese2Dep p) ≤ 2` and
    `7 ≤ finrank (ver2Span X₀ v) ≤ 9`. -/
theorem nine_arc_ver2Span_finrank_bounds [LinearOrder X]
    {X₀ : Finset X} (hX₀card : X₀.card = 9)
    (e : Fin 9 ≃ {x // x ∈ X₀}) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) :
    Module.finrank F (veronese2Dep (fun k : Fin 9 => v (e k).1)) ≤ 2 ∧
    7 ≤ Module.finrank F (ver2Span X₀ v) ∧
    Module.finrank F (ver2Span X₀ v) ≤ 9 := by
  let p : Fin 9 → Fin 4 → F := fun k => v (e k).1
  have harc : ∀ S : Finset (Fin 9), S.card ≤ 4 →
      LinearIndependent F (fun j : S => p j.1) :=
    isArcOn_to_fin_arc (r := 3) e hv (by omega)
  have hle : Module.finrank F (veronese2Dep p) ≤ 2 := by
    rw [← twistedVeroneseDep_refl_eq_veronese2Dep]
    have h := finrank_twistedVeroneseDep_le_sub (RingEquiv.refl F) (r := 3) (N := 9) harc (by omega)
    exact le_trans h (by omega)
  have hrn : Module.finrank F (ver2Span X₀ v) + Module.finrank F (veronese2Dep p) = 9 :=
    finrank_ver2Span_add_finrank_veronese2Dep e v
  exact ⟨hle, by omega, by omega⟩

/-- Any set of points lying on a twisted cubic `RNC_3` spans a Veronese-2 subspace of
    dimension at most `7` (since every degree-2 product of `(s^3, s^2 t, s t^2, t^3)`
    depends only on `i + j ∈ {0, …, 6}`). Works in **all characteristics**. -/
theorem onRNCOn_implies_ver2Span_finrank_le_seven [DecidableEq X]
    {S : Finset X} {v : X → (Fin 4 → F)} (hRNC : OnRNCOn S v) :
    Module.finrank F (ver2Span S v) ≤ 7 := by
  rcases hRNC with ⟨M, _, hM⟩
  let L : (Fin 7 → F) →ₗ[F] (SymPair4 → F) :=
    { toFun := fun w q =>
        ∑ a : Fin 4, ∑ b : Fin 4,
          M q.1.1 a * M q.1.2 b * w ⟨a.1 + b.1, by omega⟩
      map_add' := fun w₁ w₂ => by
        ext q
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext q
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring }
  have hle : ver2Span S v ≤ LinearMap.range L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases hM x hx with ⟨p, c, _, _, hux⟩
    refine ⟨fun k : Fin 7 => c ^ 2 * (p.1 ^ (6 - k.1) * p.2 ^ k.1), ?_⟩
    ext q
    change L (fun k : Fin 7 => c ^ 2 * (p.1 ^ (6 - k.1) * p.2 ^ k.1)) q = ver2Vec (v x) q
    rw [hux]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, ver2Vec, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, veroneseVec]
    have hexpand :
        c * (∑ a : Fin 4, M q.1.1 a * (p.1 ^ (3 - a.1) * p.2 ^ a.1)) *
          (c * (∑ b : Fin 4, M q.1.2 b * (p.1 ^ (3 - b.1) * p.2 ^ b.1))) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          M q.1.1 a * M q.1.2 b *
            (c ^ 2 * (p.1 ^ (6 - (a.1 + b.1)) * p.2 ^ (a.1 + b.1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsub : 6 - (a.1 + b.1) = (3 - a.1) + (3 - b.1) := by omega
      rw [hsub, pow_add, pow_add]
      ring
    exact hexpand.symm
  calc
    Module.finrank F (ver2Span S v)
        ≤ Module.finrank F (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ Module.finrank F (Fin 7 → F) := LinearMap.finrank_range_le L
    _ = 7 := by simp

/-- **Fusion Theorem 56.2A (`all_char`, `Stage17 × Stage52`)**:
    Over ANY field `F` (arbitrary characteristic), a 9-arc `X₀ ⊂ ℙ^3(F)` lies on a
    twisted cubic (`OnRNCOn X₀ v`) if and only if `finrank (ver2Span X₀ v) = 7`,
    if and only if `finrank (veronese2Dep p) = 2`. -/
theorem nine_arc_onRNCOn_iff_ver2Span_finrank_eq_seven [LinearOrder X]
    {X₀ : Finset X} (hX₀card : X₀.card = 9)
    (e : Fin 9 ≃ {x // x ∈ X₀}) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) :
    (OnRNCOn X₀ v ↔ Module.finrank F (ver2Span X₀ v) = 7) ∧
    (Module.finrank F (ver2Span X₀ v) = 7 ↔
      Module.finrank F (veronese2Dep (fun k : Fin 9 => v (e k).1)) = 2) := by
  have hb := nine_arc_ver2Span_finrank_bounds hX₀card e hv
  have hge7 := hb.2.1
  have hrn := finrank_ver2Span_add_finrank_veronese2Dep e v
  constructor
  · constructor
    · intro hRNC
      have hle7 := onRNCOn_implies_ver2Span_finrank_le_seven hRNC
      omega
    · intro h7
      exact ver2_rank_le_7_on_9arc_implies_onRNCOn_P3 hv hX₀card (by omega)
  · omega

/-- **Fusion Theorem 56.2B (`all_char`, Exact Route-2 Dichotomy)**:
    Any non-RNC 9-arc `X₀ ⊂ ℙ^3(F)` falls into exactly one of two regimes:
    - Full Veronese-2 rank (`rk = 9`, `dim ker Ver_2 = 0`), or
    - Elliptic-quartic rank (`rk = 8`, `dim ker Ver_2 = 1`). -/
theorem nine_arc_not_onRNCOn_ver2Span_dichotomy [LinearOrder X]
    {X₀ : Finset X} (hX₀card : X₀.card = 9)
    (e : Fin 9 ≃ {x // x ∈ X₀}) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (hnotRNC : ¬ OnRNCOn X₀ v) :
    (Module.finrank F (ver2Span X₀ v) = 9 ∧
      Module.finrank F (veronese2Dep (fun k : Fin 9 => v (e k).1)) = 0) ∨
    (Module.finrank F (ver2Span X₀ v) = 8 ∧
      Module.finrank F (veronese2Dep (fun k : Fin 9 => v (e k).1)) = 1) := by
  have hb := nine_arc_ver2Span_finrank_bounds hX₀card e hv
  have hge7 := hb.2.1
  have hle9 := hb.2.2
  have hiff := (nine_arc_onRNCOn_iff_ver2Span_finrank_eq_seven hX₀card e hv).1
  have hne7 : Module.finrank F (ver2Span X₀ v) ≠ 7 := fun h7 => hnotRNC (hiff.mpr h7)
  have hrn := finrank_ver2Span_add_finrank_veronese2Dep e v
  omega

end FusionTheorem2

/-! ### Section 3: Fusion Theorem 3 — Three-Projection `S_2 → Ver_2` Inductive Lifting (`all_char`) -/

section FusionTheorem3

variable {F : Type*} [Field F] {X : Type*}

/-- **Classical Three-Projection Veronese-2 Gluing (`all_char`, All `r, N`)**:
    Specialization of `Stage35::twistedVeroneseDep_three_projection_gluing` at `σ = id`. -/
theorem veronese2Dep_three_projection_gluing {r N : ℕ}
    (p : Fin (N + 1) → Fin (r + 2) → F)
    (E : (Fin (r + 2) → F) ≃ₗ[F] (Fin (r + 2) → F))
    (idx : Fin 3 → Fin (N + 1)) (coord : Fin 3 ↪ Fin (r + 2))
    (hbasis : ∀ k : Fin 3, E (p (idx k)) = Pi.single (coord k) 1)
    (lam : Fin (N + 1) → F) :
    lam ∈ veronese2Dep p ↔
      ∀ k : Fin 3,
        (fun i : Fin N => lam ((idx k).succAbove i)) ∈
          veronese2Dep (fun i : Fin N =>
            dropCoordLin (coord k) (E (p ((idx k).succAbove i)))) := by
  rw [← twistedVeroneseDep_refl_eq_veronese2Dep]
  have h := twistedVeroneseDep_three_projection_gluing (RingEquiv.refl F) p E idx coord hbasis lam
  simpa only [twistedVeroneseDep_refl_eq_veronese2Dep] using h

/-- **Fusion Theorem 56.3 (`all_char`, `Stage4 × Stage35 × Stage12`)**:
    Three-projection `S_2 → Ver_2 → S_2` inductive lifting bridge for arbitrary dimension
    `r + 1` (`r ≥ 1`, i.e. `ℙ^2, ℙ^3, ℙ^4, …`):
    1. Any `StarTensorSystem 2 X₀ α x` projects with zero leakage from each of the 3 basis
       points `e (idx k)` to a `StarTensorSystem 2` solution in one lower dimension `r`.
    2. Whenever a weight vector `lam` on `X₀` projects into `veronese2Dep` under those 3
       coordinate-dropped projections, it glues automatically to `lam ∈ veronese2Dep p` in
       `ℙ^{r+1}`, and its Veronese-2 lift lies in `ker (arcStarConstraintMap 2)` in `ℙ^{r+1}`. -/
theorem starTensor2_three_projection_inductive_gluing [LinearOrder X]
    {r N : ℕ} (hr1 : 1 ≤ r) {X₀ : Finset X} (e : Fin (N + 1) ≃ {x // x ∈ X₀})
    (v : X → (Fin (r + 2) → F))
    (α : Finset X → (Fin (r + 2) → F) →ₗ[F] F)
    (x : Finset X → F) (hS2 : StarTensorSystem 2 X₀ α x)
    (E : (Fin (r + 2) → F) ≃ₗ[F] (Fin (r + 2) → F))
    (idx : Fin 3 → Fin (N + 1)) (coord : Fin 3 ↪ Fin (r + 2))
    (hbasis : ∀ k : Fin 3, E (v (e (idx k)).1) = Pi.single (coord k) 1)
    (j₁ j₂ : Rm1SubsetOn X₀ (r + 1) → X)
    (lam : Fin (N + 1) → F)
    (hproj : ∀ k : Fin 3,
      (fun i : Fin N => lam ((idx k).succAbove i)) ∈
        veronese2Dep (fun i : Fin N =>
          dropCoordLin (coord k) (E (v (e ((idx k).succAbove i)).1)))) :
    (∀ k : Fin 3,
      let r' : ℕ := (r + 1) - 1
      let hr_eq : r' + 1 = r + 1 := by omega
      let castEquiv : (Fin (r' + 1) → F) ≃ₗ[F] (Fin (r + 1) → F) :=
        LinearEquiv.funCongrLeft F F (finCongr hr_eq).symm
      let α' : Finset X → (Fin (r' + 1) → F) →ₗ[F] F :=
        fun C' => ((α (insert (e (idx k)).1 C')).comp (sectionAt (coord k))).comp
          castEquiv.toLinearMap
      StarTensorSystem 2 (X₀.erase (e (idx k)).1) α'
        (fun C' => x (insert (e (idx k)).1 C'))) ∧
    lam ∈ veronese2Dep (fun m : Fin (N + 1) => v (e m).1) ∧
    veronese2Lift e lam ∈
      LinearMap.ker (arcStarConstraintMap 2 (r + 1) X₀ v (arcDetForm v) j₁ j₂) := by
  have hglued : lam ∈ veronese2Dep (fun m : Fin (N + 1) => v (e m).1) :=
    (veronese2Dep_three_projection_gluing
      (fun m : Fin (N + 1) => v (e m).1) E idx coord hbasis lam).mpr hproj
  refine ⟨fun k => ?_, hglued, ?_⟩
  · exact star_tensor_zero_leakage_projection (r := r + 1) (d := 2) (by omega)
      α x hS2 (e (idx k)).2 (coord k)
  · exact veronese2Dep_lift_mem_ker_arcStar_d2 (r := r + 1) (by omega) e v j₁ j₂ hglued

end FusionTheorem3

/-! ### Section 4: Fusion Theorem 4 — Joint Classical (`σ = id`) + Frobenius-Twisted (`σ`) MDS Obstruction -/

section FusionTheorem4

/-- **Fusion Theorem 56.4A (`all_char`, `Stage47 × Stage45 × Stage46 × Stage11 × Stage16 × Stage17`)**:
    For ANY MDS generator matrix `G : Matrix (Fin (r + 1)) (Fin N) K` (`2r + 2 ≤ N`) and
    ANY field automorphism `σ : K ≃+* K`, its column arc `p j i = G i j` SIMULTANEOUSLY
    satisfies both ends of the classical/twisted duality:
    - **Classical (`σ = id`) end**: Veronese-2 support bound `≥ 2r + 2`, kernel dimension
      bound `≤ N - (2r + 1)`, and exact rank-nullity duality with `quadIdeal p`.
    - **Frobenius-twisted (`σ`) end**: `(r + 1)`-dimensional determinantal `(1, σ)`-hypersurface
      vanishing and dual-twist pencil cap `≤ r + 1`. -/
theorem mds_dual_end_classical_and_twisted_obstruction {K : Type*} [Field K] [DecidableEq K]
    (σ : K ≃+* K) {r N : ℕ} (hN : 2 * r + 2 ≤ N)
    (G : Matrix (Fin (r + 1)) (Fin N) K)
    (hG : ∀ f : Fin (r + 1) → Fin N, Function.Injective f → detCols G f ≠ 0) :
    let p : Fin N → Fin (r + 1) → K := fun j i => G i j
    (∀ lam ∈ veronese2Dep p, lam ≠ 0 →
      2 * r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card) ∧
    Module.finrank K (veronese2Dep p) ≤ N - (2 * r + 1) ∧
    Module.finrank K (veronese2Dep p) + Nat.choose (r + 2) 2 =
      N + Module.finrank K (quadIdeal p) ∧
    (N + (r + 1) ≤ Module.finrank K (twistedVeroneseDep σ p) + (r + 1) ^ 2 →
      ∃ M : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) K,
        (∀ k : Fin (r + 1), M k ∈ twistedHypersurfaceSpace σ p) ∧
        LinearIndependent K M ∧
        ∀ j : Fin N, detHypersurface M (p j) = 0) ∧
    (∀ {M₀ M₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) K},
      M₀ ∈ twistedHypersurfaceSpace σ p →
      M₁ ∈ twistedHypersurfaceSpace σ.symm p →
      M₀.det ≠ 0 →
      (∀ c : K, (M₁.map σ).transpose ≠ c • M₀) →
      (M₁.map σ).transpose ∈ twistedHypersurfaceSpace σ p ∧
      ∀ S₀ : Finset (Fin N),
        (∀ j ∈ S₀, ¬ LinearIndependent K ![M₀.transpose.mulVec (p j),
          (M₁.map σ).transpose.transpose.mulVec (p j)]) →
        S₀.card ≤ r + 1) := by
  intro p
  have hbridge := mds_code_high_dim_twisted_hypersurface_bridge σ (by omega) G hG
  have harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent K (fun j : S => p j.1) :=
    hbridge.1
  refine ⟨?_, ?_, veronese2_rank_nullity_duality p, hbridge.2.1, hbridge.2.2⟩
  · intro lam hlam hne
    exact veronese2Dep_support_card_ge_two_mul_add_two harc hlam hne
  · rw [← twistedVeroneseDep_refl_eq_veronese2Dep]
    exact finrank_twistedVeroneseDep_le_sub (RingEquiv.refl K) harc hN

/-- **Fusion Theorem 56.4B (`char_p`, Open-Frontier `[q + 2, p + 1 + d]_q` Joint Bundle)**:
    Strengthens `Stage47::mds_open_frontier_dual_obstruction_bundle` by coupling the mod-`p`
    Ball-weight slice rigidity and `(1, σ)`-twisted hypersurface obstructions with the
    classical (`σ = id`) Veronese-2 support, dimension, and `quadIdeal` rank-nullity laws
    on the exact same open-frontier `[q + 2, p + 1 + d]_q` MDS generator matrix `G`. -/
theorem mds_open_frontier_joint_classical_twisted_bundle
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) {d : ℕ} (hd : d ≤ p - 1) (hp2 : 2 ≤ p)
    (hkq : p + 1 + d ≤ Fintype.card K - 1)
    (h2k : 2 * (p + 1 + d) ≤ Fintype.card K + 2)
    (G : Matrix (Fin (p + 1 + d)) (Fin (Fintype.card K + 2)) K)
    (hG : ∀ f : Fin (p + 1 + d) → Fin (Fintype.card K + 2),
      Function.Injective f → detCols G f ≠ 0)
    (e : Fin (p + 1 + d) ≃ Fin (p + d + 1)) :
    let pt' : Fin (Fintype.card K + 2) → Fin (p + d + 1) → K := fun j i => G (e.symm i) j
    (∀ lam ∈ veronese2Dep (r := p + d) pt', lam ≠ 0 →
      2 * (p + d) + 2 ≤
        (Finset.univ.filter (fun j : Fin (Fintype.card K + 2) => lam j ≠ 0)).card) ∧
    Module.finrank K (veronese2Dep (r := p + d) pt') ≤
      (Fintype.card K + 2) - (2 * (p + d) + 1) ∧
    Module.finrank K (veronese2Dep (r := p + d) pt') + Nat.choose (p + d + 2) 2 =
      (Fintype.card K + 2) + Module.finrank K (quadIdeal (r := p + d) pt') ∧
    (∀ A C₀ : Finset (Fin (Fintype.card K + 2)),
      A.card = 2 * (p + 1 + d) - 3 → C₀ ⊆ A → C₀.card = p + d →
      (∀ j < p, ballSliceSum G A C₀ j = 0) ∧
      (∀ r ≤ d, ballSliceSum G A C₀ (p + r) =
        (-1 : K) ^ (d + r) * ((Nat.choose d r : ℕ) : K) * ballWeight G A C₀)) ∧
    ((Fintype.card K + 2) + (p + d + 1) ≤
        Module.finrank K (twistedVeroneseDep (r := p + d) σ pt') + (p + d + 1) ^ 2 →
      ∃ M : Fin (p + d + 1) → Matrix (Fin (p + d + 1)) (Fin (p + d + 1)) K,
        (∀ l : Fin (p + d + 1), M l ∈ twistedHypersurfaceSpace (r := p + d) σ pt') ∧
        LinearIndependent K M ∧
        ∀ j : Fin (Fintype.card K + 2), detHypersurface M (pt' j) = 0) := by
  intro pt'
  let G' : Matrix (Fin (p + d + 1)) (Fin (Fintype.card K + 2)) K := G.submatrix e.symm id
  have hG' : ∀ f : Fin (p + d + 1) → Fin (Fintype.card K + 2),
      Function.Injective f → detCols G' f ≠ 0 := by
    intro f hf
    have hdet : detCols G' f =
        (Matrix.reindex e e (G.submatrix id (f ∘ e))).det := by
      unfold detCols G'
      congr 1
      ext i j
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hdet, Matrix.det_reindex_self]
    exact hG (f ∘ e) (hf.comp e.injective)
  have hjoint := mds_dual_end_classical_and_twisted_obstruction (r := p + d)
    (N := Fintype.card K + 2) σ (by omega) G' hG'
  have hbundle := mds_open_frontier_dual_obstruction_bundle p σ hd hp2 hkq (by omega) G hG
  exact ⟨hjoint.1, hjoint.2.1, hjoint.2.2.1, hbundle.1, hjoint.2.2.2.1⟩

end FusionTheorem4

end FiniteFieldFermat.Stage56CrossTrackFusionTheorems
