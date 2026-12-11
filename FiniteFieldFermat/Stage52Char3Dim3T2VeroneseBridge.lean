import FiniteFieldFermat.Stage4StarTensorReduction
import FiniteFieldFermat.Stage4CremonaCastelnuovo
import FiniteFieldFermat.Stage4CastelnuovoGluing
import FiniteFieldFermat.Stage49Char3T1Closure

/-!
# Stage 52: Link 2 (`T2`) Veronese-2 & 3-Quadrics Rigidity Bridge at `r = 3` (`ℙ^3`)

This module formalizes the exact Veronese-2 / 3-quadrics rigidity architecture for Link 2 (`T2`)
at `r = 3, |X₀| = 9` in characteristic `3`, reducing the full Fan-boundary MDS closure at `r = 3`
to a single 8-arc Veronese-2 dependence lemma.

## Main Theorems

1. `char3_ker_D3_2_peeled_no_point_vanishing` (**Theorem 52.1**):
   In `CharP F 3`, on any `9`-arc `X₀ ⊂ ℙ^3`, if `x ∈ ker D_3^{(2)}(X₀)` is nonzero, then for
   EVERY `p ∈ X₀`, the peeled function `x_p(C) := x(C) * α_C(v_p)` lies in `ker D_3^{(1)}(X₀ \ {p})`
   and has **no point vanishing** on `X₀ \ {p}`.
2. `ver2_dep_of_all_8subsets_implies_rank_le_7` (**Theorem 52.2**):
   Over ANY field `F`, for any `9`-subset `X₀ ⊂ ℙ^3`, if every `8`-subset `Y ⊂ X₀` admits a nonzero
   Veronese-2 linear dependence `∑_{y ∈ Y} c(y) v_y ⊗ v_y = 0`, then the Veronese-2 span of `X₀`
   has `finrank ≤ 7` (equivalently, `≥ 3` linearly independent quadrics vanish on `X₀`).
3. `ver2_rank_le_7_on_9arc_implies_onRNCOn_P3` (**Theorem 52.3**):
   Characteristic-free (over ANY field `F`): on any `9`-arc `X₀ ⊂ ℙ^3(F)`, if the Veronese-2 span
   has `finrank ≤ 7` (`≥ 3` linearly independent quadrics vanish on `X₀`), then `OnRNCOn X₀ v`
   (all `9` points lie on a twisted cubic).
4. `char3_dim3_9arc_rigidity_from_8arc_ver2_dep` & `char3_dim3_T2_from_8arc_ver2_dep`
   (**Theorem 52.4**):
   Unconditional bridge combining `Stage49`, Theorems 52.1–52.3, and `Stage4CastelnuovoGluing`,
   reducing all of Link 2 (`T2`) at `r = 3` (and the full `|X₀| ≤ q + 1` arc bound) to the single
   `8`-arc statement: `ker D_3^{(1)}(Y)` with no point vanishing `⟹` `HasVer2Dep Y v`.
5. `ver2_dep_implies_S2_solution_P3` (**Theorem 52.5**):
   Over ANY field `F`, on any `Y ⊂ ℙ^3`, any Veronese-2 linear dependence
   `∑_{y ∈ Y} c(y) v_y ⊗ v_y = 0` explicitly constructs a solution `x(C) = ∏_{y ∈ C} c(y)` of
   `StarTensorSystem 2 Y α x` for cofactor hyperplane functionals `α`.
-/

namespace FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge

open Finset Matrix Polynomial
open FiniteFieldFermat.InclusionBallot
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.Stage4FanBoundary
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage49Char3T1Closure

/-! ### Section 0: Veronese-2 Definitions in `ℙ^3` -/

section Ver2Defs

variable {F : Type*} [Field F] {X : Type*}

/-- Upper-triangular index pairs `(i, j)` with `i ≤ j` in `Fin 4` (10 coordinates). -/
abbrev SymPair4 := { p : Fin 4 × Fin 4 // p.1 ≤ p.2 }

/-- The Veronese-2 embedding `v ↦ (v_i v_j)_{0 ≤ i ≤ j ≤ 3} ∈ F^{10}`. -/
def ver2Vec (u : Fin 4 → F) : SymPair4 → F := fun p => u p.1.1 * u p.1.2

/-- The linear span of the Veronese-2 images of `v` on `S`. -/
def ver2Span (S : Finset X) (v : X → (Fin 4 → F)) : Submodule F (SymPair4 → F) :=
  Submodule.span F ((S : Set X).image (fun x => ver2Vec (v x)))

/-- A nonzero Veronese-2 linear dependence on `Y`: there exists `c : X → F`, not identically
    zero on `Y`, such that `∑ y ∈ Y, c y * (v y i * v y j) = 0` for all `i, j : Fin 4`. -/
def HasVer2Dep (Y : Finset X) (v : X → (Fin 4 → F)) : Prop :=
  ∃ c : X → F, (∃ y ∈ Y, c y ≠ 0) ∧ ∀ i j : Fin 4, ∑ y ∈ Y, c y * (v y i * v y j) = 0

lemma symPair4_card : Fintype.card SymPair4 = 10 := by decide

lemma hasVer2Dep_iff_linearDep (Y : Finset X) (v : X → (Fin 4 → F)) :
    HasVer2Dep Y v ↔
      ∃ c : X → F, (∃ y ∈ Y, c y ≠ 0) ∧ ∑ y ∈ Y, c y • ver2Vec (v y) = 0 := by
  constructor
  · rintro ⟨c, hne, hsum⟩
    refine ⟨c, hne, ?_⟩
    ext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ver2Vec]
    exact hsum p.1.1 p.1.2
  · rintro ⟨c, hne, hsum⟩
    refine ⟨c, hne, fun i j => ?_⟩
    rcases le_total i j with hij | hji
    · have h := congr_fun hsum ⟨(i, j), hij⟩
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ver2Vec] using h
    · have h := congr_fun hsum ⟨(j, i), hji⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ver2Vec] at h
      simpa [mul_comm (v _ i) (v _ j)] using h

end Ver2Defs

/-! ### Section 1: Theorem 52.1 — Peeled `ker D_3^{(1)}` Has No Point Vanishing -/

section Theorem52_1

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 52.1 (Peeled `ker D_3^{(1)}` No-Point-Vanishing in Characteristic `3`)**:
    Over any field `F` of characteristic `3`, on any `9`-arc `X₀ ⊂ ℙ^3`, if
    `x ∈ ker D_3^{(2)}(X₀)` is nonzero on some `3`-subset `C₀ ⊆ X₀`, then for EVERY `p ∈ X₀`,
    the peeled function `x_p(C) := x(C) * α C (v p)` on `Y := X₀.erase p` satisfies:
    1. `x_p ∈ ker D_3^{(1)}(Y)`, and
    2. `x_p` has no point vanishing on `Y` (for every `q ∈ Y`, there is a `3`-subset `C ⊆ Y`
       containing `q` with `x_p C ≠ 0`). -/
theorem char3_ker_D3_2_peeled_no_point_vanishing [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    {p : X} (hp : p ∈ X₀) :
    (∀ u ∈ X₀.erase p, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
      matchingSupport P ⊆ (X₀.erase p).erase u →
      matchingDiff P (fun C => (x C * α C (v p)) * α C (v u)) = 0) ∧
    (∀ q ∈ X₀.erase p, ∃ C, C ⊆ X₀.erase p ∧ C.card = 3 ∧ q ∈ C ∧ x C * α C (v p) ≠ 0) := by
  have hS2 : StarTensorSystem 2 X₀ α x :=
    char3_ker_D3_2_implies_S2 hv hX₀card α hα_van hα_ne x hker
  refine ⟨?_, ?_⟩
  · intro u hu P hP hPsub
    have hup : u ≠ p := (mem_erase.mp hu).1
    have huX₀ : u ∈ X₀ := (mem_erase.mp hu).2
    let U : Finset X := {p, u}
    have hUsub : U ⊆ X₀ := by
      intro z hz
      simp only [U, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hUcard : U.card = 2 := by
      simp [U, hup.symm]
    have hsupp : matchingSupport P ⊆ X₀ \ U := by
      intro z hz
      have hz' := hPsub hz
      rw [mem_erase, mem_erase] at hz'
      rw [mem_sdiff]
      refine ⟨hz'.2.2, ?_⟩
      simp [U, hz'.1, hz'.2.1]
    have h0 := hker U hUsub hUcard P hP hsupp
    have hfun : (fun C => x C * ∏ w ∈ U, α C (v w)) =
        (fun C => (x C * α C (v p)) * α C (v u)) := by
      funext C
      simp [U, Finset.prod_pair hup.symm, mul_assoc]
    rwa [hfun] at h0
  · intro q hq
    by_contra hvan_q
    push Not at hvan_q
    have hqp : q ≠ p := (mem_erase.mp hq).1
    have hqX₀ : q ∈ X₀ := (mem_erase.mp hq).2
    -- First, x C = 0 for every 3-subset C ⊆ X₀.erase p containing q.
    have hx_no_p : ∀ C, C ⊆ X₀.erase p → C.card = 3 → q ∈ C → x C = 0 := by
      intro C hCsub hCcard hqC
      have hpC : p ∉ C := fun hpC => (mem_erase.mp (hCsub hpC)).1 rfl
      have hαp : α C (v p) ≠ 0 :=
        hα_ne C (hCsub.trans (erase_subset p X₀)) hCcard p (mem_sdiff.mpr ⟨hp, hpC⟩)
      exact (mul_eq_zero.mp (hvan_q C hCsub hCcard hqC)).resolve_right hαp
    -- Next, extend to ALL 3-subsets C ⊆ X₀ containing q via S_2(X₀).
    have hx_all_q : ∀ C, C ⊆ X₀ → C.card = 3 → q ∈ C → x C = 0 := by
      intro C hCsub hCcard hqC
      by_cases hpC : p ∈ C
      · -- C = {p, q, a} for a unique a ∈ C \ {p, q}.
        let A : Finset X := C.erase p
        have hAsub : A ⊆ X₀ := (erase_subset p C).trans hCsub
        have hAcard : A.card = 2 := by rw [card_erase_of_mem hpC, hCcard]
        have hqA : q ∈ A := mem_erase.mpr ⟨hqp, hqC⟩
        have hp_not_A : p ∉ A := notMem_erase p C
        have hC_eq : insert p A = C := insert_erase hpC
        -- Pick b ∈ X₀ \ C (exists since |X₀| = 9 > 3 = |C|).
        have hdiff_nonempty : (X₀ \ C).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset hCsub, hX₀card, hCcard]
          omega
        rcases hdiff_nonempty with ⟨b, hb⟩
        have hS2_eq := hS2 A hAsub hAcard (fun _ => v b)
        have hsum_single :
            ∑ w ∈ X₀ \ A, x (insert w A) * ∏ _m : Fin 2, α (insert w A) (v b) =
              x (insert p A) * ∏ _m : Fin 2, α (insert p A) (v b) := by
          refine Finset.sum_eq_single p ?_ ?_
          · intro w hw hwp
            have hwX₀ : w ∈ X₀ := (mem_sdiff.mp hw).1
            have hwA : w ∉ A := (mem_sdiff.mp hw).2
            have hins_sub : insert w A ⊆ X₀.erase p := by
              intro z hz
              rcases mem_insert.mp hz with rfl | hzA
              · exact mem_erase.mpr ⟨hwp, hwX₀⟩
              · exact mem_erase.mpr ⟨fun hzp => hp_not_A (hzp ▸ hzA), hAsub hzA⟩
            have hins_card : (insert w A).card = 3 := by
              rw [card_insert_of_notMem hwA, hAcard]
            have hxw : x (insert w A) = 0 :=
              hx_no_p (insert w A) hins_sub hins_card (mem_insert_of_mem hqA)
            simp [hxw]
          · intro hp_not
            exact absurd (mem_sdiff.mpr ⟨hp, hp_not_A⟩) hp_not
        rw [hsum_single, hC_eq] at hS2_eq
        simp only [Fin.prod_univ_two] at hS2_eq
        have hαb : α C (v b) ≠ 0 := hα_ne C hCsub hCcard b hb
        have hαb2 : α C (v b) * α C (v b) ≠ 0 := mul_ne_zero hαb hαb
        exact (mul_eq_zero.mp hS2_eq).resolve_right hαb2
      · refine hx_no_p C ?_ hCcard hqC
        intro z hz
        exact mem_erase.mpr ⟨fun hzp => hpC (hzp ▸ hz), hCsub hz⟩
    -- Now Stage 4 boundary no-point-vanishing forces x ≡ 0, contradicting x C₀ ≠ 0.
    have hx_zero : ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0 :=
      char3_boundary_no_point_vanishing (r := 3) le_rfl hv (by omega) α hα_van hα_ne x hker
        hqX₀ hx_all_q
    exact hC₀nz (hx_zero C₀ hC₀sub hC₀card)

end Theorem52_1

/-! ### Section 2: Theorem 52.2 — All 8-Subsets Veronese-2 Dependent `⟹` `finrank ≤ 7` -/

section Theorem52_2

variable {F : Type*} [Field F] {X : Type*} [DecidableEq X]

/-- **Theorem 52.2 (All `8`-Subsets Veronese-2 Dependent Implies `finrank ≤ 7`)**:
    Over ANY field `F`, for any `9`-subset `X₀ ⊂ ℙ^3`, if every `8`-subset `X₀.erase p`
    (`p ∈ X₀`) has a nonzero Veronese-2 linear dependence, then `finrank F (ver2Span X₀ v) ≤ 7`. -/
theorem ver2_dep_of_all_8subsets_implies_rank_le_7
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hX₀card : X₀.card = 9)
    (hdep : ∀ p ∈ X₀, HasVer2Dep (X₀.erase p) v) :
    Module.finrank F (ver2Span X₀ v) ≤ 7 := by
  by_contra hgt
  push Not at hgt
  -- Extract a linearly independent subset T of the generating set {ver2Vec (v x) | x ∈ X₀}
  -- that spans ver2Span X₀ v.
  obtain ⟨T, hTsub, hTspan, hTli⟩ :=
    exists_linearIndependent F ((X₀ : Set X).image (fun x => ver2Vec (v x)))
  have hTfin : T.Finite :=
    (X₀.finite_toSet.image (fun x => ver2Vec (v x))).subset hTsub
  let Tf : Finset (SymPair4 → F) := hTfin.toFinset
  have hTf_coe : (Tf : Set (SymPair4 → F)) = T := hTfin.coe_toFinset
  have hTf_li : LinearIndependent F (fun t : Tf => (t : SymPair4 → F)) := by
    let eT : Tf ≃ T := Equiv.subtypeEquivRight (fun z => by rw [← hTf_coe]; rfl)
    exact hTli.comp eT eT.injective
  have hTf_span : Submodule.span F (Set.range (fun t : Tf => (t : SymPair4 → F))) = ver2Span X₀ v := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hTf_coe]
    exact hTspan
  have hTf_card : Tf.card = Module.finrank F (ver2Span X₀ v) := by
    have hfr := finrank_span_eq_card hTf_li
    rw [hTf_span, Fintype.card_coe] at hfr
    exact hfr.symm
  -- Pick a preimage in X₀ for each element of Tf.
  have hpre : ∀ t ∈ Tf, ∃ x ∈ X₀, ver2Vec (v x) = t := by
    intro t ht
    have htT : t ∈ T := by rwa [← hTf_coe]
    rcases hTsub htT with ⟨x, hx, hxt⟩
    exact ⟨x, hx, hxt⟩
  classical
  let pick : (SymPair4 → F) → X := fun t =>
    if ht : t ∈ Tf then (hpre t ht).choose else (Finset.card_pos.mp (by omega : 0 < X₀.card)).choose
  let B : Finset X := Tf.image pick
  have hBsub : B ⊆ X₀ := by
    intro x hx
    rcases mem_image.mp hx with ⟨t, ht, rfl⟩
    simp only [pick, ht, ↓reduceDIte]
    exact (hpre t ht).choose_spec.1
  have hpick_spec : ∀ t ∈ Tf, ver2Vec (v (pick t)) = t := by
    intro t ht
    simp only [pick, ht, ↓reduceDIte]
    exact (hpre t ht).choose_spec.2
  have hpick_inj : Set.InjOn pick (Tf : Set (SymPair4 → F)) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have h1 := hpick_spec t₁ ht₁
    have h2 := hpick_spec t₂ ht₂
    rw [hEq] at h1
    exact h1.symm.trans h2
  have hBcard : 8 ≤ B.card := by
    rw [card_image_of_injOn hpick_inj, hTf_card]
    omega
  -- ver2Vec ∘ v is linearly independent on B.
  have hBli : LinearIndependent F (fun b : B => ver2Vec (v b.1)) := by
    let hequiv : B ≃ Tf :=
      Equiv.ofBijective (fun b : B => ⟨ver2Vec (v b.1), by
        rcases mem_image.mp b.2 with ⟨t, ht, htb⟩
        rw [← htb, hpick_spec t ht]
        exact ht⟩) ⟨by
        intro b₁ b₂ hEq
        apply Subtype.ext
        rcases mem_image.mp b₁.2 with ⟨t₁, ht₁, h1⟩
        rcases mem_image.mp b₂.2 with ⟨t₂, ht₂, h2⟩
        have htEq : t₁ = t₂ := by
          have := congr_arg Subtype.val hEq
          dsimp only at this
          rw [← h1, ← h2, hpick_spec t₁ ht₁, hpick_spec t₂ ht₂] at this
          exact this
        rw [← h1, ← h2, htEq], by
        rintro ⟨t, ht⟩
        refine ⟨⟨pick t, mem_image.mpr ⟨t, ht, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        exact hpick_spec t ht⟩
    have hcomp : (fun b : B => ver2Vec (v b.1)) = (fun t : Tf => (t : SymPair4 → F)) ∘ hequiv := rfl
    rw [hcomp]
    exact hTf_li.comp hequiv hequiv.injective
  -- Since B ⊆ X₀, |B| ≥ 8, and |X₀| = 9, there exists p ∈ X₀ with X₀.erase p ⊆ B.
  have hex_p : ∃ p ∈ X₀, X₀.erase p ⊆ B := by
    by_cases hBX₀ : B = X₀
    · rcases Finset.card_pos.mp (by omega : 0 < X₀.card) with ⟨p, hp⟩
      exact ⟨p, hp, hBX₀ ▸ erase_subset p X₀⟩
    · have hne : (X₀ \ B).Nonempty := by
        rw [sdiff_nonempty]
        intro hsub
        exact hBX₀ (Subset.antisymm hBsub hsub)
      rcases hne with ⟨p, hp⟩
      have hpX₀ : p ∈ X₀ := (mem_sdiff.mp hp).1
      have hpB : p ∉ B := (mem_sdiff.mp hp).2
      have hB_sub_erase : B ⊆ X₀.erase p := fun z hz =>
        mem_erase.mpr ⟨fun hzp => hpB (hzp ▸ hz), hBsub hz⟩
      have hEq : B = X₀.erase p :=
        eq_of_subset_of_card_le hB_sub_erase (by rw [card_erase_of_mem hpX₀, hX₀card]; omega)
      exact ⟨p, hpX₀, hEq.symm.subset⟩
  rcases hex_p with ⟨p, hpX₀, herase_sub⟩
  -- Contradict HasVer2Dep (X₀.erase p) v.
  rcases (hasVer2Dep_iff_linearDep (X₀.erase p) v).mp (hdep p hpX₀) with ⟨c, ⟨y₀, hy₀, hcy₀⟩, hsum⟩
  let cB : B → F := fun b => if b.1 ∈ X₀.erase p then c b.1 else 0
  have hsumB : ∑ b : B, cB b • ver2Vec (v b.1) = 0 := by
    have h1 : ∑ b : B, cB b • ver2Vec (v b.1) =
        ∑ x ∈ B, (if x ∈ X₀.erase p then c x else 0) • ver2Vec (v x) :=
      Finset.sum_coe_sort B (fun x => (if x ∈ X₀.erase p then c x else 0) • ver2Vec (v x))
    rw [h1]
    have h2 : ∑ x ∈ B, (if x ∈ X₀.erase p then c x else 0) • ver2Vec (v x) =
        ∑ x ∈ X₀.erase p, c x • ver2Vec (v x) := by
      rw [← Finset.sum_subset herase_sub]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp [hx]
      · intro x _ hx
        simp [hx]
    rw [h2]
    exact hsum
  have hcB0 : ∀ b : B, cB b = 0 := fun b =>
    Fintype.linearIndependent_iff.mp hBli cB hsumB b
  have hy0_eq := hcB0 ⟨y₀, herase_sub hy₀⟩
  simp only [cB, hy₀, ↓reduceIte] at hy0_eq
  exact hcy₀ hy0_eq

end Theorem52_2

/-! ### Section 3: Theorem 52.3 — Characteristic-Free 3-Quadrics Rigidity on a `9`-Arc in `ℙ^3` -/

section Theorem52_3

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

private lemma isArcOn_mulVec_of_isUnit {r : ℕ} {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hA : IsUnit A.det) :
    IsArcOn S (fun x => A.mulVec (v x)) := by
  intro T hTcard hTsub
  have hmul : arcCols (fun x => A.mulVec (v x)) T hTcard = A * arcCols v T hTcard := by
    ext i j
    simp [arcCols, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hmul, Matrix.det_mul]
  exact hA.mul (hv T hTcard hTsub)

/-- Linear map on `SymPair4 → F` induced by `u ↦ A.mulVec u`. -/
private def ver2MulVecMap (A : Matrix (Fin 4) (Fin 4) F) :
    (SymPair4 → F) →ₗ[F] (SymPair4 → F) where
  toFun z p :=
    ∑ a : Fin 4, ∑ b : Fin 4,
      A p.1.1 a * A p.1.2 b *
        (if h : a ≤ b then z ⟨(a, b), h⟩ else z ⟨(b, a), le_of_not_ge h⟩)
  map_add' z₁ z₂ := by
    ext p
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  map_smul' c z := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring

private lemma ver2MulVecMap_ver2Vec (A : Matrix (Fin 4) (Fin 4) F) (u : Fin 4 → F) :
    ver2MulVecMap A (ver2Vec u) = ver2Vec (A.mulVec u) := by
  ext p
  simp only [ver2MulVecMap, LinearMap.coe_mk, AddHom.coe_mk, ver2Vec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

omit [LinearOrder X] in
private lemma ver2Span_mulVec_finrank_le (S : Finset X) (v : X → (Fin 4 → F))
    (A : Matrix (Fin 4) (Fin 4) F) :
    Module.finrank F (ver2Span S (fun x => A.mulVec (v x))) ≤ Module.finrank F (ver2Span S v) := by
  have hmap : ver2Span S (fun x => A.mulVec (v x)) = (ver2Span S v).map (ver2MulVecMap A) := by
    simp only [ver2Span, Submodule.map_span, Set.image_image]
    congr 1
    ext z
    simp [ver2MulVecMap_ver2Vec]
  rw [hmap]
  exact Submodule.finrank_map_le (ver2MulVecMap A) (ver2Span S v)

/-- Evaluation of an off-diagonal quadric `q : Fin 6 → F` at `z : Fin 4 → F`:
    `q 0 * z₀ z₁ + q 1 * z₀ z₂ + q 2 * z₀ z₃ + q 3 * z₁ z₂ + q 4 * z₁ z₃ + q 5 * z₂ z₃`. -/
private def evalOffQuad (q : Fin 6 → F) (z : Fin 4 → F) : F :=
  q 0 * (z 0 * z 1) + q 1 * (z 0 * z 2) + q 2 * (z 0 * z 3) +
  q 3 * (z 1 * z 2) + q 4 * (z 1 * z 3) + q 5 * (z 2 * z 3)

/-- A nonzero hyperplane `∑ i, α i * z i = 0` cannot vanish on `4` distinct points of a `ℙ^3`-arc. -/
private lemma no_hyperplane_on_4_arc_points
    {S : Finset X} {w : X → (Fin 4 → F)} (hw : IsArcOn S w)
    {T : Finset X} (hTsub : T ⊆ S) (hTcard : 4 ≤ T.card)
    (α : Fin 4 → F) (hα : ∃ i, α i ≠ 0)
    (hvan : ∀ x ∈ T, ∑ i : Fin 4, α i * w x i = 0) : False := by
  obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hTcard
  have hUsub : U ⊆ S := hUT.trans hTsub
  let M : Matrix (Fin 4) (Fin 4) F := (arcCols w U hUcard).transpose
  have hMunit : IsUnit M.det := by
    rw [Matrix.det_transpose]
    exact hw U hUcard hUsub
  have hMα : M.mulVec α = 0 := by
    ext j
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, arcCols, Matrix.of_apply,
      Pi.zero_apply]
    have hmem : (U.orderEmbOfFin hUcard j) ∈ T := hUT (U.orderEmbOfFin_mem hUcard j)
    have h0 := hvan _ hmem
    simpa [mul_comm] using h0
  have hα0 : α = 0 := by
    have h1 := congrArg M⁻¹.mulVec hMα
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMunit] using h1
  rcases hα with ⟨i, hi⟩
  exact hi (congrFun hα0 i)

/-- Key elimination lemma (characteristic-free):
    If `R ⊆ X₀` has `|R| = 5`, `e₀, e₃ ∈ X₀ \ R` are standard basis points (up to nonzero scalars),
    all points of `R` have nonzero coordinates, and `y_k(x) := w x 0 / w x k` (`k = 1, 2, 3`)
    satisfy the three quadratic relations
    `y₂ y₃ = a₁ y₁ + b₁ y₂ + c₁ y₃`,
    `y₁ y₃ = a₂ y₁ + b₂ y₂ + c₂ y₃`,
    `y₁ y₂ = a₃ y₁ + b₃ y₂ + c₃ y₃`
    on all `x ∈ R`, then `False`. -/
private lemma no_three_quadrics_full_rank_at_vertex
    {X₀ R : Finset X} {w : X → (Fin 4 → F)} (hw : IsArcOn X₀ w)
    (hRsub : R ⊆ X₀) (hRcard : R.card = 5)
    {e₀ e₃ : X} (he₀_mem : e₀ ∈ X₀) (he₃_mem : e₃ ∈ X₀) (he03 : e₀ ≠ e₃)
    (he₀_notR : e₀ ∉ R) (he₃_notR : e₃ ∉ R)
    (he₀_std : ∃ c : F, c ≠ 0 ∧ w e₀ = c • stdBasisVec 3 0)
    (he₃_std : ∃ c : F, c ≠ 0 ∧ w e₃ = c • stdBasisVec 3 3)
    (hRnz : ∀ x ∈ R, ∀ i : Fin 4, w x i ≠ 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : F)
    (heq1 : ∀ x ∈ R, (w x 0 / w x 2) * (w x 0 / w x 3) =
      a₁ * (w x 0 / w x 1) + b₁ * (w x 0 / w x 2) + c₁ * (w x 0 / w x 3))
    (heq2 : ∀ x ∈ R, (w x 0 / w x 1) * (w x 0 / w x 3) =
      a₂ * (w x 0 / w x 1) + b₂ * (w x 0 / w x 2) + c₂ * (w x 0 / w x 3))
    (heq3 : ∀ x ∈ R, (w x 0 / w x 1) * (w x 0 / w x 2) =
      a₃ * (w x 0 / w x 1) + b₃ * (w x 0 / w x 2) + c₃ * (w x 0 / w x 3)) :
    False := by
  -- Helper: if y₃ = m₁ y₁ + m₂ y₂ on ≥ 4 points of R, eq3 gives a hyperplane on ≥ 4 points.
  have hlin_y3_absurd : ∀ (T : Finset X), T ⊆ R → 4 ≤ T.card →
      ∀ m₁ m₂ : F, (∀ x ∈ T, w x 0 / w x 3 = m₁ * (w x 0 / w x 1) + m₂ * (w x 0 / w x 2)) →
      False := by
    intro T hTR hTcard m₁ m₂ hm
    refine no_hyperplane_on_4_arc_points hw (hTR.trans hRsub) hTcard
      ![1, -(b₃ + c₃ * m₂), -(a₃ + c₃ * m₁), 0] ⟨0, by simp⟩ fun x hx => ?_
    have hxR : x ∈ R := hTR hx
    have h0 : w x 0 ≠ 0 := hRnz x hxR 0
    have h1 : w x 1 ≠ 0 := hRnz x hxR 1
    have h2 : w x 2 ≠ 0 := hRnz x hxR 2
    have h3eq := heq3 x hxR
    rw [hm x hx] at h3eq
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmul : w x 0 * (w x 0 - (b₃ + c₃ * m₂) * w x 1 - (a₃ + c₃ * m₁) * w x 2) = 0 := by
      have hclear := congrArg (· * (w x 1 * w x 2)) h3eq
      have hL : (w x 0 / w x 1) * (w x 0 / w x 2) * (w x 1 * w x 2) = w x 0 * w x 0 := by
        field_simp [h1, h2]
      have hR : (a₃ * (w x 0 / w x 1) + b₃ * (w x 0 / w x 2) +
          c₃ * (m₁ * (w x 0 / w x 1) + m₂ * (w x 0 / w x 2))) * (w x 1 * w x 2) =
          w x 0 * ((b₃ + c₃ * m₂) * w x 1 + (a₃ + c₃ * m₁) * w x 2) := by
        field_simp [h1, h2]; ring
      rw [hL, hR] at hclear
      linear_combination hclear
    have hvan' := (mul_eq_zero.mp hmul).resolve_left h0
    linear_combination hvan'
  -- Subcase 1: c₃ = 0 gives a hyperplane immediately on all 5 points of R.
  by_cases hc3 : c₃ = 0
  · refine no_hyperplane_on_4_arc_points hw hRsub (by omega)
      ![1, -b₃, -a₃, 0] ⟨0, by simp⟩ fun x hx => ?_
    have h0 : w x 0 ≠ 0 := hRnz x hx 0
    have h1 : w x 1 ≠ 0 := hRnz x hx 1
    have h2 : w x 2 ≠ 0 := hRnz x hx 2
    have h3eq := heq3 x hx
    rw [hc3, zero_mul, add_zero] at h3eq
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hclear := congrArg (· * (w x 1 * w x 2)) h3eq
    have hL : (w x 0 / w x 1) * (w x 0 / w x 2) * (w x 1 * w x 2) = w x 0 * w x 0 := by
      field_simp [h1, h2]
    have hR : (a₃ * (w x 0 / w x 1) + b₃ * (w x 0 / w x 2)) * (w x 1 * w x 2) =
        w x 0 * (b₃ * w x 1 + a₃ * w x 2) := by
      field_simp [h1, h2]; ring
    rw [hL, hR] at hclear
    have hmul : w x 0 * (w x 0 - b₃ * w x 1 - a₃ * w x 2) = 0 := by linear_combination hclear
    have hvan' := (mul_eq_zero.mp hmul).resolve_left h0
    linear_combination hvan'
  -- Define ratio t(x) = y₂(x) / y₁(x) = w x 1 / w x 2 and show it is injective on R.
  let t : X → F := fun x => w x 1 / w x 2
  have ht_inj : Set.InjOn t (R : Set X) := by
    intro x hx x' hx' htx
    by_contra hne
    have h2x : w x 2 ≠ 0 := hRnz x hx 2
    have h2x' : w x' 2 ≠ 0 := hRnz x' hx' 2
    have hcross : w x 2 * w x' 1 - w x 1 * w x' 2 = 0 := by
      dsimp only [t] at htx
      field_simp [h2x, h2x'] at htx
      linear_combination -htx
    let T4 : Finset X := {x, x', e₀, e₃}
    have hT4sub : T4 ⊆ X₀ := by
      intro z hz
      simp only [T4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hRsub hx
      · exact hRsub hx'
      · exact he₀_mem
      · exact he₃_mem
    have hT4card : T4.card = 4 := by
      have hx0 : x ≠ e₀ := fun h => he₀_notR (h ▸ hx)
      have hx3 : x ≠ e₃ := fun h => he₃_notR (h ▸ hx)
      have hx'0 : x' ≠ e₀ := fun h => he₀_notR (h ▸ hx')
      have hx'3 : x' ≠ e₃ := fun h => he₃_notR (h ▸ hx')
      simp [T4, hne, hx0, hx3, hx'0, hx'3, he03]
    refine no_hyperplane_on_4_arc_points hw hT4sub (by omega)
      ![0, w x 2, -w x 1, 0] ⟨1, by simp [h2x]⟩ fun z hz => ?_
    simp only [T4, mem_insert, mem_singleton] at hz
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases hz with rfl | rfl | rfl | rfl
    · ring
    · linear_combination hcross
    · rcases he₀_std with ⟨c, _, hEq⟩
      rw [hEq]; simp [stdBasisVec]
    · rcases he₃_std with ⟨c, _, hEq⟩
      rw [hEq]; simp [stdBasisVec]
  -- Define polynomials L, P, H in F[X] (using Polynomial.X to avoid shadowing type X).
  let L : Polynomial F := C c₁ - C c₂ * Polynomial.X
  let P : Polynomial F := C a₁ + C (b₁ - a₂) * Polynomial.X - C b₂ * Polynomial.X ^ 2
  let H : Polynomial F :=
    (C a₁ + C b₁ * Polynomial.X) * L ^ 2 - (C (c₁ - a₃) - C b₃ * Polynomial.X) * L * P - C c₃ * P ^ 2
  -- Show u(x) * L(t x) = -P(t x) and H(t x) = 0 for every x ∈ R.
  have hLP_eq : ∀ x ∈ R, (w x 1 / w x 3) * L.eval (t x) = -P.eval (t x) := by
    intro x hx
    have h0 : w x 0 ≠ 0 := hRnz x hx 0
    have h1 : w x 1 ≠ 0 := hRnz x hx 1
    have h2 : w x 2 ≠ 0 := hRnz x hx 2
    have h3 : w x 3 ≠ 0 := hRnz x hx 3
    have h1eq := heq1 x hx
    have h2eq := heq2 x hx
    simp only [L, P, t, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    -- y₁ * eq1 - y₂ * eq2 = 0, then divide by y₁^2.
    have hcomb : (w x 0 / w x 1) * ((w x 0 / w x 2) * (w x 0 / w x 3) -
        (a₁ * (w x 0 / w x 1) + b₁ * (w x 0 / w x 2) + c₁ * (w x 0 / w x 3))) -
      (w x 0 / w x 2) * ((w x 0 / w x 1) * (w x 0 / w x 3) -
        (a₂ * (w x 0 / w x 1) + b₂ * (w x 0 / w x 2) + c₂ * (w x 0 / w x 3))) = 0 := by
      rw [h1eq, h2eq]; ring
    field_simp [h0, h1, h2, h3] at hcomb ⊢
    have hfac : w x 0 ^ 2 * (w x 1 * (c₁ * w x 2 - c₂ * w x 1) * w x 2 +
        w x 3 * (a₁ * w x 2 ^ 2 + (b₁ - a₂) * w x 1 * w x 2 - b₂ * w x 1 ^ 2)) = 0 := by
      linear_combination -hcomb
    have hzero := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 h0)
    linear_combination hzero
  have hH_van : ∀ x ∈ R, H.eval (t x) = 0 := by
    intro x hx
    have h0 : w x 0 ≠ 0 := hRnz x hx 0
    have h1 : w x 1 ≠ 0 := hRnz x hx 1
    have h2 : w x 2 ≠ 0 := hRnz x hx 2
    have h3 : w x 3 ≠ 0 := hRnz x hx 3
    have h1eq := heq1 x hx
    have h3eq := heq3 x hx
    -- y₁ * eq1 - y₃ * eq3 = 0, divide by y₁^2.
    have hquad_u :
        (a₁ + b₁ * t x) + ((c₁ - a₃) - b₃ * t x) * (w x 1 / w x 3) -
          c₃ * (w x 1 / w x 3) ^ 2 = 0 := by
      have hcomb : (w x 0 / w x 1) * ((w x 0 / w x 2) * (w x 0 / w x 3) -
          (a₁ * (w x 0 / w x 1) + b₁ * (w x 0 / w x 2) + c₁ * (w x 0 / w x 3))) -
        (w x 0 / w x 3) * ((w x 0 / w x 1) * (w x 0 / w x 2) -
          (a₃ * (w x 0 / w x 1) + b₃ * (w x 0 / w x 2) + c₃ * (w x 0 / w x 3))) = 0 := by
        rw [h1eq, h3eq]; ring
      dsimp only [t]
      field_simp [h0, h1, h2, h3] at hcomb ⊢
      have hfac : w x 0 ^ 2 * ((a₁ * w x 2 + b₁ * w x 1) * w x 3 ^ 2 +
          ((c₁ - a₃) * w x 2 - b₃ * w x 1) * w x 1 * w x 3 - c₃ * w x 1 ^ 2 * w x 2) = 0 := by
        linear_combination -hcomb
      have hzero := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 h0)
      linear_combination hzero
    have hLP := hLP_eq x hx
    simp only [H, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination (L.eval (t x)) ^ 2 * hquad_u -
      ((c₁ - a₃ - b₃ * t x) * L.eval (t x) - c₃ * (w x 1 / w x 3 * L.eval (t x) - P.eval (t x))) * hLP
  -- Degree bound: H.natDegree ≤ 4, yet H has 5 distinct roots {t x | x ∈ R}, so H = 0.
  have hH_zero : H = 0 := by
    have hdegL : L.natDegree ≤ 1 := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans natDegree_mul_le (by simp)
    have hdegP : P.natDegree ≤ 2 := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans natDegree_mul_le (by simp)
      · exact le_trans natDegree_mul_le (by simp)
    have hdegH : H.natDegree ≤ 4 := by
      refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans natDegree_mul_le ?_
          have h1 : (C a₁ + C b₁ * Polynomial.X).natDegree ≤ 1 :=
            le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
          have h2 : (L ^ 2).natDegree ≤ 2 := le_trans natDegree_pow_le (by omega)
          omega
        · refine le_trans natDegree_mul_le ?_
          have h1 : ((C (c₁ - a₃) - C b₃ * Polynomial.X) * L).natDegree ≤ 2 := by
            refine le_trans natDegree_mul_le ?_
            have h1a : (C (c₁ - a₃) - C b₃ * Polynomial.X).natDegree ≤ 1 :=
              le_trans (natDegree_sub_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
            omega
          omega
      · refine le_trans natDegree_mul_le ?_
        have h2 : (P ^ 2).natDegree ≤ 4 := le_trans natDegree_pow_le (by omega)
        simp only [natDegree_C, zero_add]; exact h2
    classical
    by_contra hHne
    have hroots : (R.image t).val ⊆ H.roots := by
      intro r hr
      rw [mem_roots hHne]
      rcases mem_image.mp hr with ⟨x, hx, rfl⟩
      exact hH_van x hx
    have hcard_le : (R.image t).card ≤ H.roots.card := by
      have hnd : (R.image t).val.Nodup := (R.image t).nodup
      exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hroots)
    have himg_card : (R.image t).card = 5 := by
      rw [card_image_of_injOn ht_inj, hRcard]
    have hroot_bound : H.roots.card ≤ H.natDegree := Polynomial.card_roots' H
    omega
  -- Now split on c₂ = 0 vs c₂ ≠ 0.
  by_cases hc2 : c₂ = 0
  · by_cases hc1 : c₁ = 0
    · -- Subcase B: L = 0, so -c₃ P^2 = 0, hence P = 0, hence a₁ = 0 and eq1 gives y₃ = b₁.
      have hL0 : L = 0 := by simp [L, hc1, hc2]
      have hP20 : C c₃ * P ^ 2 = 0 := by
        have := hH_zero
        simp only [H, hL0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul, sub_zero, zero_sub, neg_eq_zero] at this
        exact this
      have hP0 : P = 0 := by
        rcases mul_eq_zero.mp hP20 with h | h
        · exact absurd (C_eq_zero.mp h) hc3
        · exact eq_zero_of_pow_eq_zero h
      have ha1 : a₁ = 0 := by
        have := congrArg (fun f : Polynomial F => f.eval 0) hP0
        simpa [P] using this
      -- eq1 gives y₂ * y₃ = b₁ * y₂, so y₃ = b₁ on all 5 points of R (hyperplane z₀ - b₁ z₃ = 0).
      refine no_hyperplane_on_4_arc_points hw hRsub (by omega)
        ![1, 0, 0, -b₁] ⟨0, by simp⟩ fun x hx => ?_
      have h2 : w x 2 ≠ 0 := hRnz x hx 2
      have h0 : w x 0 ≠ 0 := hRnz x hx 0
      have h3 : w x 3 ≠ 0 := hRnz x hx 3
      have h1eq := heq1 x hx
      rw [ha1, hc1, zero_mul, zero_add, zero_mul, add_zero] at h1eq
      have hy2_ne : w x 0 / w x 2 ≠ 0 := div_ne_zero h0 h2
      have hy3 : w x 0 / w x 3 = b₁ := mul_left_cancel₀ hy2_ne (by linear_combination h1eq)
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [h3] at hy3
      linear_combination hy3
    · -- Subcase C: c₂ = 0, c₁ ≠ 0. Then L = C c₁, and coeff H 4 = -c₃ * b₂^2 = 0, so b₂ = 0.
      have hL_eq : L = C c₁ := by simp [L, hc2]
      have hcoeff4 : H.coeff 4 = -c₃ * b₂ ^ 2 := by
        simp only [H, hL_eq, P]
        have h1 : ((C a₁ + C b₁ * Polynomial.X) * C c₁ ^ 2).coeff 4 = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt natDegree_mul_le ?_
          have ha : (C a₁ + C b₁ * Polynomial.X).natDegree ≤ 1 :=
            le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
          have hb : (C c₁ ^ 2).natDegree = 0 := by simp [← map_pow]
          omega
        have h2 : ((C (c₁ - a₃) - C b₃ * Polynomial.X) * C c₁ *
            (C a₁ + C (b₁ - a₂) * Polynomial.X - C b₂ * Polynomial.X ^ 2)).coeff 4 = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          refine lt_of_le_of_lt natDegree_mul_le ?_
          have ha : ((C (c₁ - a₃) - C b₃ * Polynomial.X) * C c₁).natDegree ≤ 1 := by
            refine le_trans natDegree_mul_le ?_
            have ha' : (C (c₁ - a₃) - C b₃ * Polynomial.X).natDegree ≤ 1 :=
              le_trans (natDegree_sub_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
            simp only [natDegree_C, add_zero]; exact ha'
          have hb : (C a₁ + C (b₁ - a₂) * Polynomial.X - C b₂ * Polynomial.X ^ 2).natDegree ≤ 2 := by
            refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
            · exact le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
            · exact le_trans natDegree_mul_le (by simp)
          omega
        have h3 : (C c₃ * (C a₁ + C (b₁ - a₂) * Polynomial.X - C b₂ * Polynomial.X ^ 2) ^ 2).coeff 4 =
            c₃ * b₂ ^ 2 := by
          rw [coeff_C_mul]
          have hsq : (C a₁ + C (b₁ - a₂) * Polynomial.X - C b₂ * Polynomial.X ^ 2) ^ 2 =
              (C a₁ + C (b₁ - a₂) * Polynomial.X) ^ 2 -
                C (2 * b₂) * Polynomial.X ^ 2 * (C a₁ + C (b₁ - a₂) * Polynomial.X) +
                C (b₂ ^ 2) * Polynomial.X ^ 4 := by
            simp only [map_mul, map_ofNat, map_pow]; ring
          rw [hsq, coeff_add, coeff_sub]
          have ha : ((C a₁ + C (b₁ - a₂) * Polynomial.X) ^ 2).coeff 4 = 0 := by
            apply coeff_eq_zero_of_natDegree_lt
            have h1' : (C a₁ + C (b₁ - a₂) * Polynomial.X).natDegree ≤ 1 :=
              le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
            have h2' : ((C a₁ + C (b₁ - a₂) * Polynomial.X) ^ 2).natDegree ≤ 2 * (C a₁ + C (b₁ - a₂) * Polynomial.X).natDegree :=
              natDegree_pow_le
            omega
          have hb : (C (2 * b₂) * Polynomial.X ^ 2 * (C a₁ + C (b₁ - a₂) * Polynomial.X)).coeff 4 = 0 := by
            apply coeff_eq_zero_of_natDegree_lt
            refine lt_of_le_of_lt natDegree_mul_le ?_
            have h1' : (C (2 * b₂) * Polynomial.X ^ 2).natDegree ≤ 2 := by
              calc (C (2 * b₂) * Polynomial.X ^ 2).natDegree
                  ≤ (C (2 * b₂)).natDegree + (Polynomial.X ^ 2).natDegree := natDegree_mul_le
                _ ≤ 0 + 2 := by simp only [natDegree_C, natDegree_X_pow, zero_add, le_refl]
            have h2' : (C a₁ + C (b₁ - a₂) * Polynomial.X).natDegree ≤ 1 :=
              le_trans (natDegree_add_le _ _) (max_le (by simp) (le_trans natDegree_mul_le (by simp)))
            omega
          rw [ha, hb, zero_sub, neg_zero, zero_add, coeff_C_mul, coeff_X_pow]
          simp
        rw [coeff_sub, coeff_sub, h1, h2, h3]
        ring
      rw [hH_zero, coeff_zero] at hcoeff4
      have hb2 : b₂ = 0 := by
        have hsq0 : b₂ ^ 2 = 0 := by
          have : c₃ * b₂ ^ 2 = 0 := by linear_combination hcoeff4
          exact (mul_eq_zero.mp this).resolve_left hc3
        exact eq_zero_of_pow_eq_zero hsq0
      -- Now y₃ = -(a₁/c₁) y₁ - ((b₁ - a₂)/c₁) y₂ on all 5 points of R.
      refine hlin_y3_absurd R Subset.rfl (by omega) (-(a₁ / c₁)) (-((b₁ - a₂) / c₁)) fun x hx => ?_
      have hLP := hLP_eq x hx
      rw [hL_eq] at hLP
      simp only [P, hb2, map_zero, zero_mul, sub_zero, eval_C, eval_add, eval_mul, eval_X, t] at hLP
      have h1 : w x 1 ≠ 0 := hRnz x hx 1
      have h2 : w x 2 ≠ 0 := hRnz x hx 2
      have h3 : w x 3 ≠ 0 := hRnz x hx 3
      have hgoal : w x 0 / w x 3 = (w x 0 / w x 1) * (w x 1 / w x 3) := by field_simp [h1]
      have hu : w x 1 / w x 3 = -(a₁ + (b₁ - a₂) * (w x 1 / w x 2)) / c₁ := by
        rw [eq_div_iff hc1]; exact hLP
      rw [hgoal, hu]
      field_simp [h1, h2, hc1]
      ring
  · -- Subcase D: c₂ ≠ 0. Evaluate H = 0 at t₀ = c₁ / c₂ to get P(t₀) = 0.
    let t₀ : F := c₁ / c₂
    have hLt0 : L.eval t₀ = 0 := by
      simp only [L, t₀, eval_sub, eval_mul, eval_C, eval_X]
      field_simp [hc2]; ring
    have hPt0 : P.eval t₀ = 0 := by
      have h0 := congrArg (fun f : Polynomial F => f.eval t₀) hH_zero
      simp only [H, eval_zero, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, hLt0,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero,
        zero_sub, neg_eq_zero] at h0
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left hc3)
    -- Factor P(s) = L(s) * (m₁ + m₂ * s) explicitly using P(t₀) = 0.
    let m₁ : F := -((b₁ - a₂ - b₂ * t₀) / c₂)
    let m₂ : F := b₂ / c₂
    have hP_fac : ∀ s : F, P.eval s = L.eval s * (m₁ + m₂ * s) := by
      intro s
      have hPt0' : a₁ + (b₁ - a₂) * (c₁ / c₂) - b₂ * (c₁ / c₂) ^ 2 = 0 := by
        simpa [P, t₀] using hPt0
      simp only [P, L, m₁, m₂, t₀, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      field_simp [hc2] at hPt0' ⊢
      linear_combination hPt0'
    -- On R' = {x ∈ R | t x ≠ t₀}, we have |R'| ≥ 4 and y₃ = -m₁ y₁ - m₂ y₂.
    classical
    let R' : Finset X := R.filter (fun x => t x ≠ t₀)
    have hR'sub : R' ⊆ R := filter_subset _ R
    have hR'card : 4 ≤ R'.card := by
      have hcompl : (R.filter (fun x => t x = t₀)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx x' hx'
        exact ht_inj (mem_filter.mp hx).1 (mem_filter.mp hx').1
          ((mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm)
      have hpart := Finset.card_filter_add_card_filter_not (s := R) (p := fun x => t x = t₀)
      have hR'_eq : R' = R.filter (fun x => ¬ t x = t₀) := rfl
      rw [← hR'_eq, hRcard] at hpart
      omega
    refine hlin_y3_absurd R' hR'sub hR'card (-m₁) (-m₂) fun x hx => ?_
    have hxR : x ∈ R := (mem_filter.mp hx).1
    have htx_ne : t x ≠ t₀ := (mem_filter.mp hx).2
    have hL_ne : L.eval (t x) ≠ 0 := by
      intro h0
      simp only [L, eval_sub, eval_mul, eval_C, eval_X] at h0
      apply htx_ne
      dsimp only [t₀]
      field_simp [hc2]
      linear_combination -h0
    have hLP := hLP_eq x hxR
    rw [hP_fac (t x)] at hLP
    have hu_eq : w x 1 / w x 3 = -(m₁ + m₂ * t x) := by
      apply mul_right_cancel₀ hL_ne
      linear_combination hLP
    have h1 : w x 1 ≠ 0 := hRnz x hxR 1
    have h2 : w x 2 ≠ 0 := hRnz x hxR 2
    dsimp only [t] at hu_eq
    have hgoal : w x 0 / w x 3 = (w x 0 / w x 1) * (w x 1 / w x 3) := by field_simp [h1]
    rw [hgoal, hu_eq]
    field_simp [h1, h2]
    ring

/-- From a `≥ 3`-dimensional space of off-diagonal quadrics vanishing on `R` (`|R| = 5`),
    extract a nonzero relation among `u₁, u₂, u₃` (with `u_k = (w x k)⁻¹`) for vertex `e₀`. -/
private lemma exists_cremona_rel_omitting_0
    {X₀ R : Finset X} {w : X → (Fin 4 → F)} (hw : IsArcOn X₀ w)
    (hRsub : R ⊆ X₀) (hRcard : R.card = 5)
    {e₀ e₃ : X} (he₀_mem : e₀ ∈ X₀) (he₃_mem : e₃ ∈ X₀) (he03 : e₀ ≠ e₃)
    (he₀_notR : e₀ ∉ R) (he₃_notR : e₃ ∉ R)
    (he₀_std : ∃ c : F, c ≠ 0 ∧ w e₀ = c • stdBasisVec 3 0)
    (he₃_std : ∃ c : F, c ≠ 0 ∧ w e₃ = c • stdBasisVec 3 3)
    (hRnz : ∀ x ∈ R, ∀ i : Fin 4, w x i ≠ 0)
    (Q : Submodule F (Fin 6 → F)) (hQdim : 3 ≤ Module.finrank F Q)
    (hQvan : ∀ q ∈ Q, ∀ x ∈ R, evalOffQuad q (w x) = 0) :
    ∃ r : Fin 4 → F, r ≠ 0 ∧ r 0 = 0 ∧
      ∀ x ∈ R, ∑ i : Fin 4, r i * cremonaInv (w x) i = 0 := by
  let π : Q →ₗ[F] (Fin 3 → F) :=
    { toFun := fun q => ![q.1 0, q.1 1, q.1 2]
      map_add' := fun q₁ q₂ => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }
  by_cases hker : LinearMap.ker π = ⊥
  · -- π is injective and finrank Q ≥ 3 = finrank (Fin 3 → F), so π is surjective.
    have hsurj : Function.Surjective π := by
      have hfr := LinearMap.finrank_range_add_finrank_ker π
      rw [hker, finrank_bot, add_zero] at hfr
      have htop : LinearMap.range π = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hle := Submodule.finrank_le (LinearMap.range π)
        rw [Module.finrank_fin_fun] at hle ⊢
        omega
      intro y
      have hy : y ∈ LinearMap.range π := by rw [htop]; trivial
      exact hy
    obtain ⟨⟨q₁, hq₁⟩, hπ1⟩ := hsurj ![1, 0, 0]
    obtain ⟨⟨q₂, hq₂⟩, hπ2⟩ := hsurj ![0, 1, 0]
    obtain ⟨⟨q₃, hq₃⟩, hπ3⟩ := hsurj ![0, 0, 1]
    have hq1_0 : q₁ 0 = 1 := congrFun hπ1 0
    have hq1_1 : q₁ 1 = 0 := congrFun hπ1 1
    have hq1_2 : q₁ 2 = 0 := congrFun hπ1 2
    have hq2_0 : q₂ 0 = 0 := congrFun hπ2 0
    have hq2_1 : q₂ 1 = 1 := congrFun hπ2 1
    have hq2_2 : q₂ 2 = 0 := congrFun hπ2 2
    have hq3_0 : q₃ 0 = 0 := congrFun hπ3 0
    have hq3_1 : q₃ 1 = 0 := congrFun hπ3 1
    have hq3_2 : q₃ 2 = 1 := congrFun hπ3 2
    have hconv : ∀ (q : Fin 6 → F) (x : X), x ∈ R → evalOffQuad q (w x) = 0 →
        q 0 * ((w x 0 / w x 2) * (w x 0 / w x 3)) +
        q 1 * ((w x 0 / w x 1) * (w x 0 / w x 3)) +
        q 2 * ((w x 0 / w x 1) * (w x 0 / w x 2)) +
        q 5 * (w x 0 / w x 1) + q 4 * (w x 0 / w x 2) + q 3 * (w x 0 / w x 3) = 0 := by
      intro q x hx h0
      have hw1 : w x 1 ≠ 0 := hRnz x hx 1
      have hw2 : w x 2 ≠ 0 := hRnz x hx 2
      have hw3 : w x 3 ≠ 0 := hRnz x hx 3
      dsimp only [evalOffQuad] at h0
      field_simp [hw1, hw2, hw3]
      linear_combination w x 0 * h0
    exfalso
    refine no_three_quadrics_full_rank_at_vertex hw hRsub hRcard he₀_mem he₃_mem he03
      he₀_notR he₃_notR he₀_std he₃_std hRnz
      (-q₁ 5) (-q₁ 4) (-q₁ 3) (-q₂ 5) (-q₂ 4) (-q₂ 3) (-q₃ 5) (-q₃ 4) (-q₃ 3) ?_ ?_ ?_
    · intro x hx
      have h := hconv q₁ x hx (hQvan q₁ hq₁ x hx)
      rw [hq1_0, hq1_1, hq1_2] at h; linear_combination h
    · intro x hx
      have h := hconv q₂ x hx (hQvan q₂ hq₂ x hx)
      rw [hq2_0, hq2_1, hq2_2] at h; linear_combination h
    · intro x hx
      have h := hconv q₃ x hx (hQvan q₃ hq₃ x hx)
      rw [hq3_0, hq3_1, hq3_2] at h; linear_combination h
  · -- ker π ≠ ⊥: pick a nonzero q ∈ Q with q 0 = q 1 = q 2 = 0.
    obtain ⟨⟨q, hqQ⟩, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hq0 : q 0 = 0 := congrFun hq_ker 0
    have hq1 : q 1 = 0 := congrFun hq_ker 1
    have hq2 : q 2 = 0 := congrFun hq_ker 2
    let r : Fin 4 → F := ![0, q 5, q 4, q 3]
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hq_ne
      apply Subtype.ext
      ext i
      fin_cases i
      · exact hq0
      · exact hq1
      · exact hq2
      · exact congrFun hr0 3
      · exact congrFun hr0 2
      · exact congrFun hr0 1
    refine ⟨r, hr_ne, rfl, fun x hx => ?_⟩
    have hw1 : w x 1 ≠ 0 := hRnz x hx 1
    have hw2 : w x 2 ≠ 0 := hRnz x hx 2
    have hw3 : w x 3 ≠ 0 := hRnz x hx 3
    have h0 := hQvan q hqQ x hx
    dsimp only [evalOffQuad] at h0
    rw [hq0, hq1, hq2] at h0
    simp only [r, cremonaInv, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_mul, zero_add]
    field_simp [hw1, hw2, hw3]
    linear_combination h0

/-- **Theorem 52.3 (Characteristic-Free 3-Quadrics Rigidity on a `9`-Arc in `ℙ^3`)**:
    Over ANY field `F` (of any characteristic), on any `9`-arc `X₀ ⊂ ℙ^3(F)`, if the Veronese-2
    span `ver2Span X₀ v` has `finrank ≤ 7` (equivalently, `≥ 3` linearly independent quadrics
    vanish on `X₀`), then `OnRNCOn X₀ v` (all `9` points lie on a twisted cubic). -/
theorem ver2_rank_le_7_on_9arc_implies_onRNCOn_P3
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (hrank : Module.finrank F (ver2Span X₀ v) ≤ 7) :
    OnRNCOn X₀ v := by
  -- Step 1: Pick 4 basis points e : Fin 4 → X and a 5th unit point p₀ ∈ X₀.
  obtain ⟨S5, hS5sub, hS5card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ X₀.card)
  let eqv5 : Fin 5 ≃ S5 := (Fintype.equivFinOfCardEq (by simp [hS5card])).symm
  let e : Fin 4 → X := fun k => (eqv5 k.castSucc).1
  let p₀ : X := (eqv5 ⟨4, by omega⟩).1
  have he_inj : Function.Injective e := fun k₁ k₂ h => by
    have := eqv5.injective (Subtype.ext h)
    exact Fin.castSucc_injective 4 this
  have he_mem : ∀ k, e k ∈ X₀ := fun k => hS5sub (eqv5 k.castSucc).2
  have hp₀_mem : p₀ ∈ X₀ := hS5sub (eqv5 ⟨4, by omega⟩).2
  have hp₀_ne : ∀ k, p₀ ≠ e k := fun k h => by
    have := eqv5.injective (Subtype.ext h)
    have hval := congrArg Fin.val this
    have hk4 : k.val < 4 := k.isLt
    simp only [Fin.val_castSucc] at hval
    omega
  -- Simplex normalization via Stage4CremonaCastelnuovo.
  obtain ⟨A, hA_unit, he_std, hp₀_ones, hrem_nz, hrem_inj⟩ :=
    exists_simplex_normalization_of_isArc hv e he_inj he_mem p₀ hp₀_mem hp₀_ne
  let w : X → (Fin 4 → F) := fun x => A.mulVec (v x)
  have hw_arc : IsArcOn X₀ w := isArcOn_mulVec_of_isUnit hv hA_unit
  have hwrank : Module.finrank F (ver2Span X₀ w) ≤ 7 :=
    le_trans (ver2Span_mulVec_finrank_le X₀ v A) hrank
  -- Define R = X₀ \ {e 0, e 1, e 2, e 3} (card 5).
  let E4 : Finset X := Finset.univ.image e
  have hE4sub : E4 ⊆ X₀ := by
    intro x hx
    rcases mem_image.mp hx with ⟨k, _, rfl⟩
    exact he_mem k
  have hE4card : E4.card = 4 := by
    rw [card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
  let R : Finset X := X₀ \ E4
  have hRsub : R ⊆ X₀ := sdiff_subset
  have hRcard : R.card = 5 := by rw [card_sdiff_of_subset hE4sub, hX₀card, hE4card]
  have hR_ne_e : ∀ x ∈ R, ∀ k, x ≠ e k := fun x hx k h =>
    (mem_sdiff.mp hx).2 (mem_image.mpr ⟨k, mem_univ k, h.symm⟩)
  have hRnz : ∀ x ∈ R, ∀ i : Fin 4, w x i ≠ 0 := fun x hx =>
    hrem_nz x (hRsub hx) (hR_ne_e x hx)
  have hp₀_R : p₀ ∈ R := mem_sdiff.mpr ⟨hp₀_mem, fun h => by
    rcases mem_image.mp h with ⟨k, _, hk⟩
    exact hp₀_ne k hk.symm⟩
  -- Step 2: Build the ≥ 3-dimensional submodule Q ⊆ (Fin 6 → F) of off-diagonal quadrics
  -- vanishing on all of X₀ (hence on R).
  let E : Submodule F (SymPair4 → F) := ver2Span X₀ w
  let res : Module.Dual F (SymPair4 → F) →ₗ[F] Module.Dual F E :=
    E.subtype.dualMap
  have hker_dim : 3 ≤ Module.finrank F (LinearMap.ker res) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker res
    have hdom : Module.finrank F (Module.Dual F (SymPair4 → F)) = 10 := by
      rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, symPair4_card]
    have hrng : Module.finrank F (LinearMap.range res) ≤ 7 := by
      calc Module.finrank F (LinearMap.range res)
          ≤ Module.finrank F (Module.Dual F E) := Submodule.finrank_le _
        _ = Module.finrank F E := Subspace.dual_finrank_eq
        _ ≤ 7 := hwrank
    omega
  -- Map φ ∈ ker res to its 6 off-diagonal coefficients.
  let idx6 : Fin 6 → SymPair4 :=
    ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
      ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]
  let toOff : LinearMap.ker res →ₗ[F] (Fin 6 → F) :=
    { toFun := fun φ k => φ.1 (Pi.single (idx6 k) 1)
      map_add' := fun φ₁ φ₂ => by ext k; simp
      map_smul' := fun c φ => by ext k; simp }
  have hdiag_zero : ∀ (φ : LinearMap.ker res) (k : Fin 4),
      φ.1 (Pi.single ⟨(k, k), le_rfl⟩ 1) = 0 := by
    intro φ k
    rcases he_std k with ⟨c, hc, hEq⟩
    have hmem : ver2Vec (w (e k)) ∈ E :=
      Submodule.subset_span ⟨e k, he_mem k, rfl⟩
    have h0 : φ.1 (ver2Vec (w (e k))) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2) ⟨ver2Vec (w (e k)), hmem⟩
    have hvec : ver2Vec (w (e k)) = (c * c) • Pi.single ⟨(k, k), le_rfl⟩ (1 : F) := by
      ext p
      rcases p with ⟨⟨i, j⟩, hij⟩
      change A.mulVec (v (e k)) i * A.mulVec (v (e k)) j = (c * c) * Pi.single (M := fun _ : SymPair4 => F) ⟨(k, k), le_rfl⟩ 1 ⟨(i, j), hij⟩
      rw [hEq]
      simp only [Pi.smul_apply, smul_eq_mul, stdBasisVec]
      by_cases h1 : (⟨(i, j), hij⟩ : SymPair4) = ⟨(k, k), le_rfl⟩
      · cases h1
        simp only [Pi.single_eq_same]
        ring
      · rw [Pi.single_eq_of_ne h1, mul_zero]
        have hne : i ≠ k ∨ j ≠ k := by
          by_contra h
          push Not at h
          exact h1 (Subtype.ext (Prod.ext h.1 h.2))
        rcases hne with hi | hj
        · rw [Pi.single_eq_of_ne hi]; ring
        · rw [Pi.single_eq_of_ne hj]; ring
    rw [hvec, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc hc)
  have htoOff_inj : Function.Injective toOff := by
    intro φ₁ φ₂ hEq
    have hφ : toOff (φ₁ - φ₂) = 0 := by ext k; simp only [toOff, LinearMap.coe_mk, AddHom.coe_mk, AddSubgroupClass.coe_sub, LinearMap.sub_apply, Pi.zero_apply]; exact sub_eq_zero.mpr (congrFun hEq k)
    have hsub0 : φ₁ - φ₂ = 0 := by
      let φ := φ₁ - φ₂
      change φ = 0
      apply Subtype.ext
      apply LinearMap.ext
      intro z
      have hz : z = ∑ p : SymPair4, z p • Pi.single p (1 : F) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      rw [hz, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [map_smul]
      rcases p with ⟨⟨i, j⟩, hij⟩
      have hval : φ.1 (Pi.single ⟨(i, j), hij⟩ 1) = 0 := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact hdiag_zero φ _
          | exact congrFun hφ 0
          | exact congrFun hφ 1
          | exact congrFun hφ 2
          | exact congrFun hφ 3
          | exact congrFun hφ 4
          | exact congrFun hφ 5
          | exact absurd hij (by decide)
      rw [hval, smul_zero]
    exact sub_eq_zero.mp hsub0

  let Q : Submodule F (Fin 6 → F) := LinearMap.range toOff
  have hQdim : 3 ≤ Module.finrank F Q := by
    change 3 ≤ Module.finrank F (LinearMap.range toOff)
    rw [LinearMap.finrank_range_of_inj htoOff_inj]
    exact hker_dim
  have hQvan : ∀ q ∈ Q, ∀ x ∈ R, evalOffQuad q (w x) = 0 := by
    rintro q ⟨φ, rfl⟩ x hx
    have hmem : ver2Vec (w x) ∈ E :=
      Submodule.subset_span ⟨x, hRsub hx, rfl⟩
    have h0 : φ.1 (ver2Vec (w x)) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp φ.2) ⟨ver2Vec (w x), hmem⟩
    have hdecomp : ver2Vec (w x) = ∑ p : SymPair4, ver2Vec (w x) p • Pi.single p (1 : F) := by
      ext q'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum] at h0
    have hsum_eval : ∑ p : SymPair4, φ.1 (ver2Vec (w x) p • Pi.single p 1) =
        evalOffQuad (toOff φ) (w x) := by
      have hsimp : ∀ p : SymPair4,
          φ.1 (ver2Vec (w x) p • Pi.single p 1) = ver2Vec (w x) p * φ.1 (Pi.single p 1) :=
        fun p => by rw [map_smul, smul_eq_mul]
      simp_rw [hsimp]
      let all10 : Finset SymPair4 :=
        {⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
         ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩,
         ⟨(2, 2), by decide⟩, ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩}
      have huniv : (Finset.univ : Finset SymPair4) = all10 := by decide
      rw [huniv]
      simp only [all10, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, Subtype.mk.injEq, Prod.mk.injEq, Fin.isValue,
        Fin.reduceEq, and_self, and_false, false_and, or_self, not_false_eq_true]
      rw [hdiag_zero φ 0, hdiag_zero φ 1, hdiag_zero φ 2, hdiag_zero φ 3]
      simp only [evalOffQuad, toOff, idx6, LinearMap.coe_mk, AddHom.coe_mk, ver2Vec,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add, add_zero]
      ring
    rw [← hsum_eval]
    exact h0
  -- Step 3: For each k : Fin 4, apply exists_cremona_rel_omitting_0 after swapping coord 0 ↔ k.
  have hrel_k : ∀ k : Fin 4, ∃ r : Fin 4 → F, r ≠ 0 ∧ r k = 0 ∧
      ∀ x ∈ R, ∑ i : Fin 4, r i * cremonaInv (w x) i = 0 := by
    intro k
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
    let w' : X → (Fin 4 → F) := fun x i => w x (σ i)
    let Pmat : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => if j = σ i then 1 else 0
    have hw'_mul : ∀ x, w' x = Pmat.mulVec (w x) := by
      intro x; ext i
      simp [w', Pmat, Matrix.mulVec, dotProduct]
    have hPmat_unit : IsUnit Pmat.det := by
      have hmul : Pmat * Pmat = 1 := by
        ext i j
        simp only [Pmat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (σ i)]
        · simp [σ, Equiv.swap_apply_self, eq_comm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (mem_univ _) h
      have hdet : Pmat.det * Pmat.det = 1 := by rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet)
    have hw'_arc : IsArcOn X₀ w' := by
      have h1 := isArcOn_mulVec_of_isUnit hw_arc hPmat_unit
      convert h1 using 1
      funext x; exact hw'_mul x
    have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
    -- Map Q to off-diagonal quadrics for w' by permuting pairs via σ = swap 0 k.
    let permIdx : Fin 6 → Fin 6 :=
      match k with
      | 0 => ![0, 1, 2, 3, 4, 5]
      | 1 => ![0, 3, 4, 1, 2, 5]
      | 2 => ![3, 1, 5, 0, 4, 2]
      | 3 => ![4, 5, 2, 3, 0, 1]
    let permOff : (Fin 6 → F) →ₗ[F] (Fin 6 → F) :=
      { toFun := fun q i => q (permIdx i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hperm_eval : ∀ q z, evalOffQuad (permOff q) (fun i => z (σ i)) = evalOffQuad q z := by
      intro q z
      fin_cases k <;>
        simp [permOff, permIdx, evalOffQuad, σ, Equiv.swap_apply_def] <;>
        ring
    have hperm_inj : Function.Injective permOff := by
      have hinv : Function.LeftInverse permOff permOff := by
        intro q; ext i
        fin_cases k <;> fin_cases i <;> rfl
      exact hinv.injective
    let Q' : Submodule F (Fin 6 → F) := Q.map permOff
    have hQ'dim : 3 ≤ Module.finrank F Q' := by
      have heq := (Submodule.equivMapOfInjective permOff hperm_inj Q).finrank_eq
      change 3 ≤ Module.finrank F (Q.map permOff)
      rw [← heq]
      exact hQdim
    have hQ'van : ∀ q' ∈ Q', ∀ x ∈ R, evalOffQuad q' (w' x) = 0 := by
      rintro q' ⟨q, hqQ, rfl⟩ x hx
      rw [hperm_eval q (w x)]
      exact hQvan q hqQ x hx
    have hstd0 : ∃ c : F, c ≠ 0 ∧ w' (e (σ 0)) = c • stdBasisVec 3 0 := by
      rcases he_std (σ 0) with ⟨c, hc, hEq⟩
      refine ⟨c, hc, ?_⟩
      ext i
      simp only [w', w, hEq, Pi.smul_apply, smul_eq_mul, stdBasisVec, Pi.single_apply]
      have hiff : σ i = σ 0 ↔ i = 0 := σ.injective.eq_iff
      simp [hiff]
    have hstd3 : ∃ c : F, c ≠ 0 ∧ w' (e (σ 3)) = c • stdBasisVec 3 3 := by
      rcases he_std (σ 3) with ⟨c, hc, hEq⟩
      refine ⟨c, hc, ?_⟩
      ext i
      simp only [w', w, hEq, Pi.smul_apply, smul_eq_mul, stdBasisVec, Pi.single_apply]
      have hiff : σ i = σ 3 ↔ i = 3 := σ.injective.eq_iff
      simp [hiff]
    obtain ⟨r', hr'_ne, hr'0, hr'_van⟩ := exists_cremona_rel_omitting_0 hw'_arc hRsub hRcard
      (he_mem (σ 0)) (he_mem (σ 3)) (fun h => h03 (he_inj h))
      (fun h => hR_ne_e _ h (σ 0) rfl) (fun h => hR_ne_e _ h (σ 3) rfl)
      hstd0 hstd3 (fun x hx i => hRnz x hx (σ i)) Q' hQ'dim hQ'van
    let r : Fin 4 → F := fun i => r' (σ i)
    have hr_ne : r ≠ 0 := by
      intro h0
      apply hr'_ne
      ext i
      have := congrFun h0 (σ i)
      simpa [r, σ] using this
    have hrk : r k = 0 := by
      simp [r, σ, hr'0]
    refine ⟨r, hr_ne, hrk, fun x hx => ?_⟩
    have hsum := hr'_van x hx
    have hbij : ∑ i : Fin 4, r i * cremonaInv (w x) i =
        ∑ i : Fin 4, r' i * cremonaInv (w' x) i := by
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      simp [r, w', cremonaInv, σ]
    rw [hbij]
    exact hsum
  -- Step 4: Four nonzero orthogonal vectors r_k with r_k(k) = 0 force finrank(U) ≤ 2.
  let U : Submodule F (Fin 4 → F) :=
    Submodule.span F ((R : Set X).image (fun x => cremonaInv (w x)))
  let dotFun : (Fin 4 → F) →ₗ[F] Module.Dual F U :=
    { toFun := fun r =>
        { toFun := fun u => ∑ i : Fin 4, r i * u.1 i
          map_add' := fun u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      map_add' := fun r₁ r₂ => by
        ext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        ext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  have hmem_ker_dot : ∀ r : Fin 4 → F,
      (∀ x ∈ R, ∑ i : Fin 4, r i * cremonaInv (w x) i = 0) → r ∈ LinearMap.ker dotFun := by
    intro r hvan
    rw [LinearMap.mem_ker]
    ext ⟨u, hu⟩
    simp only [dotFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    refine Submodule.span_induction (p := fun z _ => ∑ i : Fin 4, r i * z i = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, hx, rfl⟩; exact hvan x hx
    · simp
    · intro z₁ z₂ _ _ h1 h2; simp [mul_add, Finset.sum_add_distrib, h1, h2]
    · intro c z _ h1
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ i : Fin 4, r i * (c * z i) = c * ∑ i : Fin 4, r i * z i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, h1, mul_zero]
  have hker_dot_ge2 : 2 ≤ Module.finrank F (LinearMap.ker dotFun) := by
    by_contra hlt
    push Not at hlt
    choose r hr_ne hr_zero hr_van using hrel_k
    have hr_mem : ∀ k : Fin 4, r k ∈ LinearMap.ker dotFun := fun k => hmem_ker_dot (r k) (hr_van k)
    have hfr1 : Module.finrank F (LinearMap.ker dotFun) ≤ 1 := by omega
    have hr0_ne : (⟨r 0, hr_mem 0⟩ : LinearMap.ker dotFun) ≠ 0 := by
      intro h; exact hr_ne 0 (congrArg Subtype.val h)
    have hspan0 : Submodule.span F { (⟨r 0, hr_mem 0⟩ : LinearMap.ker dotFun) } = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 : Module.finrank F (Submodule.span F { (⟨r 0, hr_mem 0⟩ : LinearMap.ker dotFun) }) = 1 :=
        finrank_span_singleton hr0_ne
      have h2 := Submodule.finrank_le (Submodule.span F { (⟨r 0, hr_mem 0⟩ : LinearMap.ker dotFun) })
      omega
    have hr0_all0 : r 0 = 0 := by
      ext k
      have hk_mem : (⟨r k, hr_mem k⟩ : LinearMap.ker dotFun) ∈
          Submodule.span F { (⟨r 0, hr_mem 0⟩ : LinearMap.ker dotFun) } := by
        rw [hspan0]; trivial
      rw [Submodule.mem_span_singleton] at hk_mem
      rcases hk_mem with ⟨c, hc⟩
      have hc_val : c • r 0 = r k := congrArg Subtype.val hc
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hc_val; exact hr_ne k hc_val.symm
      have hk0 : c * r 0 k = 0 := by
        have := congrFun hc_val k
        simpa [hr_zero k] using this
      exact (mul_eq_zero.mp hk0).resolve_left hc_ne
    exact hr_ne 0 hr0_all0
  have hU_dim_le2 : Module.finrank F U ≤ 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker dotFun
    have hdom : Module.finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
    have hsurj : LinearMap.range dotFun = ⊤ := by
      have hsurj' : Function.Surjective dotFun := by
        intro φ
        obtain ⟨ψ, hψ⟩ := φ.exists_extend
        refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
        ext ⟨u, hu⟩
        simp only [dotFun, LinearMap.coe_mk, AddHom.coe_mk]
        have hu_eq : u = ∑ i : Fin 4, u i • Pi.single i (1 : F) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have h1' : ψ u = φ ⟨u, hu⟩ := by
          have := LinearMap.congr_fun hψ ⟨u, hu⟩
          simpa using this
        rw [← h1']
        conv_rhs => rw [hu_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      exact LinearMap.range_eq_top.mpr hsurj'
    rw [hsurj, finrank_top, Subspace.dual_finrank_eq, hdom] at h1
    omega
  -- Step 5: Pick p₁ ∈ R \ {p₀}; then allOnesVec 3 and a := cremonaInv (w p₁) are
  -- linearly independent in U and hence span U, giving Cremona collinearity!
  have hR_erase_ne : (R.erase p₀).Nonempty := by
    rw [← card_pos, card_erase_of_mem hp₀_R, hRcard]; omega
  rcases hR_erase_ne with ⟨p₁, hp₁⟩
  have hp₁_ne : p₁ ≠ p₀ := (mem_erase.mp hp₁).1
  have hp₁_R : p₁ ∈ R := (mem_erase.mp hp₁).2
  let a : Fin 4 → F := cremonaInv (w p₁)
  have ha_inj : Function.Injective a := by
    intro i j hEq
    have hwinj := hrem_inj p₁ (hRsub hp₁_R) (hR_ne_e p₁ hp₁_R) hp₁_ne
    exact hwinj (inv_injective hEq)
  have hone_mem : allOnesVec 3 ∈ U := by
    have hEq : cremonaInv (w p₀) = allOnesVec 3 := by
      ext i; simp [w, hp₀_ones, cremonaInv, allOnesVec]
    rw [← hEq]
    exact Submodule.subset_span ⟨p₀, hp₀_R, rfl⟩
  have ha_mem : a ∈ U := Submodule.subset_span ⟨p₁, hp₁_R, rfl⟩
  let uPair : Fin 2 → U := ![⟨allOnesVec 3, hone_mem⟩, ⟨a, ha_mem⟩]
  have huPair_li : LinearIndependent F uPair := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun (congrArg Subtype.val hc) 0
    have h1 := congrFun (congrArg Subtype.val hc) 1
    simp only [Fin.sum_univ_two, uPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      allOnesVec, mul_one, ZeroMemClass.coe_zero, Pi.zero_apply] at h0 h1
    have ha01 : a 0 ≠ a 1 := fun h => by
      have := ha_inj h; exact (by decide : (0 : Fin 4) ≠ 1) this
    have hc1 : c 1 = 0 := by
      have hdiff : c 1 * (a 0 - a 1) = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr ha01)
    have hc0 : c 0 = 0 := by rw [hc1, zero_mul, add_zero] at h0; exact h0
    intro i; fin_cases i <;> assumption
  have hU_span : Submodule.span F (Set.range uPair) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank F (Submodule.span F (Set.range uPair)) = 2 := by
      rw [finrank_span_eq_card huPair_li, Fintype.card_fin]
    have h2 := Submodule.finrank_le (Submodule.span F (Set.range uPair))
    omega
  -- Apply cremona_collinear_implies_onRNC on w, then pull back via onRNCOn_mulVec_iff!
  have hw_rnc : OnRNCOn X₀ w := by
    refine cremona_collinear_implies_onRNC e p₀ he_std ⟨1, one_ne_zero, by simp [w, hp₀_ones]⟩
      ha_inj fun x hx hx_ne_e _ => ?_
    have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, fun h => by
      rcases mem_image.mp h with ⟨k, _, hk⟩
      exact hx_ne_e k hk.symm⟩
    refine ⟨hRnz x hxR, ?_⟩
    have hxU : (⟨cremonaInv (w x), Submodule.subset_span ⟨x, hxR, rfl⟩⟩ : U) ∈
        Submodule.span F (Set.range uPair) := by
      rw [hU_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hxU
    rcases hxU with ⟨c, hc⟩
    refine ⟨c 0, c 1, fun i => ?_⟩
    have hi := congrFun (congrArg Subtype.val hc) i
    simp only [Fin.sum_univ_two, uPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      allOnesVec, mul_one] at hi
    exact hi.symm
  exact (onRNCOn_mulVec_iff hA_unit).mp hw_rnc

end Theorem52_3

/-! ### Section 4: Theorem 52.4 — Unconditional Reduction of `r = 3` Link 2 to the 8-Arc Veronese-2 Lemma -/

section Theorem52_4

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 52.4a (Local `9`-Arc Rigidity Reduction in Characteristic `3`)**:
    Over ANY field `F` of characteristic `3`, on any `9`-arc `X₀ ⊂ ℙ^3`, if every `8`-subset
    `Y ⊂ X₀` satisfies the single Veronese-2 lemma
    (`ker D_3^{(1)}(Y)` with no point vanishing `⟹` `HasVer2Dep Y v`),
    then any nonzero `x ∈ ker D_3^{(2)}(X₀)` forces `OnRNCOn X₀ v`. -/
theorem char3_dim3_9arc_rigidity_from_8arc_ver2_dep [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (h8arc : ∀ Y, Y ⊆ X₀ → Y.card = 8 →
      ∀ z : Finset X → F,
        (∀ u ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
          matchingSupport P ⊆ Y.erase u →
          matchingDiff P (fun C => z C * α C (v u)) = 0) →
        (∀ q ∈ Y, ∃ C, C ⊆ Y ∧ C.card = 3 ∧ q ∈ C ∧ z C ≠ 0) →
        HasVer2Dep Y v) :
    OnRNCOn X₀ v := by
  have hdep : ∀ p ∈ X₀, HasVer2Dep (X₀.erase p) v := by
    intro p hp
    have hpeel := char3_ker_D3_2_peeled_no_point_vanishing hv hX₀card α hα_van hα_ne x
      hC₀sub hC₀card hC₀nz hker hp
    exact h8arc (X₀.erase p) (erase_subset p X₀) (by rw [card_erase_of_mem hp, hX₀card])
      (fun C => x C * α C (v p)) hpeel.1 hpeel.2
  have hrank : Module.finrank F (ver2Span X₀ v) ≤ 7 :=
    ver2_dep_of_all_8subsets_implies_rank_le_7 hX₀card hdep
  exact ver2_rank_le_7_on_9arc_implies_onRNCOn_P3 hv hX₀card hrank

/-- **Theorem 52.4b (Global Finite-Field `r = 3` MDS Closure from the 8-Arc Veronese-2 Lemma)**:
    Over ANY finite field `F` of characteristic `3`, any arc `X₀ ⊂ ℙ^3(F)` (`|X₀| ≥ 9`) carrying
    a nonzero `D_3^{(2)}`-kernel witness lies on a single twisted cubic and satisfies
    `|X₀| ≤ |F| + 1`, assuming only the single `8`-arc Veronese-2 dependence lemma. -/
theorem char3_dim3_T2_from_8arc_ver2_dep [Fintype F] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀ : 9 ≤ X₀.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 9 → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (h8arc : ∀ Y, Y ⊆ X₀ → Y.card = 8 →
      ∀ z : Finset X → F,
        (∀ u ∈ Y, ∀ P : Fin 3 → X × X, IsPresentedMatching P →
          matchingSupport P ⊆ Y.erase u →
          matchingDiff P (fun C => z C * α C (v u)) = 0) →
        (∀ q ∈ Y, ∃ C, C ⊆ Y ∧ C.card = 3 ∧ q ∈ C ∧ z C ≠ 0) →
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
  exact char3_dim3_9arc_rigidity_from_8arc_ver2_dep hvS hScard α hα_vanS hα_neS x
    hC'sub hC'card hC'nz hSker (fun Y hYS => h8arc Y (hYS.trans hSsub))

end Theorem52_4

/-! ### Section 5: Theorem 52.5 — Explicit Veronese-2 Construction of `S_2` Solutions in `ℙ^3` -/

section Theorem52_5

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Theorem 52.5 (Veronese-2 Linear Dependence Explicitly Constructs an `S_2` Solution)**:
    Over ANY field `F`, on ANY `Y ⊂ ℙ^3`, if `c : X → F` satisfies the Veronese-2 linear
    dependence `∑ y ∈ Y, c y * (v y i * v y j) = 0` for all `i, j : Fin 4`, and `α` is any
    family of cofactor hyperplane forms (up to a sign `s` with `s^2 = 1` per triple), then
    `x(C) := ∏ y ∈ C, c y` explicitly solves `StarTensorSystem 2 Y α x`. -/
theorem ver2_dep_implies_S2_solution_P3
    {Y : Finset X} {v : X → (Fin 4 → F)}
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_cof : ∀ A, A ⊆ Y → A.card = 2 →
      ∃ L : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F,
        (∀ a ∈ A, ∀ ξ, L (v a) ξ = 0) ∧
        (∀ w ∈ Y \ A, ∃ s : F, s ^ 2 = 1 ∧ ∀ ξ, α (insert w A) ξ = s * L (v w) ξ))
    (c : X → F)
    (hver2 : ∀ i j : Fin 4, ∑ y ∈ Y, c y * (v y i * v y j) = 0) :
    StarTensorSystem 2 Y α (fun C => ∏ y ∈ C, c y) := by
  intro A hAY hAcard ξ
  rcases hα_cof A hAY hAcard with ⟨L, hL_van, hL_sign⟩
  -- For each w ∈ Y \ A, s^2 = 1 cancels the sign in α(insert w A)(ξ 0) * α(insert w A)(ξ 1).
  have hterm : ∀ w ∈ Y \ A,
      (∏ y ∈ insert w A, c y) * ∏ m : Fin 2, α (insert w A) (ξ m) =
        (∏ y ∈ A, c y) * (c w * (L (v w) (ξ 0) * L (v w) (ξ 1))) := by
    intro w hw
    have hwA : w ∉ A := (mem_sdiff.mp hw).2
    rcases hL_sign w hw with ⟨s, hs2, hs⟩
    rw [Finset.prod_insert hwA, Fin.prod_univ_two, hs (ξ 0), hs (ξ 1)]
    have hcalc : (c w * ∏ y ∈ A, c y) * (s * L (v w) (ξ 0) * (s * L (v w) (ξ 1))) =
        s ^ 2 * ((∏ y ∈ A, c y) * (c w * (L (v w) (ξ 0) * L (v w) (ξ 1)))) := by ring
    rw [hcalc, hs2, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Extend the sum from Y \ A to all of Y using L(v a) = 0 for a ∈ A.
  have hext : ∑ w ∈ Y \ A, c w * (L (v w) (ξ 0) * L (v w) (ξ 1)) =
      ∑ w ∈ Y, c w * (L (v w) (ξ 0) * L (v w) (ξ 1)) := by
    refine Finset.sum_subset sdiff_subset fun w hwY hw_not => ?_
    have hwA : w ∈ A := by
      by_contra h
      exact hw_not (mem_sdiff.mpr ⟨hwY, h⟩)
    simp [hL_van w hwA (ξ 0)]
  rw [hext]
  -- Expand L (v w) (ξ m) = ∑ i, v w i * L (Pi.single i 1) (ξ m).
  have hexpand : ∀ (u : Fin 4 → F) (η : Fin 4 → F),
      L u η = ∑ i : Fin 4, u i * L (Pi.single i 1) η := by
    intro u η
    have hu : u = ∑ i : Fin 4, u i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hsum0 : ∑ w ∈ Y, c w * (L (v w) (ξ 0) * L (v w) (ξ 1)) = 0 := by
    calc ∑ w ∈ Y, c w * (L (v w) (ξ 0) * L (v w) (ξ 1))
        = ∑ w ∈ Y, ∑ i : Fin 4, ∑ j : Fin 4,
            (L (Pi.single i 1) (ξ 0) * L (Pi.single j 1) (ξ 1)) * (c w * (v w i * v w j)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hexpand (v w) (ξ 0), hexpand (v w) (ξ 1), Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 4, ∑ j : Fin 4,
            (L (Pi.single i 1) (ξ 0) * L (Pi.single j 1) (ξ 1)) *
              (∑ w ∈ Y, c w * (v w i * v w j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          rw [hver2 i j, mul_zero]
  rw [hsum0, mul_zero]

end Theorem52_5

end FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
