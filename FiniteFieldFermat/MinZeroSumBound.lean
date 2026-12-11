/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound

/-!
# Quantitative Defect Bounds for Codes with Zero-Sum Weight Subsets

When `w : ι → K` is allowed to have zero-sum subsets (in particular, unweighted codes
`w = 1` over a finite field `𝔽_q` of characteristic `p` when `N ≥ p`), let `s₀ ≥ 1`
be a lower bound on the size of every nonempty zero-weight subset (`MinZeroSumSize w s₀`).
In particular, for `w = 1` over `𝔽_q` (`char = p`), `s₀ = p`.

We prove unconditionally over **any** field `K` (via `RatFunc K` scalar extension) that
for every `k ≥ 2` and every `U ≤ (ι → K)` satisfying multilinear orthogonality
`⟨U^i, U^j⟩_w = 0` (`1 ≤ i, j`, `i + j ≤ k`):
  `k * finrank K U ≤ N + (k - 2) * (N / s₀) + (k - 2)`.
For `k < char(K)`, the same holds under power-sum vanishing `∑ a, w a * (x a)^j = 0` (`2 ≤ j ≤ k`),
and in particular for unweighted `k`-power-sum self-orthogonal codes (`w = 1`) over `𝔽_q` (`p > k`):
  `k * finrank K U ≤ N + (k - 2) * (N / p) + (k - 2)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

/-- `MinZeroSumSize w s₀` means `w` is pointwise nonzero and every nonempty subset of `ι`
    whose `w`-weights sum to `0` has cardinality at least `s₀`. -/
def MinZeroSumSize {K ι : Type*} [CommRing K] (w : ι → K) (s₀ : ℕ) : Prop :=
  (∀ a : ι, w a ≠ 0) ∧ ∀ S : Finset ι, S.Nonempty → ∑ a ∈ S, w a = 0 → s₀ ≤ S.card

lemma minZeroSumSize_unweighted {K ι : Type*} [Field K]
    (_hp : 0 < ringChar K) :
    MinZeroSumSize (fun _ : ι => (1 : K)) (ringChar K) := by
  refine ⟨fun _ => one_ne_zero, fun S hSne hsum => ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [ringChar.spec] at hsum
  exact Nat.le_of_dvd hSne.card_pos hsum

private lemma minZeroSumSize_map {K L ι : Type*} [Field K] [Field L] (φ : K →+* L)
    {w : ι → K} {s₀ : ℕ} (hw : MinZeroSumSize w s₀) :
    MinZeroSumSize (fun a => φ (w a)) s₀ := by
  refine ⟨fun a h => hw.1 a (φ.injective (h.trans φ.map_zero.symm)), fun S hSne hsum => ?_⟩
  apply hw.2 S hSne
  apply φ.injective
  simpa [map_sum, φ.map_zero] using hsum

private lemma minZeroSumSize_sub {K ι ι' : Type*} [CommRing K]
    {w : ι → K} {s₀ : ℕ} (hw : MinZeroSumSize w s₀)
    (f : ι' ↪ ι) :
    MinZeroSumSize (fun a => w (f a)) s₀ := by
  refine ⟨fun a => hw.1 (f a), fun S hSne hsum => ?_⟩
  have hmap : ∑ a ∈ S.map f, w a = 0 := by simpa [Finset.sum_map] using hsum
  have hle := hw.2 (S.map f) hSne.map hmap
  simpa [Finset.card_map] using hle

section Helpers

private lemma finrank_sup_span_one_of_notMem' {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
    (V : Submodule K (ι → K)) (h1 : (1 : ι → K) ∉ V) :
    Module.finrank K ↥(V ⊔ Submodule.span K {(1 : ι → K)}) = Module.finrank K V + 1 := by
  let K1 : Submodule K (ι → K) := Submodule.span K {(1 : ι → K)}
  have h1_ne : (1 : ι → K) ≠ 0 := by
    obtain ⟨a₀⟩ := ‹Nonempty ι›; intro h; have := congr_fun h a₀; simp at this
  have hinf : V ⊓ K1 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvV, hvK⟩
    rcases Submodule.mem_span_singleton.mp hvK with ⟨α, rfl⟩
    by_cases hα : α = 0
    · simp [hα]
    · exfalso; apply h1
      have := V.smul_mem α⁻¹ hvV
      rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq V K1
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1_ne] at h
  exact h

private lemma mul_mem_iSup_hadamardPow' {K ι : Type*} [Field K] [Fintype ι]
    (U : Submodule K (ι → K)) {a b : ℕ} {v u : ι → K}
    (hv : v ∈ ⨆ j ∈ Finset.Icc a b, hadamardPow U j) (hu : u ∈ U) :
    v * u ∈ ⨆ j ∈ Finset.Icc (a + 1) (b + 1), hadamardPow U j := by
  have hle : (⨆ j ∈ Finset.Icc a b, hadamardPow U j) ≤
      Submodule.comap (LinearMap.mulRight K u) (⨆ j ∈ Finset.Icc (a + 1) (b + 1), hadamardPow U j) :=
    iSup₂_le fun j hj t ht => by
      simp only [Finset.mem_Icc] at hj
      exact Submodule.mem_iSup_of_mem (j + 1)
        (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (mul_mem_hadamardProd ht hu))
  exact hle hv

private lemma schurStab_WmU_mul_mem' {K ι : Type*} [Field K] [Fintype ι]
    (U : Submodule K (ι → K)) (m : ℕ) (hm : 1 ≤ m)
    {a : ι → K} (ha : a ∈ schurStab (hadamardProd (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) U)) :
    ∀ r : ℕ, 1 ≤ r →
      ∀ x ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j), ∀ y ∈ hadamardPow U r,
      a * (x * y) ∈ (⨆ j ∈ Finset.Icc 2 (m + r), hadamardPow U j)
  | 0, hr, _, _, _, _ => by omega
  | 1, _, x, hx, y, hy => by
    rw [hadamardPow_one] at hy
    have hle : hadamardProd (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) U ≤
        ⨆ j ∈ Finset.Icc 2 (m + 1), hadamardPow U j :=
      Submodule.span_le.mpr fun _ ⟨_, hv, _, hu, h⟩ => h ▸ mul_mem_iSup_hadamardPow' U hv hu
    exact hle (ha (x * y) (mul_mem_hadamardProd hx hy))
  | r + 2, _, x, hx, y, hy => by
    have ih := schurStab_WmU_mul_mem' U m hm ha (r + 1) (by omega) x hx
    refine Submodule.span_induction
      (p := fun v _ => a * (x * v) ∈ ⨆ j ∈ Finset.Icc 2 (m + (r + 2)), hadamardPow U j)
      (by rintro _ ⟨y₁, hy₁, u, hu, rfl⟩
          rw [show a * (x * (y₁ * u)) = (a * (x * y₁)) * u by ring]
          have hsub : (⨆ j ∈ Finset.Icc 3 (m + (r + 1) + 1), hadamardPow U j) ≤
              ⨆ j ∈ Finset.Icc 2 (m + (r + 2)), hadamardPow U j :=
            iSup₂_le fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl
          exact hsub (mul_mem_iSup_hadamardPow' U (ih y₁ hy₁) hu))
      (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ => by rw [show a * (x * (v₁ + v₂)) = a * (x * v₁) + a * (x * v₂) by ring]; exact Submodule.add_mem _ h₁ h₂)
      (fun c v _ hv => by rw [show a * (x * (c • v)) = c • (a * (x * v)) by ext i; simp; ring]; exact Submodule.smul_mem _ c hv)
      hy

private lemma wPair_symm' {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (x y : ι → K) :
    wPair w x y = wPair w y x := by
  unfold wPair; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma wPair_add_left' {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (x₁ x₂ y : ι → K) :
    wPair w (x₁ + x₂) y = wPair w x₁ y + wPair w x₂ y := by
  unfold wPair; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma wPair_add_right' {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (x y₁ y₂ : ι → K) :
    wPair w x (y₁ + y₂) = wPair w x y₁ + wPair w x y₂ := by
  unfold wPair; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma wPair_smul_left' {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (c : K) (x y : ι → K) :
    wPair w (c • x) y = c * wPair w x y := by
  unfold wPair; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring

private lemma wPair_smul_right' {K ι : Type*} [Field K] [Fintype ι] (w : ι → K) (c : K) (x y : ι → K) :
    wPair w x (c • y) = c * wPair w x y := by
  rw [wPair_symm', wPair_smul_left', wPair_symm']

private lemma wPair_iSup_Icc_eq_zero' {K ι : Type*} [Field K] [Fintype ι]
    (w : ι → K) (U : Submodule K (ι → K)) {a₁ b₁ a₂ b₂ : ℕ}
    (h : ∀ i j, a₁ ≤ i → i ≤ b₁ → a₂ ≤ j → j ≤ b₂ →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    ∀ x ∈ (⨆ i ∈ Finset.Icc a₁ b₁, hadamardPow U i),
    ∀ y ∈ (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j), wPair w x y = 0 := by
  have hL : (⨆ i ∈ Finset.Icc a₁ b₁, hadamardPow U i) ≤
      wPerp w (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j) :=
    iSup₂_le fun i hi x hx => by
      simp only [Finset.mem_Icc] at hi
      have hR : (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j) ≤ wPerp w (Submodule.span K {x}) :=
        iSup₂_le fun j hj y hy z hz => by
          simp only [Finset.mem_Icc] at hj
          rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
          rw [wPair_smul_right', wPair_symm', h i j hi.1 hi.2 hj.1 hj.2 x hx y hy, mul_zero]
      intro y hy; rw [wPair_symm']; exact hR hy x (Submodule.subset_span (Set.mem_singleton x))
  exact fun x hx y hy => hL hx y hy

end Helpers

section ZeroBlockBounds

/-- Number of zero-weight blocks of a unital subalgebra `H ≤ (ι → K)` is bounded by `|ι| / s₀`. -/
private lemma zero_blocks_card_mul_le {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} {s₀ : ℕ} (hw : MinZeroSumSize w s₀) (H : Subalgebra K (ι → K)) :
    ∀ [DecidableEq (Quotient (subalgSetoid H))] [DecidablePred (fun c : Quotient (subalgSetoid H) =>
      ∑ a ∈ Finset.univ.filter (fun i : ι => Quotient.mk (subalgSetoid H) i = c), w a = 0)],
    (Finset.univ.filter (fun c : Quotient (subalgSetoid H) =>
      ∑ a ∈ Finset.univ.filter (fun i : ι => Quotient.mk (subalgSetoid H) i = c), w a = 0)).card * s₀ ≤
      Fintype.card ι := by
  intro _ _
  let Q := Quotient (subalgSetoid H)
  let proj : ι → Q := Quotient.mk (subalgSetoid H)
  let wQ : Q → K := fun c => ∑ a ∈ Finset.univ.filter (fun i : ι => proj i = c), w a
  let Q0 := Finset.univ.filter (fun c : Q => wQ c = 0)
  have hblock_ge : ∀ c ∈ Q0, s₀ ≤ (Finset.univ.filter (fun i : ι => proj i = c)).card := by
    intro c hc
    obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep c
    have hne : (Finset.univ.filter (fun i : ι => proj i = c)).Nonempty :=
      ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
    exact hw.2 _ hne (Finset.mem_filter.mp hc).2
  have hsum_ge : Q0.card * s₀ ≤ ∑ c ∈ Q0, (Finset.univ.filter (fun i : ι => proj i = c)).card := by
    calc Q0.card * s₀ = ∑ _c ∈ Q0, s₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ Q0, (Finset.univ.filter (fun i : ι => proj i = c)).card := Finset.sum_le_sum hblock_ge
  have hsum_le_all : ∑ c ∈ Q0, (Finset.univ.filter (fun i : ι => proj i = c)).card ≤
      ∑ c : Q, (Finset.univ.filter (fun i : ι => proj i = c)).card :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ Q0)
  have hsum_eq : ∑ c : Q, (Finset.univ.filter (fun i : ι => proj i = c)).card = Fintype.card ι := by
    have hcard_c : ∀ c : Q, (Finset.univ.filter (fun i : ι => proj i = c)).card =
        Fintype.card {a : ι // proj a = c} := fun c => (Fintype.card_subtype _).symm
    simp_rw [hcard_c]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun ⟨_, a⟩ => a.1, fun a => ⟨proj a, ⟨a, rfl⟩⟩,
       fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl, fun _ => rfl⟩
  exact le_trans hsum_ge (le_trans hsum_le_all hsum_eq.le)

/-- For a unital subalgebra `H ≤ (ι → K)` under `MinZeroSumSize w s₀`, any `wPair`-isotropic
    subspace `T ≤ H` satisfies `2 * finrank K T ≤ finrank K H + (|ι| / s₀)` (when `1 ≤ s₀`). -/
private lemma finrank_isotropic_in_subalgebra_with_zero_blocks {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀) (H : Subalgebra K (ι → K))
    {T : Submodule K (ι → K)} (hTH : T ≤ H.toSubmodule)
    (hiso : ∀ x ∈ T, ∀ y ∈ T, wPair w x y = 0) :
    2 * Module.finrank K T ≤ Module.finrank K H + Fintype.card ι / s₀ := by
  classical
  let Q := Quotient (subalgSetoid H)
  let proj : ι → Q := Quotient.mk (subalgSetoid H)
  let wQ : Q → K := fun c => ∑ a ∈ Finset.univ.filter (fun i : ι => proj i = c), w a
  let Q0 := Finset.univ.filter (fun c : Q => wQ c = 0)
  let Qpos := {c : Q // wQ c ≠ 0}
  have hQ0_bound : Q0.card ≤ Fintype.card ι / s₀ := by
    have hmul := zero_blocks_card_mul_le hw H
    exact Nat.le_div_iff_mul_le hs₀ |>.mpr hmul
  let toQ : H.toSubmodule →ₗ[K] (Q → K) :=
    { toFun := fun a c => Quotient.lift (fun i => a.1 i) (fun _ _ (hij : (subalgSetoid H).r _ _) => hij a.1 a.2) c
      map_add' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl
      map_smul' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl }
  have htoQ_inj : Function.Injective toQ := fun _ _ h => Subtype.ext (funext fun i => congr_fun h (proj i))
  have hpair_eq : ∀ a b : H.toSubmodule, wPair wQ (toQ a) (toQ b) = wPair w a.1 b.1 := fun a b => by
    unfold wPair
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [wQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hic : proj i = c := (Finset.mem_filter.mp hi).2
    rw [show toQ a c = a.1 i by rw [← hic]; rfl, show toQ b c = b.1 i by rw [← hic]; rfl]
  let T_in_H : Submodule K H.toSubmodule := T.comap H.toSubmodule.subtype
  let TQ : Submodule K (Q → K) := T_in_H.map toQ
  have hTQ_dim : Module.finrank K TQ = Module.finrank K T := by
    have hmap : T_in_H.map H.toSubmodule.subtype = T := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, T_in_H]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hTH hx⟩, hx, rfl⟩⟩
    exact (Submodule.equivMapOfInjective toQ htoQ_inj T_in_H).finrank_eq.symm.trans
      (hmap ▸ (Submodule.equivMapOfInjective H.toSubmodule.subtype Subtype.val_injective T_in_H).finrank_eq)
  have hTQ_iso : ∀ x ∈ TQ, ∀ y ∈ TQ, wPair wQ x y = 0 := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hpair_eq]
    exact hiso a.1 ha b.1 hb
  -- Restrict `TQ` to `Qpos`
  let resPos : (Q → K) →ₗ[K] (Qpos → K) := restrictLM Subtype.val
  let f : TQ →ₗ[K] (Qpos → K) := resPos.domRestrict TQ
  have hdim_f := LinearMap.finrank_range_add_finrank_ker f
  -- 1. `ker f` embeds into `Q0 → K`, so `finrank (ker f) ≤ Q0.card`.
  let toQ0 : LinearMap.ker f →ₗ[K] ({c : Q // wQ c = 0} → K) :=
    { toFun := fun v c => v.1.1 c.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htoQ0_inj : Function.Injective toQ0 := by
    intro v₁ v₂ h
    apply Subtype.ext; apply Subtype.ext; ext c
    by_cases hc : wQ c = 0
    · exact congr_fun h ⟨c, hc⟩
    · have hv1 : f v₁.1 ⟨c, hc⟩ = 0 := by
        have := LinearMap.mem_ker.mp v₁.2; rw [this]; rfl
      have hv2 : f v₂.1 ⟨c, hc⟩ = 0 := by
        have := LinearMap.mem_ker.mp v₂.2; rw [this]; rfl
      exact hv1.trans hv2.symm
  have hker_le : Module.finrank K (LinearMap.ker f) ≤ Q0.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective htoQ0_inj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h1
    exact h1
  -- 2. `range f` is isotropic for `wQpos := fun c => wQ c.1` on `Qpos → K`.
  let wQpos : Qpos → K := fun c => wQ c.1
  have hwQpos : ∀ c : Qpos, wQpos c ≠ 0 := fun c => c.2
  have hrange_iso : ∀ x ∈ LinearMap.range f, ∀ y ∈ LinearMap.range f, wPair wQpos x y = 0 := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩ _ ⟨⟨y, hy⟩, rfl⟩
    have hpair_pos : wPair wQpos (f ⟨x, hx⟩) (f ⟨y, hy⟩) = wPair wQ x y := by
      unfold wPair
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Q => wQ c ≠ 0)]
      have hz : ∑ c ∈ Finset.univ.filter (fun c : Q => ¬ wQ c ≠ 0), wQ c * x c * y c = 0 :=
        Finset.sum_eq_zero fun c hc => by
          have hc0 : wQ c = 0 := by simpa using (Finset.mem_filter.mp hc).2
          simp [hc0]
      rw [hz, add_zero]
      exact Finset.sum_bij (fun (c : Qpos) _ => c.1)
        (fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hpair_pos]
    exact hTQ_iso x hx y hy
  have hrange_half := finrank_isotropic_le_half hwQpos hrange_iso
  have hQ_sum : Fintype.card Qpos + Q0.card = Fintype.card Q := by
    have h1 : Fintype.card Qpos = (Finset.univ.filter (fun c : Q => wQ c ≠ 0)).card :=
      Fintype.card_subtype _
    have h2 : Q0.card = (Finset.univ.filter (fun c : Q => ¬ wQ c ≠ 0)).card := by
      congr 1; ext c; simp [Q0]
    rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hQ_eq : Module.finrank K H = Fintype.card Q := subalgebra_finrank_eq_card_quotient H
  rw [hQ_eq, ← hTQ_dim]
  omega

/-- Lower bound on `Wm := ⨆ j ∈ Icc 1 m, U^j` when `Wm` is `wPair`-isotropic under `MinZeroSumSize w s₀`:
    `m * finrank K U ≤ finrank K Wm + (m - 1) * (|ι| / s₀) + (m - 1)`. -/
private lemma finrank_Wm_lower_of_isotropic_minZeroSum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Infinite K] [Nonempty ι]
    {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {m : ℕ} (hm : 1 ≤ m)
    (hWm_iso : ∀ x ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j),
      ∀ y ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j), wPair w x y = 0) :
    m * Module.finrank K U ≤
      Module.finrank K ↥(⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) +
        (m - 1) * (Fintype.card ι / s₀) + (m - 1) := by
  let Wm : Submodule K (ι → K) := ⨆ j ∈ Finset.Icc 1 m, hadamardPow U j
  let K1 : Submodule K (ι → K) := Submodule.span K {(1 : ι → K)}
  have hU_le_Wm : U ≤ Wm := by
    rw [← hadamardPow_one U]
    exact le_iSup₂_of_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) le_rfl
  let Utilde : Submodule K (ι → K) := U ⊔ K1
  have hUm_eq : hadamardPow Utilde m = K1 ⊔ Wm := hadamardPow_sup_one U m hm
  let Sm := schurStab (hadamardPow Utilde m)
  have hSm_le : Sm.toSubmodule ≤ K1 ⊔ Wm := fun a ha => by
    have h := ha 1 (one_mem_hadamardPow
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) m)
    rwa [mul_one, hUm_eq] at h
  by_cases h1 : (1 : ι → K) ∈ Wm
  · -- Case 1: `1 ∈ Wm`, so `K1 ⊔ Wm = Wm` and `Sm ≤ Wm`.
    have hK1_le_Wm : K1 ≤ Wm := Submodule.span_le.mpr (by simpa using h1)
    have hUm_eq' : hadamardPow Utilde m = Wm := by
      rw [hUm_eq]; exact sup_eq_right.mpr hK1_le_Wm
    have hSm_le_Wm : Sm.toSubmodule ≤ Wm := fun a ha => by
      have h := hSm_le ha
      exact (sup_eq_right.mpr hK1_le_Wm) ▸ h
    have hSm_iso : ∀ x ∈ Sm.toSubmodule, ∀ y ∈ Sm.toSubmodule, wPair w x y = 0 :=
      fun x hx y hy => hWm_iso x (hSm_le_Wm hx) y (hSm_le_Wm hy)
    have hSm_bound : 2 * Module.finrank K Sm.toSubmodule ≤ Module.finrank K Sm + Fintype.card ι / s₀ :=
      finrank_isotropic_in_subalgebra_with_zero_blocks hs₀ hw Sm le_rfl hSm_iso
    have hSm_eq : Module.finrank K Sm.toSubmodule = Module.finrank K Sm := rfl
    rw [hSm_eq] at hSm_bound
    have hSm_le_div : Module.finrank K Sm ≤ Fintype.card ι / s₀ := by omega
    have hkneser : m * Module.finrank K Utilde ≤
        Module.finrank K (hadamardPow Utilde m) + (m - 1) * Module.finrank K Sm :=
      schur_kneser_iterated
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)) : (1 : ι → K) ∈ Utilde) m hm
    have hUtilde_le : Module.finrank K U ≤ Module.finrank K Utilde :=
      Submodule.finrank_mono le_sup_left
    have hUm_dim : Module.finrank K (hadamardPow Utilde m) = Module.finrank K Wm := by rw [hUm_eq']
    rw [hUm_dim] at hkneser
    have hmul_U : m * Module.finrank K U ≤ m * Module.finrank K Utilde :=
      Nat.mul_le_mul_left m hUtilde_le
    have hmul_Sm : (m - 1) * Module.finrank K Sm ≤ (m - 1) * (Fintype.card ι / s₀) :=
      Nat.mul_le_mul_left (m - 1) hSm_le_div
    exact le_trans (le_trans hmul_U hkneser) (by exact Nat.le_trans (Nat.add_le_add_left hmul_Sm _) (Nat.le_add_right _ _))
  · -- Case 2: `1 ∉ Wm`, so `1 ∉ U` as well.
    have hUtilde_dim : Module.finrank K Utilde = Module.finrank K U + 1 :=
      finrank_sup_span_one_of_notMem' U (fun h => h1 (hU_le_Wm h))
    have hUm_dim : Module.finrank K (hadamardPow Utilde m) = 1 + Module.finrank K Wm := by
      rw [hUm_eq, sup_comm, finrank_sup_span_one_of_notMem' Wm h1]; omega
    have hkneser : m * (Module.finrank K U + 1) ≤ (1 + Module.finrank K Wm) + (m - 1) * Module.finrank K Sm := by
      have h := schur_kneser_iterated
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)) : (1 : ι → K) ∈ Utilde) m hm
      rwa [hUtilde_dim, hUm_dim] at h
    let T : Submodule K (ι → K) := Sm.toSubmodule ⊓ Wm
    have hT_codim : Module.finrank K Sm ≤ Module.finrank K T + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Sm.toSubmodule Wm
      have hsup_dim : Module.finrank K ↥(Sm.toSubmodule ⊔ Wm) ≤ 1 + Module.finrank K Wm := by
        have := Submodule.finrank_mono (sup_le hSm_le le_sup_right)
        rw [← hUm_eq, hUm_dim] at this; exact this
      change Module.finrank K ↥(Sm.toSubmodule ⊔ Wm) + Module.finrank K T =
        Module.finrank K Sm + Module.finrank K Wm at h
      omega
    have hT_bound : 2 * Module.finrank K T ≤ Module.finrank K Sm + Fintype.card ι / s₀ :=
      finrank_isotropic_in_subalgebra_with_zero_blocks hs₀ hw Sm inf_le_left
        (fun x hx y hy => hWm_iso x hx.2 y hy.2)
    have hSm_le_bound : Module.finrank K Sm ≤ Fintype.card ι / s₀ + 2 := by omega
    have hmul_le : (m - 1) * Module.finrank K Sm ≤ (m - 1) * (Fintype.card ι / s₀ + 2) :=
      Nat.mul_le_mul_left (m - 1) hSm_le_bound
    have hdist1 : m * (Module.finrank K U + 1) = m * Module.finrank K U + m := by ring
    have hdist2 : (m - 1) * (Fintype.card ι / s₀ + 2) = (m - 1) * (Fintype.card ι / s₀) + 2 * (m - 1) := by ring
    change m * Module.finrank K U ≤ Module.finrank K Wm + (m - 1) * (Fintype.card ι / s₀) + (m - 1)
    have hstep1 : m * (Module.finrank K U + 1) ≤ (1 + Module.finrank K Wm) + (m - 1) * (Fintype.card ι / s₀ + 2) :=
      le_trans hkneser (Nat.add_le_add_left hmul_le _)
    rw [hdist1, hdist2] at hstep1
    omega

/-- Even-degree bound (`k = 2m`) over an infinite field under `MinZeroSumSize w s₀`. -/
private theorem weighted_fermat_N_div_2m_minZeroSum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Infinite K] {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {m : ℕ} (hm : 2 ≤ m)
    (horth : ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    m * Module.finrank K U ≤ Fintype.card ι / 2 + (m - 1) * (Fintype.card ι / s₀) + (m - 1) := by
  classical
  by_cases hι : IsEmpty ι
  · rw [Module.finrank_zero_of_subsingleton (M := U), mul_zero]; omega
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hWm_iso := wPair_iSup_Icc_eq_zero' w U horth
  have hWm_dim := finrank_isotropic_le_half hw.1 hWm_iso
  have hlow := finrank_Wm_lower_of_isotropic_minZeroSum hs₀ hw U (by omega) hWm_iso
  omega

/-- Odd-degree bound (`k = 2m + 1`) over an infinite field under `MinZeroSumSize w s₀`. -/
private theorem weighted_fermat_N_div_odd_minZeroSum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Infinite K] {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {m : ℕ} (hm : 1 ≤ m)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ 2 * m + 1 →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    (2 * m + 1) * Module.finrank K U ≤
      Fintype.card ι + (2 * m - 1) * (Fintype.card ι / s₀) + 2 * (m - 1) := by
  classical
  let ι' := {a : ι // ∃ u ∈ U, u a ≠ 0}
  let res : (ι → K) →ₗ[K] (ι' → K) := restrictLM Subtype.val
  let U' : Submodule K (ι' → K) := U.map res
  let w' : ι' → K := fun a => w a.1
  have hdimU' : Module.finrank K U' = Module.finrank K U := by
    have hinj : Function.Injective (res.domRestrict U) := fun u₁ u₂ h => Subtype.ext <| funext fun a => by
      by_cases ha : ∃ u ∈ U, u a ≠ 0
      · exact congr_fun h ⟨a, ha⟩
      · push Not at ha; rw [ha u₁.1 u₁.2, ha u₂.1 u₂.2]
    have h1 := LinearMap.finrank_range_of_inj hinj
    rwa [show LinearMap.range (res.domRestrict U) = U' by ext v; simp [U', Submodule.mem_map]] at h1
  by_cases hι' : IsEmpty ι'
  · rw [← hdimU', Module.finrank_zero_of_subsingleton (M := U'), mul_zero]; omega
  have : Nonempty ι' := not_isEmpty_iff.mp hι'
  have hU'_full : HasFullSupport U' := fun a => let ⟨u, hu, hua⟩ := a.2; ⟨res u, ⟨u, hu, rfl⟩, hua⟩
  have hw' : MinZeroSumSize w' s₀ := minZeroSumSize_sub hw ⟨Subtype.val, Subtype.val_injective⟩
  have hU_vanish : ∀ r : ℕ, 1 ≤ r → ∀ x ∈ hadamardPow U r, ∀ a : ι, (¬ ∃ u ∈ U, u a ≠ 0) → x a = 0 := by
    intro r hr; induction r with
    | zero => omega
    | succ r _ =>
      intro x hx a hna
      cases r with
      | zero => rw [hadamardPow_one] at hx; push Not at hna; exact hna x hx
      | succ r' =>
        refine Submodule.span_induction (p := fun v _ => v a = 0)
          (by rintro _ ⟨_, _, u, hu, rfl⟩; push Not at hna; simp [hna u hu])
          rfl (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ hv => by simp [hv]) hx
  have horth' : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ 2 * m + 1 →
      ∀ x ∈ hadamardPow U' i, ∀ y ∈ hadamardPow U' j, wPair w' x y = 0 := by
    intro i j hi hj hij x hx y hy
    rw [hadamardPow_map_restrict Subtype.val U i hi] at hx
    rw [hadamardPow_map_restrict Subtype.val U j hj] at hy
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hres : wPair w' (res x₀) (res y₀) = wPair w x₀ y₀ := by
      unfold wPair
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ι => ∃ u ∈ U, u a ≠ 0)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a : ι => ¬ ∃ u ∈ U, u a ≠ 0), w a * x₀ a * y₀ a = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [hU_vanish i hi x₀ hx₀ a (Finset.mem_filter.mp ha).2]
      rw [hz, add_zero]
      exact Finset.sum_bij (fun (a : ι') _ => a.1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hres]; exact horth i j hi hj hij x₀ hx₀ y₀ hy₀
  have h_one_perp : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * m + 1 → ∀ z ∈ hadamardPow U' r, wPair w' z 1 = 0 := by
    intro r hr hrm z hz
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Submodule.span_induction (p := fun v _ => wPair w' v 1 = 0)
      (by rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [show wPair w' (x * y) 1 = wPair w' x y from Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]]
          rw [← hadamardPow_one U'] at hy
          exact horth' r' 1 (by omega) le_rfl (by omega) x hx y hy)
      (by simp [wPair])
      (fun a b _ _ ha hb => by rw [wPair_add_left', ha, hb, add_zero])
      (fun c a _ ha => by rw [wPair_smul_left', ha, mul_zero]) hz
  let Wm : Submodule K (ι' → K) := ⨆ j ∈ Finset.Icc 1 m, hadamardPow U' j
  let Y : Submodule K (ι' → K) := hadamardProd Wm U'
  have hU'_le_Wm : U' ≤ Wm := by
    rw [← hadamardPow_one U']; exact le_iSup₂_of_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) le_rfl
  have hWm_full : HasFullSupport Wm := fun a => let ⟨u, hu, hua⟩ := hU'_full a; ⟨u, hU'_le_Wm hu, hua⟩
  have hY_le : Y ≤ ⨆ j ∈ Finset.Icc 2 (m + 1), hadamardPow U' j :=
    Submodule.span_le.mpr fun _ ⟨_, hv, _, hu, h⟩ => h ▸ mul_mem_iSup_hadamardPow' U' hv hu
  have hY_perp_Wm : ∀ z ∈ Y, ∀ y ∈ Wm, wPair w' z y = 0 := fun z hz y hy =>
    wPair_iSup_Icc_eq_zero' w' U' (fun i j hi₁ hi₂ hj₁ hj₂ => horth' i j (by omega) hj₁ (by omega))
      z (hY_le hz) y hy
  have h2m_perp_one : ∀ r_max ≤ 2 * m + 1,
      ∀ z ∈ (⨆ j ∈ Finset.Icc 2 r_max, hadamardPow U' j), wPair w' z 1 = 0 := fun r_max hr z hz => by
    have hle : (⨆ j ∈ Finset.Icc 2 r_max, hadamardPow U' j) ≤
        wPerp w' (Submodule.span K {(1 : ι' → K)}) :=
      iSup₂_le fun j hj v hv t ht => by
        rcases Submodule.mem_span_singleton.mp ht with ⟨c, rfl⟩
        simp only [Finset.mem_Icc] at hj
        rw [wPair_smul_right', h_one_perp j hj.1 (by omega) v hv, mul_zero]
    exact hle hz 1 (Submodule.subset_span (Set.mem_singleton _))
  let S := schurStab Y
  let Q := Quotient (subalgSetoid S)
  let proj : ι' → Q := Quotient.mk (subalgSetoid S)
  let wQ : Q → K := fun c => ∑ a ∈ Finset.univ.filter (fun i : ι' => proj i = c), w' a
  have hkneser_Y : Module.finrank K Wm + Module.finrank K U' ≤ Module.finrank K Y + Fintype.card Q := by
    have hk := schur_kneser_full_support hWm_full hU'_full
    rw [subalgebra_finrank_eq_card_quotient S] at hk; omega
  have hblock : ∀ c : Q,
      Module.finrank K (Y.map (restrictLM (Subtype.val : {a : ι' // proj a = c} → ι'))) +
      Module.finrank K (Wm.map (restrictLM (Subtype.val : {a : ι' // proj a = c} → ι'))) +
      (if wQ c ≠ 0 then 1 else 0) ≤
      Fintype.card {a : ι' // proj a = c} := by
    intro c
    let Bc := {a : ι' // proj a = c}
    let res_c : (ι' → K) →ₗ[K] (Bc → K) := restrictLM Subtype.val
    let wc : Bc → K := fun a => w' a.1
    let ec : ι' → K := blockIndicator S c
    have hecS : ec ∈ S := blockIndicator_mem S c
    obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep c
    have : Nonempty Bc := ⟨⟨a₀, ha₀⟩⟩
    have hpair_ec : ∀ z y : ι' → K, wPair wc (res_c z) (res_c y) = wPair w' (ec * z) y := fun z y => by
      unfold wPair
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ι' => proj a = c)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a : ι' => ¬ proj a = c), w' a * (ec * z) a * y a = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [ec, blockIndicator, proj, (Finset.mem_filter.mp ha).2]
      rw [hz, add_zero]
      exact Finset.sum_bij (fun (a : Bc) _ => a.1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ => by have ha2 : Quotient.mk (subalgSetoid S) a.1 = c := a.2
                       simp [wc, res_c, restrictLM, ec, blockIndicator, ha2])
    by_cases hwc : wQ c ≠ 0
    · simp only [hwc, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1_not_Wc : (1 : Bc → K) ∉ Wm.map res_c := by
        rintro ⟨u, huWm, hu1⟩
        have hec_eq : ec = ec * (u * u) := funext fun a => by
          by_cases ha : proj a = c
          · have hua : u a = 1 := congr_fun hu1 ⟨a, ha⟩
            simp [ec, blockIndicator, proj, ha, hua]
          · simp [ec, blockIndicator, proj, ha]
        have hec_mem : ec * (u * u) ∈ ⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j := by
          have hle_u : Wm ≤ Submodule.comap ((LinearMap.mulLeft K ec).comp (LinearMap.mulLeft K u))
              (⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j) :=
            iSup₂_le fun r hr y hy => by
              simp only [Finset.mem_Icc] at hr
              have hmono : (⨆ j ∈ Finset.Icc 2 (m + r), hadamardPow U' j) ≤
                  ⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j :=
                iSup₂_le fun j hj => by
                  simp only [Finset.mem_Icc] at hj
                  exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩) le_rfl
              exact hmono (schurStab_WmU_mul_mem' U' m hm hecS r hr.1 u huWm y hy)
          exact hle_u huWm
        have hsum0 : wPair w' ec 1 = 0 := h2m_perp_one (2 * m) (by omega) ec (hec_eq ▸ hec_mem)
        have hsum_eq : wPair w' ec 1 = wQ c := by
          rw [show wPair w' ec 1 = wPair wc (res_c 1) (res_c 1) by rw [hpair_ec, mul_one]]
          exact Finset.sum_bij (fun (a : Bc) _ => a.1) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => by simp [wc, res_c, restrictLM])
        exact hwc (hsum_eq ▸ hsum0)
      have horth_c : ∀ x ∈ Y.map res_c, ∀ y ∈ Wm.map res_c ⊔ Submodule.span K {(1 : Bc → K)},
          wPair wc x y = 0 := by
        rintro _ ⟨z, hzY, rfl⟩ y hy
        rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, huWm, rfl⟩, v, hvK1, rfl⟩
        rcases Submodule.mem_span_singleton.mp hvK1 with ⟨α, rfl⟩
        rw [wPair_add_right', wPair_smul_right', hpair_ec z u, hY_perp_Wm (ec * z) (hecS z hzY) u huWm,
          show (1 : Bc → K) = res_c 1 from rfl, hpair_ec z 1,
          h2m_perp_one (m + 1) (by omega) (ec * z) (hY_le (hecS z hzY)), mul_zero, add_zero]
      have hle := finrank_add_le_of_wPair_eq_zero (fun (a : Bc) => hw'.1 a.1) horth_c
      rwa [finrank_sup_span_one_of_notMem' (Wm.map res_c) h1_not_Wc] at hle
    · simp only [hwc, ↓reduceIte, add_zero]
      have horth_c : ∀ x ∈ Y.map res_c, ∀ y ∈ Wm.map res_c, wPair wc x y = 0 := by
        rintro _ ⟨z, hzY, rfl⟩ _ ⟨u, huWm, rfl⟩
        rw [hpair_ec z u, hY_perp_Wm (ec * z) (hecS z hzY) u huWm]
      exact finrank_add_le_of_wPair_eq_zero (fun (a : Bc) => hw'.1 a.1) horth_c
  have hQ0_le : (Finset.univ.filter (fun c : Q => wQ c = 0)).card ≤ Fintype.card ι' / s₀ := by
    have hmul := zero_blocks_card_mul_le hw' S
    exact Nat.le_div_iff_mul_le hs₀ |>.mpr hmul
  have h2Wm_U' : 2 * Module.finrank K Wm + Module.finrank K U' ≤ Fintype.card ι + Fintype.card ι / s₀ := by
    have h1 := finrank_le_sum_block_projections proj Y
    have h2' := finrank_le_sum_block_projections proj Wm
    have h3' := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hblock c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3'
    have hcard_sum : ∑ c : Q, Fintype.card {a : ι' // proj a = c} = Fintype.card ι' := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun ⟨_, a⟩ => a.1, fun a => ⟨proj a, ⟨a, rfl⟩⟩,
         fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl, fun _ => rfl⟩
    have hpos_sum : ∑ c : Q, (if wQ c ≠ 0 then (1 : ℕ) else 0) +
        (Finset.univ.filter (fun c : Q => wQ c = 0)).card = Fintype.card Q := by
      have h1_eq : ∑ c : Q, (if wQ c ≠ 0 then (1 : ℕ) else 0) =
          (Finset.univ.filter (fun c : Q => wQ c ≠ 0)).card := by
        simp [Finset.card_filter]
      have h2_eq : (Finset.univ.filter (fun c : Q => wQ c = 0)).card =
          (Finset.univ.filter (fun c : Q => ¬ wQ c ≠ 0)).card := by
        congr 1; ext c; simp
      rw [h1_eq, h2_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hcard_le : Fintype.card ι' ≤ Fintype.card ι := Fintype.card_subtype_le _
    have hdiv_le : Fintype.card ι' / s₀ ≤ Fintype.card ι / s₀ := Nat.div_le_div_right hcard_le
    omega
  have hWm_iso := wPair_iSup_Icc_eq_zero' w' U' (a₁ := 1) (b₁ := m) (a₂ := 1) (b₂ := m)
    fun i j hi₁ hi₂ hj₁ hj₂ => horth' i j hi₁ hj₁ (by omega)
  have hWm_lower : m * Module.finrank K U' ≤ Module.finrank K Wm + (m - 1) * (Fintype.card ι' / s₀) + (m - 1) :=
    finrank_Wm_lower_of_isotropic_minZeroSum hs₀ hw' U' hm hWm_iso
  have hcard_le : Fintype.card ι' ≤ Fintype.card ι := Fintype.card_subtype_le _
  have hdiv_le : Fintype.card ι' / s₀ ≤ Fintype.card ι / s₀ := Nat.div_le_div_right hcard_le
  have hmul_div : 2 * ((m - 1) * (Fintype.card ι' / s₀)) + Fintype.card ι / s₀ ≤
      (2 * m - 1) * (Fintype.card ι / s₀) := by
    calc 2 * ((m - 1) * (Fintype.card ι' / s₀)) + Fintype.card ι / s₀
        ≤ 2 * ((m - 1) * (Fintype.card ι / s₀)) + Fintype.card ι / s₀ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (m - 1) hdiv_le)) _
      _ = (2 * (m - 1) + 1) * (Fintype.card ι / s₀) := by ring
      _ = (2 * m - 1) * (Fintype.card ι / s₀) := by rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  rw [← hdimU']
  have hring1 : (2 * m + 1) * Module.finrank K U' = 2 * (m * Module.finrank K U') + Module.finrank K U' := by ring
  omega

private theorem weighted_fermat_N_div_k_minZeroSum_inf {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Infinite K] {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    k * Module.finrank K U ≤
      Fintype.card ι + (k - 2) * (Fintype.card ι / s₀) + (k - 2) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · by_cases hm1 : m = 1
    · subst hm1
      have hiso : ∀ x ∈ U, ∀ y ∈ U, wPair w x y = 0 := fun x hx y hy => by
        rw [← hadamardPow_one U] at hx hy; exact horth 1 1 le_rfl le_rfl (by omega) x hx y hy
      have h2 := finrank_isotropic_le_half hw.1 hiso
      omega
    · have h2m := weighted_fermat_N_div_2m_minZeroSum hs₀ hw U (m := m) (by omega)
        fun i j hi him hj hjm x hx y hy => horth i j hi hj (by omega) x hx y hy
      have h1 : (m + m) * Module.finrank K U = 2 * (m * Module.finrank K U) := by ring
      have h2 : 2 * ((m - 1) * (Fintype.card ι / s₀)) = (m + m - 2) * (Fintype.card ι / s₀) := by
        rw [← mul_assoc, show 2 * (m - 1) = m + m - 2 by omega]
      have h3 : 2 * (m - 1) = m + m - 2 := by omega
      omega
  · have hodd := weighted_fermat_N_div_odd_minZeroSum hs₀ hw U (m := m) (by omega) horth
    have h1 : 2 * m + 1 - 2 = 2 * m - 1 := by omega
    rw [h1]
    omega

end ZeroBlockBounds

section PublicTheorems

/-- **Theorem 2A (Arbitrary-Field Quantitative Defect Bound under `MinZeroSumSize w s₀`)**:
    Over **any** field `K` (including all finite fields `𝔽_q`), if `w : ι → K` satisfies
    `MinZeroSumSize w s₀` (`1 ≤ s₀`), and `U ≤ (ι → K)` satisfies multilinear orthogonality
    `⟨U^i, U^j⟩_w = 0` (`1 ≤ i, j`, `i + j ≤ k`), then
      `k * finrank K U ≤ |ι| + (k - 2) * (|ι| / s₀) + (k - 2)`. -/
theorem weighted_fermat_N_div_k_minZeroSum_general [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → K} {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (hw : MinZeroSumSize w s₀)
    (U : Submodule K (ι → K)) {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    k * Module.finrank K U ≤
      Fintype.card ι + (k - 2) * (Fintype.card ι / s₀) + (k - 2) := by
  let : Infinite (RatFunc K) := infinite_ratFunc K
  let φ : K →+* RatFunc K := RatFunc.C
  have hwL : MinZeroSumSize (fun a => φ (w a)) s₀ := minZeroSumSize_map φ hw
  let UL := extendSubmodule φ U
  have horthL := hadamardPow_extendSubmodule_orth φ w U k horth
  have hbound := weighted_fermat_N_div_k_minZeroSum_inf hs₀ hwL UL hk horthL
  rwa [finrank_extendSubmodule φ U] at hbound

/-- **Theorem 2B (Unweighted Higher-Order Self-Orthogonal Codes over `𝔽_q`, `p > k`)**:
    Over any finite field `K` of characteristic `p > k`, any unweighted `k`-power-sum
    self-orthogonal linear code `U ≤ (ι → K)` (`∑ a, (x a)^j = 0` for all `x ∈ U`, `2 ≤ j ≤ k`)
    unconditionally satisfies
      `k * finrank K U ≤ |ι| + (k - 2) * (|ι| / p) + (k - 2)`. -/
theorem higher_order_self_orthogonal_code_bound_unweighted [Field K] [Fintype ι] [DecidableEq ι]
    (U : Submodule K (ι → K)) {k : ℕ} (hk : 2 ≤ k) (hp : k < ringChar K)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, (x a) ^ j = 0) :
    k * Module.finrank K U ≤
      Fintype.card ι + (k - 2) * (Fintype.card ι / ringChar K) + (k - 2) := by
  have hfact : (Nat.factorial k : K) ≠ 0 := by
    intro hzero
    rw [ringChar.spec] at hzero
    have : NeZero (ringChar K) := ⟨by omega⟩
    have hprime : Nat.Prime (ringChar K) := (CharP.char_is_prime_of_pos K (ringChar K)).out
    exact absurd ((Nat.Prime.dvd_factorial hprime).mp hzero) (by omega)
  have hw : MinZeroSumSize (fun _ : ι => (1 : K)) (ringChar K) :=
    minZeroSumSize_unweighted (by omega)
  have hpow' : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, (1 : K) * (x a) ^ j = 0 := by
    intro j hj hjk x hx; simpa using hpow j hj hjk x hx
  exact weighted_fermat_N_div_k_minZeroSum_general (by omega) hw U hk
    (polarize_fermat_k_of_factorial_ne_zero (fun _ => 1) U k hfact hpow')

end PublicTheorems

end FiniteFieldFermat
