/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib

/-!
# Rank-Metric $q$-Analogue: MRD Frobenius Expansion and Higher-Order Gabidulin Rigidity (Conjecture C)

This module proves **Conjecture C** in full generality for **any** field `L`,
**any** field automorphism `σ : L ≃+* L`, and **any** base field `F` embedded
as the fixed field of `σ` (in particular `L = 𝔽_{q^m}`, `F = 𝔽_q`, `σ(x) = x^q`):

1. `rankWeight F v`: the `F`-rank weight `finrank F (span F (Set.range v))` of `v : ι → L`.
   `IsMRD F C`: every nonzero `v ∈ C` satisfies `|ι| - dim_L C + 1 ≤ rankWeight F v`.
2. `finrank_ker_sigmaPoly_le`:
   For any `σ`-linear operator `P(x) = ∑ j : Fin (m + 1), c j * σ^[j] x` with `c m ≠ 0`,
   the `F`-dimension of `ker P` is at most `m` (proved via the logarithmic difference
   `Δ_{x₀}(x) = σ(x / x₀) - x / x₀`, without Moore determinants).
3. `linearIndependent_sigma_iter_of_rank_ge`:
   If `d ≤ rankWeight F g`, then `g, g^{[1]}, ..., g^{[d-1]}` are `L`-linearly independent.
4. `frobenius_shift_compact_eq_gabidulin` (**Theorem 9A: $q$-Analogue of `shift_compact_mds_eq_grs`**):
   If `C ≤ (ι → L)` has `d = dim_L C ≥ 1`, every nonzero `v ∈ C` has `d ≤ rankWeight F v`,
   and `d - 1 ≤ dim_L (C ⊓ C^{[1]})`, then there exists `g ∈ C \ {0}` such that
     `C = span_L { g^{[j]} | 0 ≤ j < d } = Gab_d(g)`.
5. `rankWeight_le_finrank_of_sigma_invariant` (**Galois Descent Bound**):
   Every `σ`-invariant subspace `W ≤ (ι → L)` (`W^{[1]} = W`) satisfies
   `rankWeight F v ≤ dim_L W` for all `v ∈ W`.
6. `mrd_frobenius_expansion_lower_bound` (**Theorem 9B: Higher-Order MRD Frobenius Expansion**):
   For every MRD code `C ≤ (ι → L)` of dimension `d ≥ 1` and every `k ≥ 1`,
     `min (|ι| - d + 1) (d + k - 1) ≤ dim_L (⨆ j < k, C^{[j]})`.
7. `higher_order_critical_mrd_eq_gabidulin` (**Theorem 9C: Higher-Order $k$-Step Gabidulin Rigidity**):
   For any `k ≥ 2` and any MRD code `C` of dimension `d ≥ 1` with `2 * d + k - 1 ≤ |ι|`,
   the critical expansion bound `dim_L (⨆ j < k, C^{[j]}) ≤ d + k - 1` forces
   `dim_L (C ⊓ C^{[1]}) = d - 1` and hence `C = Gab_d(g)` for some `g ∈ C \ {0}`.
-/

noncomputable section

namespace FiniteFieldFermat

section SigmaBasics

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L]

/-- The `F`-rank weight of a vector `v : ι → L`: the `F`-dimension of the span of its entries. -/
def rankWeight (F : Type*) [Field F] {L ι : Type*} [Field L] [Algebra F L] (v : ι → L) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range v))

/-- A linear code `C ≤ (ι → L)` is MRD (Maximum Rank Distance) over `F` if every nonzero
    codeword `v ∈ C` has `F`-rank weight at least `|ι| - dim_L C + 1`. -/
def IsMRD (F : Type*) [Field F] {L ι : Type*} [Field L] [Algebra F L] [Fintype ι]
    (C : Submodule L (ι → L)) : Prop :=
  ∀ v ∈ C, v ≠ 0 → Fintype.card ι - Module.finrank L C + 1 ≤ rankWeight F v

/-- Componentwise application of a ring automorphism `σ : L ≃+* L` to a vector `v : ι → L`. -/
def vecTwist (σ : L ≃+* L) (v : ι → L) : ι → L := fun a => σ (v a)

/-- The `σ`-twist `C^{[1]} = { σ ∘ v | v ∈ C }` of an `L`-submodule `C ≤ (ι → L)`. -/
def codeTwist (σ : L ≃+* L) (C : Submodule L (ι → L)) : Submodule L (ι → L) where
  carrier := vecTwist σ '' (C : Set (ι → L))
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, C.add_mem hu hv, ?_⟩
    ext a; simp [vecTwist, map_add]
  zero_mem' := ⟨0, C.zero_mem, by ext a; simp [vecTwist]⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨σ.symm c • u, C.smul_mem (σ.symm c) hu, ?_⟩
    ext a; simp [vecTwist, map_mul]

/-- The `j`-th iterated `σ`-twist `C^{[j]}` of `C`. -/
def codeTwistPow (σ : L ≃+* L) (j : ℕ) (C : Submodule L (ι → L)) : Submodule L (ι → L) :=
  codeTwist (σ ^ j) C

/-- The `k`-step Frobenius expansion `⨆ j < k, C^{[j]}`. -/
def frobeniusExpansion (σ : L ≃+* L) (k : ℕ) (C : Submodule L (ι → L)) : Submodule L (ι → L) :=
  ⨆ j ∈ Finset.range k, codeTwistPow σ j C

lemma mem_codeTwist {σ : L ≃+* L} {C : Submodule L (ι → L)} {w : ι → L} :
    w ∈ codeTwist σ C ↔ ∃ v ∈ C, vecTwist σ v = w := Iff.rfl

lemma mem_codeTwist_symm {σ : L ≃+* L} {C : Submodule L (ι → L)} {w : ι → L} :
    w ∈ codeTwist σ C ↔ vecTwist σ.symm w ∈ C := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have : vecTwist σ.symm (vecTwist σ v) = v := by ext a; simp [vecTwist]
    rwa [this]
  · intro hw
    exact ⟨vecTwist σ.symm w, hw, by ext a; simp [vecTwist]⟩

lemma codeTwist_mono {σ : L ≃+* L} {C₁ C₂ : Submodule L (ι → L)} (h : C₁ ≤ C₂) :
    codeTwist σ C₁ ≤ codeTwist σ C₂ := by
  rintro _ ⟨v, hv, rfl⟩; exact ⟨v, h hv, rfl⟩

lemma codeTwist_sup {σ : L ≃+* L} (C₁ C₂ : Submodule L (ι → L)) :
    codeTwist σ (C₁ ⊔ C₂) = codeTwist σ C₁ ⊔ codeTwist σ C₂ := by
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    have heq : vecTwist σ (u + v) = vecTwist σ u + vecTwist σ v := by ext a; simp [vecTwist]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨u, hu, rfl⟩) (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
  · exact sup_le (codeTwist_mono le_sup_left) (codeTwist_mono le_sup_right)

lemma vecTwist_one (v : ι → L) : vecTwist (1 : L ≃+* L) v = v := rfl

lemma codeTwist_one (C : Submodule L (ι → L)) : codeTwist (1 : L ≃+* L) C = C := by
  ext w; simp [mem_codeTwist, vecTwist_one]

lemma codeTwist_mul (σ τ : L ≃+* L) (C : Submodule L (ι → L)) :
    codeTwist (σ * τ) C = codeTwist σ (codeTwist τ C) := by
  ext w
  simp only [mem_codeTwist]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨vecTwist τ v, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩

lemma ringEquiv_pow_succ_apply (σ : L ≃+* L) (k : ℕ) (x : L) :
    (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
  rw [pow_succ']; rfl

lemma ringEquiv_pow_succ_apply' (σ : L ≃+* L) (k : ℕ) (x : L) :
    (σ ^ (k + 1)) x = (σ ^ k) (σ x) := by
  rw [pow_succ]; rfl

lemma frobeniusExpansion_one (σ : L ≃+* L) (C : Submodule L (ι → L)) :
    frobeniusExpansion σ 1 C = C := by
  simp only [frobeniusExpansion, Finset.range_one, Finset.mem_singleton, iSup_iSup_eq_left,
    codeTwistPow, pow_zero, codeTwist_one]

lemma frobeniusExpansion_succ (σ : L ≃+* L) (m : ℕ) (hm : 1 ≤ m) (C : Submodule L (ι → L)) :
    frobeniusExpansion σ (m + 1) C =
      frobeniusExpansion σ m C ⊔ codeTwist σ (frobeniusExpansion σ m C) := by
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    simp only [Finset.mem_range] at hj
    cases j with
    | zero =>
      exact le_sup_of_le_left (le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl)
    | succ j' =>
      have htw : codeTwistPow σ (j' + 1) C = codeTwist σ (codeTwistPow σ j' C) := by
        simp only [codeTwistPow, pow_succ', codeTwist_mul]
      rw [htw]
      exact le_sup_of_le_right (codeTwist_mono (le_iSup₂_of_le j' (Finset.mem_range.mpr (by omega)) le_rfl))
  · refine sup_le ?_ ?_
    · exact iSup₂_le fun j hj => le_iSup₂_of_le j
        (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega)) le_rfl
    · rintro _ ⟨w, hw, rfl⟩
      have hle_img : frobeniusExpansion σ m C ≤ codeTwist σ.symm (frobeniusExpansion σ (m + 1) C) := by
        refine iSup₂_le fun j hj => ?_
        simp only [Finset.mem_range] at hj
        intro x hx
        rw [mem_codeTwist_symm]
        have hx' : vecTwist σ x ∈ codeTwistPow σ (j + 1) C := by
          have htw : codeTwistPow σ (j + 1) C = codeTwist σ (codeTwistPow σ j C) := by
            simp only [codeTwistPow, pow_succ', codeTwist_mul]
          rw [htw]; exact ⟨x, hx, rfl⟩
        have hle_j : codeTwistPow σ (j + 1) C ≤ frobeniusExpansion σ (m + 1) C :=
          le_iSup₂_of_le (j + 1) (Finset.mem_range.mpr (by omega)) le_rfl
        have hmem : vecTwist σ x ∈ frobeniusExpansion σ (m + 1) C := hle_j hx'
        simpa [vecTwist] using hmem
      have h1 := hle_img hw
      rw [mem_codeTwist_symm] at h1
      simpa [vecTwist] using h1

/-- `codeTwist σ C` has the same `L`-dimension as `C`. -/
lemma finrank_codeTwist [Fintype ι] (σ : L ≃+* L) (C : Submodule L (ι → L)) :
    Module.finrank L (codeTwist σ C) = Module.finrank L C := by
  let b := Module.finBasis L C
  let d := Module.finrank L C
  let f : Fin d → codeTwist σ C := fun i => ⟨vecTwist σ (b i).1, ⟨(b i).1, (b i).2, rfl⟩⟩
  have hli : LinearIndependent L f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ i : Fin d, σ.symm (c i) • b i = 0 := by
      apply Subtype.ext; ext a
      have hpt := congr_fun (congr_arg Subtype.val hc) a
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, f, vecTwist, Submodule.coe_zero, Pi.zero_apply] at hpt ⊢
      have hmap := congr_arg σ.symm hpt
      simp only [map_sum, map_mul, RingEquiv.symm_apply_apply, map_zero] at hmap
      exact hmap
    intro i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => σ.symm (c j)) hsum i
    have := congr_arg σ hi
    simpa using this
  have hsp : ⊤ ≤ Submodule.span L (Set.range f) := by
    intro ⟨w, hw⟩ _
    rcases hw with ⟨v, hvC, rfl⟩
    have hrepr := (b.sum_repr ⟨v, hvC⟩).symm
    have heq : (⟨vecTwist σ v, ⟨v, hvC, rfl⟩⟩ : codeTwist σ C) =
        ∑ i : Fin d, σ (b.repr ⟨v, hvC⟩ i) • f i := by
      apply Subtype.ext; ext a
      have hv_pt : v a = ∑ i : Fin d, b.repr ⟨v, hvC⟩ i * (b i).1 a := by
        have := congr_fun (congr_arg Subtype.val hrepr) a
        simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul] using this
      simp only [vecTwist, hv_pt, map_sum, map_mul, Submodule.coe_sum, Finset.sum_apply,
        SetLike.val_smul, Pi.smul_apply, smul_eq_mul, f]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' := Module.Basis.mk hli hsp
  simpa [d] using Module.finrank_eq_card_basis b'

end SigmaBasics

section SigmaLinearIndependence

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Evaluation of a `σ`-linear operator `P(x) = ∑ j : Fin (m + 1), c j * (σ ^ j) x`. -/
def evalSigmaOp (σ : L ≃+* L) {m : ℕ} (c : Fin (m + 1) → L) (x : L) : L :=
  ∑ j : Fin (m + 1), c j * (σ ^ j.1) x

/-- Kernel of `evalSigmaOp σ c` as an `F`-submodule of `L` (when `σ` fixes `F`). -/
def sigmaOpKer (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (σ : L ≃+* L) (hfixF : ∀ a : F, σ (algebraMap F L a) = algebraMap F L a)
    {m : ℕ} (c : Fin (m + 1) → L) : Submodule F L where
  carrier := {x : L | evalSigmaOp σ c x = 0}
  add_mem' := fun {x y} hx hy => by
    change evalSigmaOp σ c x = 0 at hx
    change evalSigmaOp σ c y = 0 at hy
    change evalSigmaOp σ c (x + y) = 0
    simp only [evalSigmaOp, map_add, mul_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  zero_mem' := by
    change evalSigmaOp σ c 0 = 0
    simp [evalSigmaOp]
  smul_mem' := fun a {x} hx => by
    change evalSigmaOp σ c x = 0 at hx
    change evalSigmaOp σ c (a • x) = 0
    have hpow : ∀ k : ℕ, (σ ^ k) (algebraMap F L a) = algebraMap F L a := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ringEquiv_pow_succ_apply, ih, hfixF]
    simp only [evalSigmaOp, Algebra.smul_def, map_mul, hpow] at hx ⊢
    have heq : ∑ j : Fin (m + 1), c j * (algebraMap F L a * (σ ^ j.1) x) =
        algebraMap F L a * ∑ j : Fin (m + 1), c j * (σ ^ j.1) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq, hx, mul_zero]

/-- **Dimension Bound for `σ`-Linear Operators (Determinant-Free Proof)**:
    Over any field `L` with automorphism `σ : L ≃+* L` whose fixed field is `F`
    (`∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x`), any nonzero `σ`-operator
    of order `m` (`c m ≠ 0`) has `F`-kernel dimension at most `m`. -/
theorem finrank_sigmaOpKer_le [FiniteDimensional F L]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x) :
    ∀ (m : ℕ) (c : Fin (m + 1) → L), c ⟨m, Nat.lt_succ_self m⟩ ≠ 0 →
      Module.finrank F (sigmaOpKer F σ (fun a => (hfix (algebraMap F L a)).mpr ⟨a, rfl⟩) c) ≤ m := by
  have hfixF : ∀ a : F, σ (algebraMap F L a) = algebraMap F L a :=
    fun a => (hfix (algebraMap F L a)).mpr ⟨a, rfl⟩
  intro m
  induction m with
  | zero =>
    intro c hc0
    have hbot : sigmaOpKer F σ hfixF c = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      change evalSigmaOp σ c x = 0 at hx
      have hx' : c ⟨0, Nat.lt_succ_self 0⟩ * x = 0 := by
        simpa [evalSigmaOp, Fin.sum_univ_one] using hx
      exact (Submodule.mem_bot F).mpr ((mul_eq_zero.mp hx').resolve_left hc0)
    rw [hbot, finrank_bot]
  | succ m ih =>
    intro c hcm
    let S := sigmaOpKer F σ hfixF c
    change Module.finrank F S ≤ m + 1
    by_cases hS_bot : S = ⊥
    · rw [hS_bot, finrank_bot]; exact Nat.zero_le _
    · obtain ⟨x₀, hx₀S, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_bot
      -- Define `Δ : L →ₗ[F] L` by `Δ(x) = σ(x / x₀) - x / x₀`.
      let Δ : L →ₗ[F] L :=
        { toFun := fun x => σ (x / x₀) - x / x₀
          map_add' := fun x y => by rw [add_div, map_add]; ring
          map_smul' := fun a x => by
            simp only [Algebra.smul_def, mul_div_assoc, map_mul, hfixF, RingHom.id_apply]
            ring }
      -- `ker (Δ.domRestrict S)` has `F`-dimension `≤ 1` (it lies in `F • x₀`).
      have hker_le : Module.finrank F (LinearMap.ker (Δ.domRestrict S)) ≤ 1 := by
        have hsub : (LinearMap.ker (Δ.domRestrict S)).map S.subtype ≤ Submodule.span F ({x₀} : Set L) := by
          rintro _ ⟨⟨x, _⟩, hxker, rfl⟩
          have h0 : σ (x / x₀) = x / x₀ := sub_eq_zero.mp (LinearMap.mem_ker.mp hxker)
          rcases (hfix (x / x₀)).mp h0 with ⟨a, ha⟩
          change x ∈ Submodule.span F ({x₀} : Set L)
          have hx_eq : x = a • x₀ := by
            rw [Algebra.smul_def, ha, div_mul_cancel₀ _ hx₀_ne]
          rw [hx_eq]
          exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton x₀))
        have h1 := (Submodule.equivMapOfInjective S.subtype Subtype.val_injective
          (LinearMap.ker (Δ.domRestrict S))).finrank_eq
        have h2 := Submodule.finrank_mono hsub
        have h3 : Module.finrank F (Submodule.span F ({x₀} : Set L)) = 1 :=
          finrank_span_singleton hx₀_ne
        omega
      -- Construct the order-`m` operator `c'` killing `Δ(x)` for all `x ∈ S`!
      let c' : Fin (m + 1) → L := fun t =>
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 2))).filter (fun j => t.1 < j.1),
          c j * (σ ^ j.1) x₀
      have hc'_lead : c' ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
        have hfilt : (Finset.univ : Finset (Fin (m + 2))).filter (fun j => m < j.1) =
            {⟨m + 1, Nat.lt_succ_self (m + 1)⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; apply Fin.ext; change j.1 = m + 1; omega
          · rintro rfl; change m < m + 1; omega
        simp only [c', hfilt, Finset.sum_singleton]
        exact mul_ne_zero hcm (by
          intro h0
          exact hx₀_ne ((σ ^ (m + 1)).injective (h0.trans (map_zero _).symm)))
      have hrange_le : LinearMap.range (Δ.domRestrict S) ≤ sigmaOpKer F σ hfixF c' := by
        rintro _ ⟨⟨x, hxS⟩, rfl⟩
        change evalSigmaOp σ c' (σ (x / x₀) - x / x₀) = 0
        let u := x / x₀
        let y := σ u - u
        -- Telescoping identity: `(σ ^ j) u = u + ∑ t < j, (σ ^ t) y`.
        have htel : ∀ j : ℕ, (σ ^ j) u = u + ∑ t ∈ Finset.range j, (σ ^ t) y := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [Finset.sum_range_succ, ← add_assoc, ← ihj]
            rw [ringEquiv_pow_succ_apply']
            have : σ u = u + y := by simp [y]
            rw [this, map_add]
        -- Expand `0 = evalSigmaOp σ c x = ∑ j, c j * (σ ^ j) (u * x₀)`.
        have hx0_eval : evalSigmaOp σ c x₀ = 0 := hx₀S
        have hx_eval : evalSigmaOp σ c x = 0 := hxS
        have hx_eq_ux₀ : x = u * x₀ := (div_mul_cancel₀ x hx₀_ne).symm
        rw [hx_eq_ux₀] at hx_eval
        have hexpand : evalSigmaOp σ c (u * x₀) =
            u * evalSigmaOp σ c x₀ + evalSigmaOp σ c' y := by
          simp only [evalSigmaOp, map_mul, htel]
          rw [Finset.mul_sum]
          have hsplit : ∑ j : Fin (m + 2), c j * ((u + ∑ t ∈ Finset.range j.1, (σ ^ t) y) * (σ ^ j.1) x₀) =
              (∑ j : Fin (m + 2), u * (c j * (σ ^ j.1) x₀)) +
              (∑ j : Fin (m + 2), ∑ t ∈ Finset.range j.1, c j * (σ ^ j.1) x₀ * (σ ^ t) y) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun t _ => by ring
          rw [hsplit]
          congr 1
          -- Swap the double sum `∑ j, ∑ t < j` to `∑ t : Fin (m + 1), c' t * (σ ^ t) y`!
          simp only [c', Finset.sum_mul]
          -- Convert `Finset.range j.1` to `(Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.1 < j.1)`.
          have hconv : ∀ j : Fin (m + 2),
              ∑ t ∈ Finset.range j.1, c j * (σ ^ j.1) x₀ * (σ ^ t) y =
              ∑ t ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun t => t.1 < j.1),
                c j * (σ ^ j.1) x₀ * (σ ^ t.1) y := by
            intro j
            refine Finset.sum_bij (fun t ht => ⟨t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_ ?_
            · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩
            · intro t₁ _ t₂ _ h; exact congr_arg Fin.val h
            · intro t ht; exact ⟨t.1, Finset.mem_range.mpr (Finset.mem_filter.mp ht).2, rfl⟩
            · intro _ _; rfl
          simp_rw [hconv, Finset.sum_filter]
          rw [Finset.sum_comm]
        rw [hx_eval, hx0_eval, mul_zero, zero_add] at hexpand
        exact hexpand.symm
      have hrk := LinearMap.finrank_range_add_finrank_ker (Δ.domRestrict S)
      have hrange_dim : Module.finrank F (LinearMap.range (Δ.domRestrict S)) ≤ m :=
        le_trans (Submodule.finrank_mono hrange_le) (ih c' hc'_lead)
      omega

/-- **Linear Independence of `σ`-Powers from Rank Weight**:
    If `d ≤ rankWeight F g`, then `g, g^{[1]}, ..., g^{[d-1]}` are `L`-linearly independent. -/
theorem linearIndependent_sigma_iter_of_rank_ge [FiniteDimensional F L] {ι : Type*} [Fintype ι]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x)
    {g : ι → L} {d : ℕ} (hrk : d ≤ rankWeight F g) :
    LinearIndependent L (fun j : Fin d => vecTwist (σ ^ j.1) g) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  -- Find the largest `m : Fin d` with `c m ≠ 0`.
  let nz : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => c j ≠ 0)
  have hnz_ne : nz.Nonempty := by
    rcases hne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let m := nz.max' hnz_ne
  have hm_ne : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz_ne)).2
  have hm_max : ∀ j : Fin d, m < j → c j = 0 := by
    intro j hmj
    by_contra hjne
    have hle := Finset.le_max' nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩)
    exact not_lt.mpr hle hmj
  let c' : Fin (m.1 + 1) → L := fun j => c ⟨j.1, by omega⟩
  have hfixF : ∀ a : F, σ (algebraMap F L a) = algebraMap F L a :=
    fun a => (hfix (algebraMap F L a)).mpr ⟨a, rfl⟩
  have hspan_le : Submodule.span F (Set.range g) ≤ sigmaOpKer F σ hfixF c' := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change evalSigmaOp σ c' (g a) = 0
    have hpt := congr_fun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecTwist, Pi.zero_apply] at hpt
    have heq : evalSigmaOp σ c' (g a) = ∑ j : Fin d, c j * (σ ^ j.1) (g a) := by
      unfold evalSigmaOp
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun j : Fin d => j.1 ≤ m.1)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j.1 ≤ m.1; omega⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro j hj
          have hjm : j.1 ≤ m.1 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      · intro j _ hjnot
        have hgt : m < j := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
          exact hjnot
        rw [hm_max j hgt, zero_mul]
    rw [heq, hpt]
  have hdim_le := Submodule.finrank_mono hspan_le
  have hker_le := finrank_sigmaOpKer_le σ hfix m.1 c' hm_ne
  change d ≤ Module.finrank F (Submodule.span F (Set.range g)) at hrk
  omega

end SigmaLinearIndependence

section GabidulinRigidity

variable {F L ι : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- **Theorem 9A ($q$-Analogue of `shift_compact_mds_eq_grs` — Shift-Compactness to Gabidulin)**:
    If `C ≤ (ι → L)` has dimension `d ≥ 1`, every nonzero `v ∈ C` has `rankWeight F v ≥ d`,
    and `d - 1 ≤ dim_L (C ⊓ C^{[1]})`, then there exists `g ∈ C \ {0}` such that
      `C = span_L { g^{[j]} | 0 ≤ j < d } = Gab_d(g)`. -/
theorem frobenius_shift_compact_eq_gabidulin [Fintype ι]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x)
    (C : Submodule L (ι → L)) (hd : 1 ≤ Module.finrank L C)
    (hrk : ∀ v ∈ C, v ≠ 0 → Module.finrank L C ≤ rankWeight F v)
    (hshift : Module.finrank L C - 1 ≤ Module.finrank L ↥(C ⊓ codeTwist σ C)) :
    ∃ g ∈ C, g ≠ 0 ∧
      C = Submodule.span L (Set.range fun j : Fin (Module.finrank L C) => vecTwist (σ ^ j.1) g) := by
  let d := Module.finrank L C
  -- Define descending chain `V 0 = C`, `V (j + 1) = V j ⊓ codeTwist σ.symm (V j)`.
  let V : ℕ → Submodule L (ι → L) := fun j =>
    Nat.rec (motive := fun _ => Submodule L (ι → L)) C (fun _ acc => acc ⊓ codeTwist σ.symm acc) j
  have hV_step : ∀ j : ℕ, Module.finrank L ↥(V j) ≤ Module.finrank L ↥(V (j + 1)) + 1 := by
    intro j
    induction j with
    | zero =>
      -- `V 1 = C ⊓ codeTwist σ.symm C`, which twists under `σ` to `codeTwist σ C ⊓ C`!
      have htw : codeTwist σ (V 1) = C ⊓ codeTwist σ C := by
        ext w
        simp only [V, Submodule.mem_inf, mem_codeTwist_symm]
        constructor
        · intro ⟨h1, h2⟩
          have h2' : w ∈ C := by
            have : vecTwist σ (vecTwist σ.symm w) = w := by ext a; simp [vecTwist]
            rw [← this]; exact (mem_codeTwist_symm.mp h2)
          exact ⟨h2', h1⟩
        · intro ⟨h1, h2⟩
          exact ⟨h2, ⟨w, h1, rfl⟩⟩
      have hdim1 : Module.finrank L (V 1) = Module.finrank L ↥(C ⊓ codeTwist σ C) := by
        rw [← htw, finrank_codeTwist]
      change Module.finrank L C ≤ Module.finrank L (V 1) + 1
      omega
    | succ j ihj =>
      -- `V (j + 1) ⊔ codeTwist σ.symm (V (j + 1)) ≤ codeTwist σ.symm (V j)`!
      have hsup_le : V (j + 1) ⊔ codeTwist σ.symm (V (j + 1)) ≤ codeTwist σ.symm (V j) := by
        refine sup_le ?_ ?_
        · exact inf_le_right
        · exact codeTwist_mono inf_le_left
      have h1 := Submodule.finrank_mono hsup_le
      rw [finrank_codeTwist] at h1
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (V (j + 1)) (codeTwist σ.symm (V (j + 1)))
      rw [finrank_codeTwist] at hmod
      change Module.finrank L (V (j + 1)) ≤ Module.finrank L ↥(V (j + 1) ⊓ codeTwist σ.symm (V (j + 1))) + 1
      omega
  have hV_dim : ∀ j : ℕ, d ≤ Module.finrank L ↥(V j) + j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ihj => have := hV_step j; omega
  have hV_pos : 1 ≤ Module.finrank L ↥(V (d - 1)) := by
    have := hV_dim (d - 1); omega
  have hV_ne : V (d - 1) ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hV_pos; omega
  obtain ⟨g, hgV, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
  -- Show `∀ j ≤ d - 1, vecTwist (σ ^ j) g ∈ C`.
  have hpow_mem : ∀ (k : ℕ) (v : ι → L), v ∈ V k → ∀ j : ℕ, j ≤ k → vecTwist (σ ^ j) v ∈ C := by
    intro k
    induction k with
    | zero =>
      intro v hv j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [V, vecTwist_one] using hv
    | succ k ihk =>
      intro v hv j hj
      cases j with
      | zero =>
        simpa [vecTwist_one] using ihk v hv.1 0 (Nat.zero_le k)
      | succ j' =>
        have hstep : vecTwist σ v ∈ V k := by
          have hv2 : v ∈ codeTwist σ.symm (V k) := hv.2
          rw [mem_codeTwist_symm] at hv2
          simpa [V, vecTwist_one] using hv2
        have hmem := ihk (vecTwist σ v) hstep j' (by omega)
        have heq : vecTwist (σ ^ (j' + 1)) v = vecTwist (σ ^ j') (vecTwist σ v) := by
          ext a
          simp only [vecTwist]
          exact ringEquiv_pow_succ_apply' σ j' (v a)
        rwa [heq]
  have hgC : g ∈ C := by simpa [vecTwist_one] using hpow_mem (d - 1) g hgV 0 (Nat.zero_le _)
  let G := Submodule.span L (Set.range fun j : Fin d => vecTwist (σ ^ j.1) g)
  have hG_le : G ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hpow_mem (d - 1) g hgV j.1 (by omega)
  have hli := linearIndependent_sigma_iter_of_rank_ge σ hfix (hrk g hgC hg_ne)
  have hG_dim : Module.finrank L G = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hEq : G = C := Submodule.eq_of_le_of_finrank_eq hG_le hG_dim
  exact ⟨g, hgC, hg_ne, hEq.symm⟩

/-- Helper: every subspace `W ≤ (ι → L)` has a pivot set `P : Finset ι` of size `dim_L W`
    on which restriction `res_P : W → (P → L)` is injective (hence bijective). -/
lemma exists_pivot_set [Fintype ι] [DecidableEq ι] (W : Submodule L (ι → L)) :
    ∃ P : Finset ι, P.card = Module.finrank L W ∧
      Function.Injective (fun w : W => fun a : P => w.1 a.1) := by
  -- Induct on `k = finrank L W` by adding one coordinate at a time via a basis? Even easier:
  -- Induct on `N = (S : Finset ι).card` for minimal `P ⊆ Finset.univ` with injective restriction!
  have haux : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      Function.Injective (fun w : W => fun a : S => w.1 a.1) →
      ∃ P : Finset ι, P.card = Module.finrank L W ∧
        Function.Injective (fun w : W => fun a : P => w.1 a.1) := by
    intro n
    induction n with
    | zero =>
      intro S hScard hinj
      have hdim0 : Module.finrank L W ≤ 0 := by
        let f : W →ₗ[L] (S → L) :=
          { toFun := fun w a => w.1 a.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        have h1 := LinearMap.finrank_le_finrank_of_injective (f := f) hinj
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hScard] using h1
      exact ⟨S, by omega, hinj⟩
    | succ n ih =>
      intro S hScard hinj
      let f : W →ₗ[L] (S → L) :=
        { toFun := fun w a => w.1 a.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hdim_le : Module.finrank L W ≤ S.card := by
        have h1 := LinearMap.finrank_le_finrank_of_injective (f := f) hinj
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using h1
      by_cases heq : S.card = Module.finrank L W
      · exact ⟨S, heq, hinj⟩
      · -- Since `finrank L W < S.card`, `f` is not surjective, so there is a nonzero dual functional
        -- killing `range f`, i.e., a nontrivial linear relation `∑ a ∈ S, c a * w a = 0` on `W`!
        have hlt : Module.finrank L (LinearMap.range f) < Module.finrank L (S → L) := by
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
          omega
        have hne_top : LinearMap.range f ≠ ⊤ := fun htop => by
          rw [htop, finrank_top] at hlt; omega
        obtain ⟨φ, hφ_ne, hφ_zero⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range f) (lt_top_iff_ne_top.mpr hne_top)
        -- Find `a₀ : S` such that `φ (Pi.single a₀ 1) ≠ 0`.
        have hex_a₀ : ∃ a₀ : S, φ (Pi.single a₀ (1 : L)) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hφ_ne; apply LinearMap.ext; intro g
          have hg : g = ∑ a : S, g a • Pi.single a (1 : L) := by
            ext x; simp [Finset.sum_apply, Pi.single_apply]
          rw [hg, map_sum]
          simp [hall]
        rcases hex_a₀ with ⟨a₀, ha₀_ne⟩
        let S' : Finset ι := S.erase a₀.1
        have hS'_card : S'.card = n := by
          rw [Finset.card_erase_of_mem a₀.2, hScard]; omega
        have hinj' : Function.Injective (fun w : W => fun a : S' => w.1 a.1) := by
          intro w₁ w₂ h12
          apply hinj
          ext a
          by_cases ha : a = a₀
          · rw [ha]
            have hdiff0 : φ (f (w₁ - w₂)) = 0 := hφ_zero ⟨w₁ - w₂, rfl⟩
            have hrepr : f (w₁ - w₂) = ∑ x : S, (w₁.1 x.1 - w₂.1 x.1) • Pi.single x (1 : L) := by
              ext x; simp [f, Finset.sum_apply, Pi.single_apply]
            rw [hrepr, map_sum, Finset.sum_eq_single a₀] at hdiff0
            · simp only [map_smul, smul_eq_mul] at hdiff0
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right ha₀_ne)
            · intro x _ hxne
              have hxS' : x.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), x.2⟩
              have hx_eq := congr_fun h12 ⟨x.1, hxS'⟩
              simp [hx_eq]
            · intro h_abs; exact absurd (Finset.mem_univ a₀) h_abs
          · have haS' : a.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => ha (Subtype.ext h), a.2⟩
            exact congr_fun h12 ⟨a.1, haS'⟩
        exact ih S' hS'_card hinj'
  exact haux (Fintype.card ι) Finset.univ (Finset.card_univ) (fun w₁ w₂ h => by
    apply Subtype.ext; ext a; exact congr_fun h ⟨a, Finset.mem_univ a⟩)

/-- **Galois Descent Rank Bound**:
    If `W ≤ (ι → L)` is `σ`-invariant (`codeTwist σ W = W`), then every `v ∈ W` has
    `rankWeight F v ≤ finrank L W`. -/
theorem rankWeight_le_finrank_of_sigma_invariant [Fintype ι] [DecidableEq ι]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x)
    {W : Submodule L (ι → L)} (hinv : codeTwist σ W = W)
    {v : ι → L} (hv : v ∈ W) :
    rankWeight F v ≤ Module.finrank L W := by
  obtain ⟨P, hP_card, hP_inj⟩ := exists_pivot_set W
  let resP : W →ₗ[L] (P → L) :=
    { toFun := fun w a => w.1 a.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hP_surj : Function.Surjective resP := by
    have hdim : Module.finrank L W = Module.finrank L (P → L) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hP_card]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hP_inj
  -- For each `p : P`, let `e p ∈ W` be the unique vector with `resP (e p) = Pi.single p 1`.
  choose e he using fun p : P => hP_surj (Pi.single p (1 : L))
  -- Every `e p` is fixed by `σ` (by uniqueness of `resP`!), hence has all entries in `F`!
  have he_fix : ∀ (p : P) (a : ι), ∃ c : F, algebraMap F L c = (e p).1 a := by
    intro p a
    rw [← hfix]
    have htw_mem : vecTwist σ (e p).1 ∈ W := by
      have hm : vecTwist σ (e p).1 ∈ codeTwist σ W := ⟨(e p).1, (e p).2, rfl⟩
      rwa [hinv] at hm
    have hres_eq : resP ⟨vecTwist σ (e p).1, htw_mem⟩ = resP (e p) := by
      ext q
      have hq := congr_fun (he p) q
      simp only [resP, LinearMap.coe_mk, AddHom.coe_mk, vecTwist] at hq ⊢
      rw [hq]
      by_cases hqp : q = p <;> simp [hqp]
    have heq : (⟨vecTwist σ (e p).1, htw_mem⟩ : W) = e p := hP_inj hres_eq
    exact congr_fun (congr_arg Subtype.val heq) a
  -- Express `v = ∑ p : P, v p.1 • (e p).1` (by injectivity of `resP`)!
  have hv_eq : v = ∑ p : P, v p.1 • (e p).1 := by
    have hres_eq : resP ⟨v, hv⟩ = resP (∑ p : P, v p.1 • e p) := by
      ext q
      simp only [resP, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, he, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h1 : (⟨v, hv⟩ : W) = ∑ p : P, v p.1 • e p := hP_inj hres_eq
    simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val h1
  -- Therefore `Set.range v ⊆ span_F (Set.range (fun p : P => v p.1))`!
  have hspan_le : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range fun p : P => v p.1) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hva : v a = ∑ p : P, (v p.1 • (e p).1) a := by rw [← Finset.sum_apply, ← hv_eq]
    rw [hva]
    refine Submodule.sum_mem _ fun p _ => ?_
    rcases he_fix p a with ⟨c, hc⟩
    have heq : (v p.1 • (e p).1) a = c • v p.1 := by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, hc, mul_comm]
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨p, rfl⟩)
  have h1 := Submodule.finrank_mono hspan_le
  have h2 : Module.finrank F (Submodule.span F (Set.range fun p : P => v p.1)) ≤ P.card := by
    classical
    have ha := finrank_span_le_card (R := F) (Set.range fun p : P => v p.1)
    have hb : (Set.range fun p : P => v p.1).toFinset.card ≤ P.card := by
      have := Finset.card_image_le (s := (Finset.univ : Finset P)) (f := fun p : P => v p.1)
      simpa [Set.toFinset_range] using this
    exact le_trans ha (by simpa using hb)
  unfold rankWeight
  omega

/-- **Theorem 9B (Higher-Order MRD Frobenius Expansion Lower Bound)**:
    For any field automorphism `σ : L ≃+* L` with fixed field `F`, any MRD code `C ≤ (ι → L)`
    of dimension `d ≥ 1`, and any `k ≥ 1`:
      `min (|ι| - d + 1) (d + k - 1) ≤ dim_L (frobeniusExpansion σ k C)`. -/
theorem mrd_frobenius_expansion_lower_bound [Fintype ι] [DecidableEq ι]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x)
    (C : Submodule L (ι → L)) (hd : 1 ≤ Module.finrank L C) (hmrd : IsMRD F C) :
    ∀ k : ℕ, 1 ≤ k →
      min (Fintype.card ι - Module.finrank L C + 1) (Module.finrank L C + k - 1) ≤
        Module.finrank L (frobeniusExpansion σ k C) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      rw [frobeniusExpansion_one]
      exact le_trans (min_le_right _ _) (by omega)
    | succ k' =>
      have ih' := ih (by omega)
      have hle : frobeniusExpansion σ (k' + 1) C ≤ frobeniusExpansion σ (k' + 2) C := by
        rw [frobeniusExpansion_succ σ (k' + 1) (by omega) C]; exact le_sup_left
      have hdim_le := Submodule.finrank_mono hle
      by_cases hstrict : Module.finrank L (frobeniusExpansion σ (k' + 1) C) + 1 ≤
          Module.finrank L (frobeniusExpansion σ (k' + 2) C)
      · change min (Fintype.card ι - Module.finrank L C + 1) (Module.finrank L C + (k' + 2) - 1) ≤
          Module.finrank L (frobeniusExpansion σ (k' + 2) C)
        omega
      · have heq_sub : frobeniusExpansion σ (k' + 1) C = frobeniusExpansion σ (k' + 2) C :=
          Submodule.eq_of_le_of_finrank_eq hle (by omega)
        have hinv_le : codeTwist σ (frobeniusExpansion σ (k' + 1) C) ≤ frobeniusExpansion σ (k' + 1) C := by
          conv_rhs => rw [heq_sub, frobeniusExpansion_succ σ (k' + 1) (by omega) C]
          exact le_sup_right
        have hinv : codeTwist σ (frobeniusExpansion σ (k' + 1) C) = frobeniusExpansion σ (k' + 1) C :=
          Submodule.eq_of_le_of_finrank_eq hinv_le (finrank_codeTwist σ _)
        have hC_ne : C ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hd; omega
        obtain ⟨v, hvC, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
        have hv_in : v ∈ frobeniusExpansion σ (k' + 1) C := by
          have h0 : codeTwistPow σ 0 C ≤ frobeniusExpansion σ (k' + 1) C :=
            le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl
          apply h0
          simpa [codeTwistPow, pow_zero, codeTwist_one] using hvC
        have hrk_le := rankWeight_le_finrank_of_sigma_invariant σ hfix hinv hv_in
        have hrk_ge := hmrd v hvC hv_ne
        change min (Fintype.card ι - Module.finrank L C + 1) (Module.finrank L C + (k' + 2) - 1) ≤
          Module.finrank L (frobeniusExpansion σ (k' + 2) C)
        omega

/-- **Theorem 9C (Higher-Order $k$-Step MRD-to-Gabidulin Rigidity — Conjecture C)**:
    Over **any** field `L` with automorphism `σ : L ≃+* L` and fixed field `F`,
    for **any** `k ≥ 2` and **any** MRD code `C ≤ (ι → L)` of dimension `d ≥ 1` with
    `2 * d + k - 1 ≤ |ι|`:
    if `dim_L (frobeniusExpansion σ k C) ≤ d + k - 1`, then:
    1. `dim_L (C ⊓ C^{[1]}) = d - 1` (forced 1-step shift-compactness); and
    2. there exists `g ∈ C \ {0}` such that `C = Gab_d(g)`. -/
theorem higher_order_critical_mrd_eq_gabidulin [Fintype ι] [DecidableEq ι]
    (σ : L ≃+* L) (hfix : ∀ x : L, σ x = x ↔ ∃ a : F, algebraMap F L a = x)
    (C : Submodule L (ι → L)) (hd : 1 ≤ Module.finrank L C) (hmrd : IsMRD F C)
    {k : ℕ} (hk : 2 ≤ k)
    (hN : 2 * Module.finrank L C + k - 1 ≤ Fintype.card ι)
    (hcrit : Module.finrank L (frobeniusExpansion σ k C) ≤ Module.finrank L C + k - 1) :
    Module.finrank L ↥(C ⊓ codeTwist σ C) = Module.finrank L C - 1 ∧
    ∃ g ∈ C, g ≠ 0 ∧
      C = Submodule.span L (Set.range fun j : Fin (Module.finrank L C) => vecTwist (σ ^ j.1) g) := by
  have hstep_strict : ∀ m : ℕ, 1 ≤ m → m < k →
      Module.finrank L (frobeniusExpansion σ m C) + 1 ≤ Module.finrank L (frobeniusExpansion σ (m + 1) C) := by
    intro m hm hmk
    have hle : frobeniusExpansion σ m C ≤ frobeniusExpansion σ (m + 1) C := by
      rw [frobeniusExpansion_succ σ m hm C]; exact le_sup_left
    have hdim_le := Submodule.finrank_mono hle
    by_contra hnot
    have heq_sub : frobeniusExpansion σ m C = frobeniusExpansion σ (m + 1) C :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hinv_le : codeTwist σ (frobeniusExpansion σ m C) ≤ frobeniusExpansion σ m C := by
      conv_rhs => rw [heq_sub, frobeniusExpansion_succ σ m hm C]
      exact le_sup_right
    have hinv : codeTwist σ (frobeniusExpansion σ m C) = frobeniusExpansion σ m C :=
      Submodule.eq_of_le_of_finrank_eq hinv_le (finrank_codeTwist σ _)
    have hC_ne : C ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hd; omega
    obtain ⟨v, hvC, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    have hv_in : v ∈ frobeniusExpansion σ m C := by
      have h0 : codeTwistPow σ 0 C ≤ frobeniusExpansion σ m C :=
        le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl
      apply h0; simpa [codeTwistPow, pow_zero, codeTwist_one] using hvC
    have hrk_le := rankWeight_le_finrank_of_sigma_invariant σ hfix hinv hv_in
    have hrk_ge := hmrd v hvC hv_ne
    have hmono : frobeniusExpansion σ m C ≤ frobeniusExpansion σ k C :=
      iSup₂_le fun j hj => le_iSup₂_of_le j
        (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega)) le_rfl
    have hm_le_k := Submodule.finrank_mono hmono
    omega
  have htelescope : ∀ t : ℕ, 2 + t ≤ k →
      Module.finrank L (frobeniusExpansion σ 2 C) + t ≤ Module.finrank L (frobeniusExpansion σ (2 + t) C) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      have h1 := iht (by omega)
      have h2 := hstep_strict (2 + t) (by omega) (by omega)
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega]
      omega
  have hE2_le : Module.finrank L (frobeniusExpansion σ 2 C) ≤ Module.finrank L C + 1 := by
    have htel := htelescope (k - 2) (by omega)
    rw [show 2 + (k - 2) = k by omega] at htel
    omega
  have hE2_ge : Module.finrank L C + 1 ≤ Module.finrank L (frobeniusExpansion σ 2 C) := by
    have h1 := hstep_strict 1 (le_rfl) (by omega)
    rw [frobeniusExpansion_one] at h1
    exact h1
  have hE2_eq : frobeniusExpansion σ 2 C = C ⊔ codeTwist σ C := by
    rw [frobeniusExpansion_succ σ 1 le_rfl C, frobeniusExpansion_one]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq C (codeTwist σ C)
  rw [← hE2_eq, finrank_codeTwist] at hmod
  have hinf_eq : Module.finrank L ↥(C ⊓ codeTwist σ C) = Module.finrank L C - 1 := by omega
  refine ⟨hinf_eq, ?_⟩
  have hrk : ∀ v ∈ C, v ≠ 0 → Module.finrank L C ≤ rankWeight F v := fun v hv hvne => by
    have := hmrd v hv hvne; omega
  exact frobenius_shift_compact_eq_gabidulin σ hfix C hd hrk (le_of_eq hinf_eq.symm)

end GabidulinRigidity

end FiniteFieldFermat
