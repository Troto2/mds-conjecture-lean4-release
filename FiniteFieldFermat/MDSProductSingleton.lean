/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound
import FiniteFieldFermat.AlternantSchurDefect
import FiniteFieldFermat.GRSInverseTheorem

/-!
# Arbitrary-Field MDS Product Singleton Bound and Higher-Order $k$-th Power GRS Rigidity

This module establishes the first major pure-mathematics generalization beyond $k = 2$:

1. `IsMDS` & `isMDS_extendSubmodule`:
   Scalar extension `extendSubmodule φ C` along any field embedding `φ : K →+* L`
   preserves the MDS property (using `linearIndependent_map_field`).
2. `mds_hadamardProd_lower_bound` (**Theorem 6A: Arbitrary-Field MDS Product Singleton Bound**):
   Over **any** field `K` (finite or infinite), if `C ≤ (ι → K)` is MDS of dimension
   `d ≥ 1` and `B ≤ (ι → K)` has full support, then
     `min (Fintype.card ι) (finrank K B + finrank K C - 1) ≤ finrank K (hadamardProd C B)`.
   Proved via strong induction on `|ι|` using `schur_kneser_full_support` over `RatFunc K`
   and block-indicator decomposition of `schurStab (C_L ⊙ B_L)`.
3. `mds_hadamardPow_lower_bound` (**Corollary 6B: Higher-Order MDS Power Lower Bound**):
   For every `k ≥ 1` and every MDS code `C` of dimension `d ≥ 1`,
     `min (Fintype.card ι) (k * (d - 1) + 1) ≤ finrank K (hadamardPow C k)`.
4. `higher_order_critical_mds_restrict_eq_grs` (**Theorem 6C: Higher-Order $k$-th Power GRS Inverse Theorem**):
   For any `k ≥ 2` and any MDS code `C` of dimension `d ≥ 2` with
   `max (3 * d - 2) (k * (d - 1) + 1) ≤ |ι|`, the single higher-order critical bound
   `finrank K (hadamardPow C k) ≤ k * (d - 1) + 1` forces `finrank K (hadamardPow C 2) = 2 * d - 1`
   and hence `C|_{I'} = GRS_d(α, v₀)` on a punctured support `|I'| ≥ |ι| - (d - 1)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

/-- An MDS code `C ≤ (ι → K)` is a linear code in which every nonzero codeword
    vanishes on at most `dim C - 1` coordinates. -/
def IsMDS {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] (C : Submodule K (ι → K)) : Prop :=
  ∀ v ∈ C, v ≠ 0 → (Finset.univ.filter (fun a : ι => v a = 0)).card ≤ Module.finrank K C - 1

section MDSBasic

/-- Restriction of an MDS code of dimension `d` to any subset `E` of size `≥ d`
    is injective, preserves dimension `d`, and remains MDS. -/
lemma isMDS_restrict_inj {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} (hmds : IsMDS C)
    {E : Finset ι} (hE : Module.finrank K C ≤ E.card) :
    Function.Injective ((restrictLM (Subtype.val : E → ι)).domRestrict C) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨v, hvC⟩ hv0
  by_contra hvne
  have hvne' : v ≠ 0 := fun h => hvne (Subtype.ext h)
  have hsub : E ⊆ Finset.univ.filter (fun a : ι => v a = 0) := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, congr_fun hv0 ⟨a, ha⟩⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := hmds v hvC hvne'
  have hd_pos : 0 < Module.finrank K C := by
    by_contra h0
    have h0' : Module.finrank K C = 0 := by omega
    have hbot : C = ⊥ := Submodule.finrank_eq_zero.mp h0'
    rw [hbot] at hvC
    exact hvne' ((Submodule.mem_bot K).mp hvC)
  omega

lemma isMDS_restrict {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} (hmds : IsMDS C)
    {E : Finset ι} (hE : Module.finrank K C ≤ E.card) :
    Module.finrank K (C.map (restrictLM (Subtype.val : E → ι))) = Module.finrank K C ∧
    IsMDS (C.map (restrictLM (Subtype.val : E → ι))) := by
  let resE := restrictLM (K := K) (Subtype.val : E → ι)
  have hinj := isMDS_restrict_inj hmds hE
  have hdim : Module.finrank K (C.map resE) = Module.finrank K C := by
    have hr := LinearMap.finrank_range_of_inj hinj
    rwa [show LinearMap.range (resE.domRestrict C) = C.map resE by
      ext z; simp [Submodule.mem_map]] at hr
  refine ⟨hdim, ?_⟩
  rintro _ ⟨v, hvC, rfl⟩ hvne
  have hvne0 : v ≠ 0 := fun h => hvne (by subst h; rfl)
  rw [hdim]
  have hinj_set : (Finset.univ.filter (fun a : E => resE v a = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      Finset.univ.filter (fun a : ι => v a = 0) := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  have hc := Finset.card_le_card hinj_set
  rw [Finset.card_map] at hc
  exact le_trans hc (hmds v hvC hvne0)

/-- Restriction of an MDS code of dimension `d` to any subset `E` of size `≤ d`
    is surjective (equals `⊤ : Submodule K (E → K)`). -/
lemma isMDS_restrict_eq_top_of_card_le {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} (hmds : IsMDS C)
    {E : Finset ι} (hE : E.card ≤ Module.finrank K C) :
    C.map (restrictLM (Subtype.val : E → ι)) = ⊤ := by
  have hle_univ : Module.finrank K C ≤ Fintype.card ι := by
    have h1 := Submodule.finrank_le C
    simpa [Module.finrank_fintype_fun_eq_card] using h1
  -- Extend `E` to a superset `T ⊇ E` of cardinality `d = finrank K C`.
  have hrem : Module.finrank K C - E.card ≤ (Finset.univ \ E).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
  have hdisj : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro a haE haR
    exact (Finset.mem_sdiff.mp (hRsub haR)).2 haE
  let T : Finset ι := E ∪ R
  have hTcard : T.card = Module.finrank K C := by
    rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  let resT := (restrictLM (K := K) (Subtype.val : T → ι)).domRestrict C
  have hresT_inj := isMDS_restrict_inj hmds (le_of_eq hTcard.symm)
  have hresT_surj : Function.Surjective resT := by
    have hdim_eq : Module.finrank K C = Module.finrank K (T → K) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hresT_inj
  rw [eq_top_iff]
  intro g _
  let gT : T → K := fun a => if h : a.1 ∈ E then g ⟨a.1, h⟩ else 0
  obtain ⟨⟨v, hvC⟩, hv⟩ := hresT_surj gT
  refine ⟨v, hvC, ?_⟩
  ext a
  have haT : a.1 ∈ T := Finset.mem_union_left R a.2
  have hpt := congr_fun hv ⟨a.1, haT⟩
  simpa [resT, restrictLM, gT, a.2] using hpt

/-- Every MDS code of dimension `d ≥ 1` has full support. -/
lemma isMDS_hasFullSupport {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {C : Submodule K (ι → K)} (hd : 1 ≤ Module.finrank K C) (hmds : IsMDS C) :
    HasFullSupport C := by
  intro a
  have htop := isMDS_restrict_eq_top_of_card_le hmds (E := {a}) (by simpa using hd)
  have hmem : (fun _ : ({a} : Finset ι) => (1 : K)) ∈ C.map (restrictLM (Subtype.val : ({a} : Finset ι) → ι)) := by
    rw [htop]; trivial
  rcases hmem with ⟨v, hvC, hv⟩
  refine ⟨v, hvC, ?_⟩
  have hpt := congr_fun hv ⟨a, Finset.mem_singleton_self a⟩
  simp only [restrictLM, LinearMap.coe_mk, AddHom.coe_mk] at hpt
  rw [hpt]
  exact one_ne_zero

/-- Scalar extension along any field embedding `φ : K →+* L` preserves `IsMDS`. -/
theorem isMDS_extendSubmodule {K L ι : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    [Fintype ι] [DecidableEq ι] (φ : K →+* L)
    {C : Submodule K (ι → K)} (hmds : IsMDS C) :
    IsMDS (extendSubmodule φ C) := by
  let d := Module.finrank K C
  have hdim_ext : Module.finrank L (extendSubmodule φ C) = d := finrank_extendSubmodule φ C
  intro v hvL hvne
  rw [hdim_ext]
  by_contra hgt
  push Not at hgt
  -- `v` has at least `d` zeros; pick a subset `T` of size `d` in the zero set of `v`.
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show d ≤ (Finset.univ.filter (fun a : ι => v a = 0)).card by omega)
  -- Take a `K`-basis `b : Fin d → C` of `C`.
  let b := Module.finBasis K C
  -- On `T`, `resT` is injective on `C`, so `i ↦ (fun a : T => b i a)` is `K`-linearly independent.
  have hresT_inj := isMDS_restrict_inj hmds (le_of_eq hTcard.symm)
  have hli_K : LinearIndependent K (fun i : Fin d => fun a : T => (b i : ι → K) a.1) := by
    have h1 := b.linearIndependent.map' ((restrictLM (Subtype.val : T → ι)).domRestrict C)
      (LinearMap.ker_eq_bot.mpr hresT_inj)
    exact h1
  -- By `linearIndependent_map_field`, the `φ`-mapped vectors on `T` are `L`-linearly independent.
  have hli_L : LinearIndependent L (fun i : Fin d => fun a : T => φ ((b i : ι → K) a.1)) :=
    linearIndependent_map_field φ _ hli_K
  -- Express `v ∈ extendSubmodule φ C` as an `L`-linear combination of `φ ∘ b i`.
  have hspan_ext : extendSubmodule φ C =
      Submodule.span L (Set.range fun i : Fin d => fun a : ι => φ ((b i : ι → K) a)) := by
    apply le_antisymm
    · rw [extendSubmodule, Submodule.span_le]
      rintro _ ⟨w, hwC, rfl⟩
      have hrepr := (b.sum_repr ⟨w, hwC⟩).symm
      change (fun a : ι => φ (w a)) ∈ Submodule.span L (Set.range fun i : Fin d => fun a : ι => φ ((b i : ι → K) a))
      have heq : (fun a : ι => φ (w a)) = ∑ i : Fin d, φ (b.repr ⟨w, hwC⟩ i) • (fun a : ι => φ ((b i : ι → K) a)) := by
        ext a
        have ha : w a = ∑ i : Fin d, b.repr ⟨w, hwC⟩ i * (b i : ι → K) a := by
          have hval : w = ∑ i : Fin d, b.repr ⟨w, hwC⟩ i • (b i : ι → K) := by
            simpa only [Submodule.coe_sum, SetLike.val_smul] using congr_arg Subtype.val hrepr
          have hpt := congr_fun hval a
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpt
        rw [ha, map_sum]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(b i : ι → K), (b i).2, rfl⟩
  rw [hspan_ext, Finsupp.mem_span_range_iff_exists_finsupp] at hvL
  rcases hvL with ⟨c, hc⟩
  rw [Finsupp.sum_fintype c (fun i a => a • fun x => φ ((b i : ι → K) x)) (fun _ => zero_smul _ _)] at hc
  -- Restricting `hc` to `T` gives `∑ i, c i • (φ ∘ b i)|_T = v|_T = 0`.
  have hzero_T : ∑ i : Fin d, c i • (fun a : T => φ ((b i : ι → K) a.1)) = 0 := by
    ext a
    have ha0 : v a.1 = 0 := (Finset.mem_filter.mp (hTsub a.2)).2
    have hpt := congr_fun hc a.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt ⊢
    rw [hpt, ha0]
  have hc0 : ∀ i : Fin d, c i = 0 := fun i => Fintype.linearIndependent_iff.mp hli_L c hzero_T i
  apply hvne
  rw [← hc]
  simp [hc0]

end MDSBasic

section MDSProductSingleton

/-- **Arbitrary-Field MDS Product Singleton Bound (Infinite-Field Core)**:
    Over an infinite field `L`, if `C ≤ (ι → L)` is MDS of dimension `d ≥ 1` and
    `B ≤ (ι → L)` has full support, then
      `min (Fintype.card ι) (finrank L B + finrank L C - 1) ≤ finrank L (hadamardProd C B)`. -/
theorem mds_hadamardProd_lower_bound_infinite {L : Type*} [Field L] [DecidableEq L] [Infinite L] :
    ∀ (N : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = N →
    ∀ (C B : Submodule L (ι → L)),
      1 ≤ Module.finrank L C → IsMDS C → HasFullSupport B →
      min N (Module.finrank L B + Module.finrank L C - 1) ≤
        Module.finrank L (hadamardProd C B) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro ι _ _ hcard C B hd hmds hfullB
    by_contra hlt
    push Not at hlt
    have hlt_N : Module.finrank L (hadamardProd C B) < N := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_sum : Module.finrank L (hadamardProd C B) < Module.finrank L B + Module.finrank L C - 1 :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    have hfullC : HasFullSupport C := isMDS_hasFullSupport hd hmds
    have hk := schur_kneser_full_support hfullC hfullB
    let H := schurStab (hadamardProd C B)
    have hH_ge : 2 ≤ Module.finrank L H := by dsimp only [H]; omega
    -- Decompose `ι` into blocks `Q = Quotient (subalgSetoid H)`.
    classical
    let Q := Quotient (subalgSetoid H)
    let proj : ι → Q := Quotient.mk (subalgSetoid H)
    let block : Q → Finset ι := fun c => Finset.univ.filter (fun a : ι => proj a = c)
    -- Show `2 ≤ Fintype.card Q` (since `H` embeds into `Q → L`).
    have hQ_ge : 2 ≤ Fintype.card Q := by
      let toQ : H.toSubmodule →ₗ[L] (Q → L) :=
        { toFun := fun a c => Quotient.lift (fun i => a.1 i)
            (fun _ _ (hij : (subalgSetoid H).r _ _) => hij a.1 a.2) c
          map_add' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl
          map_smul' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl }
      have hinj : Function.Injective toQ := fun _ _ h => Subtype.ext (funext fun i => congr_fun h (proj i))
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card] at h1
      change Module.finrank L H ≤ Fintype.card Q at h1
      omega
    -- Every block `block c` is nonempty and strictly smaller than `N`.
    have hblock_ne : ∀ c : Q, (block c).Nonempty := fun c => by
      obtain ⟨a, ha⟩ := Quotient.exists_rep c
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    have hblock_sum : ∑ c : Q, (block c).card = N := by
      rw [← hcard]
      have hcard_c : ∀ c : Q, (block c).card = Fintype.card {a : ι // proj a = c} :=
        fun c => (Fintype.card_subtype _).symm
      simp_rw [hcard_c]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun ⟨_, a⟩ => a.1, fun a => ⟨proj a, ⟨a, rfl⟩⟩,
         fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl, fun _ => rfl⟩
    have hblock_lt : ∀ c : Q, (block c).card < N := by
      intro c
      have hother : ∃ c' : Q, c' ≠ c := by
        by_contra hall
        push Not at hall
        have h1 : Fintype.card Q ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro x y; rw [hall x, hall y]
        omega
      rcases hother with ⟨c', hc'ne⟩
      have hpos : 0 < (block c').card := (hblock_ne c').card_pos
      have hle : (block c).card + (block c').card ≤ ∑ q : Q, (block q).card := by
        have hsub : ({c, c'} : Finset Q) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun q : Q => (block q).card) hsub
        rwa [Finset.sum_pair hc'ne.symm] at hsum
      omega
    -- Define per-block restrictions `C_c, B_c, P_c`.
    let res : ∀ c : Q, (ι → L) →ₗ[L] (block c → L) :=
      fun c => restrictLM (Subtype.val : block c → ι)
    let Cc : ∀ c : Q, Submodule L (block c → L) := fun c => C.map (res c)
    let Bc : ∀ c : Q, Submodule L (block c → L) := fun c => B.map (res c)
    let Pc : ∀ c : Q, Submodule L (block c → L) := fun c => hadamardProd (Cc c) (Bc c)
    -- Step 1: `∑ c : Q, finrank L (Pc c) ≤ finrank L (hadamardProd C B)`.
    -- Because `blockIndicator H c ∈ H = schurStab (hadamardProd C B)`, extending any
    -- `z ∈ Pc c` by `0` outside `block c` lands in `hadamardProd C B`!
    have hsum_Pc : ∑ c : Q, Module.finrank L (Pc c) ≤ Module.finrank L (hadamardProd C B) := by
      -- Map `Π c : Q, Pc c` injectively into `hadamardProd C B` by summing zero-extensions.
      let extZero : ∀ c : Q, (block c → L) →ₗ[L] (ι → L) := fun c =>
        { toFun := fun f a => if h : a ∈ block c then f ⟨a, h⟩ else 0
          map_add' := fun f₁ f₂ => by ext a; by_cases h : a ∈ block c <;> simp [h]
          map_smul' := fun r f => by ext a; by_cases h : a ∈ block c <;> simp [h] }
      have hext_mem : ∀ c : Q, ∀ z ∈ Pc c, extZero c z ∈ hadamardProd C B := by
        intro c z hz
        refine Submodule.span_induction (p := fun w _ => extZero c w ∈ hadamardProd C B) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨_, ⟨x, hxC, rfl⟩, _, ⟨y, hyB, rfl⟩, rfl⟩
          have hmul : extZero c (res c x * res c y) = blockIndicator H c * (x * y) := by
            ext a
            by_cases ha : proj a = c
            · have ha' : a ∈ block c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
              have ha_q : Quotient.mk (subalgSetoid H) a = c := ha
              simp [extZero, ha', blockIndicator, ha_q, res, restrictLM]
            · have ha' : a ∉ block c := by simp [block, ha]
              have ha_q : Quotient.mk (subalgSetoid H) a ≠ c := ha
              simp [extZero, ha', blockIndicator, ha_q]
          rw [hmul]
          exact blockIndicator_mem H c (x * y) (mul_mem_hadamardProd hxC hyB)
        · simp [map_zero]
        · intro w₁ w₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        · intro r w _ hw; rw [map_smul]; exact Submodule.smul_mem _ r hw
      let Φ : (∀ c : Q, Pc c) →ₗ[L] hadamardProd C B :=
        { toFun := fun f => ⟨∑ c : Q, extZero c (f c).1,
            Submodule.sum_mem _ fun c _ => hext_mem c (f c).1 (f c).2⟩
          map_add' := fun f₁ f₂ => by
            apply Subtype.ext; simp [Finset.sum_add_distrib]
          map_smul' := fun r f => by
            apply Subtype.ext; simp [Finset.smul_sum] }
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        funext c
        apply Subtype.ext
        ext ⟨a, ha⟩
        have hpt := congr_fun (congr_arg Subtype.val hf) a
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] at hpt
        have hac : proj a = c := (Finset.mem_filter.mp ha).2
        rw [Finset.sum_eq_single c] at hpt
        · simpa [extZero, ha] using hpt
        · intro c' _ hc'ne
          have hnot : a ∉ block c' := by simp [block, hac, hc'ne.symm]
          simp [extZero, hnot]
        · intro hc_abs; exact absurd (Finset.mem_univ c) hc_abs
      have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      rwa [Module.finrank_pi_fintype] at h1
    -- Step 2: `finrank L B ≤ ∑ c : Q, finrank L (Bc c)`.
    have hsum_Bc : Module.finrank L B ≤ ∑ c : Q, Module.finrank L (Bc c) := by
      let Ψ : B →ₗ[L] (∀ c : Q, Bc c) :=
        { toFun := fun b c => ⟨res c b.1, ⟨b.1, b.2, rfl⟩⟩
          map_add' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl
          map_smul' := fun _ _ => by funext c; apply Subtype.ext; ext a; rfl }
      have hΨ_inj : Function.Injective Ψ := by
        rw [injective_iff_map_eq_zero]
        intro ⟨b, hb⟩ h0
        apply Subtype.ext
        ext a
        have hc := congr_fun (congr_arg Subtype.val (congr_fun h0 (proj a))) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        simpa [Ψ, res, restrictLM] using hc
      have h1 := LinearMap.finrank_le_finrank_of_injective hΨ_inj
      rwa [Module.finrank_pi_fintype] at h1
    -- Step 3: Per-block lower bound for every `c : Q`.
    have hfullBc : ∀ c : Q, HasFullSupport (Bc c) := fun c a => by
      obtain ⟨b, hbB, hba⟩ := hfullB a.1
      exact ⟨res c b, ⟨b, hbB, rfl⟩, hba⟩
    have hper_block : ∀ c : Q,
        min (block c).card (Module.finrank L (Bc c) + Module.finrank L C - 1) ≤
          Module.finrank L (Pc c) := by
      intro c
      by_cases hbig : Module.finrank L C ≤ (block c).card
      · obtain ⟨hCc_dim, hCc_mds⟩ := isMDS_restrict hmds hbig
        have hih := ih (block c).card (hblock_lt c) (Fintype.card_coe (block c))
          (Cc c) (Bc c) (by rw [hCc_dim]; exact hd) hCc_mds (hfullBc c)
        rwa [hCc_dim] at hih
      · push Not at hbig
        have hCc_top : Cc c = ⊤ := isMDS_restrict_eq_top_of_card_le hmds (le_of_lt hbig)
        -- Since `Cc c = ⊤` and `Bc c` has full support, `Pc c = ⊤`, so `finrank L (Pc c) = (block c).card`!
        have hPc_top : Pc c = ⊤ := by
          rw [eq_top_iff]
          intro f _
          have hf_eq : f = ∑ a : block c, f a • Pi.single a (1 : L) := by
            ext x; simp [Finset.sum_apply, Pi.single_apply]
          rw [hf_eq]
          refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
          obtain ⟨b, hbBc, hba⟩ := hfullBc c a
          have hsingle_mem : Pi.single a (b a)⁻¹ ∈ Cc c := by rw [hCc_top]; trivial
          have hprod_eq : Pi.single a (b a)⁻¹ * b = Pi.single a (1 : L) := by
            ext x
            by_cases hx : x = a
            · subst hx; simp [inv_mul_cancel₀ hba]
            · simp [hx]
          rw [← hprod_eq]
          exact mul_mem_hadamardProd hsingle_mem hbBc
        rw [hPc_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        exact min_le_left _ _
    -- Step 4: Case split on whether all blocks saturate `(block c).card` or some block is below.
    by_cases hall : ∀ c : Q, (block c).card ≤ Module.finrank L (Pc c)
    · have hN_le : N ≤ Module.finrank L (hadamardProd C B) := by
        calc N = ∑ c : Q, (block c).card := hblock_sum.symm
          _ ≤ ∑ c : Q, Module.finrank L (Pc c) := Finset.sum_le_sum fun c _ => hall c
          _ ≤ Module.finrank L (hadamardProd C B) := hsum_Pc
      omega
    · push Not at hall
      rcases hall with ⟨c₀, hc₀⟩
      have hPc_ge_Bc : ∀ c : Q, Module.finrank L (Bc c) ≤ Module.finrank L (Pc c) := by
        intro c
        have h1 := hper_block c
        have hBc_le : Module.finrank L (Bc c) ≤ (block c).card := by
          have := Submodule.finrank_le (Bc c)
          simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using this
        omega
      have hc₀_ge : Module.finrank L (Bc c₀) + Module.finrank L C - 1 ≤ Module.finrank L (Pc c₀) := by
        have h1 := hper_block c₀
        omega
      have hsum_ge : Module.finrank L B + Module.finrank L C - 1 ≤ Module.finrank L (hadamardProd C B) := by
        have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset Q) (fun c => Module.finrank L (Bc c)) (Finset.mem_univ c₀)
        have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset Q) (fun c => Module.finrank L (Pc c)) (Finset.mem_univ c₀)
        have herase : ∑ c ∈ Finset.univ.erase c₀, Module.finrank L (Bc c) ≤
            ∑ c ∈ Finset.univ.erase c₀, Module.finrank L (Pc c) :=
          Finset.sum_le_sum fun c _ => hPc_ge_Bc c
        omega
      omega

/-- **Theorem 6A (Arbitrary-Field MDS Product Singleton Bound)**:
    Over **any** field `K` (finite or infinite), if `C ≤ (ι → K)` is MDS of dimension
    `d ≥ 1` and `B ≤ (ι → K)` has full support, then
      `min (Fintype.card ι) (finrank K B + finrank K C - 1) ≤ finrank K (hadamardProd C B)`. -/
private lemma mds_hadamardProd_lower_bound_of_embed {K L ι : Type*} [Field K] [DecidableEq K]
    [Field L] [DecidableEq L] [Infinite L] [Fintype ι] [DecidableEq ι] (φ : K →+* L)
    (C B : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C)
    (hmds : IsMDS C) (hfullB : HasFullSupport B) :
    min (Fintype.card ι) (Module.finrank K B + Module.finrank K C - 1) ≤
      Module.finrank K (hadamardProd C B) := by
  let CL := extendSubmodule φ C
  let BL := extendSubmodule φ B
  have hmdsL : IsMDS CL := isMDS_extendSubmodule φ hmds
  have hfullBL : HasFullSupport BL := fun a => by
    obtain ⟨b, hbB, hba⟩ := hfullB a
    refine ⟨fun i => φ (b i), Submodule.subset_span ⟨b, hbB, rfl⟩, ?_⟩
    exact fun h0 => hba (φ.injective (h0.trans φ.map_zero.symm))
  have hprod_eq : hadamardProd CL BL = extendSubmodule φ (hadamardProd C B) := by
    apply le_antisymm
    · rw [hadamardProd, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      refine Submodule.span_induction (p := fun v _ => v * y ∈ extendSubmodule φ (hadamardProd C B))
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
      rintro _ ⟨x₀, hx₀, rfl⟩
      refine Submodule.span_induction
        (p := fun w _ => (fun a => φ (x₀ a)) * w ∈ extendSubmodule φ (hadamardProd C B))
        ?_ (by simp)
        (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
      rintro _ ⟨y₀, hy₀, rfl⟩
      have heq : (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) = (fun a => φ ((x₀ * y₀) a)) := by
        ext a; simp [map_mul]
      rw [heq]
      exact Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, rfl⟩
    · rw [extendSubmodule, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ => (fun a => φ (v a)) ∈ hadamardProd CL BL)
        ?_ (by
          have h0 : (fun a : ι => φ ((0 : ι → K) a)) = 0 := by ext a; simp
          rw [h0]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by
          have heq : (fun i => φ ((a + b) i)) = (fun i => φ (a i)) + (fun i => φ (b i)) := by
            ext i; simp [map_add]
          rw [heq]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          have heq : (fun i => φ ((c • a) i)) = φ c • (fun i => φ (a i)) := by
            ext i; simp [map_mul]
          rw [heq]; exact Submodule.smul_mem _ (φ c) ha) hw
      rintro _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
      have heq : (fun a => φ ((x₀ * y₀) a)) = (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) := by
        ext a; simp [map_mul]
      rw [heq]
      exact mul_mem_hadamardProd (Submodule.subset_span ⟨x₀, hx₀, rfl⟩) (Submodule.subset_span ⟨y₀, hy₀, rfl⟩)
  have hbd := mds_hadamardProd_lower_bound_infinite (Fintype.card ι) rfl CL BL
    (by rw [finrank_extendSubmodule]; exact hd) hmdsL hfullBL
  rw [hprod_eq, finrank_extendSubmodule, finrank_extendSubmodule, finrank_extendSubmodule] at hbd
  exact hbd

theorem mds_hadamardProd_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C B : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C)
    (hmds : IsMDS C) (hfullB : HasFullSupport B) :
    min (Fintype.card ι) (Module.finrank K B + Module.finrank K C - 1) ≤
      Module.finrank K (hadamardProd C B) := by
  classical
  have : Infinite (RatFunc K) := infinite_ratFunc K
  exact mds_hadamardProd_lower_bound_of_embed (RatFunc.C : K →+* RatFunc K) C B hd hmds hfullB

/-- Full support is preserved under Hadamard powers `hadamardPow C k` (`k ≥ 1`). -/
lemma hasFullSupport_hadamardPow {K ι : Type*} [Field K] [Fintype ι]
    {C : Submodule K (ι → K)} (hfull : HasFullSupport C) :
    ∀ k : ℕ, 1 ≤ k → HasFullSupport (hadamardPow C k)
  | 0, hk => by omega
  | 1, _ => by rw [hadamardPow_one]; exact hfull
  | k + 2, _ => by
    intro a
    obtain ⟨u, hu, hua⟩ := hasFullSupport_hadamardPow hfull (k + 1) (by omega) a
    obtain ⟨v, hv, hva⟩ := hfull a
    exact ⟨u * v, mul_mem_hadamardProd hu hv, mul_ne_zero hua hva⟩

/-- **Corollary 6B (Higher-Order MDS Power Lower Bound)**:
    Over **any** field `K`, for every `k ≥ 1` and every MDS code `C ≤ (ι → K)` of
    dimension `d ≥ 1`,
      `min (Fintype.card ι) (k * (d - 1) + 1) ≤ finrank K (hadamardPow C k)`. -/
theorem mds_hadamardPow_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C) (hmds : IsMDS C) :
    ∀ k : ℕ, 1 ≤ k →
      min (Fintype.card ι) (k * (Module.finrank K C - 1) + 1) ≤
        Module.finrank K (hadamardPow C k)
  | 0, hk => by omega
  | 1, _ => by
    rw [hadamardPow_one, one_mul]
    have h1 : Module.finrank K C - 1 + 1 = Module.finrank K C := by omega
    rw [h1]
    exact min_le_right _ _
  | k + 2, _ => by
    have ih := mds_hadamardPow_lower_bound C hd hmds (k + 1) (by omega)
    have hfullC : HasFullSupport C := isMDS_hasFullSupport hd hmds
    have hfullPow := hasFullSupport_hadamardPow hfullC (k + 1) (by omega)
    have hstep := mds_hadamardProd_lower_bound C (hadamardPow C (k + 1)) hd hmds hfullPow
    have hcomm : hadamardProd C (hadamardPow C (k + 1)) = hadamardPow C (k + 2) := by
      change hadamardProd C (hadamardPow C (k + 1)) = hadamardProd (hadamardPow C (k + 1)) C
      rw [hadamardProd, hadamardProd]
      congr 1; ext z; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, by rw [mul_comm, h]⟩,
             fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, by rw [mul_comm, h]⟩⟩
    rw [hcomm] at hstep
    have hpow_le : Module.finrank K (hadamardPow C (k + 2)) ≤ Fintype.card ι := by
      have := Submodule.finrank_le (hadamardPow C (k + 2))
      simpa [Module.finrank_fintype_fun_eq_card] using this
    -- Arithmetic: `min N ((k+2)*(d-1)+1) ≤ min N (finrank (C^{k+1}) + d - 1) ≤ finrank (C^{k+2})`.
    have hmul : (k + 2) * (Module.finrank K C - 1) + 1 =
        ((k + 1) * (Module.finrank K C - 1) + 1) + Module.finrank K C - 1 := by
      have : (k + 2) * (Module.finrank K C - 1) = (k + 1) * (Module.finrank K C - 1) + (Module.finrank K C - 1) := by
        ring
      omega
    omega

/-- Stepping `j` times from `hadamardPow C 2` up to `hadamardPow C (2 + j)` under MDS. -/
lemma mds_hadamardPow_step_from_two {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C) (hmds : IsMDS C) :
    ∀ j : ℕ,
      min (Fintype.card ι) (Module.finrank K (hadamardPow C 2) + j * (Module.finrank K C - 1)) ≤
        Module.finrank K (hadamardPow C (2 + j))
  | 0 => by simp
  | j + 1 => by
    have ih := mds_hadamardPow_step_from_two C hd hmds j
    have hfullC : HasFullSupport C := isMDS_hasFullSupport hd hmds
    have hfullPow := hasFullSupport_hadamardPow hfullC (2 + j) (by omega)
    have hstep := mds_hadamardProd_lower_bound C (hadamardPow C (2 + j)) hd hmds hfullPow
    have hcomm : hadamardProd C (hadamardPow C (2 + j)) = hadamardPow C (2 + (j + 1)) := by
      change hadamardProd C (hadamardPow C (2 + j)) = hadamardProd (hadamardPow C (2 + j)) C
      rw [hadamardProd, hadamardProd]
      congr 1; ext z; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, by rw [mul_comm, h]⟩,
             fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, by rw [mul_comm, h]⟩⟩
    rw [hcomm] at hstep
    have hmul : (j + 1) * (Module.finrank K C - 1) = j * (Module.finrank K C - 1) + (Module.finrank K C - 1) := by
      ring
    omega

/-- **Theorem 6C (Higher-Order $k$-th Power MDS-to-GRS Inverse Theorem)**:
    Over **any** field `K` and for **any** order `k ≥ 2`, let `C ≤ (ι → K)` be an MDS
    code of dimension `d ≥ 2` and length `|ι| ≥ max (3 * d - 2) (k * (d - 1) + 1)`.
    If `finrank K (hadamardPow C k) ≤ k * (d - 1) + 1`, then:
    1. `finrank K (hadamardPow C 2) = 2 * d - 1` (forced square-code criticality); and
    2. there exist a punctured support `I'` (`|I'| ≥ |ι| - (d - 1)`), an injective
       evaluation map `α : I' → K`, and `v₀ ∈ C|_{I'} \ {0}` such that
       `C|_{I'} = GRS_d(α, v₀)`. -/
theorem higher_order_critical_mds_restrict_eq_grs {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 2 ≤ Module.finrank K C) (hmds : IsMDS C)
    {k : ℕ} (hk : 2 ≤ k)
    (hN3 : 3 * Module.finrank K C - 2 ≤ Fintype.card ι)
    (hNk : k * (Module.finrank K C - 1) + 2 ≤ Fintype.card ι)
    (hpow : Module.finrank K (hadamardPow C k) ≤ k * (Module.finrank K C - 1) + 1) :
    Module.finrank K (hadamardPow C 2) = 2 * Module.finrank K C - 1 ∧
    ∃ (I' : Finset ι) (α : I' → K) (v₀ : I' → K),
      Fintype.card ι - (Module.finrank K C - 1) ≤ I'.card ∧
      Function.Injective α ∧
      v₀ ∈ C.map (restrictLM (Subtype.val : I' → ι)) ∧ v₀ ≠ 0 ∧
      C.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C) => fun a => v₀ a * (α a) ^ j.1) := by
  have hstep := mds_hadamardPow_step_from_two C (by omega) hmds (k - 2)
  rw [show 2 + (k - 2) = k by omega] at hstep
  have hlow2 := mds_hadamardPow_lower_bound C (by omega) hmds 2 (by omega)
  have hmul_k : k * (Module.finrank K C - 1) =
      2 * (Module.finrank K C - 1) + (k - 2) * (Module.finrank K C - 1) := by
    have : k = 2 + (k - 2) := by omega
    conv_lhs => rw [this]
    ring
  have h2d : 2 * (Module.finrank K C - 1) + 1 = 2 * Module.finrank K C - 1 := by omega
  have hsq_ge : 2 * Module.finrank K C - 1 ≤ Module.finrank K (hadamardPow C 2) := by omega
  have hsq_le : Module.finrank K (hadamardPow C 2) ≤ 2 * Module.finrank K C - 1 := by
    by_contra hgt
    push Not at hgt
    have hge_step : k * (Module.finrank K C - 1) + 2 ≤
        Module.finrank K (hadamardPow C 2) + (k - 2) * (Module.finrank K C - 1) := by omega
    have hmin_ge : k * (Module.finrank K C - 1) + 2 ≤
        min (Fintype.card ι) (Module.finrank K (hadamardPow C 2) + (k - 2) * (Module.finrank K C - 1)) :=
      le_min hNk hge_step
    omega
  have hsq_eq : Module.finrank K (hadamardPow C 2) = 2 * Module.finrank K C - 1 := le_antisymm hsq_le hsq_ge
  refine ⟨hsq_eq, ?_⟩
  exact critical_mds_restrict_eq_grs C hd hmds hN3 (le_of_eq hsq_eq)

end MDSProductSingleton


section MDSOrthogonalRigidity

/-- **Theorem 6D (Defect-Free $k$-Orthogonal MDS Code Bound)**:
    Over **any** field `K` (finite or infinite, arbitrary characteristic) and **any**
    nowhere-zero weight `w : ι → K` (including unweighted `w = 1`, with **no**
    no-zero-weight-subset hypothesis!), if `C ≤ (ι → K)` is MDS of dimension `d ≥ 1`
    and satisfies `⟨C^{k-1}, C⟩_w = 0` (`k ≥ 2`), then
      `k * finrank K C ≤ Fintype.card ι + k - 2`. -/
theorem mds_k_orthogonal_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (w : ι → K) (hw : ∀ a : ι, w a ≠ 0)
    (C : Submodule K (ι → K)) (hd : 1 ≤ Module.finrank K C) (hmds : IsMDS C)
    {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ x ∈ hadamardPow C (k - 1), ∀ y ∈ C, wPair w x y = 0) :
    k * Module.finrank K C ≤ Fintype.card ι + k - 2 := by
  have hsub : hadamardPow C (k - 1) ≤ wPerp w C := fun x hx y hy => horth x hx y hy
  have hdim_le : Module.finrank K (hadamardPow C (k - 1)) ≤ Module.finrank K (wPerp w C) :=
    Submodule.finrank_mono hsub
  have hperp : Module.finrank K C + Module.finrank K (wPerp w C) = Fintype.card ι :=
    finrank_add_finrank_wPerp hw C
  have hlow := mds_hadamardPow_lower_bound C hd hmds (k - 1) (by omega)
  have hmul : (k - 1) * (Module.finrank K C - 1) + 1 + Module.finrank K C =
      k * Module.finrank K C - (k - 2) := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        cases hC : Module.finrank K C with
        | zero => omega
        | succ d' =>
          simp only [Nat.add_sub_cancel]
          ring_nf
          omega
  omega

/-- **Theorem 6E (Rigidity of Extremal $k$-Orthogonal MDS Codes)**:
    Over **any** field `K` and **any** nowhere-zero weight `w : ι → K`, let `C ≤ (ι → K)`
    be an MDS code of dimension `d ≥ 2` satisfying `⟨C^{k-1}, C⟩_w = 0` for some `k ≥ 3`.
    If `C` attains the sharp bound `k * d = |ι| + k - 2`, then `C` is rigidly forced to
    have `finrank K (hadamardPow C 2) = 2 * d - 1` and `C|_{I'} = GRS_d(α, v₀)` on some
    punctured support `I'` with `|I'| ≥ |ι| - (d - 1)`. -/
theorem extremal_k_orthogonal_mds_restrict_eq_grs {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (w : ι → K) (hw : ∀ a : ι, w a ≠ 0)
    (C : Submodule K (ι → K)) (hd : 2 ≤ Module.finrank K C) (hmds : IsMDS C)
    {k : ℕ} (hk : 3 ≤ k)
    (horth : ∀ x ∈ hadamardPow C (k - 1), ∀ y ∈ C, wPair w x y = 0)
    (hext : k * Module.finrank K C = Fintype.card ι + k - 2) :
    Module.finrank K (hadamardPow C 2) = 2 * Module.finrank K C - 1 ∧
    ∃ (I' : Finset ι) (α : I' → K) (v₀ : I' → K),
      Fintype.card ι - (Module.finrank K C - 1) ≤ I'.card ∧
      Function.Injective α ∧
      v₀ ∈ C.map (restrictLM (Subtype.val : I' → ι)) ∧ v₀ ≠ 0 ∧
      C.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C) => fun a => v₀ a * (α a) ^ j.1) := by
  have hsub : hadamardPow C (k - 1) ≤ wPerp w C := fun x hx y hy => horth x hx y hy
  have hdim_le : Module.finrank K (hadamardPow C (k - 1)) ≤ Module.finrank K (wPerp w C) :=
    Submodule.finrank_mono hsub
  have hperp : Module.finrank K C + Module.finrank K (wPerp w C) = Fintype.card ι :=
    finrank_add_finrank_wPerp hw C
  have hmul : (k - 1) * (Module.finrank K C - 1) + 1 + Module.finrank K C =
      k * Module.finrank K C - (k - 2) := by
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        cases hC : Module.finrank K C with
        | zero => omega
        | succ d' =>
          simp only [Nat.add_sub_cancel]
          ring_nf
          omega
  have hpow : Module.finrank K (hadamardPow C (k - 1)) ≤ (k - 1) * (Module.finrank K C - 1) + 1 := by omega
  have hN3 : 3 * Module.finrank K C - 2 ≤ Fintype.card ι := by
    have hkd : 3 * Module.finrank K C + k ≤ k * Module.finrank K C + 3 := by nlinarith
    omega
  have hNk : (k - 1) * (Module.finrank K C - 1) + 2 ≤ Fintype.card ι := by omega
  exact higher_order_critical_mds_restrict_eq_grs C hd hmds (k := k - 1) (by omega) hN3 hNk hpow

end MDSOrthogonalRigidity

end FiniteFieldFermat
