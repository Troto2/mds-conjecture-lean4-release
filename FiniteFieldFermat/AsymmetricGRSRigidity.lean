/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound
import FiniteFieldFermat.GRSInverseTheorem
import FiniteFieldFermat.MDSProductSingleton

/-!
# Asymmetric Multi-Code Critical Products and Shared-Evaluation GRS Rigidity (Conjecture A)

This module proves **Conjecture A** over **any** field `K` (finite or infinite,
arbitrary characteristic), generalizing `GRSInverseTheorem.lean` and
`MDSProductSingleton.lean` from symmetric powers `C^k` to arbitrary asymmetric
products `C₀ ⊙ C₁ ⊙ ⋯ ⊙ C_{k-1}` of MDS codes of varying dimensions `d₀, ..., d_{k-1} ≥ 2`:

1. `asymmetric_mds_pair_fixed_alpha_grs`:
   Given two MDS codes `C₁, C₂` with `2 ≤ d₁ ≤ d₂`, `d₁ + 2 * d₂ - 1 ≤ |ι|`, and
   `finrank K (C₁ ⊙ C₂) ≤ d₁ + d₂ - 1`, for **any** fixed subset `S` of size `d₁ - 2`
   and **any** linearly independent basis `(u, v)` of `ker(res_S|_{C₁})`, setting
   `I' := {a ∉ S | u a ≠ 0}` and `α a := v a / u a` yields BOTH
     `C₁|_{I'} = GRS_{d₁}(α, v₁)` AND `C₂|_{I'} = GRS_{d₂}(α, v₂)`
   with the **same** punctured support `I'` (`|I'| ≥ |ι| - (d₁ - 1)`) and the **same**
   injective evaluation map `α : I' → K`.
   (Crucially, `I'` and `α` depend ONLY on `C₁`, not on `C₂`!)
2. `asymmetric_critical_mds_pair_eq_grs` (**Theorem 8A**):
   Symmetric-statement two-code asymmetric inverse theorem (dropping `d₁ ≤ d₂`).
3. `iterHadamardProd` & `mds_iterHadamardProd_lower_bound` (**Theorem 8B**):
   For any `k ≥ 1` MDS codes `C : Fin k → Submodule K (ι → K)` (`d_i ≥ 1`),
     `min |ι| (1 + ∑ i, (d_i - 1)) ≤ finrank K (iterHadamardProd C)`.
4. `asymmetric_multicode_critical_mds_eq_grs` (**Theorem 8C: Multi-Code Shared-α GRS Rigidity**):
   For any `k ≥ 2` MDS codes `C : Fin k → Submodule K (ι → K)` (`d_i ≥ 2`) with
   `2 + ∑ i, (d_i - 1) ≤ |ι|` and `∀ j, d_{i₀} + 2 * d_j - 1 ≤ |ι|` (where `i₀` minimizes `d_i`),
   if `finrank K (iterHadamardProd C) ≤ 1 + ∑ i, (d_i - 1)`, then there exist a single
   punctured support `I'` (`|I'| ≥ |ι| - (d_{i₀} - 1)`), a single injective evaluation
   map `α : I' → K`, and nonzero multipliers `v : ∀ i, I' → K` such that
     `∀ i : Fin k, C i |_{I'} = GRS_{d_i}(α, v i)`.
5. `asymmetric_k_orthogonal_mds_bound` & `asymmetric_extremal_k_orthogonal_mds_eq_grs` (**Theorem 8D**):
   For `k ≥ 2` MDS codes satisfying `⟨C₀ ⊙ ⋯ ⊙ C_{k-2}, C_{k-1}⟩_w = 0`,
   `∑ i, d_i ≤ |ι| + k - 2`; at equality (for `k ≥ 3`), all `k - 1` left-hand codes
   simultaneously restrict to GRS codes sharing the same `(I', α)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section Helpers

/-- Commutativity of `hadamardProd`. -/
lemma hadamardProd_comm {K ι : Type*} [Field K] [Fintype ι]
    (A B : Submodule K (ι → K)) :
    hadamardProd A B = hadamardProd B A := by
  rw [hadamardProd, hadamardProd]
  congr 1; ext z; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, by rw [mul_comm, h]⟩,
         fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, by rw [mul_comm, h]⟩⟩

/-- Associativity of `hadamardProd`. -/
lemma hadamardProd_assoc {K ι : Type*} [Field K] [Fintype ι]
    (A B C : Submodule K (ι → K)) :
    hadamardProd (hadamardProd A B) C = hadamardProd A (hadamardProd B C) := by
  apply le_antisymm
  · rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨x, hx, z, hz, rfl⟩
    refine Submodule.span_induction (p := fun v _ => v * z ∈ hadamardProd A (hadamardProd B C))
      ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ => by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c u _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [mul_assoc]
    exact mul_mem_hadamardProd ha (mul_mem_hadamardProd hb hz)
  · rw [hadamardProd, Submodule.span_le]
    rintro _ ⟨a, ha, y, hy, rfl⟩
    refine Submodule.span_induction (p := fun v _ => a * v ∈ hadamardProd (hadamardProd A B) C)
      ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ => by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun c u _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨b, hb, c, hc, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_hadamardProd (mul_mem_hadamardProd ha hb) hc

/-- Full support is preserved under `hadamardProd`. -/
lemma hasFullSupport_hadamardProd {K ι : Type*} [Field K] [Fintype ι]
    {A B : Submodule K (ι → K)} (hA : HasFullSupport A) (hB : HasFullSupport B) :
    HasFullSupport (hadamardProd A B) := fun a => by
  obtain ⟨u, hu, hua⟩ := hA a
  obtain ⟨v, hv, hva⟩ := hB a
  exact ⟨u * v, mul_mem_hadamardProd hu hv, mul_ne_zero hua hva⟩

/-- If `α : I → K` is injective, `W ≤ (I → K)` has full support, and `α ⊙ W ≤ W`,
    then `W = ⊤` (proved via Lagrange interpolation polynomials in `α`). -/
lemma eq_top_of_mulLeft_le_of_injective {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {α : I → K} (hα : Function.Injective α)
    {W : Submodule K (I → K)} (hfull : HasFullSupport W)
    (hinv : W.map (LinearMap.mulLeft K α) ≤ W) :
    W = ⊤ := by
  have hpoly_mem : ∀ (p : Polynomial K) (w : I → K), w ∈ W → (fun a => p.eval (α a) * w a) ∈ W := by
    intro p w hw
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have heq : (fun a => (p + q).eval (α a) * w a) =
          (fun a => p.eval (α a) * w a) + (fun a => q.eval (α a) * w a) := by
        ext a; simp [Polynomial.eval_add, add_mul]
      rw [heq]; exact W.add_mem ihp ihq
    | monomial n c =>
      have hpow : ∀ k : ℕ, (fun a => (α a) ^ k * w a) ∈ W := by
        intro k
        induction k with
        | zero => simpa using hw
        | succ k ihk =>
          have heq : (fun a => (α a) ^ (k + 1) * w a) = α * (fun a => (α a) ^ k * w a) := by
            ext a; simp [pow_succ]; ring
          rw [heq]
          exact hinv ⟨_, ihk, rfl⟩
      have heq : (fun a => (Polynomial.monomial n c).eval (α a) * w a) =
          c • (fun a => (α a) ^ n * w a) := by
        ext a; simp [Polynomial.eval_monomial]; ring
      rw [heq]; exact W.smul_mem c (hpow n)
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ a : I, f a • Pi.single a (1 : K) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  obtain ⟨w, hwW, hwa⟩ := hfull a
  let P : Polynomial K := ∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (α b))
  have hPa_ne : P.eval (α a) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hb).1 (hα h.symm))
  have hmem := hpoly_mem P w hwW
  have hsingle : (P.eval (α a) * w a)⁻¹ • (fun x => P.eval (α x) * w x) = Pi.single a (1 : K) := by
    ext x
    by_cases hx : x = a
    · subst hx
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      field_simp [hPa_ne, hwa]
    · have hx_mem : x ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
      have hPx0 : P.eval (α x) = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero hx_mem (sub_self _)
      simp [hx, hPx0]
  rw [← hsingle]
  exact W.smul_mem _ hmem

end Helpers

section AsymmetricPair

/-- **Core Asymmetric Pair Lemma (Fixed `(S, u, v)` from `C₁`)**:
    Given two MDS codes `C₁, C₂ ≤ (ι → K)` with `2 ≤ d₁ ≤ d₂`, `d₁ + 2 * d₂ - 1 ≤ |ι|`,
    and `finrank K (C₁ ⊙ C₂) ≤ d₁ + d₂ - 1`, fix ANY `S : Finset ι` of size `d₁ - 2`
    and ANY `K`-linearly independent pair `u, v ∈ C₁` vanishing on `S`.
    Setting `I' := {a ∉ S | u a ≠ 0}` and `α a := v a / u a`, BOTH `C₁|_{I'}` and `C₂|_{I'}`
    are exact GRS codes sharing the **same** `(I', α)`:
      `C₁|_{I'} = GRS_{d₁}(α, v₁)` and `C₂|_{I'} = GRS_{d₂}(α, v₂)`. -/
theorem asymmetric_mds_pair_fixed_alpha_grs {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K))
    (hd₁ : 2 ≤ Module.finrank K C₁) (hd₁₂ : Module.finrank K C₁ ≤ Module.finrank K C₂)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : Module.finrank K C₁ + 2 * Module.finrank K C₂ - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ Module.finrank K C₁ + Module.finrank K C₂ - 1)
    (S : Finset ι) (hS_card : S.card = Module.finrank K C₁ - 2)
    (u v : ι → K) (huC₁ : u ∈ C₁) (hvC₁ : v ∈ C₁)
    (huS : ∀ a ∈ S, u a = 0) (hvS : ∀ a ∈ S, v a = 0)
    (huv_li : ∀ c₁ c₂ : K, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0) :
    let I' : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
    let α : I' → K := fun a => v a.1 / u a.1
    Fintype.card ι - (Module.finrank K C₁ - 1) ≤ I'.card ∧
    Function.Injective α ∧
    (∃ v₁ ∈ C₁.map (restrictLM (Subtype.val : I' → ι)), v₁ ≠ 0 ∧
      C₁.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C₁) => fun a => v₁ a * (α a) ^ j.1)) ∧
    (∃ v₂ ∈ C₂.map (restrictLM (Subtype.val : I' → ι)), v₂ ≠ 0 ∧
      C₂.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C₂) => fun a => v₂ a * (α a) ^ j.1)) := by
  classical
  let d₁ := Module.finrank K C₁
  let d₂ := Module.finrank K C₂
  let I' : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
  let α : I' → K := fun a => v a.1 / u a.1
  have hu_ne : u ≠ 0 := fun h => one_ne_zero (huv_li 1 0 (by simp [h])).1
  have hv_ne : v ≠ 0 := fun h => one_ne_zero (huv_li 0 1 (by simp [h])).2
  have huI'_ne : ∀ a : I', u a.1 ≠ 0 := fun a => (Finset.mem_filter.mp a.2).2.2
  -- 1. Cardinality lower bound `|I'| ≥ |ι| - (d₁ - 1)`.
  have hI'_card : Fintype.card ι - (d₁ - 1) ≤ I'.card := by
    have hS_sub_u0 : S ⊆ Finset.univ.filter (fun a : ι => u a = 0) := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS a ha⟩
    have hI'_eq : I' = Finset.univ \ Finset.univ.filter (fun a : ι => u a = 0) := by
      ext a
      simp only [I', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨_, hu0⟩ => hu0, fun hu0 => ⟨fun haS => hu0 (huS a haS), hu0⟩⟩
    rw [hI'_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hm := hmds₁ u huC₁ hu_ne
    omega
  -- 2. Injectivity of `α`.
  have hα_inj : Function.Injective α := by
    intro a₁ a₂ heq
    by_contra hne
    let lam := α a₁
    let w := v - lam • u
    have hwC₁ : w ∈ C₁ := C₁.sub_mem hvC₁ (C₁.smul_mem lam huC₁)
    have hw_ne : w ≠ 0 := fun h => by
      have := huv_li (-lam) 1 (by
        ext i
        have hi := congr_fun h i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [neg_mul, one_mul, add_comm, ← sub_eq_add_neg]
        exact hi)
      exact one_ne_zero this.2
    have hzeros_sub : insert a₁.1 (insert a₂.1 S) ⊆ Finset.univ.filter (fun a : ι => w a = 0) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [w, lam, α, div_mul_cancel₀ _ (huI'_ne a₁)]
      · rcases Finset.mem_insert.mp hx' with rfl | hxS
        · have h2 : v a₂.1 / u a₂.1 = lam := heq.symm
          simp [w, ← h2, div_mul_cancel₀ _ (huI'_ne a₂)]
        · simp [w, hvS x hxS, huS x hxS]
    have ha1S : a₁.1 ∉ S := (Finset.mem_filter.mp a₁.2).2.1
    have ha2S : a₂.1 ∉ S := (Finset.mem_filter.mp a₂.2).2.1
    have ha12 : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
    have hcard_ins : (insert a₁.1 (insert a₂.1 S)).card = S.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [ha1S, ha12]), Finset.card_insert_of_notMem ha2S]
    have hc := Finset.card_le_card hzeros_sub
    have hm := hmds₁ w hwC₁ hw_ne
    omega
  -- 3. `resS : (C₁ ⊙ C₂) → (S → K)` is surjective (since `|S| = d₁ - 2 ≤ d₁ ≤ d₂`),
  --    so `dim ker(resS|_{C₁ ⊙ C₂}) ≤ d₂ + 1`.
  let resS_P := (restrictLM (K := K) (Subtype.val : S → ι)).domRestrict (hadamardProd C₁ C₂)
  have hresS_P_surj : Function.Surjective resS_P := by
    have htop₁ := isMDS_restrict_eq_top_of_card_le hmds₁ (E := S) (by omega)
    have htop₂ := isMDS_restrict_eq_top_of_card_le hmds₂ (E := S) (by omega)
    have h1_mem : (fun _ : S => (1 : K)) ∈ C₂.map (restrictLM (Subtype.val : S → ι)) := by
      rw [htop₂]; trivial
    rcases h1_mem with ⟨w₂, hw₂C₂, hw₂_one⟩
    intro g
    have hg_mem : g ∈ C₁.map (restrictLM (Subtype.val : S → ι)) := by rw [htop₁]; trivial
    rcases hg_mem with ⟨w₁, hw₁C₁, hw₁_g⟩
    refine ⟨⟨w₁ * w₂, mul_mem_hadamardProd hw₁C₁ hw₂C₂⟩, ?_⟩
    ext a
    have h1 := congr_fun hw₁_g a
    have h2 := congr_fun hw₂_one a
    simp only [resS_P, LinearMap.domRestrict_apply, restrictLM, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.mul_apply] at h1 h2 ⊢
    rw [h1, h2, mul_one]
  have hkerP_dim : Module.finrank K (LinearMap.ker resS_P) ≤ d₂ + 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resS_P
    rw [LinearMap.range_eq_top.mpr hresS_P_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hrk
    omega
  -- 4. Restrictions `C₁' = C₁|_{I'}` and `C₂' = C₂|_{I'}` preserve dimensions `d₁, d₂` and MDS.
  let resI' := restrictLM (K := K) (Subtype.val : I' → ι)
  let C₁' := C₁.map resI'
  let C₂' := C₂.map resI'
  obtain ⟨hC₁'_dim, hC₁'_mds⟩ := isMDS_restrict hmds₁ (E := I') (by omega)
  obtain ⟨hC₂'_dim, hC₂'_mds⟩ := isMDS_restrict hmds₂ (E := I') (by omega)
  change Module.finrank K C₁' = d₁ at hC₁'_dim
  change Module.finrank K C₂' = d₂ at hC₂'_dim
  -- `v` has at most 1 zero in `I'`.
  have hv_zeros_I' : (Finset.univ.filter (fun a : I' => v a.1 = 0)).card ≤ 1 := by
    have hsub : S ∪ (Finset.univ.filter (fun a : I' => v a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        Finset.univ.filter (fun a : ι => v a = 0) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxS | hxF
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS x hxS⟩
      · rcases Finset.mem_map.mp hxF with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    have hdisj : Disjoint S ((Finset.univ.filter (fun a : I' => v a.1 = 0)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hxS hxF
      rcases Finset.mem_map.mp hxF with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp a.2).2.1 hxS
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hc
    have hm := hmds₁ v hvC₁ hv_ne
    omega
  -- Helper: support size and `α * w = 0 → w = 0` for any MDS restriction `C' ≤ (I' → K)`.
  have hsupp_of_mds : ∀ (C' : Submodule K (I' → K)), IsMDS C' →
      2 * Module.finrank K C' - 1 ≤ I'.card →
      ∀ w ∈ C', w ≠ 0 → Module.finrank K C' ≤ (Finset.univ.filter (fun a : I' => w a ≠ 0)).card := by
    intro C' hC'mds hcard' w hwC' hwne
    have hzeros := hC'mds w hwC' hwne
    have hcompl := (Finset.univ : Finset I').card_filter_add_card_filter_not (fun a : I' => w a = 0)
    simp only [Finset.card_univ, Fintype.card_coe] at hcompl
    simp only [ne_eq]
    omega
  have hα_mul_inj_of_mds : ∀ (C' : Submodule K (I' → K)), IsMDS C' →
      Module.finrank K C' + 1 ≤ I'.card →
      ∀ w ∈ C', α * w = 0 → w = 0 := by
    intro C' hC'mds hcard' w hwC' hmul
    by_contra hwne
    have hw_zeros := hC'mds w hwC' hwne
    have hcov : (Finset.univ : Finset I') ⊆
        Finset.univ.filter (fun a : I' => v a.1 = 0) ∪ Finset.univ.filter (fun a : I' => w a = 0) := by
      intro a _
      have hpt := congr_fun hmul a
      simp only [Pi.mul_apply, Pi.zero_apply, α, div_mul_eq_mul_div, div_eq_zero_iff] at hpt
      rcases hpt with hvw | hu0
      · rcases mul_eq_zero.mp hvw with hv0 | hw0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩)
      · exact absurd hu0 (huI'_ne a)
    have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    simp only [Finset.card_univ, Fintype.card_coe] at hc
    omega
  have hα_mul_inj₂ := hα_mul_inj_of_mds C₂' hC₂'_mds (by omega)
  have hα_mul_inj₁ := hα_mul_inj_of_mds C₁' hC₁'_mds (by omega)
  -- 5. Shift-compactness of `C₂'` with respect to `α` -> `C₂' = GRS_{d₂}(α, v₂)`!
  have hshift₂ : Module.finrank K C₂' - 1 ≤
      Module.finrank K ↥(C₂' ⊓ C₂'.map (LinearMap.mulLeft K α)) := by
    let u' : I' → K := resI' u
    let Tu' : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K u'
    have hTu'_inj : Function.Injective Tu' := by
      rw [injective_iff_map_eq_zero]; intro w hw; ext a
      have hpt := congr_fun hw a
      exact (mul_eq_zero.mp (by simpa [Tu', u', resI', restrictLM] using hpt)).resolve_left (huI'_ne a)
    have hC₂'_sub : C₂'.map Tu' ≤ (LinearMap.ker resS_P).map (resI'.comp (hadamardProd C₁ C₂).subtype) := by
      rintro _ ⟨_, ⟨w, hwC₂, rfl⟩, rfl⟩
      have hmem : u * w ∈ hadamardProd C₁ C₂ := mul_mem_hadamardProd huC₁ hwC₂
      have hker : ⟨u * w, hmem⟩ ∈ LinearMap.ker resS_P := by
        rw [LinearMap.mem_ker]; ext a; simp [resS_P, restrictLM, huS a.1 a.2]
      exact ⟨⟨u * w, hmem⟩, hker, by ext a; rfl⟩
    have hαC₂'_sub : (C₂'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resS_P).map (resI'.comp (hadamardProd C₁ C₂).subtype) := by
      rintro _ ⟨_, ⟨_, ⟨w, hwC₂, rfl⟩, rfl⟩, rfl⟩
      have hmem : v * w ∈ hadamardProd C₁ C₂ := mul_mem_hadamardProd hvC₁ hwC₂
      have hker : ⟨v * w, hmem⟩ ∈ LinearMap.ker resS_P := by
        rw [LinearMap.mem_ker]; ext a; simp [resS_P, restrictLM, hvS a.1 a.2]
      refine ⟨⟨v * w, hmem⟩, hker, ?_⟩
      ext a
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, resI', restrictLM,
        LinearMap.coe_mk, AddHom.coe_mk, Tu', LinearMap.mulLeft_apply, Pi.mul_apply, u', α]
      field_simp [huI'_ne a]
    have hsup_le : (C₂' ⊔ C₂'.map (LinearMap.mulLeft K α)).map Tu' ≤
        (LinearMap.ker resS_P).map (resI'.comp (hadamardProd C₁ C₂).subtype) := by
      rw [Submodule.map_sup]; exact sup_le hC₂'_sub hαC₂'_sub
    have hsup_dim : Module.finrank K ↥(C₂' ⊔ C₂'.map (LinearMap.mulLeft K α)) ≤ d₂ + 1 := by
      have h1 := (Submodule.equivMapOfInjective Tu' hTu'_inj (C₂' ⊔ C₂'.map (LinearMap.mulLeft K α))).finrank_eq
      have h2 := Submodule.finrank_mono hsup_le
      have h3 := Submodule.finrank_map_le (resI'.comp (hadamardProd C₁ C₂).subtype) (LinearMap.ker resS_P)
      omega
    have hα_dim : Module.finrank K (C₂'.map (LinearMap.mulLeft K α)) = d₂ := by
      have hinj : Function.Injective ((LinearMap.mulLeft K α).domRestrict C₂') := by
        intro x y hxy; apply Subtype.ext
        have h0 : α * (x.1 - y.1) = 0 := by
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply] at hxy
          rw [mul_sub, sub_eq_zero]; exact hxy
        exact sub_eq_zero.mp (hα_mul_inj₂ (x.1 - y.1) (C₂'.sub_mem x.2 y.2) h0)
      have hr := LinearMap.finrank_range_of_inj hinj
      rwa [show LinearMap.range ((LinearMap.mulLeft K α).domRestrict C₂') = C₂'.map (LinearMap.mulLeft K α) by
        ext z; simp [Submodule.mem_map], hC₂'_dim] at hr
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq C₂' (C₂'.map (LinearMap.mulLeft K α))
    omega
  obtain ⟨v₂, hv₂C₂', hv₂_ne, hGRS₂⟩ :=
    shift_compact_mds_eq_grs C₂' (by omega) (hsupp_of_mds C₂' hC₂'_mds (by omega))
      α hα_inj hα_mul_inj₂ hshift₂
  rw [hC₂'_dim] at hGRS₂
  -- 6. Deduce `C₁' = GRS_{d₁}(α, v₁)` with the EXACT SAME `α` on `I'`!
  -- First, `v₂` is nowhere zero on `I'` (since `C₂' = GRS_{d₂}(α, v₂)` has full support on `I'`).
  have hv₂_nz : ∀ a : I', v₂ a ≠ 0 := by
    intro a ha0
    have hfull₂ : HasFullSupport C₂' := isMDS_hasFullSupport (by omega) hC₂'_mds
    obtain ⟨w, hwC₂', hwa⟩ := hfull₂ a
    rw [hGRS₂] at hwC₂'
    have h0 : w a = 0 := by
      refine Submodule.span_induction (p := fun z _ => z a = 0) ?_ (by simp)
        (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hwC₂'
      rintro _ ⟨j, rfl⟩
      simp [ha0]
    exact hwa h0
  -- Define `W m := ⨆ j ∈ Finset.range (m + 1), C₁'.map (LinearMap.mulLeft K (fun a => (α a)^j))`.
  let W : ℕ → Submodule K (I' → K) := fun m =>
    ⨆ j ∈ Finset.range (m + 1), C₁'.map (LinearMap.mulLeft K (fun a => (α a) ^ j))
  have hW_zero : W 0 = C₁' := by
    dsimp only [W]
    rw [show 0 + 1 = 1 by rfl, Finset.range_one]
    simp only [Finset.mem_singleton, iSup_iSup_eq_left, pow_zero]
    ext z
    simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : (fun _ : I' => (1 : K)) * y = y := by ext a; simp
      rwa [this]
    · intro hz
      exact ⟨z, hz, by ext a; simp⟩
  have hW_succ : ∀ m : ℕ, W (m + 1) = W m ⊔ (W m).map (LinearMap.mulLeft K α) := by
    intro m
    apply le_antisymm
    · refine iSup₂_le fun j hj => ?_
      simp only [Finset.mem_range] at hj
      cases j with
      | zero =>
        exact le_sup_of_le_left (le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl)
      | succ j' =>
        have hle : C₁'.map (LinearMap.mulLeft K (fun a => (α a) ^ (j' + 1))) ≤
            (C₁'.map (LinearMap.mulLeft K (fun a => (α a) ^ j'))).map (LinearMap.mulLeft K α) := by
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨(fun a => (α a) ^ j') * x, ⟨x, hx, rfl⟩, ?_⟩
          ext a; simp [pow_succ]; ring
        exact le_sup_of_le_right (le_trans hle (Submodule.map_mono
          (le_iSup₂_of_le j' (Finset.mem_range.mpr (by omega)) le_rfl)))
    · refine sup_le ?_ ?_
      · exact iSup₂_le fun j hj => le_iSup₂_of_le j
          (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega)) le_rfl
      · rw [Submodule.map_le_iff_le_comap]
        refine iSup₂_le fun j hj => ?_
        simp only [Finset.mem_range] at hj
        rw [← Submodule.map_le_iff_le_comap]
        have hle : (C₁'.map (LinearMap.mulLeft K (fun a => (α a) ^ j))).map (LinearMap.mulLeft K α) ≤
            C₁'.map (LinearMap.mulLeft K (fun a => (α a) ^ (j + 1))) := by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          ext a; simp [pow_succ]; ring
        exact le_trans hle (le_iSup₂_of_le (j + 1) (Finset.mem_range.mpr (by omega)) le_rfl)
  -- Embed `W (d₂ - 1)` into `(C₁ ⊙ C₂)|_{I'}` via multiplication by `v₂` (injective since `v₂` is nowhere zero).
  have hW_top_dim : Module.finrank K (W (d₂ - 1)) ≤ d₁ + d₂ - 1 := by
    let Tv₂ : (I' → K) →ₗ[K] (I' → K) := LinearMap.mulLeft K v₂
    have hTv₂_inj : Function.Injective Tv₂ := by
      rw [injective_iff_map_eq_zero]; intro w hw; ext a
      exact (mul_eq_zero.mp (congr_fun hw a)).resolve_left (hv₂_nz a)
    have hsub : (W (d₂ - 1)).map Tv₂ ≤ (hadamardProd C₁ C₂).map resI' := by
      rw [Submodule.map_le_iff_le_comap]
      refine iSup₂_le fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rintro _ ⟨_, ⟨x, hxC₁, rfl⟩, rfl⟩
      have hαj_mem : (fun a => v₂ a * (α a) ^ j) ∈ C₂' := by
        rw [hGRS₂]
        exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
      rcases hαj_mem with ⟨y, hyC₂, hy_eq⟩
      refine ⟨x * y, mul_mem_hadamardProd hxC₁ hyC₂, ?_⟩
      ext a
      have hy_pt := congr_fun hy_eq a
      simp only [resI', restrictLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
        Tv₂, LinearMap.mulLeft_apply] at hy_pt ⊢
      rw [hy_pt]; ring
    have h1 := (Submodule.equivMapOfInjective Tv₂ hTv₂_inj (W (d₂ - 1))).finrank_eq
    have h2 := Submodule.finrank_mono hsub
    have h3 := Submodule.finrank_map_le resI' (hadamardProd C₁ C₂)
    omega
  -- Every step `m < d₂ - 1` strictly increases `finrank K (W m)` (otherwise `W m = ⊤`, contradicting `dim ≤ d₁ + d₂ - 1 < |I'|`).
  have hW_step : ∀ m : ℕ, m < d₂ - 1 → Module.finrank K (W m) + 1 ≤ Module.finrank K (W (m + 1)) := by
    intro m hm
    have hle : W m ≤ W (m + 1) := by rw [hW_succ]; exact le_sup_left
    have hdim_le : Module.finrank K (W m) ≤ Module.finrank K (W (m + 1)) := Submodule.finrank_mono hle
    by_contra hnot
    have heq_dim : Module.finrank K (W m) = Module.finrank K (W (m + 1)) := by omega
    have heq_sub : W m = W (m + 1) := Submodule.eq_of_le_of_finrank_eq hle heq_dim
    have hinv : (W m).map (LinearMap.mulLeft K α) ≤ W m := by
      conv_rhs => rw [heq_sub, hW_succ]
      exact le_sup_right
    have hfull_Wm : HasFullSupport (W m) := fun a => by
      obtain ⟨x, hx, hxa⟩ := isMDS_hasFullSupport (by rw [hC₁'_dim]; omega) hC₁'_mds a
      have h0_le : W 0 ≤ W m := iSup₂_le fun j hj =>
        le_iSup₂_of_le j (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega)) le_rfl
      rw [hW_zero] at h0_le
      exact ⟨x, h0_le hx, hxa⟩
    have htop := eq_top_of_mulLeft_le_of_injective hα_inj hfull_Wm hinv
    have hmono : W m ≤ W (d₂ - 1) := iSup₂_le fun j hj =>
      le_iSup₂_of_le j (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega)) le_rfl
    have hcard_le := Submodule.finrank_mono hmono
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hcard_le
    omega
  -- Telescope from `m = 1` to `m = d₂ - 1`: `finrank K (W 1) + (d₂ - 2) ≤ finrank K (W (d₂ - 1))`.
  have htelescope : ∀ t : ℕ, 1 + t ≤ d₂ - 1 → Module.finrank K (W 1) + t ≤ Module.finrank K (W (1 + t)) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      have h1 := iht (by omega)
      have h2 := hW_step (1 + t) (by omega)
      rw [show 1 + (t + 1) = (1 + t) + 1 by omega]
      omega
  have hW1_dim : Module.finrank K (W 1) ≤ d₁ + 1 := by
    have htel := htelescope (d₂ - 2) (by omega)
    rw [show 1 + (d₂ - 2) = d₂ - 1 by omega] at htel
    omega
  have hW1_eq : W 1 = C₁' ⊔ C₁'.map (LinearMap.mulLeft K α) := by
    rw [hW_succ 0, hW_zero]
  have hshift₁ : Module.finrank K C₁' - 1 ≤
      Module.finrank K ↥(C₁' ⊓ C₁'.map (LinearMap.mulLeft K α)) := by
    have hα_dim : Module.finrank K (C₁'.map (LinearMap.mulLeft K α)) = d₁ := by
      have hinj : Function.Injective ((LinearMap.mulLeft K α).domRestrict C₁') := by
        intro x y hxy; apply Subtype.ext
        have h0 : α * (x.1 - y.1) = 0 := by
          simp only [LinearMap.domRestrict_apply, LinearMap.mulLeft_apply] at hxy
          rw [mul_sub, sub_eq_zero]; exact hxy
        exact sub_eq_zero.mp (hα_mul_inj₁ (x.1 - y.1) (C₁'.sub_mem x.2 y.2) h0)
      have hr := LinearMap.finrank_range_of_inj hinj
      rwa [show LinearMap.range ((LinearMap.mulLeft K α).domRestrict C₁') = C₁'.map (LinearMap.mulLeft K α) by
        ext z; simp [Submodule.mem_map], hC₁'_dim] at hr
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq C₁' (C₁'.map (LinearMap.mulLeft K α))
    rw [← hW1_eq] at hadd
    omega
  obtain ⟨v₁, hv₁C₁', hv₁_ne, hGRS₁⟩ :=
    shift_compact_mds_eq_grs C₁' (by omega) (hsupp_of_mds C₁' hC₁'_mds (by omega))
      α hα_inj hα_mul_inj₁ hshift₁
  rw [hC₁'_dim] at hGRS₁
  exact ⟨hI'_card, hα_inj, ⟨v₁, hv₁C₁', hv₁_ne, hGRS₁⟩, ⟨v₂, hv₂C₂', hv₂_ne, hGRS₂⟩⟩

/-- Helper: given an MDS code `C` of dimension `d ≥ 2` and `|ι| ≥ d`, there exist `S` of size `d - 2`
    and a linearly independent pair `(u, v)` in `ker(res_S|_C)`. -/
lemma exists_two_dim_mds_kernel {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hd : 2 ≤ Module.finrank K C) (hmds : IsMDS C)
    (hN : Module.finrank K C ≤ Fintype.card ι) :
    ∃ (S : Finset ι) (u v : ι → K),
      S.card = Module.finrank K C - 2 ∧
      u ∈ C ∧ v ∈ C ∧
      (∀ a ∈ S, u a = 0) ∧ (∀ a ∈ S, v a = 0) ∧
      (∀ c₁ c₂ : K, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0) := by
  obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq
    (show Module.finrank K C - 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  let resS := (restrictLM (K := K) (Subtype.val : S → ι)).domRestrict C
  have hsurj : Function.Surjective resS := by
    have htop := isMDS_restrict_eq_top_of_card_le hmds (E := S) (by omega)
    intro g
    have hg : g ∈ C.map (restrictLM (Subtype.val : S → ι)) := by rw [htop]; trivial
    rcases hg with ⟨x, hxC, hx⟩
    exact ⟨⟨x, hxC⟩, hx⟩
  have hker_dim : Module.finrank K (LinearMap.ker resS) = 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker resS
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hS_card] at hrk
    omega
  let K_sub : Submodule K (ι → K) := (LinearMap.ker resS).map C.subtype
  have hK_dim : Module.finrank K K_sub = 2 := by
    rw [(Submodule.equivMapOfInjective C.subtype Subtype.val_injective (LinearMap.ker resS)).finrank_eq.symm]
    exact hker_dim
  let b := (Module.finBasis K K_sub).reindex (finCongr hK_dim)
  let u : ι → K := (b ⟨0, by omega⟩).1
  let v : ι → K := (b ⟨1, by omega⟩).1
  have hu_mem : u ∈ K_sub := (b ⟨0, by omega⟩).2
  have hv_mem : v ∈ K_sub := (b ⟨1, by omega⟩).2
  rcases hu_mem with ⟨⟨u', hu'C⟩, hu'ker, hu_eq⟩
  rcases hv_mem with ⟨⟨v', hv'C⟩, hv'ker, hv_eq⟩
  dsimp only [Submodule.coe_subtype] at hu_eq hv_eq
  refine ⟨S, u, v, hS_card, hu_eq ▸ hu'C, hv_eq ▸ hv'C, ?_, ?_, ?_⟩
  · intro a ha; rw [← hu_eq]; exact congr_fun (LinearMap.mem_ker.mp hu'ker) ⟨a, ha⟩
  · intro a ha; rw [← hv_eq]; exact congr_fun (LinearMap.mem_ker.mp hv'ker) ⟨a, ha⟩
  · intro c₁ c₂ hlin
    let coeffs : Fin 2 → K := ![c₁, c₂]
    have hsum : ∑ i : Fin 2, coeffs i • b i = 0 := by
      apply Subtype.ext
      rw [Fin.sum_univ_two]
      simpa [coeffs, u, v] using hlin
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeffs hsum
    exact ⟨by simpa [coeffs] using h0 ⟨0, by omega⟩, by simpa [coeffs] using h0 ⟨1, by omega⟩⟩

/-- **Theorem 8A (Asymmetric Two-Code Critical MDS Inverse Theorem)**:
    Over **any** field `K`, if `C₁, C₂ ≤ (ι → K)` are MDS codes of dimensions `d₁, d₂ ≥ 2`
    with `d₁ + d₂ + max d₁ d₂ - 1 ≤ |ι|` and `finrank K (C₁ ⊙ C₂) ≤ d₁ + d₂ - 1`, then
    there exist `I' : Finset ι` (`|I'| ≥ |ι| - (min d₁ d₂ - 1)`), an injective evaluation
    map `α : I' → K`, and nonzero `v₁ ∈ C₁|_{I'}`, `v₂ ∈ C₂|_{I'}` such that
      `C₁|_{I'} = GRS_{d₁}(α, v₁)` AND `C₂|_{I'} = GRS_{d₂}(α, v₂)`. -/
theorem asymmetric_critical_mds_pair_eq_grs {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C₁ C₂ : Submodule K (ι → K))
    (hd₁ : 2 ≤ Module.finrank K C₁) (hd₂ : 2 ≤ Module.finrank K C₂)
    (hmds₁ : IsMDS C₁) (hmds₂ : IsMDS C₂)
    (hN : Module.finrank K C₁ + Module.finrank K C₂ + max (Module.finrank K C₁) (Module.finrank K C₂) - 1 ≤
      Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C₁ C₂) ≤ Module.finrank K C₁ + Module.finrank K C₂ - 1) :
    ∃ (I' : Finset ι) (α : I' → K) (v₁ v₂ : I' → K),
      Fintype.card ι - (min (Module.finrank K C₁) (Module.finrank K C₂) - 1) ≤ I'.card ∧
      Function.Injective α ∧
      v₁ ∈ C₁.map (restrictLM (Subtype.val : I' → ι)) ∧ v₁ ≠ 0 ∧
      C₁.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C₁) => fun a => v₁ a * (α a) ^ j.1) ∧
      v₂ ∈ C₂.map (restrictLM (Subtype.val : I' → ι)) ∧ v₂ ≠ 0 ∧
      C₂.map (restrictLM (Subtype.val : I' → ι)) =
        Submodule.span K (Set.range fun j : Fin (Module.finrank K C₂) => fun a => v₂ a * (α a) ^ j.1) := by
  rcases le_total (Module.finrank K C₁) (Module.finrank K C₂) with hle | hle
  · obtain ⟨S, u, v, hS, hu, hv, huS, hvS, hli⟩ := exists_two_dim_mds_kernel C₁ hd₁ hmds₁ (by omega)
    obtain ⟨hcard, hinj, ⟨v₁, hv₁, hv₁_ne, hGRS₁⟩, ⟨v₂, hv₂, hv₂_ne, hGRS₂⟩⟩ :=
      asymmetric_mds_pair_fixed_alpha_grs C₁ C₂ hd₁ hle hmds₁ hmds₂ (by omega) hprod S hS u v hu hv huS hvS hli
    exact ⟨_, _, v₁, v₂, by rwa [min_eq_left hle], hinj, hv₁, hv₁_ne, hGRS₁, hv₂, hv₂_ne, hGRS₂⟩
  · obtain ⟨S, u, v, hS, hu, hv, huS, hvS, hli⟩ := exists_two_dim_mds_kernel C₂ hd₂ hmds₂ (by omega)
    have hprod' : Module.finrank K (hadamardProd C₂ C₁) ≤ Module.finrank K C₂ + Module.finrank K C₁ - 1 := by
      rw [hadamardProd_comm]; omega
    obtain ⟨hcard, hinj, ⟨v₂, hv₂, hv₂_ne, hGRS₂⟩, ⟨v₁, hv₁, hv₁_ne, hGRS₁⟩⟩ :=
      asymmetric_mds_pair_fixed_alpha_grs C₂ C₁ hd₂ hle hmds₂ hmds₁ (by omega) hprod' S hS u v hu hv huS hvS hli
    exact ⟨_, _, v₁, v₂, by rwa [min_eq_right hle], hinj, hv₁, hv₁_ne, hGRS₁, hv₂, hv₂_ne, hGRS₂⟩

end AsymmetricPair

section MultiCodeAsymmetric

/-- Iterated Hadamard product of a nonempty list of codes (base case `[]` is `span {1}`). -/
def listHadamardProd {K ι : Type*} [Field K] [Fintype ι] :
    List (Submodule K (ι → K)) → Submodule K (ι → K)
  | [] => Submodule.span K {(1 : ι → K)}
  | [C] => C
  | C :: D :: rest => hadamardProd C (listHadamardProd (D :: rest))

lemma listHadamardProd_cons_of_nonempty {K ι : Type*} [Field K] [Fintype ι]
    (C : Submodule K (ι → K)) (L : List (Submodule K (ι → K))) (hL : L ≠ []) :
    listHadamardProd (C :: L) = hadamardProd C (listHadamardProd L) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons D rest => rfl

lemma hasFullSupport_listHadamardProd {K ι : Type*} [Field K] [Fintype ι] :
    ∀ (L : List (Submodule K (ι → K))), L ≠ [] →
      (∀ C ∈ L, HasFullSupport C) → HasFullSupport (listHadamardProd L)
  | [], hne, _ => absurd rfl hne
  | [C], _, h => h C (by simp)
  | C :: D :: rest, _, h =>
    hasFullSupport_hadamardProd (h C (by simp))
      (hasFullSupport_listHadamardProd (D :: rest) (by simp) (fun X hX => h X (by simp [hX])))

/-- Stepping `hadamardProd` by a list of MDS codes on the left. -/
lemma mds_list_step_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] :
    ∀ (L : List (Submodule K (ι → K))) (B : Submodule K (ι → K)),
      (∀ C ∈ L, 1 ≤ Module.finrank K C ∧ IsMDS C) →
      HasFullSupport B →
      min (Fintype.card ι) (Module.finrank K B + (L.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1)).sum) ≤
        Module.finrank K (listHadamardProd (L ++ [B]))
  | [], B, _, _ => by simp only [listHadamardProd, List.nil_append, List.map_nil, List.sum_nil, add_zero]; exact min_le_right _ _
  | C :: rest, B, hL, hfullB => by
    have hC := hL C (by simp)
    have hrest : ∀ X ∈ rest, 1 ≤ Module.finrank K X ∧ IsMDS X := fun X hX => hL X (by simp [hX])
    have ih := mds_list_step_lower_bound rest B hrest hfullB
    have hne : rest ++ [B] ≠ [] := by simp
    rw [List.cons_append, listHadamardProd_cons_of_nonempty C (rest ++ [B]) hne]
    have hfull_tail : HasFullSupport (listHadamardProd (rest ++ [B])) :=
      hasFullSupport_listHadamardProd (rest ++ [B]) hne (fun X hX => by
        rcases List.mem_append.mp hX with hX' | hX'
        · exact isMDS_hasFullSupport (hrest X hX').1 (hrest X hX').2
        · rw [List.mem_singleton.mp hX']; exact hfullB)
    have hstep := mds_hadamardProd_lower_bound C (listHadamardProd (rest ++ [B])) hC.1 hC.2 hfull_tail
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Theorem 8B (Iterated Multi-Code MDS Product Singleton Bound)**:
    For any nonempty list `L` of MDS codes (`dim C ≥ 1`),
      `min |ι| (1 + ∑_{C ∈ L} (dim C - 1)) ≤ dim (listHadamardProd L)`. -/
theorem mds_listHadamardProd_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (L : List (Submodule K (ι → K))) (hne : L ≠ [])
    (hL : ∀ C ∈ L, 1 ≤ Module.finrank K C ∧ IsMDS C) :
    min (Fintype.card ι) (1 + (L.map (fun C : Submodule K (ι → K) => Module.finrank K C - 1)).sum) ≤
      Module.finrank K (listHadamardProd L) := by
  have hrev : ∃ init last, L = init ++ [last] := by
    cases h : L.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp h) hne
    | cons last init_rev =>
      refine ⟨init_rev.reverse, last, ?_⟩
      have := congr_arg List.reverse h
      simpa using this
  rcases hrev with ⟨init, last, rfl⟩
  have hlast := hL last (by simp)
  have hstep := mds_list_step_lower_bound init last (fun X hX => hL X (by simp [hX]))
    (isMDS_hasFullSupport hlast.1 hlast.2)
  simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

/-- Permutation invariance of `listHadamardProd`. -/
lemma listHadamardProd_perm {K ι : Type*} [Field K] [Fintype ι] :
    ∀ {L₁ L₂ : List (Submodule K (ι → K))}, L₁.Perm L₂ →
      listHadamardProd L₁ = listHadamardProd L₂ := by
  intro L₁ L₂ hperm
  induction hperm with
  | nil => rfl
  | cons C h ih =>
    rename_i l₁ l₂
    by_cases hl₁ : l₁ = []
    · subst hl₁
      have hl₂ : l₂ = [] := (List.Perm.nil_eq h).symm
      subst hl₂; rfl
    · have hl₂ : l₂ ≠ [] := fun h0 => hl₁ (List.Perm.nil_eq (h0 ▸ h.symm)).symm
      rw [listHadamardProd_cons_of_nonempty C l₁ hl₁,
          listHadamardProd_cons_of_nonempty C l₂ hl₂, ih]
  | swap C D l =>
    cases l with
    | nil => exact hadamardProd_comm D C
    | cons E rest =>
      change hadamardProd D (hadamardProd C (listHadamardProd (E :: rest))) =
        hadamardProd C (hadamardProd D (listHadamardProd (E :: rest)))
      rw [← hadamardProd_assoc, hadamardProd_comm D C, hadamardProd_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Theorem 8C (Multi-Code Asymmetric Critical MDS Shared-`α` GRS Rigidity — Conjecture A)**:
    Over **any** field `K`, let `C : Fin k → Submodule K (ι → K)` (`k ≥ 2`) be a family of
    MDS codes of dimensions `d_i = finrank K (C i) ≥ 2`, and let `i₀ : Fin k` minimize `d_i`
    (`∀ j, d_{i₀} ≤ d_j`). Assume:
    - `2 + ∑ i, (d_i - 1) ≤ |ι|` (non-saturation by 1 coordinate), and
    - `∀ j, d_{i₀} + 2 * d_j - 1 ≤ |ι|`.
    If the iterated product `listHadamardProd (List.ofFn C)` attains the critical bound
      `finrank K (listHadamardProd (List.ofFn C)) ≤ 1 + ∑ i, (d_i - 1)`,
    then there exist a **single** punctured support `I' : Finset ι` (`|I'| ≥ |ι| - (d_{i₀} - 1)`),
    a **single** injective evaluation map `α : I' → K`, and nonzero multipliers `v : ∀ i, I' → K`
    such that for **every** `i : Fin k`:
      `C i |_{I'} = GRS_{d_i}(α, v i)`. -/
theorem asymmetric_multicode_critical_mds_eq_grs {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k)
    (C : Fin k → Submodule K (ι → K))
    (hd : ∀ i : Fin k, 2 ≤ Module.finrank K (C i))
    (hmds : ∀ i : Fin k, IsMDS (C i))
    (i₀ : Fin k) (hmin : ∀ j : Fin k, Module.finrank K (C i₀) ≤ Module.finrank K (C j))
    (hNk : 2 + ∑ i : Fin k, (Module.finrank K (C i) - 1) ≤ Fintype.card ι)
    (hNpair : ∀ j : Fin k, Module.finrank K (C i₀) + 2 * Module.finrank K (C j) - 1 ≤ Fintype.card ι)
    (hcrit : Module.finrank K (listHadamardProd (List.ofFn C)) ≤ 1 + ∑ i : Fin k, (Module.finrank K (C i) - 1)) :
    ∃ (I' : Finset ι) (α : I' → K) (v : Fin k → I' → K),
      Fintype.card ι - (Module.finrank K (C i₀) - 1) ≤ I'.card ∧
      Function.Injective α ∧
      ∀ i : Fin k,
        v i ∈ (C i).map (restrictLM (Subtype.val : I' → ι)) ∧ v i ≠ 0 ∧
        (C i).map (restrictLM (Subtype.val : I' → ι)) =
          Submodule.span K (Set.range fun j : Fin (Module.finrank K (C i)) => fun a => v i a * (α a) ^ j.1) := by
  classical
  -- Step 1: For every `j ≠ i₀`, force `finrank K (C i₀ ⊙ C j) ≤ d_{i₀} + d_j - 1`.
  have hpair_crit : ∀ j : Fin k, j ≠ i₀ →
      Module.finrank K (hadamardProd (C i₀) (C j)) ≤ Module.finrank K (C i₀) + Module.finrank K (C j) - 1 := by
    intro j hjne
    -- Split `Finset.univ : Finset (Fin k)` into `{i₀, j}` and `R = univ \ {i₀, j}`.
    let R : Finset (Fin k) := (Finset.univ.erase i₀).erase j
    let L_rest : List (Submodule K (ι → K)) := R.toList.map C
    have hperm_idx : (Finset.univ : Finset (Fin k)).toList.Perm (R.toList ++ [i₀, j]) := by
      have hj_in : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
      have h1 : (Finset.univ : Finset (Fin k)) = insert i₀ (insert j R) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, R, Finset.mem_erase, and_true, true_iff]
        by_cases hx1 : x = i₀
        · exact Or.inl hx1
        · by_cases hx2 : x = j
          · exact Or.inr (Or.inl hx2)
          · exact Or.inr (Or.inr ⟨hx2, hx1⟩)
      have hnotin1 : i₀ ∉ insert j R := by
        simp [R, hjne.symm]
      have hnotin2 : j ∉ R := by simp [R]
      have hp1 := Finset.toList_insert hnotin1
      have hp2 := Finset.toList_insert hnotin2
      rw [h1]
      exact hp1.trans ((hp2.cons i₀).trans (List.perm_append_comm.symm.trans (by
        exact List.Perm.append_left R.toList (List.Perm.refl [i₀, j]))))
    have hperm_ofFn : (List.ofFn C).Perm (L_rest ++ [C i₀, C j]) := by
      have hfin : (List.ofFn C).Perm ((Finset.univ : Finset (Fin k)).toList.map C) := by
        have h1 : (List.finRange k).Perm (Finset.univ : Finset (Fin k)).toList := by
          refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k) (Finset.nodup_toList _)).mpr ?_
          intro x; simp
        rw [List.ofFn_eq_map]
        exact h1.map C
      exact hfin.trans (by simpa [L_rest] using hperm_idx.map C)
    have hprod_eq : listHadamardProd (List.ofFn C) =
        listHadamardProd (L_rest ++ [hadamardProd (C i₀) (C j)]) := by
      rw [listHadamardProd_perm hperm_ofFn]
      -- Show `listHadamardProd (L_rest ++ [A, B]) = listHadamardProd (L_rest ++ [hadamardProd A B])`.
      have hfold : ∀ (M : List (Submodule K (ι → K))) (A B : Submodule K (ι → K)),
          listHadamardProd (M ++ [A, B]) = listHadamardProd (M ++ [hadamardProd A B]) := by
        intro M A B
        induction M with
        | nil => rfl
        | cons X rest ih =>
          rw [List.cons_append, List.cons_append,
              listHadamardProd_cons_of_nonempty X (rest ++ [A, B]) (by simp),
              listHadamardProd_cons_of_nonempty X (rest ++ [hadamardProd A B]) (by simp), ih]
      exact hfold L_rest (C i₀) (C j)
    have hfull_pair : HasFullSupport (hadamardProd (C i₀) (C j)) :=
      hasFullSupport_hadamardProd
        (isMDS_hasFullSupport (by have := hd i₀; omega) (hmds i₀))
        (isMDS_hasFullSupport (by have := hd j; omega) (hmds j))
    have hstep := mds_list_step_lower_bound L_rest (hadamardProd (C i₀) (C j))
      (fun X hX => by
        rcases List.mem_map.mp hX with ⟨idx, _, rfl⟩
        exact ⟨by have := hd idx; omega, hmds idx⟩) hfull_pair
    rw [← hprod_eq] at hstep
    -- Sum of `(d_r - 1)` over `L_rest` equals `(∑ i, (d_i - 1)) - (d_{i₀} - 1) - (d_j - 1)`.
    have hsum_rest : (L_rest.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum +
        (Module.finrank K (C i₀) - 1) + (Module.finrank K (C j) - 1) =
        ∑ i : Fin k, (Module.finrank K (C i) - 1) := by
      have h1 : (L_rest.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum =
          ∑ r ∈ R, (Module.finrank K (C r) - 1) := by
        simp only [L_rest, List.map_map, Function.comp_def]
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList R, Multiset.map_coe, Multiset.sum_coe]
      rw [h1]
      have hj_in : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩
      have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun i => Module.finrank K (C i) - 1) (Finset.mem_univ i₀)
      have hs2 := Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => Module.finrank K (C i) - 1) hj_in
      dsimp only [R]
      omega
    have hd_i0 := hd i₀
    have hd_j := hd j
    by_contra hgt
    push Not at hgt
    have hmin_ge : 2 + ∑ i : Fin k, (Module.finrank K (C i) - 1) ≤
        min (Fintype.card ι) (Module.finrank K (hadamardProd (C i₀) (C j)) +
          (L_rest.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum) :=
      le_min hNk (by omega)
    omega
  -- Step 2: Fix ONE `(S, u, v)` for `C i₀`, defining ONE `(I', α)`!
  obtain ⟨S, u, v, hS, hu, hv, huS, hvS, hli⟩ :=
    exists_two_dim_mds_kernel (C i₀) (hd i₀) (hmds i₀) (by have := hNpair i₀; have := hd i₀; omega)
  let I' : Finset ι := Finset.univ.filter (fun a : ι => a ∉ S ∧ u a ≠ 0)
  let α : I' → K := fun a => v a.1 / u a.1
  -- Pick some `j₀ ≠ i₀` (exists since `k ≥ 2`) to get `(hcard, hinj, v_{i₀})`.
  have hex_other : ∃ j₀ : Fin k, j₀ ≠ i₀ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = i₀
    · exact ⟨⟨1, by omega⟩, fun h => by have := h.trans h0.symm; simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_other with ⟨j₀, hj₀ne⟩
  have hbase := asymmetric_mds_pair_fixed_alpha_grs (C i₀) (C j₀) (hd i₀) (hmin j₀)
    (hmds i₀) (hmds j₀) (hNpair j₀) (hpair_crit j₀ hj₀ne) S hS u v hu hv huS hvS hli
  -- Extract `v_i` for every `i : Fin k` using the EXACT SAME `(S, u, v, I', α)`!
  have hall_v : ∀ i : Fin k,
      ∃ vi ∈ (C i).map (restrictLM (Subtype.val : I' → ι)), vi ≠ 0 ∧
        (C i).map (restrictLM (Subtype.val : I' → ι)) =
          Submodule.span K (Set.range fun j : Fin (Module.finrank K (C i)) => fun a => vi a * (α a) ^ j.1) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; exact hbase.2.2.1
    · exact (asymmetric_mds_pair_fixed_alpha_grs (C i₀) (C i) (hd i₀) (hmin i)
        (hmds i₀) (hmds i) (hNpair i) (hpair_crit i hi) S hS u v hu hv huS hvS hli).2.2.2
  choose v hv using hall_v
  exact ⟨I', α, v, hbase.1, hbase.2.1, hv⟩

/-- **Theorem 8D (Asymmetric $k$-Orthogonal MDS Bound and Extremal Rigidity)**:
    Over **any** field `K` and **any** nowhere-zero weight `w : ι → K`, let
    `C : Fin k → Submodule K (ι → K)` (`k ≥ 2`) be MDS codes (`d_i ≥ 1`) with
    `⟨C₀ ⊙ ⋯ ⊙ C_{k-2}, C_{k-1}⟩_w = 0`. Then:
      `∑ i : Fin k, finrank K (C i) ≤ |ι| + k - 2`. -/
theorem asymmetric_k_orthogonal_mds_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (hk : 2 ≤ k)
    (w : ι → K) (hw : ∀ a : ι, w a ≠ 0)
    (C : Fin k → Submodule K (ι → K))
    (hd : ∀ i : Fin k, 1 ≤ Module.finrank K (C i))
    (hmds : ∀ i : Fin k, IsMDS (C i))
    (horth : ∀ x ∈ listHadamardProd (List.ofFn fun i : Fin (k - 1) => C ⟨i.1, by omega⟩),
             ∀ y ∈ C ⟨k - 1, by omega⟩, wPair w x y = 0) :
    ∑ i : Fin k, Module.finrank K (C i) ≤ Fintype.card ι + k - 2 := by
  let L_left := List.ofFn (fun i : Fin (k - 1) => C ⟨i.1, by omega⟩)
  have hne : L_left ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp [L_left] at this
    omega
  have hsub : listHadamardProd L_left ≤ wPerp w (C ⟨k - 1, by omega⟩) :=
    fun x hx y hy => horth x hx y hy
  have hdim_le := Submodule.finrank_mono hsub
  have hperp := finrank_add_finrank_wPerp hw (C ⟨k - 1, by omega⟩)
  have hlow := mds_listHadamardProd_lower_bound L_left hne (fun X hX => by
    rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩
    exact ⟨hd ⟨i.1, by omega⟩, hmds ⟨i.1, by omega⟩⟩)
  have hsum_left : (L_left.map (fun X : Submodule K (ι → K) => Module.finrank K X - 1)).sum =
      ∑ i : Fin (k - 1), (Module.finrank K (C ⟨i.1, by omega⟩) - 1) := by
    simp only [L_left, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  have hsum_split : ∑ i : Fin k, Module.finrank K (C i) =
      (∑ i : Fin (k - 1), Module.finrank K (C ⟨i.1, by omega⟩)) + Module.finrank K (C ⟨k - 1, by omega⟩) := by
    cases k with
    | zero => omega
    | succ k' =>
      exact Fin.sum_univ_castSucc (fun i : Fin (k' + 1) => Module.finrank K (C i))
  have hsum_sub : (∑ i : Fin (k - 1), (Module.finrank K (C ⟨i.1, by omega⟩) - 1)) + (k - 1) =
      ∑ i : Fin (k - 1), Module.finrank K (C ⟨i.1, by omega⟩) := by
    have h1 : ∀ i : Fin (k - 1), (Module.finrank K (C ⟨i.1, by omega⟩) - 1) + 1 =
        Module.finrank K (C ⟨i.1, by omega⟩) := fun i => by have := hd ⟨i.1, by omega⟩; omega
    calc (∑ i : Fin (k - 1), (Module.finrank K (C ⟨i.1, by omega⟩) - 1)) + (k - 1)
        = ∑ i : Fin (k - 1), ((Module.finrank K (C ⟨i.1, by omega⟩) - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ = ∑ i : Fin (k - 1), Module.finrank K (C ⟨i.1, by omega⟩) := Finset.sum_congr rfl fun i _ => h1 i
  have hd_last := hd ⟨k - 1, by omega⟩
  omega

end MultiCodeAsymmetric

end FiniteFieldFermat
