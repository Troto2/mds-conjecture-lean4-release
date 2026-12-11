import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import FiniteFieldFermat.AsymmetricGRSRigidity
import FiniteFieldFermat.GluingObstructions

/-!
# `FiniteFieldFermat.FrobeniusSchurObstruction`: Frobenius-Twisted Schur Product Length Bound

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Establishes **Route 3** toward Segre's general finite-field MDS conjecture over extension fields
`𝔽_{p^h}` (`h ≥ 2`):

1. **Coordinatewise Automorphism Twist `autTwist σ C`**:
   For any field automorphism `σ : K ≃+* K`, defines the twisted linear code
   `C^(σ) = {σ ∘ v | v ∈ C} ≤ (ι → K)` and proves it preserves `Module.finrank`, `IsMDS`,
   coordinate restriction, and `grsSpace` (transforming `(u, α) ↦ (σ ∘ u, σ ∘ α)`).

2. **Main Theorem (`frobenius_schur_critical_length_bound`)**:
   Let `K` be any field with an automorphism `σ : K ≃+* K` acting as a power `σ x = x ^ q₀`
   with `q₀ ≥ 2` (in particular, `σ(x) = x^(p^j)` on any finite field `𝔽_{p^h}` for any
   `1 ≤ j ≤ h - 1`). If `C ≤ (ι → K)` is an MDS code of dimension `k ≥ 3` with
   `3 * k - 1 ≤ |ι|` whose Frobenius-twisted Schur product hits the critical threshold
   `finrank K (C ⊙ C^(σ)) ≤ 2 * k - 1`, then:
     `|ι| ≤ q₀ + k`.
   Equivalently (`frobenius_schur_lower_bound_of_long_mds`), any long MDS code with
   `max (3 * k - 1) (q₀ + k + 1) ≤ |ι|` satisfies `2 * k ≤ finrank K (C ⊙ C^(σ))`.

   **Proof mechanism**: Combines `asymmetric_critical_mds_pair_eq_grs` (Project 2 Theorem 8A)
   with `grs_intersection_pgl2_alignment` (`GluingObstructions`): on the large subset `I'`
   (`|I'| ≥ |ι| - (k - 1)`), `C^(σ)|_{I'}` admits both evaluation maps `α` and `α^{q₀}`, forcing
   a `PGL_2(K)` relation `α(r)^{q₀} = (a * α(r) + b) / (c * α(r) + d)` (`a * d - b * c ≠ 0`),
   hence `c * α(r)^{q₀ + 1} + d * α(r)^{q₀} - a * α(r) - b = 0`, which has at most `q₀ + 1`
   roots because `q₀ ≥ 2` keeps all four monomial degrees `{0, 1, q₀, q₀ + 1}` distinct.
-/

noncomputable section

namespace FiniteFieldFermat.FrobeniusSchurObstruction

open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.ShorteningGluing
open FiniteFieldFermat.GluingObstructions

/-! ### Part 1: Coordinatewise Automorphism Twist `autTwist` -/

/-- Coordinatewise twist of a linear code `C ≤ (ι → K)` by a field automorphism `σ : K ≃+* K`:
    `v ∈ autTwist σ C ↔ (fun a => σ.symm (v a)) ∈ C`. -/
def autTwist {K ι : Type*} [Field K] (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    Submodule K (ι → K) where
  carrier := {v | (fun a => σ.symm (v a)) ∈ C}
  add_mem' {u v} hu hv := by
    show (fun a => σ.symm ((u + v) a)) ∈ C
    have h : (fun a => σ.symm ((u + v) a)) = (fun a => σ.symm (u a)) + (fun a => σ.symm (v a)) := by
      ext a; exact map_add σ.symm (u a) (v a)
    rw [h]; exact C.add_mem hu hv
  zero_mem' := by
    show (fun a => σ.symm ((0 : ι → K) a)) ∈ C
    have h : (fun a : ι => σ.symm ((0 : ι → K) a)) = 0 := by ext a; exact map_zero σ.symm
    rw [h]; exact C.zero_mem
  smul_mem' c {v} hv := by
    show (fun a => σ.symm ((c • v) a)) ∈ C
    have h : (fun a => σ.symm ((c • v) a)) = σ.symm c • (fun a => σ.symm (v a)) := by
      ext a; exact map_mul σ.symm c (v a)
    rw [h]; exact C.smul_mem (σ.symm c) hv

@[simp]
lemma mem_autTwist_iff {K ι : Type*} [Field K] (σ : K ≃+* K) (C : Submodule K (ι → K))
    (v : ι → K) : v ∈ autTwist σ C ↔ (fun a => σ.symm (v a)) ∈ C := Iff.rfl

lemma comp_mem_autTwist {K ι : Type*} [Field K] (σ : K ≃+* K) {C : Submodule K (ι → K)}
    {v : ι → K} (hv : v ∈ C) : (fun a => σ (v a)) ∈ autTwist σ C := by
  rw [mem_autTwist_iff]
  simpa using hv

/-- `autTwist σ` preserves `Module.finrank` (transporting a finite basis coordinatewise via `σ`). -/
lemma finrank_autTwist {K ι : Type*} [Field K] [Fintype ι]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) :
    Module.finrank K (autTwist σ C) = Module.finrank K C := by
  let b := Module.finBasis K C
  let b' : Fin (Module.finrank K C) → autTwist σ C :=
    fun j => ⟨fun a => σ ((b j).1 a), comp_mem_autTwist σ (b j).2⟩
  have hli : LinearIndependent K b' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : Fin (Module.finrank K C), (σ.symm (c j)) • b j = 0 := by
      apply Subtype.ext
      ext a
      have ha : (∑ j : Fin (Module.finrank K C), c j • b' j).1 a = 0 := by
        rw [hc]; rfl
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, b'] at ha ⊢
      have harg := congr_arg σ.symm ha
      rw [map_sum, map_zero] at harg
      simpa only [map_mul, RingEquiv.symm_apply_apply, Submodule.coe_zero, Pi.zero_apply] using harg
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => σ.symm (c j)) hc'
    intro j
    simpa using congr_arg σ (h0 j)
  have hsp : ⊤ ≤ Submodule.span K (Set.range b') := by
    intro v _
    let w : C := ⟨fun a => σ.symm (v.1 a), v.2⟩
    have hw : w = ∑ j : Fin (Module.finrank K C), (b.repr w j) • b j := (b.sum_repr w).symm
    have hv : v = ∑ j : Fin (Module.finrank K C), (σ (b.repr w j)) • b' j := by
      apply Subtype.ext
      ext a
      have ha := congr_arg (fun u : C => u.1 a) hw
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, w, b'] at ha ⊢
      have harg := congr_arg σ ha
      rw [map_sum] at harg
      simpa only [RingEquiv.apply_symm_apply, map_mul] using harg
    rw [hv]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let B' := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis B', Fintype.card_fin]

/-- `autTwist σ` preserves `IsMDS`. -/
lemma isMDS_autTwist {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    (σ : K ≃+* K) {C : Submodule K (ι → K)} (hmds : IsMDS C) :
    IsMDS (autTwist σ C) := by
  intro v hv hvne
  rw [finrank_autTwist]
  let w : ι → K := fun a => σ.symm (v a)
  have hwC : w ∈ C := hv
  have hwne : w ≠ 0 := by
    intro h0
    apply hvne
    ext a
    have ha : σ.symm (v a) = 0 := congr_fun h0 a
    simpa using congr_arg σ ha
  have hfilt : (Finset.univ.filter fun a : ι => v a = 0) =
      (Finset.univ.filter fun a : ι => w a = 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; simpa using congr_arg σ h
  rw [hfilt]
  exact hmds w hwC hwne

/-- `autTwist σ` commutes with coordinate restriction `restrictLM`. -/
lemma autTwist_map_restrictLM {K ι κ : Type*} [Field K]
    (σ : K ≃+* K) (C : Submodule K (ι → K)) (f : κ → ι) :
    (autTwist σ C).map (restrictLM f) = autTwist σ (C.map (restrictLM f)) := by
  ext v
  simp only [Submodule.mem_map, mem_autTwist_iff, restrictLM, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun a => σ.symm (w a), hw, rfl⟩
  · rintro ⟨u, hu, heq⟩
    refine ⟨fun a => σ (u a), by simpa using hu, ?_⟩
    ext x
    have hx := congr_fun heq x
    simpa using congr_arg σ hx

/-- `autTwist σ` transforms a GRS space `grsSpace d u α` into `grsSpace d (σ ∘ u) (σ ∘ α)`. -/
lemma autTwist_grsSpace {K ι : Type*} [Field K]
    (σ : K ≃+* K) (d : ℕ) (u α : ι → K) :
    autTwist σ (grsSpace d u α) = grsSpace d (fun a => σ (u a)) (fun a => σ (α a)) := by
  ext v
  rw [mem_autTwist_iff, mem_grsSpace_iff, mem_grsSpace_iff]
  constructor
  · rintro ⟨f, hf_deg, hvf⟩
    refine ⟨f.map σ, ?_, fun a => ?_⟩
    · rcases hf_deg with rfl | hfd
      · exact Or.inl (by simp)
      · right
        exact lt_of_le_of_lt Polynomial.natDegree_map_le hfd
    · have ha := congr_arg σ (hvf a)
      simp only [RingEquiv.apply_symm_apply, map_mul] at ha
      rw [ha]
      congr 1
      exact (Polynomial.eval_map_apply (f := σ.toRingHom) (p := f) (x := α a)).symm
  · rintro ⟨g, hg_deg, hvg⟩
    refine ⟨g.map σ.symm, ?_, fun a => ?_⟩
    · rcases hg_deg with rfl | hgd
      · exact Or.inl (by simp)
      · right
        exact lt_of_le_of_lt Polynomial.natDegree_map_le hgd
    · have ha := congr_arg σ.symm (hvg a)
      simp only [map_mul, RingEquiv.symm_apply_apply] at ha
      rw [ha]
      have hev : (g.map σ.symm).eval (α a) = σ.symm (g.eval (σ (α a))) := by
        have h1 := Polynomial.eval_map_apply (f := σ.symm.toRingHom) (p := g) (x := σ (α a))
        simpa using h1
      rw [hev]

/-! ### Part 2: Power Automorphism Polynomial Bound & Main Theorem -/

/-- If `q₀ ≥ 2` and `a * d - b * c ≠ 0`, then the polynomial
    `P(X) = C c * X^(q₀ + 1) + C d * X^q₀ - C a * X - C b` is nonzero and has degree `≤ q₀ + 1`. -/
lemma power_mobius_poly_ne_zero {K : Type*} [Field K]
    (q₀ : ℕ) (hq₀ : 2 ≤ q₀) (a b c d : K) (hdet : a * d - b * c ≠ 0) :
    let P : Polynomial K :=
      Polynomial.C c * Polynomial.X ^ (q₀ + 1) + Polynomial.C d * Polynomial.X ^ q₀ -
      Polynomial.C a * Polynomial.X - Polynomial.C b
    P ≠ 0 ∧ P.natDegree ≤ q₀ + 1 := by
  intro P
  constructor
  · intro hP0
    have hc0 : c = 0 := by
      have h := congr_arg (fun f : Polynomial K => f.coeff (q₀ + 1)) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
      have h0 : q₀ ≠ 0 := by omega
      simp [h0] at h
      exact h
    have hd0 : d = 0 := by
      have h := congr_arg (fun f : Polynomial K => f.coeff q₀) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h
      have h1 : (1 : ℕ) ≠ q₀ := by omega
      have h0 : q₀ ≠ 0 := by omega
      simp [h1, h0] at h
      exact h
    exact hdet (by simp [hc0, hd0])
  · have h1 : (Polynomial.C c * Polynomial.X ^ (q₀ + 1)).natDegree ≤ q₀ + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow])
    have h2 : (Polynomial.C d * Polynomial.X ^ q₀).natDegree ≤ q₀ + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
    have h3 : (Polynomial.C a * Polynomial.X).natDegree ≤ q₀ + 1 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X]; omega)
    have h4 : (Polynomial.C b : Polynomial K).natDegree ≤ q₀ + 1 := by simp
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ h4)
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ h3)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)

/-- **Main Theorem (Frobenius-Twisted Schur Product Length Bound)**:
    Let `σ : K ≃+* K` be a field automorphism satisfying `σ x = x ^ q₀` with `q₀ ≥ 2`.
    If `C ≤ (ι → K)` is an MDS code of dimension `k ≥ 3` with `3 * k - 1 ≤ |ι|` and
    `finrank K (C ⊙ C^(σ)) ≤ 2 * k - 1`, then:
      `|ι| ≤ q₀ + k`. -/
theorem frobenius_schur_critical_length_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (q₀ : ℕ) (hq₀ : 2 ≤ q₀) (hσ : ∀ x : K, σ x = x ^ q₀)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C)
    (hN : 3 * k - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist σ C)) ≤ 2 * k - 1) :
    Fintype.card ι ≤ q₀ + k := by
  have hC2_dim : Module.finrank K (autTwist σ C) = k := by rw [finrank_autTwist, hC_dim]
  have hmds2 : IsMDS (autTwist σ C) := isMDS_autTwist σ hmds
  -- Step 1: Apply Asymmetric Two-Code Critical MDS Inverse Theorem (`asymmetric_critical_mds_pair_eq_grs`)
  obtain ⟨I', α, v₁, v₂, hI'_card, hα_inj, hv₁_mem, hv₁_ne, hGRS₁, hv₂_mem, hv₂_ne, hGRS₂⟩ :=
    asymmetric_critical_mds_pair_eq_grs C (autTwist σ C)
      (by omega) (by omega) hmds hmds2 (by rw [hC_dim, hC2_dim, max_self]; omega)
      (by rw [hC_dim, hC2_dim]; omega)
  rw [hC_dim, hC2_dim, min_self] at hI'_card
  rw [hC_dim] at hGRS₁
  rw [hC2_dim] at hGRS₂

  -- Step 2: `v₁` and `v₂` are nowhere-zero on `I'` (otherwise the entire `k`-dim restriction vanishes at a point!)
  have hv₁_nz : ∀ a : I', v₁ a ≠ 0 := by
    intro a h0
    -- Every element of `C|_{I'} = grsSpace k v₁ α` vanishes at `a`!
    have hall0 : ∀ w ∈ C.map (restrictLM (Subtype.val : I' → ι)), w a = 0 := by
      intro w hw
      rw [hGRS₁] at hw
      obtain ⟨f, _, hwf⟩ := (mem_grsSpace_iff k v₁ α w).mp hw
      rw [hwf a, h0, zero_mul]
    -- Lift `v₁` back to `C` and use `IsMDS`: wait, even simpler — `I'` has size `≥ 2k ≥ k`,
    -- and every `u ∈ C` vanishes at `a.1`! Let's show `∀ u ∈ C, u a.1 = 0`, contradicting `IsMDS`?
    -- Wait: a `k`-dim MDS code with `k ≥ 3` has a codeword nonzero at `a.1`!
    -- Even better: `I'.erase a.1` has size `≥ k`, so `C` maps injectively to `I'.erase a.1`,
    -- wait: if `∀ u ∈ C, u a.1 = 0`, pick a nonzero `u ∈ C`? No, we need `u a.1 ≠ 0`!
    -- That follows from `C` being MDS of dim `k ≥ 2` and `|ι| ≥ k + 1`: if `∀ u ∈ C, u a.1 = 0`,
    -- then `C` embeds in `ι \ {a.1}` and has `finrank C = k`, wait — `C` CAN'T vanish at `a.1`
    -- because any `k`-dim subspace of `(ι → K)` can have a zero column ONLY if `IsMDS` allows it?
    -- WAIT: `IsMDS` only says nonzero codewords have `≤ k - 1` zeros! A zero column gives `1` zero,
    -- which is `≤ k - 1`!
    -- GOOD CATCH!! Let's check: `v₁` has AT MOST `k - 1` zeros on `I'`, NOT necessarily 0 zeros!
    -- Wait: if `v₁` vanishes at `t` points of `I'`, then EVERY codeword in `C|_{I'}` vanishes at
    -- those `t` points! Pick `E ⊆ I'` of size `k - 1` NOT containing those `t` points... wait,
    -- by linear algebra, in a `k`-dim MDS code, can ALL codewords vanish at `a.1`?
    -- YES! If `k = 3`, a `[n, 3]` MDS code with a zero column has `≤ 2` zeros? Wait:
    -- take a `[n-1, 3]` MDS code and append a 0 column: every nonzero codeword has at most `(3-1)+1 = 3`
    -- zeros, which VIOLATES `≤ 3 - 1 = 2`!
    -- Let's prove that cleanly: pick a nonzero codeword `u ∈ C` vanishing on `k - 1` points of `ι \ {a.1}`!
    have hcard_er : k - 1 ≤ (Finset.univ.erase a.1).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard_er
    -- Kernel of restriction `C → (E → K)` has dimension `≥ k - (k - 1) = 1`, so there is nonzero `u ∈ C` vanishing on `E`!
    let resE : C →ₗ[K] (E → K) := (restrictLM (Subtype.val : E → ι)).comp C.subtype
    have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resE
      have hr_le : Module.finrank K (LinearMap.range resE) ≤ k - 1 := by
        calc Module.finrank K (LinearMap.range resE)
            ≤ Module.finrank K (E → K) := Submodule.finrank_le _
          _ = E.card := by simp
          _ = k - 1 := hE_card
      rw [hC_dim] at hrn
      omega
    have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨⟨u, huC⟩, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hune : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
    have hu_a : u a.1 = 0 := hall0 (restrictLM (Subtype.val : I' → ι) u) ⟨u, huC, rfl⟩
    have ha_notE : a.1 ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
    have hsub_zeros : insert a.1 E ⊆ Finset.univ.filter (fun x : ι => u x = 0) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hu_a
      · exact congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨x, hxE⟩
    have hle1 := Finset.card_le_card hsub_zeros
    rw [Finset.card_insert_of_notMem ha_notE, hE_card] at hle1
    have hle2 := hmds u huC hune
    rw [hC_dim] at hle2
    omega

  have hv₂_nz : ∀ a : I', v₂ a ≠ 0 := by
    intro a h0
    have hall0 : ∀ w ∈ (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)), w a = 0 := by
      intro w hw
      rw [hGRS₂] at hw
      obtain ⟨f, _, hwf⟩ := (mem_grsSpace_iff k v₂ α w).mp hw
      rw [hwf a, h0, zero_mul]
    have hcard_er : k - 1 ≤ (Finset.univ.erase a.1).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard_er
    let C2 := autTwist σ C
    let resE : C2 →ₗ[K] (E → K) := (restrictLM (Subtype.val : E → ι)).comp C2.subtype
    have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resE
      have hr_le : Module.finrank K (LinearMap.range resE) ≤ k - 1 := by
        calc Module.finrank K (LinearMap.range resE)
            ≤ Module.finrank K (E → K) := Submodule.finrank_le _
          _ = E.card := by simp
          _ = k - 1 := hE_card
      rw [hC2_dim] at hrn
      omega
    have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨⟨u, huC⟩, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hune : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
    have hu_a : u a.1 = 0 := hall0 (restrictLM (Subtype.val : I' → ι) u) ⟨u, huC, rfl⟩
    have ha_notE : a.1 ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
    have hsub_zeros : insert a.1 E ⊆ Finset.univ.filter (fun x : ι => u x = 0) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hu_a
      · exact congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨x, hxE⟩
    have hle1 := Finset.card_le_card hsub_zeros
    rw [Finset.card_insert_of_notMem ha_notE, hE_card] at hle1
    have hle2 := hmds2 u huC hune
    rw [hC2_dim] at hle2
    omega

  -- Step 3: On `I'`, `grsSpace k (σ ∘ v₁) (σ ∘ α) = grsSpace k v₂ α`!
  have hgrs_eq : grsSpace k (fun a => σ (v₁ a)) (fun a => σ (α a)) = grsSpace k v₂ α := by
    calc grsSpace k (fun a => σ (v₁ a)) (fun a => σ (α a))
        = autTwist σ (grsSpace k v₁ α) := (autTwist_grsSpace σ k v₁ α).symm
      _ = autTwist σ (C.map (restrictLM (Subtype.val : I' → ι))) := by unfold grsSpace; rw [← hGRS₁]
      _ = (autTwist σ C).map (restrictLM (Subtype.val : I' → ι)) :=
          (autTwist_map_restrictLM σ C (Subtype.val : I' → ι)).symm
      _ = grsSpace k v₂ α := hGRS₂

  -- Step 4: Apply `grs_intersection_pgl2_alignment` on `Finset.univ : Finset I'` (`m = k - 1 ≥ 2`)!
  have hI'_ge : 2 * (k - 1) + 1 ≤ (Finset.univ : Finset I').card := by
    rw [Finset.card_univ, Fintype.card_coe]; omega
  have hσα_inj : Set.InjOn (fun a : I' => σ (α a)) ((Finset.univ : Finset I') : Set I') :=
    fun a _ b _ h => hα_inj (σ.injective h)
  have hα_inj_S : Set.InjOn α ((Finset.univ : Finset I') : Set I') :=
    fun a _ b _ h => hα_inj h
  have hrep : ∀ j : ℕ, j ≤ k - 1 →
      ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ k - 1) ∧
        ∀ a ∈ (Finset.univ : Finset I'),
          σ (v₁ a) * (σ (α a)) ^ j = v₂ a * f.eval (α a) := by
    intro j hj
    have hmem : (fun a : I' => σ (v₁ a) * (σ (α a)) ^ j) ∈ grsSpace k v₂ α := by
      rw [← hgrs_eq]
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
    obtain ⟨f, hf_deg, hfeq⟩ := (mem_grsSpace_iff k v₂ α _).mp hmem
    refine ⟨f, ?_, fun a _ => hfeq a⟩
    rcases hf_deg with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  obtain ⟨a, b, c, d, hdet, hmob⟩ :=
    grs_intersection_pgl2_alignment (Finset.univ : Finset I') (k - 1) (by omega) hI'_ge
      (fun x => σ (v₁ x)) (fun x => σ (α x)) v₂ α
      (fun x _ => map_ne_zero_iff σ σ.injective |>.mpr (hv₁_nz x))
      (fun x _ => hv₂_nz x)
      hσα_inj hα_inj_S hrep

  -- Step 5: Every `α x` (`x : I'`) is a root of the nonzero polynomial
  -- `P(X) = C c * X^(q₀ + 1) + C d * X^q₀ - C a * X - C b` of degree `≤ q₀ + 1`!
  let P : Polynomial K :=
    Polynomial.C c * Polynomial.X ^ (q₀ + 1) + Polynomial.C d * Polynomial.X ^ q₀ -
    Polynomial.C a * Polynomial.X - Polynomial.C b
  obtain ⟨hP_ne, hP_deg⟩ := power_mobius_poly_ne_zero q₀ hq₀ a b c d hdet
  have hP_eval : ∀ x ∈ (Finset.univ : Finset I'), P.eval (α x) = 0 := by
    intro x hx
    obtain ⟨hcd_ne, hα_mob⟩ := hmob x hx
    have hmul : σ (α x) * (c * α x + d) = a * α x + b := (eq_div_iff hcd_ne).mp hα_mob
    rw [hσ (α x)] at hmul
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hexp : (α x) ^ (q₀ + 1) = (α x) ^ q₀ * α x := pow_succ (α x) q₀
    rw [hexp]
    linear_combination hmul
  have hI'_le : (Finset.univ : Finset I').card ≤ q₀ + 1 := by
    by_contra hgt
    push Not at hgt
    have hP0 := poly_eq_zero_of_eval_zero_on_finset (Finset.univ : Finset I') α hα_inj_S P
      (by dsimp only [P] at hP_deg ⊢; omega) hP_eval
    exact hP_ne hP0
  rw [Finset.card_univ, Fintype.card_coe] at hI'_le
  omega

/-- **Corollary (Schur Product Lower Bound for Long MDS Codes)**:
    Under any power automorphism `σ(x) = x^q₀` (`q₀ ≥ 2`), every `[n, k]` MDS code with
    `k ≥ 3` and `max (3 * k - 1) (q₀ + k + 1) ≤ n` satisfies
      `2 * k ≤ finrank K (C ⊙ C^(σ))`. -/
theorem frobenius_schur_lower_bound_of_long_mds {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (σ : K ≃+* K) (q₀ : ℕ) (hq₀ : 2 ≤ q₀) (hσ : ∀ x : K, σ x = x ^ q₀)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C)
    (hN1 : 3 * k - 1 ≤ Fintype.card ι)
    (hN2 : q₀ + k + 1 ≤ Fintype.card ι) :
    2 * k ≤ Module.finrank K (hadamardProd C (autTwist σ C)) := by
  by_contra hlt
  push Not at hlt
  have hle := frobenius_schur_critical_length_bound σ q₀ hq₀ hσ C k hk hC_dim hmds hN1 (by omega)
  omega

/-- **Finite Field Frobenius Automorphism Power**:
    On any finite field `K` of prime characteristic `p`, `x ↦ x^(p^j)` is a ring automorphism
    `K ≃+* K`. -/
def finiteFieldFrobEquiv (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP K p] : ℕ → (K ≃+* K)
  | 0 => RingEquiv.refl K
  | j + 1 =>
    (finiteFieldFrobEquiv K p j).trans
      (RingEquiv.ofBijective (frobenius K p)
        ⟨frobenius_inj K p, Finite.injective_iff_surjective.mp (frobenius_inj K p)⟩)

lemma finiteFieldFrobEquiv_apply (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact (Nat.Prime p)]
    [CharP K p] (j : ℕ) (x : K) :
    finiteFieldFrobEquiv K p j x = x ^ (p ^ j) := by
  induction j with
  | zero => simp [finiteFieldFrobEquiv]
  | succ j ih =>
    simp only [finiteFieldFrobEquiv, RingEquiv.trans_apply, ih]
    change frobenius K p (x ^ p ^ j) = x ^ p ^ (j + 1)
    rw [frobenius_def, ← pow_mul, ← pow_succ]

/-- **Finite Field Instantiation**:
    Over any finite field `K` of characteristic `p`, for any `j ≥ 1`, any MDS code `C ≤ (ι → K)`
    of dimension `k ≥ 3` with `3 * k - 1 ≤ |ι|` and `finrank K (C ⊙ C^(p^j)) ≤ 2 * k - 1`
    satisfies `|ι| ≤ p^j + k`. -/
theorem finite_field_frobenius_schur_length_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (j : ℕ) (hj : 1 ≤ j)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C)
    (hN : 3 * k - 1 ≤ Fintype.card ι)
    (hprod : Module.finrank K (hadamardProd C (autTwist (finiteFieldFrobEquiv K p j) C)) ≤ 2 * k - 1) :
    Fintype.card ι ≤ p ^ j + k := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq₀ : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
  exact frobenius_schur_critical_length_bound (finiteFieldFrobEquiv K p j) (p ^ j) hq₀
    (finiteFieldFrobEquiv_apply K p j) C k hk hC_dim hmds hN hprod


/-! ### Part 3: Multi-Code Mixed Frobenius-Twisted Schur Product Length Bound -/

/-- If an MDS code `C ≤ (ι → K)` of dimension `d ≥ 1` restricts on `I' ⊆ ι` to `grsSpace d v α`
    and `d ≤ |ι|`, then the multiplier `v : I' → K` is nowhere-zero on `I'`. -/
lemma grs_restriction_multiplier_ne_zero {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (d : ℕ) (hd : 1 ≤ d) (hC_dim : Module.finrank K C = d)
    (hmds : IsMDS C) (hdN : d ≤ Fintype.card ι)
    (I' : Finset ι) (v α : I' → K)
    (hGRS : C.map (restrictLM (Subtype.val : I' → ι)) =
      Submodule.span K (Set.range fun j : Fin d => fun a => v a * (α a) ^ j.1)) :
    ∀ a : I', v a ≠ 0 := by
  intro a h0
  have hall0 : ∀ w ∈ C.map (restrictLM (Subtype.val : I' → ι)), w a = 0 := by
    intro w hw
    rw [hGRS] at hw
    obtain ⟨f, _, hwf⟩ := (mem_grsSpace_iff d v α w).mp hw
    rw [hwf a, h0, zero_mul]
  have hcard_er : d - 1 ≤ (Finset.univ.erase a.1).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcard_er
  let resE : C →ₗ[K] (E → K) := (restrictLM (Subtype.val : E → ι)).comp C.subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker resE) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resE
    have hr_le : Module.finrank K (LinearMap.range resE) ≤ d - 1 := by
      calc Module.finrank K (LinearMap.range resE)
          ≤ Module.finrank K (E → K) := Submodule.finrank_le _
        _ = E.card := by simp
        _ = d - 1 := hE_card
    rw [hC_dim] at hrn
    omega
  have hker_ne : LinearMap.ker resE ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨⟨u, huC⟩, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hune : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_a : u a.1 = 0 := hall0 (restrictLM (Subtype.val : I' → ι) u) ⟨u, huC, rfl⟩
  have ha_notE : a.1 ∉ E := fun h => (Finset.mem_erase.mp (hE_sub h)).1 rfl
  have hsub_zeros : insert a.1 E ⊆ Finset.univ.filter (fun x : ι => u x = 0) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · exact hu_a
    · exact congr_fun (LinearMap.mem_ker.mp hu_ker) ⟨x, hxE⟩
  have hle1 := Finset.card_le_card hsub_zeros
  rw [Finset.card_insert_of_notMem ha_notE, hE_card] at hle1
  have hle2 := hmds u huC hune
  rw [hC_dim] at hle2
  omega

/-- **Multi-Code Mixed Schur Product Length Bound (General Family with One Power-Aut Pair)**:
    Let `C : Fin r → Submodule K (ι → K)` (`r ≥ 2`) be any family of MDS codes with minimum
    dimension achieved at `i₀ : Fin r`, satisfying the non-saturation hypotheses of
    `asymmetric_multicode_critical_mds_eq_grs`. Suppose there exist `a, b : Fin r` with
    `3 ≤ finrank K (C a)` and `C b = autTwist τ (C a)` for a power automorphism `τ(x) = x^q₀`
    (`q₀ ≥ 2`). If the iterated Schur product hits the critical bound
      `finrank K (listHadamardProd (List.ofFn C)) ≤ 1 + ∑ t, (finrank K (C t) - 1)`,
    then `|ι| ≤ q₀ + finrank K (C i₀)`. -/
theorem multicode_with_frobenius_pair_length_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 2 ≤ r)
    (C : Fin r → Submodule K (ι → K))
    (hd : ∀ t : Fin r, 2 ≤ Module.finrank K (C t))
    (hmds : ∀ t : Fin r, IsMDS (C t))
    (i₀ : Fin r) (hmin : ∀ t : Fin r, Module.finrank K (C i₀) ≤ Module.finrank K (C t))
    (hNk : 2 + ∑ t : Fin r, (Module.finrank K (C t) - 1) ≤ Fintype.card ι)
    (hNpair : ∀ t : Fin r, Module.finrank K (C i₀) + 2 * Module.finrank K (C t) - 1 ≤ Fintype.card ι)
    (hcrit : Module.finrank K (listHadamardProd (List.ofFn C)) ≤
      1 + ∑ t : Fin r, (Module.finrank K (C t) - 1))
    (a b : Fin r) (hda3 : 3 ≤ Module.finrank K (C a))
    (τ : K ≃+* K) (q₀ : ℕ) (hq₀ : 2 ≤ q₀) (hτ : ∀ x : K, τ x = x ^ q₀)
    (htwist : C b = autTwist τ (C a)) :
    Fintype.card ι ≤ q₀ + Module.finrank K (C i₀) := by
  obtain ⟨I', α, v, hI'_card, hα_inj, hGRS⟩ :=
    asymmetric_multicode_critical_mds_eq_grs hr C hd hmds i₀ hmin hNk hNpair hcrit
  let da : ℕ := Module.finrank K (C a)
  have hdb_eq : Module.finrank K (C b) = da := by rw [htwist, finrank_autTwist]
  have hdaN : da ≤ Fintype.card ι := by have := hNpair a; have := hd i₀; omega
  have hGRSa := (hGRS a).2.2
  have hGRSb := (hGRS b).2.2
  rw [hdb_eq] at hGRSb
  have hva_nz : ∀ x : I', v a x ≠ 0 :=
    grs_restriction_multiplier_ne_zero (C a) da (by omega) rfl (hmds a) hdaN I' (v a) α hGRSa
  have hvb_nz : ∀ x : I', v b x ≠ 0 :=
    grs_restriction_multiplier_ne_zero (C b) da (by omega) hdb_eq (hmds b) hdaN I' (v b) α hGRSb
  have hgrs_eq : grsSpace da (fun x => τ (v a x)) (fun x => τ (α x)) = grsSpace da (v b) α := by
    calc grsSpace da (fun x => τ (v a x)) (fun x => τ (α x))
        = autTwist τ (grsSpace da (v a) α) := (autTwist_grsSpace τ da (v a) α).symm
      _ = autTwist τ ((C a).map (restrictLM (Subtype.val : I' → ι))) := by
          unfold grsSpace; rw [← hGRSa]
      _ = (autTwist τ (C a)).map (restrictLM (Subtype.val : I' → ι)) :=
          (autTwist_map_restrictLM τ (C a) (Subtype.val : I' → ι)).symm
      _ = (C b).map (restrictLM (Subtype.val : I' → ι)) := by rw [← htwist]
      _ = grsSpace da (v b) α := hGRSb
  have hNpair_a := hNpair a
  have hI'_ge : 2 * (da - 1) + 1 ≤ (Finset.univ : Finset I').card := by
    rw [Finset.card_univ, Fintype.card_coe]; have := hd i₀; omega
  have hτα_inj : Set.InjOn (fun x : I' => τ (α x)) ((Finset.univ : Finset I') : Set I') :=
    fun x _ y _ h => hα_inj (τ.injective h)
  have hα_inj_S : Set.InjOn α ((Finset.univ : Finset I') : Set I') :=
    fun x _ y _ h => hα_inj h
  have hrep : ∀ j : ℕ, j ≤ da - 1 →
      ∃ f : Polynomial K, (f = 0 ∨ f.natDegree ≤ da - 1) ∧
        ∀ x ∈ (Finset.univ : Finset I'),
          τ (v a x) * (τ (α x)) ^ j = v b x * f.eval (α x) := by
    intro j hj
    have hmem : (fun x : I' => τ (v a x) * (τ (α x)) ^ j) ∈ grsSpace da (v b) α := by
      rw [← hgrs_eq]
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
    obtain ⟨f, hf_deg, hfeq⟩ := (mem_grsSpace_iff da (v b) α _).mp hmem
    refine ⟨f, ?_, fun x _ => hfeq x⟩
    rcases hf_deg with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  obtain ⟨A, B, C₀, D, hdet, hmob⟩ :=
    grs_intersection_pgl2_alignment (Finset.univ : Finset I') (da - 1) (by omega) hI'_ge
      (fun x => τ (v a x)) (fun x => τ (α x)) (v b) α
      (fun x _ => (map_ne_zero_iff τ τ.injective).mpr (hva_nz x))
      (fun x _ => hvb_nz x)
      hτα_inj hα_inj_S hrep
  let P : Polynomial K :=
    Polynomial.C C₀ * Polynomial.X ^ (q₀ + 1) + Polynomial.C D * Polynomial.X ^ q₀ -
    Polynomial.C A * Polynomial.X - Polynomial.C B
  obtain ⟨hP_ne, hP_deg⟩ := power_mobius_poly_ne_zero q₀ hq₀ A B C₀ D hdet
  have hP_eval : ∀ x ∈ (Finset.univ : Finset I'), P.eval (α x) = 0 := by
    intro x hx
    obtain ⟨hcd_ne, hα_mob⟩ := hmob x hx
    have hmul : τ (α x) * (C₀ * α x + D) = A * α x + B := (eq_div_iff hcd_ne).mp hα_mob
    rw [hτ (α x)] at hmul
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    have hexp : (α x) ^ (q₀ + 1) = (α x) ^ q₀ * α x := pow_succ (α x) q₀
    rw [hexp]
    linear_combination hmul
  have hI'_le : (Finset.univ : Finset I').card ≤ q₀ + 1 := by
    by_contra hgt
    push Not at hgt
    have hP0 := poly_eq_zero_of_eval_zero_on_finset (Finset.univ : Finset I') α hα_inj_S P
      (by dsimp only [P] at hP_deg ⊢; omega) hP_eval
    exact hP_ne hP0
  rw [Finset.card_univ, Fintype.card_coe] at hI'_le
  have := hd i₀
  omega

/-- Composition law for finite-field Frobenius twists: `autTwist (frob (j₁ + Δ)) C = autTwist (frob Δ) (autTwist (frob j₁) C)`. -/
lemma autTwist_finiteFieldFrobEquiv_add {K ι : Type*} [Field K] [Fintype K]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (C : Submodule K (ι → K)) (j₁ Δ : ℕ) :
    autTwist (finiteFieldFrobEquiv K p (j₁ + Δ)) C =
      autTwist (finiteFieldFrobEquiv K p Δ) (autTwist (finiteFieldFrobEquiv K p j₁) C) := by
  ext v
  simp only [mem_autTwist_iff]
  have hcomp : ∀ x : K,
      (finiteFieldFrobEquiv K p (j₁ + Δ)).symm x =
        (finiteFieldFrobEquiv K p j₁).symm ((finiteFieldFrobEquiv K p Δ).symm x) := by
    intro x
    apply (finiteFieldFrobEquiv K p (j₁ + Δ)).injective
    rw [RingEquiv.apply_symm_apply, finiteFieldFrobEquiv_apply, pow_add, pow_mul]
    rw [← finiteFieldFrobEquiv_apply K p j₁, ← finiteFieldFrobEquiv_apply K p Δ,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hfun : (fun a => (finiteFieldFrobEquiv K p (j₁ + Δ)).symm (v a)) =
      (fun a => (finiteFieldFrobEquiv K p j₁).symm ((finiteFieldFrobEquiv K p Δ).symm (v a))) :=
    funext fun a => hcomp (v a)
  rw [hfun]

/-- **Multi-Code Finite-Field Frobenius-Twisted Schur Product Length Bound**:
    Over any finite field `K` of characteristic `p`, let `C ≤ (ι → K)` be an MDS code of
    dimension `k ≥ 3`, and let `exps : Fin r → ℕ` (`r ≥ 2`) be any tuple of Frobenius exponents
    (possibly with repetitions, e.g., `C ⊙ C ⊙ C^(p^j)` or `C ⊙ C^(p^{j₁}) ⊙ ... ⊙ C^(p^{j_{r-1}})`).
    Assume `max (3 * k - 1) (2 + r * (k - 1)) ≤ |ι|`. If the iterated mixed Frobenius product
    hits the critical bound
      `finrank K (listHadamardProd (List.ofFn fun t => C^(p^(exps t)))) ≤ 1 + r * (k - 1)`,
    then for **every** pair `a, b : Fin r` with `exps a < exps b`:
      `|ι| ≤ p ^ (exps b - exps a) + k`. -/
theorem multicode_frobenius_schur_length_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    {r : ℕ} (hr : 2 ≤ r) (exps : Fin r → ℕ)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C)
    (hN1 : 3 * k - 1 ≤ Fintype.card ι)
    (hN2 : 2 + r * (k - 1) ≤ Fintype.card ι)
    (hcrit : Module.finrank K
      (listHadamardProd (List.ofFn fun t : Fin r => autTwist (finiteFieldFrobEquiv K p (exps t)) C)) ≤
      1 + r * (k - 1))
    (a b : Fin r) (hab : exps a < exps b) :
    Fintype.card ι ≤ p ^ (exps b - exps a) + k := by
  let fam : Fin r → Submodule K (ι → K) := fun t => autTwist (finiteFieldFrobEquiv K p (exps t)) C
  have hdim_fam : ∀ t : Fin r, Module.finrank K (fam t) = k := fun t => by
    simp only [fam, finrank_autTwist, hC_dim]
  have hsum : ∑ t : Fin r, (Module.finrank K (fam t) - 1) = r * (k - 1) := by
    simp [hdim_fam]
  let i₀ : Fin r := ⟨0, by omega⟩
  have hΔ : 1 ≤ exps b - exps a := by omega
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hq₀ : 2 ≤ p ^ (exps b - exps a) := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (exps b - exps a) := Nat.pow_le_pow_right (by omega) hΔ
  have htwist : fam b = autTwist (finiteFieldFrobEquiv K p (exps b - exps a)) (fam a) := by
    have hres := autTwist_finiteFieldFrobEquiv_add p C (exps a) (exps b - exps a)
    rwa [Nat.add_sub_of_le (le_of_lt hab)] at hres
  have hres := multicode_with_frobenius_pair_length_bound hr fam
    (fun t => by rw [hdim_fam t]; omega)
    (fun t => isMDS_autTwist _ hmds)
    i₀ (fun t => by rw [hdim_fam i₀, hdim_fam t])
    (by rw [hsum]; exact hN2)
    (fun t => by rw [hdim_fam i₀, hdim_fam t]; omega)
    (by rw [hsum]; exact hcrit)
    a b (by rw [hdim_fam a]; omega)
    (finiteFieldFrobEquiv K p (exps b - exps a)) (p ^ (exps b - exps a)) hq₀
    (finiteFieldFrobEquiv_apply K p (exps b - exps a)) htwist
  rwa [hdim_fam i₀] at hres

/-- **Corollary (Multi-Code Frobenius-Twisted Schur Product Lower Bound for Long MDS Codes)**:
    Under the same hypotheses, if `max (3 * k - 1) (2 + r * (k - 1)) ≤ |ι|` and there exist
    `a, b : Fin r` with `exps a < exps b` and `p ^ (exps b - exps a) + k + 1 ≤ |ι|`, then
      `2 + r * (k - 1) ≤ finrank K (listHadamardProd (List.ofFn fun t => C^(p^(exps t))))`. -/
theorem multicode_frobenius_schur_lower_bound {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype K] [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    {r : ℕ} (hr : 2 ≤ r) (exps : Fin r → ℕ)
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k)
    (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C)
    (hN1 : 3 * k - 1 ≤ Fintype.card ι)
    (hN2 : 2 + r * (k - 1) ≤ Fintype.card ι)
    (a b : Fin r) (hab : exps a < exps b)
    (hN3 : p ^ (exps b - exps a) + k + 1 ≤ Fintype.card ι) :
    2 + r * (k - 1) ≤ Module.finrank K
      (listHadamardProd (List.ofFn fun t : Fin r => autTwist (finiteFieldFrobEquiv K p (exps t)) C)) := by
  by_contra hlt
  push Not at hlt
  have hle := multicode_frobenius_schur_length_bound p hr exps C k hk hC_dim hmds hN1 hN2
    (by omega) a b hab
  omega

end FiniteFieldFermat.FrobeniusSchurObstruction
