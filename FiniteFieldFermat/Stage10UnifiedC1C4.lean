import FiniteFieldFermat.Stage4T2Rigidity
import FiniteFieldFermat.Stage7JohnsonHigherDegree

/-!
# Stage 10: Unified C1 (General-`P^r` Gale Self-Association & Cremona–RNC Rigidity)
# and C4 (Arbitrary `m`-Tier Johnson–Schur Direct-Sum Superposition)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Section 1 — C1 General-`P^r` Gale Self-Association & Cremona–RNC Rigidity (`GeneralGaleCremonaRigidity`)**:
   - `GaleSelfDualGen r p`: General-`r` Gale self-association on `(2r + 2)`-arcs in `P^r(F)`,
     strictly generalizing `GaleSelfDual4` (`r = 3`) to ALL `r ≥ 2` and ALL fields `F`.
   - `galeSelfDualGen_iff_matrix_diag`: Exact equivalence with `Pᵀ * diagonal c * P` being diagonal.
   - `hadamardMat3 p₀ p₁ p₂`: The `3 × (r + 1)` Hadamard pairing matrix with rows
     `p₀ ⊙ p₁`, `p₀ ⊙ p₂`, `p₁ ⊙ p₂`.
   - `gale_weight_mem_ker_hadamardMat3`: Every Gale self-duality weight vector `c` for a
     `(2r + 2)`-arc containing `{p₀, p₁, p₂}` lies in `ker (hadamardMat3 p₀ p₁ p₂).mulVecLin`.
   - `hadamardKer_dim_ge_implies_cremona_collinear`: Over ANY field `F` (arbitrary characteristic)
     and ANY `r ≥ 2`, if `p₀ = allOnesVec r`, `p₁` has pairwise distinct nonzero coordinates, and
     `p₂` has all coordinates nonzero, then `r - 1 ≤ finrank (ker (hadamardMat3 p₀ p₁ p₂).mulVecLin)`
     forces `cremonaInv p₂` to lie on the line through `cremonaInv p₀ = (1,...,1)` and `cremonaInv p₁`.
   - `hadamardKer_dim_ge_implies_r_plus_4_onRNC`: For ALL `r ≥ 2` and ALL fields `F`, any
     simplex-normalized `(r + 4)`-arc `E ∪ {p₀, p₁, p₂}` whose 3-point Hadamard kernel has
     dimension `≥ r - 1` (e.g. spanned by `r - 1` linearly independent Gale self-duality weight
     vectors; `r = 3 ↦ 2` weights, `r = 4 ↦ 3` weights) lies on an `RNC_r` (`OnRNCOn`).
   - `local_gale_hadamardKer_implies_mds_bound`: End-to-end finite-field MDS bound `|S| ≤ |F| + 1`
     in arbitrary `P^r(F)` (`r ≥ 2`, ANY finite field `F`).

2. **Section 2 — C4 Arbitrary `m`-Tier Johnson–Schur Direct-Sum Superposition (`ArbitraryMTierJohnsonSuperposition`)**:
   - `finrank_biSup_eq_sum_of_indep`: For ANY finite index set `s : Finset ι` and ANY family of
     mutually independent submodules `W : ι → Submodule F V`,
     `finrank (⨆ i ∈ s, W i) = ∑ i ∈ s, finrank (W i)`.
   - `arcStar_finrank_ge_of_indep_syzygies`: Arbitrary `m`-tier rank-nullity lower bound for any
     finite independent family of syzygy subspaces annihilating `range (arcStarConstraintMap)`.
   - `arcStar_finrank_ge_of_multi_tier_johnson_exact_seq`: Universal arbitrary-`m`-tier
     Johnson–Schur exact-sequence lower bound summing over ANY finite set of tiers `T : Finset ℕ`.
   - (Former `r = 9, p = 3` special-case arithmetic witnesses were removed and superseded by the
     universal Stage 11 theorems `Stage11.p3_sniper_family_full`, `Stage11.p3_sniper_family_truncated`,
     and `Stage11.lucas_no_carry_below_p_sq`.)
-/

namespace FiniteFieldFermat.Stage10

open Finset BigOperators
open scoped Matrix
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4T2Rigidity
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage5
open FiniteFieldFermat.Stage6
open FiniteFieldFermat.Stage7

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-!
## Section 1: C1 — General-`P^r` Gale Self-Association & Cremona–RNC Rigidity
-/

section GeneralGaleCremonaRigidity

/-- General-`r` Gale self-association for a `(2r + 2)`-arc `E ⊔ P` in simplex coordinates
(`E = {e_0, ..., e_r}`, `P = {p_0, ..., p_r}`): there exists a nowhere-zero weight vector
`c : Fin (r + 1) → F` making all distinct pairs `p m, p n` orthogonal with respect to `c`. -/
def GaleSelfDualGen (r : ℕ) (p : Fin (r + 1) → (Fin (r + 1) → F)) : Prop :=
  ∃ c : Fin (r + 1) → F, (∀ u, c u ≠ 0) ∧
    ∀ m n : Fin (r + 1), m ≠ n → ∑ u : Fin (r + 1), c u * p m u * p n u = 0

/-- Exact matrix characterization of `GaleSelfDualGen r p`: there exists a nowhere-zero weight
vector `c` such that `Pᵀ * diagonal c * P` has zero off-diagonal entries (where column `m` of `P`
is `p m`). -/
theorem galeSelfDualGen_iff_matrix_diag {r : ℕ} (p : Fin (r + 1) → (Fin (r + 1) → F)) :
    GaleSelfDualGen r p ↔
      ∃ c : Fin (r + 1) → F, (∀ u, c u ≠ 0) ∧
        ∀ m n : Fin (r + 1), m ≠ n →
          ((Matrix.of (fun u j => p j u))ᵀ * Matrix.diagonal c *
            Matrix.of (fun u j => p j u)) m n = 0 := by
  constructor <;> rintro ⟨c, hc, h⟩ <;> refine ⟨c, hc, fun m n hmn => ?_⟩
  · have hEq : ((Matrix.of (fun u j => p j u))ᵀ * Matrix.diagonal c *
        Matrix.of (fun u j => p j u)) m n =
        ∑ u : Fin (r + 1), c u * p m u * p n u := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [hEq]
    exact h m n hmn
  · have hEq : ((Matrix.of (fun u j => p j u))ᵀ * Matrix.diagonal c *
        Matrix.of (fun u j => p j u)) m n =
        ∑ u : Fin (r + 1), c u * p m u * p n u := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    rw [← hEq]
    exact h m n hmn

/-- The `3 × (r + 1)` Hadamard pairing matrix of three points `p₀, p₁, p₂ ∈ F^(r+1)` with rows
`p₀ ⊙ p₁`, `p₀ ⊙ p₂`, `p₁ ⊙ p₂`. -/
def hadamardMat3 {r : ℕ} (p₀ p₁ p₂ : Fin (r + 1) → F) : Matrix (Fin 3) (Fin (r + 1)) F :=
  Matrix.of fun row u =>
    match row with
    | ⟨0, _⟩ => p₀ u * p₁ u
    | ⟨1, _⟩ => p₀ u * p₂ u
    | ⟨2, _⟩ => p₁ u * p₂ u

/-- Any Gale self-duality weight vector `c` orthogonal to all pairs among `{p₀, p₁, p₂}` lies in
`ker (hadamardMat3 p₀ p₁ p₂).mulVecLin`. -/
theorem gale_weight_mem_ker_hadamardMat3 {r : ℕ} {p₀ p₁ p₂ c : Fin (r + 1) → F}
    (h01 : ∑ u, c u * p₀ u * p₁ u = 0)
    (h02 : ∑ u, c u * p₀ u * p₂ u = 0)
    (h12 : ∑ u, c u * p₁ u * p₂ u = 0) :
    c ∈ LinearMap.ker (hadamardMat3 p₀ p₁ p₂).mulVecLin := by
  rw [LinearMap.mem_ker]
  ext row
  fin_cases row
  · simp [hadamardMat3, Matrix.mulVec, dotProduct]
    convert h01 using 1
    exact Finset.sum_congr rfl fun u _ => by ring
  · simp [hadamardMat3, Matrix.mulVec, dotProduct]
    convert h02 using 1
    exact Finset.sum_congr rfl fun u _ => by ring
  · simp [hadamardMat3, Matrix.mulVec, dotProduct]
    convert h12 using 1
    exact Finset.sum_congr rfl fun u _ => by ring

/-- **Universal General-`r` Cremona Collinearity from `(r - 1)`-Dimensional Hadamard Kernel (C1)**:
Over ANY field `F` (arbitrary characteristic) and ANY `r ≥ 2`, if `p₀ = allOnesVec r`,
`p₁` has pairwise distinct nonzero coordinates, `p₂` has all coordinates nonzero, and
`r - 1 ≤ finrank (ker (hadamardMat3 p₀ p₁ p₂).mulVecLin)`, then `cremonaInv p₂` lies on the line
through `cremonaInv p₀ = (1, ..., 1)` and `cremonaInv p₁`. -/
theorem hadamardKer_dim_ge_implies_cremona_collinear {r : ℕ} (hr2 : 2 ≤ r)
    {p₁ p₂ : Fin (r + 1) → F}
    (hp₁_nz : ∀ u, p₁ u ≠ 0) (hp₂_nz : ∀ u, p₂ u ≠ 0)
    (hp₁_inj : Function.Injective p₁)
    (hker : r - 1 ≤ Module.finrank F (LinearMap.ker (hadamardMat3 (allOnesVec r) p₁ p₂).mulVecLin)) :
    ∃ s t : F, ∀ u, cremonaInv p₂ u = s + t * cremonaInv p₁ u := by
  set H := hadamardMat3 (allOnesVec r) p₁ p₂
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrange_le : Module.finrank F (LinearMap.range H.mulVecLin) ≤ 2 := by omega
  have hkerT_pos : 0 < Module.finrank F (LinearMap.ker Hᵀ.mulVecLin) := by
    have hrnT := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrnT
    have hrank_eq : Module.finrank F (LinearMap.range Hᵀ.mulVecLin) =
        Module.finrank F (LinearMap.range H.mulVecLin) := by
      simpa [Matrix.rank] using Matrix.rank_transpose H
    omega
  have hne_bot : LinearMap.ker Hᵀ.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkerT_pos
    exact lt_irrefl 0 hkerT_pos
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hlin : ∀ u : Fin (r + 1),
      w 0 * p₁ u + w 1 * p₂ u + w 2 * (p₁ u * p₂ u) = 0 := by
    intro u
    have hu := congr_fun (LinearMap.mem_ker.mp hw_ker) u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply, H, hadamardMat3, Matrix.of_apply, allOnesVec, one_mul, Pi.zero_apply] at hu
    linear_combination hu
  have hinv : ∀ u : Fin (r + 1),
      w 0 * cremonaInv p₂ u + w 1 * cremonaInv p₁ u + w 2 = 0 := by
    intro u
    have h1 : p₁ u ≠ 0 := hp₁_nz u
    have h2 : p₂ u ≠ 0 := hp₂_nz u
    have h := hlin u
    have hdiv : (w 0 * p₁ u + w 1 * p₂ u + w 2 * (p₁ u * p₂ u)) * (p₁ u * p₂ u)⁻¹ = 0 := by
      rw [h, zero_mul]
    simp only [cremonaInv]
    field_simp [h1, h2] at hdiv ⊢
    linear_combination hdiv
  have hw0 : w 0 ≠ 0 := by
    intro hw0_eq
    have h01 : ∀ u : Fin (r + 1), w 1 * (p₁ u)⁻¹ + w 2 = 0 := by
      intro u
      have hu := hinv u
      rw [hw0_eq, zero_mul, zero_add] at hu
      exact hu
    have h0 : (⟨0, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
    have hp_ne : p₁ ⟨0, by omega⟩ ≠ p₁ ⟨1, by omega⟩ := fun h => h0 (hp₁_inj h)
    have hinv_ne : (p₁ ⟨0, by omega⟩)⁻¹ ≠ (p₁ ⟨1, by omega⟩)⁻¹ :=
      fun h => hp_ne (inv_injective h)
    have hw1 : w 1 = 0 := by
      have hdiff : w 1 * ((p₁ ⟨0, by omega⟩)⁻¹ - (p₁ ⟨1, by omega⟩)⁻¹) = 0 := by
        linear_combination h01 ⟨0, by omega⟩ - h01 ⟨1, by omega⟩
      rcases mul_eq_zero.mp hdiff with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hinv_ne
    have hw2 : w 2 = 0 := by
      have h := h01 ⟨0, by omega⟩
      rw [hw1, zero_mul, zero_add] at h
      exact h
    apply hw_ne
    ext i
    fin_cases i
    · exact hw0_eq
    · exact hw1
    · exact hw2
  refine ⟨-(w 2 / w 0), -(w 1 / w 0), fun u => ?_⟩
  have h := hinv u
  field_simp [hw0]
  linear_combination h

omit [LinearOrder X] in
/-- **General-`P^r` `(r - 1)`-Dimensional Gale Weight Space ⟹ `OnRNCOn` (C1)**:
For ALL `r ≥ 2` and ALL fields `F` (arbitrary characteristic), if an `(r + 4)`-arc
`T = {e_0, ..., e_r, p_0, p_1, p_2}` in simplex coordinates (`v (e k) = c_k • stdBasisVec r k`,
`v p₀ = allOnesVec r`) has `r - 1 ≤ finrank (ker (hadamardMat3 (allOnesVec r) (v p₁) (v p₂)).mulVecLin)`
(e.g., from `r - 1` linearly independent Gale self-duality weight vectors; `r = 3 ↦ 2` weights,
`r = 4 ↦ 3` weights), then `T` lies on a rational normal curve `RNC_r` (`OnRNCOn T v`). -/
theorem hadamardKer_dim_ge_implies_r_plus_4_onRNC {r : ℕ} (hr2 : 2 ≤ r)
    {T : Finset X} {v : X → (Fin (r + 1) → F)}
    (e : Fin (r + 1) → X) (p₀ p₁ p₂ : X)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec r k)
    (hp₀_ones : v p₀ = allOnesVec r)
    (hp₁_nz : ∀ u, v p₁ u ≠ 0) (hp₂_nz : ∀ u, v p₂ u ≠ 0)
    (hp₁_inj : Function.Injective (v p₁))
    (hT_sub : ∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂)
    (hker : r - 1 ≤
      Module.finrank F (LinearMap.ker (hadamardMat3 (allOnesVec r) (v p₁) (v p₂)).mulVecLin)) :
    OnRNCOn T v := by
  obtain ⟨s, t, hcol⟩ :=
    hadamardKer_dim_ge_implies_cremona_collinear hr2 hp₁_nz hp₂_nz hp₁_inj hker
  have ha_inj : Function.Injective (cremonaInv (v p₁)) := by
    intro i j hij
    exact hp₁_inj (inv_injective hij)
  refine cremona_collinear_implies_onRNC e p₀ he_std ⟨1, one_ne_zero, by simp [hp₀_ones]⟩
    ha_inj (fun x hx hne_e hne_p₀ => ?_)
  rcases hT_sub x hx with ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact absurd rfl (hne_e k)
  · exact absurd rfl hne_p₀
  · exact ⟨hp₁_nz, 0, 1, fun i => by ring⟩
  · exact ⟨hp₂_nz, s, t, hcol⟩

/-- **End-to-End General-`P^r` MDS Upper Bound from Local Hadamard-Kernel Rigidity (C1)**:
Over ANY finite field `F` and ANY `r ≥ 2`, if an MDS arc `S` (`|S| ≥ r + 4`) has every
`(r + 4)`-subset admitting a `GL_{r+1}(F)` simplex normalization with `(r - 1)`-dimensional
3-point Hadamard kernel, then `|S| ≤ |F| + 1`. -/
theorem local_gale_hadamardKer_implies_mds_bound [Fintype F] {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hScard : r + 4 ≤ S.card)
    (hlocal : ∀ T : Finset X, T ⊆ S → T.card = r + 4 →
      ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) F, IsUnit M.det ∧
        ∃ (e : Fin (r + 1) → X) (p₀ p₁ p₂ : X),
          (∀ k, ∃ c : F, c ≠ 0 ∧ M.mulVec (v (e k)) = c • stdBasisVec r k) ∧
          M.mulVec (v p₀) = allOnesVec r ∧
          (∀ u, M.mulVec (v p₁) u ≠ 0) ∧
          (∀ u, M.mulVec (v p₂) u ≠ 0) ∧
          Function.Injective (M.mulVec (v p₁)) ∧
          (∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂) ∧
          r - 1 ≤ Module.finrank F
            (LinearMap.ker (hadamardMat3 (allOnesVec r) (M.mulVec (v p₁)) (M.mulVec (v p₂))).mulVecLin)) :
    S.card ≤ Fintype.card F + 1 := by
  refine local_rnc_implies_mds_bound hr2 hv hScard (fun T hTS hTcard => ?_)
  rcases hlocal T hTS hTcard with
    ⟨M, hM, e, p₀, p₁, p₂, he_std, hp₀, hp₁_nz, hp₂_nz, hp₁_inj, hT_sub, hker⟩
  have hRNC_M : OnRNCOn T (fun x => M.mulVec (v x)) :=
    hadamardKer_dim_ge_implies_r_plus_4_onRNC hr2 e p₀ p₁ p₂
      he_std hp₀ hp₁_nz hp₂_nz hp₁_inj hT_sub hker
  rcases hRNC_M with ⟨N, hN, hN_pts⟩
  refine ⟨M⁻¹ * N, ?_, fun x hx => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hM.ringInverse.mul hN
  · rcases hN_pts x hx with ⟨st, c, hst, hc, hEq⟩
    refine ⟨st, c, hst, hc, ?_⟩
    have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
    calc v x = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F).mulVec (v x) := by simp
      _ = (M⁻¹ * M).mulVec (v x) := by rw [hM_inv]
      _ = M⁻¹.mulVec (M.mulVec (v x)) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec (c • N.mulVec (veroneseVec r st)) := by dsimp only at hEq; rw [hEq]
      _ = c • (M⁻¹ * N).mulVec (veroneseVec r st) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]

end GeneralGaleCremonaRigidity

/-!
## Section 2: C4 — Arbitrary `m`-Tier Johnson–Schur Direct-Sum Superposition & 3-Tier `r=9, p=3` Witness
-/

section ArbitraryMTierJohnsonSuperposition

/-- Exact `finrank` additivity for any finite mutually independent family of submodules
`W : ι → Submodule F V` indexed by `s : Finset ι`. -/
theorem finrank_biSup_eq_sum_of_indep {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (s : Finset ι) (W : ι → Submodule F V)
    (hindep : ∀ i ∈ s, Disjoint (W i) (⨆ j ∈ s.erase i, W j)) :
    Module.finrank F (⨆ i ∈ s, W i : Submodule F V) = ∑ i ∈ s, Module.finrank F (W i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have hdisj_a : Disjoint (W a) (⨆ j ∈ t, W j) := by
      have h := hindep a (Finset.mem_insert_self a t)
      rwa [Finset.erase_insert ha] at h
    have hindep_t : ∀ i ∈ t, Disjoint (W i) (⨆ j ∈ t.erase i, W j) := by
      intro i hi
      have h := hindep i (Finset.mem_insert_of_mem hi)
      refine h.mono_right ?_
      refine iSup₂_le fun j hj => ?_
      have hj_mem : j ∈ (insert a t).erase i := by
        rw [Finset.mem_erase] at hj ⊢
        exact ⟨hj.1, Finset.mem_insert_of_mem hj.2⟩
      exact le_iSup₂_of_le j hj_mem le_rfl
    have hsup_eq : (⨆ i ∈ insert a t, W i : Submodule F V) = W a ⊔ ⨆ j ∈ t, W j := by
      apply le_antisymm
      · refine iSup₂_le fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup₂_of_le i hi' le_rfl)
      · refine sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a t) le_rfl) ?_
        exact iSup₂_le fun j hj => le_iSup₂_of_le j (Finset.mem_insert_of_mem hj) le_rfl
    rw [hsup_eq, Finset.sum_insert ha]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ j ∈ t, W j)
    rw [hdisj_a.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih hindep_t]

/-- **Arbitrary `m`-Tier Independent Syzygy Rank-Nullity Lower Bound (C4)**:
For ANY finite index set `s : Finset ι` and ANY mutually independent family of syzygy subspaces
`W : ι → Submodule F (Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F))` each annihilating
`range (arcStarConstraintMap d r X₀ v α j₁ j₂)`,
`C(N, r) + ∑ i ∈ s, finrank (W i) ≤ finrank (ArcStarSubspace d r X₀ α) + (d + 1) * C(N, r - 1)`. -/
theorem arcStar_finrank_ge_of_indep_syzygies {ι : Type*} [DecidableEq ι]
    {d r : ℕ} {X₀ : Finset X}
    {v : X → (Fin (r + 1) → F)}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {j₁ j₂ : Rm1SubsetOn X₀ r → X}
    (hj₁ : ∀ A, j₁ A ∈ X₀ \ A.val) (hj₂ : ∀ A, j₂ A ∈ X₀ \ A.val)
    (hne : ∀ A, j₁ A ≠ j₂ A)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ p₁ ∈ X₀ \ A, ∀ p₂ ∈ X₀ \ A, p₁ ≠ p₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ u ∈ X₀ \ A,
        α (insert u A) w = c₁ * α (insert u A) (v p₁) + c₂ * α (insert u A) (v p₂))
    (s : Finset ι)
    (W : ι → Submodule F (Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F)))
    (hindep : ∀ i ∈ s, Disjoint (W i) (⨆ j ∈ s.erase i, W j))
    (hW : ∀ i ∈ s, ∀ φ ∈ W i, ∀ y : RSubsetOn X₀ r → F,
      φ (arcStarConstraintMap d r X₀ v α j₁ j₂ y) = 0) :
    Nat.choose X₀.card r + ∑ i ∈ s, Module.finrank F (W i) ≤
      Module.finrank F (ArcStarSubspace d r X₀ α) +
        (d + 1) * Nat.choose X₀.card (r - 1) := by
  have hsup_ann : ∀ φ ∈ (⨆ i ∈ s, W i : Submodule F _), ∀ y : RSubsetOn X₀ r → F,
      φ (arcStarConstraintMap d r X₀ v α j₁ j₂ y) = 0 := by
    intro φ hφ y
    let K : Submodule F (Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F)) :=
      LinearMap.ker (LinearMap.applyₗ (arcStarConstraintMap d r X₀ v α j₁ j₂ y))
    have hle : (⨆ i ∈ s, W i) ≤ K := by
      refine iSup₂_le fun i hi => ?_
      intro ψ hψ
      exact hW i hi ψ hψ y
    exact hle hφ
  have hbound := arcStar_finrank_ge_of_dual_syzygy hj₁ hj₂ hne hproj (⨆ i ∈ s, W i) hsup_ann
  rw [finrank_biSup_eq_sum_of_indep s W hindep] at hbound
  exact hbound

/-- **Universal Arbitrary `m`-Tier Johnson–Schur Exact-Sequence Lower Bound (C4)**:
For ANY finite set of tiers `T : Finset ℕ`, if the tier syzygy subspaces `range (g k)` are
mutually independent and each sits in an exact Johnson–Schur sequence `0 → Q_{k-1} → Q_k → Syz`,
then summing across all `k ∈ T` yields the exact multi-tier lower bound:
`C(N, r) + ∑_{k ∈ T} C(r + d - k, d) C(N, k) ≤ finrank S_d + (d + 1) C(N, r - 1) + ∑_{k ∈ T} C(r + d + 1 - k, d) C(N, k - 1)`. -/
theorem arcStar_finrank_ge_of_multi_tier_johnson_exact_seq
    {d r : ℕ} {X₀ : Finset X}
    {v : X → (Fin (r + 1) → F)}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {j₁ j₂ : Rm1SubsetOn X₀ r → X}
    (hj₁ : ∀ A, j₁ A ∈ X₀ \ A.val) (hj₂ : ∀ A, j₂ A ∈ X₀ \ A.val)
    (hne : ∀ A, j₁ A ≠ j₂ A)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ p₁ ∈ X₀ \ A, ∀ p₂ ∈ X₀ \ A, p₁ ≠ p₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ u ∈ X₀ \ A,
        α (insert u A) w = c₁ * α (insert u A) (v p₁) + c₂ * α (insert u A) (v p₂))
    (T : Finset ℕ)
    (Q : ℕ → Type*) [∀ k, AddCommGroup (Q k)] [∀ k, Module F (Q k)] [∀ k, Module.Finite F (Q k)]
    (Q_prev : ℕ → Type*) [∀ k, AddCommGroup (Q_prev k)] [∀ k, Module F (Q_prev k)]
    [∀ k, Module.Finite F (Q_prev k)]
    (hQ : ∀ k ∈ T, Module.finrank F (Q k) =
      Nat.choose (r + d - k) d * Nat.choose X₀.card k)
    (hQ_prev : ∀ k ∈ T, Module.finrank F (Q_prev k) =
      if k = 0 then 0 else Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1))
    (f : ∀ k, Q_prev k →ₗ[F] Q k)
    (g : ∀ k, Q k →ₗ[F] Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F))
    (hf_inj : ∀ k ∈ T, Function.Injective (f k))
    (hker_eq : ∀ k ∈ T, LinearMap.ker (g k) = LinearMap.range (f k))
    (hindep : ∀ k ∈ T,
      Disjoint (LinearMap.range (g k)) (⨆ k' ∈ T.erase k, LinearMap.range (g k')))
    (hsyz : ∀ k ∈ T, ∀ q : Q k, ∀ y : RSubsetOn X₀ r → F,
      g k q (arcStarConstraintMap d r X₀ v α j₁ j₂ y) = 0) :
    Nat.choose X₀.card r +
        ∑ k ∈ T, Nat.choose (r + d - k) d * Nat.choose X₀.card k ≤
      Module.finrank F (ArcStarSubspace d r X₀ α) +
        (d + 1) * Nat.choose X₀.card (r - 1) +
        ∑ k ∈ T, (if k = 0 then 0 else
          Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1)) := by
  have htier_eq : ∀ k ∈ T,
      Module.finrank F (LinearMap.range (g k)) +
        (if k = 0 then 0 else Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1)) =
      Nat.choose (r + d - k) d * Nat.choose X₀.card k := by
    intro k hk
    have hrk := LinearMap.finrank_range_add_finrank_ker (g k)
    rw [hker_eq k hk, LinearMap.finrank_range_of_inj (hf_inj k hk), hQ_prev k hk, hQ k hk] at hrk
    exact hrk
  have hsum_eq :
      (∑ k ∈ T, Module.finrank F (LinearMap.range (g k))) +
        ∑ k ∈ T, (if k = 0 then 0 else
          Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1)) =
      ∑ k ∈ T, Nat.choose (r + d - k) d * Nat.choose X₀.card k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => htier_eq k hk
  have hbound := arcStar_finrank_ge_of_indep_syzygies hj₁ hj₂ hne hproj T
    (fun k => LinearMap.range (g k)) hindep
    (fun k hk φ hφ y => by rcases hφ with ⟨q, rfl⟩; exact hsyz k hk q y)
  omega

end ArbitraryMTierJohnsonSuperposition

end FiniteFieldFermat.Stage10
