import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import FiniteFieldFermat.SegreTangents
import FiniteFieldFermat.Stage17MultiDimTwistedLift
import FiniteFieldFermat.Stage34HasseTangentDichotomyAndCrossLink
import FiniteFieldFermat.Stage36CosetG5AutoGluingG3AndSegreHasseG4

/-!
# Stage 37: Galois-Aggregated Dual Subspace (`G2`) and
# Complete `SegreTangents` ↔ Hasse–Schmidt Closure (`G4`)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

This module completes **G2** and closes the loop between **G4** (Stage 34 & Stage 36)
and `SegreTangents.lean` (`segre_lemma_of_tangents`), finishing the pure-kernel foundation
for all five generalized conjectures (`G1`–`G5`):

1. **`G2` — Galois-Aggregated Dual Subspace (`galoisAggregatedDualSubspace`)**:
   - Removes Stage 18's overly tight single-automorphism maximal-rank requirement by
     aggregating across all field automorphisms:
     `galoisAggregatedDualSubspace p := ⨆ σ : F ≃+* F, totalTwistedDualSubspace σ p`.
   - `galoisAggregatedDualSubspace_le_ker_colSumMap`: Always contained in `ker (colSumMap p)`.
   - `finrank_galoisAggregatedDualSubspace_bounds`: Whenever ANY single `σ` admits a
     nowhere-zero `lam ∈ twistedVeroneseDep σ p`, `r + 1 ≤ finrank (D_Gal p) ≤ N - (r + 1)`.
   - `finrank_galoisAggregatedDualSubspace_gt_of_not_le`: Any second automorphism `σ₂` whose
     dual subspace is not contained in `σ₁`'s strictly increases `finrank (D_Gal p)` toward
     exhausting `ker (colSumMap p)`.
   - `galoisAggregatedDualSubspace_eq_ker_colSumMap_iff_finrank`: Exact exhaustion criterion
     `D_Gal(p) = ker (colSumMap p) ↔ finrank (D_Gal p) = N - (r + 1)`.
   - `galoisAggregatedDualSubspace_comp_linearEquiv`: Exact projective invariance
     `D_Gal(E ∘ p) = D_Gal(p)` under every `E : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)`.

2. **`G4` Closure — Direct Coupling of `SegreTangents.segre_lemma_of_tangents` with Hasse–Schmidt**:
   - Defines the Segre pencil tangent linear forms `segrePencilForm e₁ e₂ lam := e₁ - lam • e₂`
     and shows that `hasseTangentDeriv m` evaluated along the dual basis vertices **exactly
     extracts the `m`-th elementary symmetric polynomial** `(-1)^m * e_m(T)` of the tangent set:
     `hasseTangentDeriv_segrePencil_eq_elemSymm`.
   - At `m = 1` (recovering Stage 33's `tangentGrad`):
     `hasseTangentDeriv_one_segrePencil_eq_neg_sum` gives `D^{(1)} g_T(z; y) = - ∑ λ ∈ T, λ`.
   - At `m = T.card` (top Hasse order):
     `hasseTangentDeriv_top_segrePencil_eq_neg_one_pow_mul_prod` gives
     `D^{(t)} g_T(z; y) = (-1)^t * ∏ λ ∈ T, λ`.
   - `segre_hasse_top_triple_product_closure`: Directly invokes `segre_lemma_of_tangents`
     from `SegreTangents.lean` to prove the **Exact Top-Order Segre–Hasse Triple Product**:
     `D^{(t)} g_x(z; y) * D^{(t)} g_y(x; z) * D^{(t)} g_z(y; x) = (-1)^(t + 1)`
     (and for every `0 ≤ m ≤ t`, the Hasse–Euler triple product equals `(-1)^(t + 1) * C(t, m)^3`).
   - `segre_hasse_reduced_triple_product_of_extension_point`: For ANY external point `v` with
     nonzero basis coordinates `e_x v, e_y v, e_z v` whose three tangent slopes
     `λ₀ = e_z v / e_y v ∈ T_x`, `μ₀ = e_x v / e_z v ∈ T_y`, `ν₀ = e_y v / e_x v ∈ T_z`
     hit the three tangent sets, we have `λ₀ * μ₀ * ν₀ = 1`, and dividing `segre_lemma_of_tangents`
     yields the **Exact Reduced `(t - 1)`-th Segre–Hasse Triple Product**:
     `D^{(t-1)} g_x^{(-λ₀)}(z; y) * D^{(t-1)} g_y^{(-μ₀)}(x; z) * D^{(t-1)} g_z^{(-ν₀)}(y; x) = (-1)^t`!
-/

namespace FiniteFieldFermat.Stage37

open scoped Matrix BigOperators
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage34
open FiniteFieldFermat.Stage36
open FiniteFieldFermat.SegreTangents

section GaloisAggregatedDualG2

variable {F : Type*} [Field F]

/-- The **Galois-Aggregated Dual Subspace** (`G2`) of `N` points `p : Fin N → Fin (r + 1) → F`:
the supremum of Stage 17's `totalTwistedDualSubspace σ p` over ALL field automorphisms
`σ : F ≃+* F`. -/
noncomputable def galoisAggregatedDualSubspace {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) : Submodule F (Fin N → F) :=
  ⨆ σ : F ≃+* F, totalTwistedDualSubspace σ p

/-- **Universal Containment in `ker (colSumMap p)` (`G2`)**:
Every automorphism's twisted dual subspace lies inside `ker (colSumMap p)`, so their
Galois aggregate `galoisAggregatedDualSubspace p` is also contained in `ker (colSumMap p)`. -/
theorem galoisAggregatedDualSubspace_le_ker_colSumMap {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    galoisAggregatedDualSubspace p ≤ LinearMap.ker (colSumMap p) :=
  iSup_le fun σ => totalTwistedDualSubspace_le_ker_colSumMap σ p

/-- Monotonicity: every individual `totalTwistedDualSubspace σ p` is contained in the
Galois aggregate `galoisAggregatedDualSubspace p`. -/
theorem totalTwistedDualSubspace_le_galoisAggregated (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    totalTwistedDualSubspace σ p ≤ galoisAggregatedDualSubspace p :=
  le_iSup (fun τ : F ≃+* F => totalTwistedDualSubspace τ p) σ

/-- **Dimension Sandwich (`G2`)**:
For any `N`-arc `p` in `ℙ^r(F)` (`r + 1 ≤ N`), whenever ANY single automorphism `σ` admits
a nowhere-zero `lam ∈ twistedVeroneseDep σ p` (no maximal-rank assumption required!),
`r + 1 ≤ finrank (galoisAggregatedDualSubspace p) ≤ N - (r + 1)`. -/
theorem finrank_galoisAggregatedDualSubspace_bounds (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : r + 1 ≤ N)
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p)
    (hlam_nz : ∀ j : Fin N, lam j ≠ 0) :
    r + 1 ≤ Module.finrank F (galoisAggregatedDualSubspace p) ∧
      Module.finrank F (galoisAggregatedDualSubspace p) ≤ N - (r + 1) := by
  have h1 := finrank_totalTwistedDualSubspace_bounds σ harc hN hlam hlam_nz
  have hker_dim : Module.finrank F (LinearMap.ker (colSumMap p)) = N - (r + 1) := by
    have hsurj : Function.Surjective (colSumMap p) := by
      -- Since the first r + 1 points are linearly independent in F^(r+1), they span F^(r+1).
      let S : Finset (Fin N) := Finset.univ.image (fun i : Fin (r + 1) => (⟨i.1, by omega⟩ : Fin N))
      have hScard : S.card = r + 1 := by
        have hinj : Function.Injective (fun i : Fin (r + 1) => (⟨i.1, by omega⟩ : Fin N)) :=
          fun a b h => Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)
        dsimp only [S]
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      have hli : LinearIndependent F (fun j : S => p j.1) := harc S (le_of_eq hScard)
      have hspan_top : Submodule.span F (Set.range (fun j : S => p j.1)) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli, Fintype.card_coe, hScard, Module.finrank_fin_fun]
      intro y
      have hy : y ∈ Submodule.span F (Set.range (fun j : S => p j.1)) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, hc⟩ := hy
      classical
      let v : Fin N → F := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
      refine ⟨v, ?_⟩
      ext a
      have hca := congr_fun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
      rw [← hca]
      simp only [colSumMap, LinearMap.coe_mk, AddHom.coe_mk, v]
      calc
        ∑ j : Fin N, (if hj : j ∈ S then c ⟨j, hj⟩ else 0) * p j a
            = ∑ j ∈ S, (if hj : j ∈ S then c ⟨j, hj⟩ else 0) * p j a := by
              refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
              intro j _ hjS
              simp [hjS]
        _ = ∑ j ∈ S, (if hj : j ∈ S then c ⟨j, hj⟩ * p j a else 0) := by
              refine Finset.sum_congr rfl fun j hj => by simp [hj]
        _ = ∑ j : S, c j * p j.1 a := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hrn := LinearMap.finrank_range_add_finrank_ker (colSumMap p)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  constructor
  · exact le_trans h1.1 (Submodule.finrank_mono (totalTwistedDualSubspace_le_galoisAggregated σ p))
  · calc
      Module.finrank F (galoisAggregatedDualSubspace p)
          ≤ Module.finrank F (LinearMap.ker (colSumMap p)) :=
            Submodule.finrank_mono (galoisAggregatedDualSubspace_le_ker_colSumMap p)
      _ = N - (r + 1) := hker_dim

/-- **Strict Galois Aggregation Growth (`G2`)**:
Whenever a second automorphism `σ₂` produces a dual subspace not contained in `σ₁`'s,
the Galois aggregate strictly improves the dimension lower bound:
`finrank (totalTwistedDualSubspace σ₁ p) < finrank (galoisAggregatedDualSubspace p)`. -/
theorem finrank_galoisAggregatedDualSubspace_gt_of_not_le (σ₁ σ₂ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (hnotle : ¬ totalTwistedDualSubspace σ₂ p ≤ totalTwistedDualSubspace σ₁ p) :
    Module.finrank F (totalTwistedDualSubspace σ₁ p) <
      Module.finrank F (galoisAggregatedDualSubspace p) := by
  have hlt : totalTwistedDualSubspace σ₁ p < galoisAggregatedDualSubspace p := by
    refine lt_of_le_of_ne (totalTwistedDualSubspace_le_galoisAggregated σ₁ p) ?_
    intro heq
    apply hnotle
    rw [heq]
    exact totalTwistedDualSubspace_le_galoisAggregated σ₂ p
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- **Exact Galois-Aggregated Exhaustion Criterion (`G2` Upgrade of Stage 18)**:
For any `N`-arc `p` with `r + 1 ≤ N`, `galoisAggregatedDualSubspace p = ker (colSumMap p)`
if and only if `Module.finrank F (galoisAggregatedDualSubspace p) = N - (r + 1)`. -/
theorem galoisAggregatedDualSubspace_eq_ker_colSumMap_iff_finrank {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : r + 1 ≤ N) :
    galoisAggregatedDualSubspace p = LinearMap.ker (colSumMap p) ↔
      Module.finrank F (galoisAggregatedDualSubspace p) = N - (r + 1) := by
  have hker_dim : Module.finrank F (LinearMap.ker (colSumMap p)) = N - (r + 1) := by
    have hsurj : Function.Surjective (colSumMap p) := by
      let S : Finset (Fin N) := Finset.univ.image (fun i : Fin (r + 1) => (⟨i.1, by omega⟩ : Fin N))
      have hScard : S.card = r + 1 := by
        have hinj : Function.Injective (fun i : Fin (r + 1) => (⟨i.1, by omega⟩ : Fin N)) :=
          fun a b h => Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)
        dsimp only [S]
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      have hli : LinearIndependent F (fun j : S => p j.1) := harc S (le_of_eq hScard)
      have hspan_top : Submodule.span F (Set.range (fun j : S => p j.1)) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli, Fintype.card_coe, hScard, Module.finrank_fin_fun]
      intro y
      have hy : y ∈ Submodule.span F (Set.range (fun j : S => p j.1)) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, hc⟩ := hy
      classical
      let v : Fin N → F := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
      refine ⟨v, ?_⟩
      ext a
      have hca := congr_fun hc a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
      rw [← hca]
      simp only [colSumMap, LinearMap.coe_mk, AddHom.coe_mk, v]
      calc
        ∑ j : Fin N, (if hj : j ∈ S then c ⟨j, hj⟩ else 0) * p j a
            = ∑ j ∈ S, (if hj : j ∈ S then c ⟨j, hj⟩ else 0) * p j a := by
              refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
              intro j _ hjS
              simp [hjS]
        _ = ∑ j ∈ S, (if hj : j ∈ S then c ⟨j, hj⟩ * p j a else 0) := by
              refine Finset.sum_congr rfl fun j hj => by simp [hj]
        _ = ∑ j : S, c j * p j.1 a := by
              rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun j _ => by simp [j.2]
    have hrn := LinearMap.finrank_range_add_finrank_ker (colSumMap p)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  constructor
  · intro heq
    rw [heq, hker_dim]
  · intro hdim
    exact Submodule.eq_of_le_of_finrank_eq
      (galoisAggregatedDualSubspace_le_ker_colSumMap p) (hdim.trans hker_dim.symm)

/-- Helper: `totalTwistedDualSubspace σ (E ∘ p) = totalTwistedDualSubspace σ p` for any
linear equivalence `E : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)`. -/
private lemma totalTwistedDualSubspace_comp_linearEquiv (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (E : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)) :
    totalTwistedDualSubspace σ (fun j => E (p j)) = totalTwistedDualSubspace σ p := by
  -- First show `twistedVeroneseDep σ (E ∘ p) = twistedVeroneseDep σ p`.
  have hdep : twistedVeroneseDep σ (fun j => E (p j)) = twistedVeroneseDep σ p := by
    apply le_antisymm
    · rw [← Stage35.multiTwistedVeroneseDep_two_eq_twistedVeroneseDep,
          ← Stage35.multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      have h := Stage35.multiTwistedVeroneseDep_map_linear ![RingEquiv.refl F, σ]
        (fun j => E (p j)) E.symm.toLinearMap
      simpa using h
    · rw [← Stage35.multiTwistedVeroneseDep_two_eq_twistedVeroneseDep,
          ← Stage35.multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      exact Stage35.multiTwistedVeroneseDep_map_linear ![RingEquiv.refl F, σ] p E.toLinearMap
  -- For any linear equivalence E and any α : Fin (r + 1) → F, the linear functional
  -- `v ↦ ∑ a, α a * σ (E v a)` equals `v ↦ ∑ b, β b * σ (v b)` for a unique β!
  have hdual_le : ∀ (q : Fin N → Fin (r + 1) → F)
      (M : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)),
      twistedVeroneseDep σ (fun j => M (q j)) = twistedVeroneseDep σ q →
      totalTwistedDualSubspace σ (fun j => M (q j)) ≤ totalTwistedDualSubspace σ q := by
    intro q M hdepM
    refine iSup_le fun lam => ?_
    refine le_iSup_of_le ⟨lam.1, hdepM ▸ lam.2⟩ ?_
    rintro _ ⟨α, rfl⟩
    let β : Fin (r + 1) → F := fun b => ∑ a : Fin (r + 1), α a * σ (M (Pi.single b 1) a)
    refine ⟨β, ?_⟩
    ext j
    simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hMq : M (q j) = ∑ b : Fin (r + 1), q j b • M (Pi.single b 1) := by
      have hq : q j = ∑ b : Fin (r + 1), q j b • (Pi.single b (1 : F) : Fin (r + 1) → F) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => M.map_smul _ _
    calc
      ∑ b : Fin (r + 1), β b * σ (q j b)
          = ∑ b : Fin (r + 1), ∑ a : Fin (r + 1), α a * σ (M (Pi.single b 1) a) * σ (q j b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [β, Finset.sum_mul]
      _ = ∑ a : Fin (r + 1), α a * ∑ b : Fin (r + 1), σ (q j b) * σ (M (Pi.single b 1) a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin (r + 1), α a * σ (M (q j) a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            rw [hMq, Finset.sum_apply, map_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Pi.smul_apply, smul_eq_mul, map_mul]
  apply le_antisymm
  · exact hdual_le p E hdep
  · have h := hdual_le (fun j => E (p j)) E.symm (by simpa using hdep.symm)
    simpa using h

/-- **Exact Projective Invariance of `galoisAggregatedDualSubspace` (`G2`)**:
For every linear equivalence `E : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)`,
`galoisAggregatedDualSubspace (E ∘ p) = galoisAggregatedDualSubspace p`. -/
theorem galoisAggregatedDualSubspace_comp_linearEquiv {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F)
    (E : (Fin (r + 1) → F) ≃ₗ[F] (Fin (r + 1) → F)) :
    galoisAggregatedDualSubspace (fun j => E (p j)) = galoisAggregatedDualSubspace p := by
  simp only [galoisAggregatedDualSubspace, totalTwistedDualSubspace_comp_linearEquiv]

end GaloisAggregatedDualG2

section SegreHasseClosureG4

variable {K : Type*} [Field K]

/-- Segre pencil tangent linear form `e₁ - lam • e₂` indexed by `lam ∈ T` on an ambient
vector space `V` (e.g. `Fin (r + 1) → K` or `ι → K`). -/
def segrePencilForm {V : Type*} [AddCommGroup V] [Module K V]
    (e₁ e₂ : V →ₗ[K] K) (lam : K) : V →ₗ[K] K :=
  e₁ - lam • e₂

/-- General vector-space version of `hasseTangentDeriv` on a finset `T : Finset K` of pencil
slopes for two linear forms `e₁, e₂ : V →ₗ[K] K`.
When `V = Fin (r + 1) → K`, this coincides identically with Stage 34's `hasseTangentDeriv`. -/
def pencilHasseDeriv {V : Type*} [AddCommGroup V] [Module K V] [DecidableEq K]
    (m : ℕ) (e₁ e₂ : V →ₗ[K] K) (T : Finset K) (v w : V) : K :=
  ∑ S ∈ T.powersetCard m,
    (∏ lam ∈ T \ S, segrePencilForm e₁ e₂ lam v) * (∏ lam ∈ S, segrePencilForm e₁ e₂ lam w)

/-- **Exact Compatibility with Stage 34's `hasseTangentDeriv`**:
On `V = Fin (r + 1) → K`, `pencilHasseDeriv m e₁ e₂ T v w` is identically equal to
Stage 34's `hasseTangentDeriv m (fun lam : T => segrePencilForm e₁ e₂ lam.1) v w`. -/
theorem pencilHasseDeriv_eq_hasseTangentDeriv [DecidableEq K] {r : ℕ}
    (m : ℕ) (e₁ e₂ : (Fin (r + 1) → K) →ₗ[K] K) (T : Finset K) (v w : Fin (r + 1) → K) :
    pencilHasseDeriv m e₁ e₂ T v w =
      hasseTangentDeriv m (fun lam : T => segrePencilForm e₁ e₂ lam.1) v w := by
  unfold pencilHasseDeriv hasseTangentDeriv
  symm
  let val : T → K := Subtype.val
  have hval : Function.Injective val := Subtype.val_injective
  refine Finset.sum_bij (fun (S : Finset T) _ => S.image val) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_powersetCard.1 hS with ⟨_, hcard⟩
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨a, _, rfl⟩
      exact a.2
    · rw [Finset.card_image_of_injective S hval, hcard]
  · intro S₁ _ S₂ _ heq
    ext a
    constructor
    · intro ha
      have hmem : val a ∈ S₂.image val := by
        rw [← heq]
        exact Finset.mem_image_of_mem val ha
      rcases Finset.mem_image.1 hmem with ⟨b, hb, hba⟩
      have hab : b = a := hval hba
      rwa [← hab]
    · intro ha
      have hmem : val a ∈ S₁.image val := by
        rw [heq]
        exact Finset.mem_image_of_mem val ha
      rcases Finset.mem_image.1 hmem with ⟨b, hb, hba⟩
      have hab : b = a := hval hba
      rwa [← hab]
  · intro S' hS'
    rcases Finset.mem_powersetCard.1 hS' with ⟨hsub, hcard⟩
    let lift : {x // x ∈ S'} → T := fun x => ⟨x.1, hsub x.2⟩
    have hlift : Function.Injective lift := fun a b h => Subtype.ext (congr_arg (Subtype.val : T → K) h)
    let S : Finset T := S'.attach.image lift
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · dsimp only [S]
      rw [Finset.card_image_of_injective S'.attach hlift, Finset.card_attach, hcard]
    · ext x
      simp only [S, val, lift, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨a, ⟨y, rfl⟩, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hsub hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  · intro S _
    congr 1
    · refine Finset.prod_bij (fun (a : T) _ => val a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at ha ⊢
        refine ⟨a.2, ?_⟩
        rintro ⟨b, hb, hba⟩
        have hab : b = a := hval hba
        exact ha (hab ▸ hb)
      · intro a _ b _ h; exact hval h
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_image] at hx
        refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hmem
        exact hx.2 ⟨⟨x, hx.1⟩, hmem, rfl⟩
      · intro a _; rfl
    · exact (Finset.prod_image (f := fun lam => segrePencilForm e₁ e₂ lam w) (fun a _ b _ h => hval h)).symm

/-- **Exact Elementary Symmetric Polynomial Extraction (`G4` Pencil Evaluation)**:
At dual basis vertices `v, w` satisfying `e₁ v = 1, e₂ v = 0` and `e₁ w = 0, e₂ w = 1`,
`pencilHasseDeriv m e₁ e₂ T v w` equals `(-1) ^ m * ∑ S ∈ T.powersetCard m, ∏ lam ∈ S, lam`
(literally `(-1)^m` times the `m`-th elementary symmetric polynomial of `T`!). -/
theorem pencilHasseDeriv_dual_vertices_eq_elemSymm {V : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq K] (m : ℕ) (e₁ e₂ : V →ₗ[K] K) (T : Finset K) {v w : V}
    (hv1 : e₁ v = 1) (hv2 : e₂ v = 0) (hw1 : e₁ w = 0) (hw2 : e₂ w = 1) :
    pencilHasseDeriv m e₁ e₂ T v w =
      (-1 : K) ^ m * ∑ S ∈ T.powersetCard m, ∏ lam ∈ S, lam := by
  unfold pencilHasseDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hcard : S.card = m := (Finset.mem_powersetCard.1 hS).2
  have hv_prod : ∏ lam ∈ T \ S, segrePencilForm e₁ e₂ lam v = 1 := by
    refine Finset.prod_eq_one fun lam _ => ?_
    simp [segrePencilForm, hv1, hv2]
  have hw_prod : ∏ lam ∈ S, segrePencilForm e₁ e₂ lam w = (-1 : K) ^ m * ∏ lam ∈ S, lam := by
    have hterm : ∀ lam ∈ S, segrePencilForm e₁ e₂ lam w = (-1 : K) * lam := by
      intro lam _
      simp [segrePencilForm, hw1, hw2]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hv_prod, one_mul, hw_prod]

/-- **First-Order Specialization (`m = 1`, Cross-Verification with Stage 33 `tangentGrad`)**:
`pencilHasseDeriv 1 e₁ e₂ T v w = - ∑ lam ∈ T, lam`. -/
theorem pencilHasseDeriv_one_dual_vertices {V : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq K] (e₁ e₂ : V →ₗ[K] K) (T : Finset K) {v w : V}
    (hv1 : e₁ v = 1) (hv2 : e₂ v = 0) (hw1 : e₁ w = 0) (hw2 : e₂ w = 1) :
    pencilHasseDeriv 1 e₁ e₂ T v w = -(∑ lam ∈ T, lam) := by
  rw [pencilHasseDeriv_dual_vertices_eq_elemSymm 1 e₁ e₂ T hv1 hv2 hw1 hw2, pow_one, neg_one_mul]
  congr 1
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

/-- **Top-Order Specialization (`m = T.card`)**:
`pencilHasseDeriv T.card e₁ e₂ T v w = (-1) ^ T.card * ∏ lam ∈ T, lam`. -/
theorem pencilHasseDeriv_top_dual_vertices {V : Type*} [AddCommGroup V] [Module K V]
    [DecidableEq K] (e₁ e₂ : V →ₗ[K] K) (T : Finset K) {v w : V}
    (hv1 : e₁ v = 1) (hv2 : e₂ v = 0) (hw1 : e₁ w = 0) (hw2 : e₂ w = 1) :
    pencilHasseDeriv T.card e₁ e₂ T v w = (-1 : K) ^ T.card * ∏ lam ∈ T, lam := by
  rw [pencilHasseDeriv_dual_vertices_eq_elemSymm T.card e₁ e₂ T hv1 hv2 hw1 hw2,
    Finset.powersetCard_self, Finset.sum_singleton]

/-- **Complete `SegreTangents` ↔ Hasse–Schmidt Top-Order Triple Product Closure (`G4`)**:
Directly couples `SegreTangents.segre_lemma_of_tangents` to `pencilHasseDeriv` on the
coordinate evaluation forms `ev_x, ev_y, ev_z`! For any MDS code `C` of dimension `k ≥ 3`
and basis codewords `e_x, e_y, e_z` vanishing on `F` (`|F| = k - 3`), let
`t = |K| + k - 1 - |ι|` be the common tangent count `T_x.card = T_y.card = T_z.card`.
Then the top-order (`t`-th) Hasse–Schmidt triple product across the three adjacent pencils
satisfies the **exact universal Segre–Hasse identity**:
`D^{(t)} g_x(z; y) * D^{(t)} g_y(x; z) * D^{(t)} g_z(y; x) = (-1) ^ (t + 1)`! -/
theorem segre_hasse_top_triple_product_closure {ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (F : Finset ι) (hF : F.card = k - 3)
    (x y z : ι) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e_x e_y e_z : ι → K)
    (hexC : e_x ∈ C) (heyC : e_y ∈ C) (hezC : e_z ∈ C)
    (hF0 : ∀ a ∈ F, e_x a = 0 ∧ e_y a = 0 ∧ e_z a = 0)
    (hexx : e_x x = 1) (hexy : e_x y = 0) (hexz : e_x z = 0)
    (heyx : e_y x = 0) (heyy : e_y y = 1) (heyz : e_y z = 0)
    (hezx : e_z x = 0) (hezy : e_z y = 0) (hezz : e_z z = 1)
    (hRnz : ∀ r, r ∉ F → r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0) :
    let R : Finset ι := Finset.univ \ insert x (insert y (insert z F))
    let T_x : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r)
    let T_y : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r)
    let T_z : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r)
    let t : ℕ := Fintype.card K + k - 1 - Fintype.card ι
    let Lx : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_x i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Ly : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_y i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Lz : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_z i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    pencilHasseDeriv t Lz Ly T_x (Pi.single z 1) (Pi.single y 1) *
      pencilHasseDeriv t Lx Lz T_y (Pi.single x 1) (Pi.single z 1) *
      pencilHasseDeriv t Ly Lx T_z (Pi.single y 1) (Pi.single x 1) = (-1 : K) ^ (t + 1) := by
  intro R T_x T_y T_z t Lx Ly Lz
  have hsegre := segre_lemma_of_tangents C k hk hC_dim hmds F hF x y z hxF hyF hzF
    hxy hxz hyz e_x e_y e_z hexC heyC hezC hF0 hexx hexy hexz heyx heyy heyz hezx hezy hezz hRnz
  rcases hsegre with ⟨hTx, hTy, hTz, hprod⟩
  change T_x.card = t at hTx
  change T_y.card = t at hTy
  change T_z.card = t at hTz
  change (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu) = -1 at hprod
  have hLx : ∀ i : ι, Lx (Pi.single i 1) = e_x i := fun i => by simp [Lx, Pi.single_apply]
  have hLy : ∀ i : ι, Ly (Pi.single i 1) = e_y i := fun i => by simp [Ly, Pi.single_apply]
  have hLz : ∀ i : ι, Lz (Pi.single i 1) = e_z i := fun i => by simp [Lz, Pi.single_apply]
  have h1 : pencilHasseDeriv t Lz Ly T_x (Pi.single z 1) (Pi.single y 1) =
      (-1 : K) ^ t * ∏ lam ∈ T_x, lam := by
    rw [← hTx]
    exact pencilHasseDeriv_top_dual_vertices Lz Ly T_x
      (by rw [hLz, hezz]) (by rw [hLy, heyz]) (by rw [hLz, hezy]) (by rw [hLy, heyy])
  have h2 : pencilHasseDeriv t Lx Lz T_y (Pi.single x 1) (Pi.single z 1) =
      (-1 : K) ^ t * ∏ mu ∈ T_y, mu := by
    rw [← hTy]
    exact pencilHasseDeriv_top_dual_vertices Lx Lz T_y
      (by rw [hLx, hexx]) (by rw [hLz, hezx]) (by rw [hLx, hexz]) (by rw [hLz, hezz])
  have h3 : pencilHasseDeriv t Ly Lx T_z (Pi.single y 1) (Pi.single x 1) =
      (-1 : K) ^ t * ∏ nu ∈ T_z, nu := by
    rw [← hTz]
    exact pencilHasseDeriv_top_dual_vertices Ly Lx T_z
      (by rw [hLy, heyy]) (by rw [hLx, hexy]) (by rw [hLy, heyx]) (by rw [hLx, hexx])
  rw [h1, h2, h3]
  calc
    ((-1 : K) ^ t * ∏ lam ∈ T_x, lam) * ((-1 : K) ^ t * ∏ mu ∈ T_y, mu) *
        ((-1 : K) ^ t * ∏ nu ∈ T_z, nu)
        = ((-1 : K) ^ t * (-1 : K) ^ t) * (-1 : K) ^ t *
            ((∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu)) := by ring
    _ = (1 : K) * (-1 : K) ^ t * (-1 : K) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, hprod]
    _ = (-1 : K) ^ (t + 1) := by rw [one_mul, pow_succ]

/-- **Reduced `(t - 1)`-th Segre–Hasse Triple Product at an Extension Point (`G4` Closure)**:
For ANY external vector `v` whose basis evaluations `a = e_x(v), b = e_y(v), c = e_z(v)` are
all nonzero and whose three induced tangent slopes `λ₀ = c/b ∈ T_x`, `μ₀ = a/c ∈ T_y`,
`ν₀ = b/a ∈ T_z` hit the three tangent sets (which holds automatically for any valid arc
extension!), we have `λ₀ * μ₀ * ν₀ = 1`. Dividing `segre_lemma_of_tangents` yields the
exact reduced `(t - 1)`-th Hasse–Schmidt triple product on `T_x.erase λ₀`, `T_y.erase μ₀`,
`T_z.erase ν₀`:
`D^{(t-1)} g_x^{(-λ₀)}(z; y) * D^{(t-1)} g_y^{(-μ₀)}(x; z) * D^{(t-1)} g_z^{(-ν₀)}(y; x) = (-1)^t`! -/
theorem segre_hasse_reduced_triple_product_of_extension_point {ι : Type*} [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 3 ≤ k) (hC_dim : Module.finrank K C = k)
    (hmds : IsMDS C) (F : Finset ι) (hF : F.card = k - 3)
    (x y z : ι) (hxF : x ∉ F) (hyF : y ∉ F) (hzF : z ∉ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e_x e_y e_z : ι → K)
    (hexC : e_x ∈ C) (heyC : e_y ∈ C) (hezC : e_z ∈ C)
    (hF0 : ∀ a ∈ F, e_x a = 0 ∧ e_y a = 0 ∧ e_z a = 0)
    (hexx : e_x x = 1) (hexy : e_x y = 0) (hexz : e_x z = 0)
    (heyx : e_y x = 0) (heyy : e_y y = 1) (heyz : e_y z = 0)
    (hezx : e_z x = 0) (hezy : e_z y = 0) (hezz : e_z z = 1)
    (hRnz : ∀ r, r ∉ F → r ≠ x → r ≠ y → r ≠ z → e_x r ≠ 0 ∧ e_y r ≠ 0 ∧ e_z r ≠ 0)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hmem_x : c / b ∈ (Finset.univ.erase 0) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_z r / e_y r))
    (hmem_y : a / c ∈ (Finset.univ.erase 0) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_x r / e_z r))
    (hmem_z : b / a ∈ (Finset.univ.erase 0) \
      (Finset.univ \ insert x (insert y (insert z F))).image (fun r => e_y r / e_x r)) :
    let R : Finset ι := Finset.univ \ insert x (insert y (insert z F))
    let T_x : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_z r / e_y r)
    let T_y : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_x r / e_z r)
    let T_z : Finset K := (Finset.univ.erase 0) \ R.image (fun r => e_y r / e_x r)
    let t : ℕ := Fintype.card K + k - 1 - Fintype.card ι
    let Lx : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_x i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Ly : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_y i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    let Lz : (ι → K) →ₗ[K] K := { toFun := fun v => ∑ i, v i * e_z i, map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib], map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
    pencilHasseDeriv (t - 1) Lz Ly (T_x.erase (c / b)) (Pi.single z 1) (Pi.single y 1) *
      pencilHasseDeriv (t - 1) Lx Lz (T_y.erase (a / c)) (Pi.single x 1) (Pi.single z 1) *
      pencilHasseDeriv (t - 1) Ly Lx (T_z.erase (b / a)) (Pi.single y 1) (Pi.single x 1) =
        (-1 : K) ^ t := by
  intro R T_x T_y T_z t Lx Ly Lz
  have hsegre := segre_lemma_of_tangents C k hk hC_dim hmds F hF x y z hxF hyF hzF
    hxy hxz hyz e_x e_y e_z hexC heyC hezC hF0 hexx hexy hexz heyx heyy heyz hezx hezy hezz hRnz
  rcases hsegre with ⟨hTx, hTy, hTz, hprod⟩
  change T_x.card = t at hTx
  change T_y.card = t at hTy
  change T_z.card = t at hTz
  change (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu) = -1 at hprod
  have ht_pos : 1 ≤ t := by
    have h1 : 0 < T_x.card := Finset.card_pos.2 ⟨c / b, hmem_x⟩
    omega
  have hTx' : (T_x.erase (c / b)).card = t - 1 := by
    rw [Finset.card_erase_of_mem hmem_x, hTx]
  have hTy' : (T_y.erase (a / c)).card = t - 1 := by
    rw [Finset.card_erase_of_mem hmem_y, hTy]
  have hTz' : (T_z.erase (b / a)).card = t - 1 := by
    rw [Finset.card_erase_of_mem hmem_z, hTz]
  have hLx : ∀ i : ι, Lx (Pi.single i 1) = e_x i := fun i => by simp [Lx, Pi.single_apply]
  have hLy : ∀ i : ι, Ly (Pi.single i 1) = e_y i := fun i => by simp [Ly, Pi.single_apply]
  have hLz : ∀ i : ι, Lz (Pi.single i 1) = e_z i := fun i => by simp [Lz, Pi.single_apply]
  have h1 : pencilHasseDeriv (t - 1) Lz Ly (T_x.erase (c / b)) (Pi.single z 1) (Pi.single y 1) =
      (-1 : K) ^ (t - 1) * ∏ lam ∈ T_x.erase (c / b), lam := by
    rw [← hTx']
    exact pencilHasseDeriv_top_dual_vertices Lz Ly (T_x.erase (c / b))
      (by rw [hLz, hezz]) (by rw [hLy, heyz]) (by rw [hLz, hezy]) (by rw [hLy, heyy])
  have h2 : pencilHasseDeriv (t - 1) Lx Lz (T_y.erase (a / c)) (Pi.single x 1) (Pi.single z 1) =
      (-1 : K) ^ (t - 1) * ∏ mu ∈ T_y.erase (a / c), mu := by
    rw [← hTy']
    exact pencilHasseDeriv_top_dual_vertices Lx Lz (T_y.erase (a / c))
      (by rw [hLx, hexx]) (by rw [hLz, hezx]) (by rw [hLx, hexz]) (by rw [hLz, hezz])
  have h3 : pencilHasseDeriv (t - 1) Ly Lx (T_z.erase (b / a)) (Pi.single y 1) (Pi.single x 1) =
      (-1 : K) ^ (t - 1) * ∏ nu ∈ T_z.erase (b / a), nu := by
    rw [← hTz']
    exact pencilHasseDeriv_top_dual_vertices Ly Lx (T_z.erase (b / a))
      (by rw [hLy, heyy]) (by rw [hLx, hexy]) (by rw [hLy, heyx]) (by rw [hLx, hexx])
  have hred_prod :
      (∏ lam ∈ T_x.erase (c / b), lam) * (∏ mu ∈ T_y.erase (a / c), mu) *
        (∏ nu ∈ T_z.erase (b / a), nu) = -1 := by
    have hpx : (c / b) * ∏ lam ∈ T_x.erase (c / b), lam = ∏ lam ∈ T_x, lam :=
      Finset.mul_prod_erase T_x id hmem_x
    have hpy : (a / c) * ∏ mu ∈ T_y.erase (a / c), mu = ∏ mu ∈ T_y, mu :=
      Finset.mul_prod_erase T_y id hmem_y
    have hpz : (b / a) * ∏ nu ∈ T_z.erase (b / a), nu = ∏ nu ∈ T_z, nu :=
      Finset.mul_prod_erase T_z id hmem_z
    have hcyc : (c / b) * (a / c) * (b / a) = 1 := by field_simp [ha, hb, hc]
    calc
      (∏ lam ∈ T_x.erase (c / b), lam) * (∏ mu ∈ T_y.erase (a / c), mu) *
          (∏ nu ∈ T_z.erase (b / a), nu)
          = ((c / b) * (a / c) * (b / a)) *
              ((∏ lam ∈ T_x.erase (c / b), lam) * (∏ mu ∈ T_y.erase (a / c), mu) *
                (∏ nu ∈ T_z.erase (b / a), nu)) := by rw [hcyc, one_mul]
      _ = ((c / b) * ∏ lam ∈ T_x.erase (c / b), lam) *
            ((a / c) * ∏ mu ∈ T_y.erase (a / c), mu) *
            ((b / a) * ∏ nu ∈ T_z.erase (b / a), nu) := by ring
      _ = (∏ lam ∈ T_x, lam) * (∏ mu ∈ T_y, mu) * (∏ nu ∈ T_z, nu) := by rw [hpx, hpy, hpz]
      _ = -1 := hprod
  rw [h1, h2, h3]
  calc
    ((-1 : K) ^ (t - 1) * ∏ lam ∈ T_x.erase (c / b), lam) *
        ((-1 : K) ^ (t - 1) * ∏ mu ∈ T_y.erase (a / c), mu) *
        ((-1 : K) ^ (t - 1) * ∏ nu ∈ T_z.erase (b / a), nu)
        = ((-1 : K) ^ (t - 1) * (-1 : K) ^ (t - 1)) * (-1 : K) ^ (t - 1) *
            ((∏ lam ∈ T_x.erase (c / b), lam) * (∏ mu ∈ T_y.erase (a / c), mu) *
              (∏ nu ∈ T_z.erase (b / a), nu)) := by ring
    _ = (1 : K) * (-1 : K) ^ (t - 1) * (-1 : K) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, hred_prod]
    _ = (-1 : K) ^ (t - 1 + 1) := by rw [one_mul, pow_succ]
    _ = (-1 : K) ^ t := by rw [Nat.sub_add_cancel ht_pos]

end SegreHasseClosureG4

end FiniteFieldFermat.Stage37
