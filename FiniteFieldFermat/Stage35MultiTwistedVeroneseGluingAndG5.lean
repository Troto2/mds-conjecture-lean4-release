import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import FiniteFieldFermat.Stage15TwistedFrobeniusGale
import FiniteFieldFermat.Stage17MultiDimTwistedLift

/-!
# Stage 35: Multi-Frobenius Arbitrary-Degree `d` Twisted Veronese (`G1`),
# `(d + 1)`-Projection Gluing (`G3`), and Universal Perturbed-RNC Degeneration (`G5`)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

This module removes three core over-restrictions from earlier stages and establishes
a unified mutual cross-verification linking **G1**, **G3**, and **G5**:

1. **G1 — Multi-Frobenius Degree-`d` Twisted Veronese Dependencies (`multiTwistedVeroneseDep`)**:
   - Generalizes Stage 15–32's bilinear `(1, σ)` Veronese dependency `twistedVeroneseDep σ p`
     to an arbitrary degree `d ≥ 1` and an arbitrary `d`-tuple of field automorphisms
     `σs : Fin d → (F ≃+* F)`:
     `∑ j, lam j * ∏ ℓ : Fin d, σs ℓ (p j (α ℓ)) = 0`.
   - `multiTwistedVeroneseDep_two_eq_twistedVeroneseDep`: At `d = 2` with `(id, σ)`,
     recovers Stage 15's `twistedVeroneseDep σ p` identically.
   - `multiTwistedVeroneseDep_multilinear_vanish`: Equivalence with vanishing on all
     `d`-tuples of linear forms `L : Fin d → (Fin (r + 1) → F) →ₗ[F] F`.
   - `multiTwistedVeroneseDep_contraction`: Contracting the last factor with any linear form
     reduces degree `d + 1 → d`, bridging arbitrary degree `d` directly down to Stage 16.
   - `multiTwistedVeroneseDep_support_card_ge`: Sharp support lower bound
     `d * r + 2 ≤ support(lam).card` for every `N`-arc in `ℙ^r(F)`.
   - `multiTwistedVeroneseDep_eq_bot_of_lt`, `multiTwistedVeroneseDep_nowhere_zero_of_card_eq`,
     `finrank_multiTwistedVeroneseDep_le_sub`: Generalizes Stage 17's `N - (2r + 1)` bound
     and Stage 30's `2r + 2` boundary to `N - (d * r + 1)` and `d * r + 2` for ALL `d ≥ 1`.
   - `multiTwistedVeroneseDep_map_linear` & `multiTwistedVeroneseDep_project_point`:
     Linear-map covariance and point-projection preservation for ALL `d ≥ 1`.

2. **G3 — Universal `(d + 1)`-Projection Gluing & Coordinate-Free 3-Projection Gluing**:
   - `multiTwistedVeroneseDep_iff_dropCoord_projections`: Whenever `d ≤ r` and `d + 1` arc
     points are standard basis vectors `e_0, ..., e_d`, a weight vector `lam` lies in
     `multiTwistedVeroneseDep σs p` **if and only if** its restrictions to the `d + 1`
     coordinate-drop projections each lie in `multiTwistedVeroneseDep σs` (via Pigeonhole).
   - `twistedVeroneseDep_three_projection_gluing`: Coordinate-free `d = 2` specialization
     for Stage 15's `twistedVeroneseDep σ p` — in ANY `ℙ^r(F)` (`r ≥ 2`), ANY 3 distinct arc
     points' projections to `ℙ^{r-1}(F)` glue back to `twistedVeroneseDep σ p` if and only if
     the weight restricts to `twistedVeroneseDep σ` on all 3 projections.

3. **G5 — Universal Homogeneous Degeneration for Single-Coordinate Perturbed RNC Curves**:
   - For `p_{m,k,c}(t) = (1, t, ..., t^m + c * t^k, ..., t^r)` over ANY field `F`:
   - `perturbedRNC_det_scaling`: Exact Vandermonde-ratio homogeneity identity
     `det(p_{m,k,c}(α • t)) = α ^ (∑ j, j) * (Δ(t) + c * α^(k - m) * Δ_{m → k}(t))`.
   - `perturbedRNC_not_isArc_of_power_surjective`: Whenever `x ↦ x ^ (k - m)` is surjective
     on `Fˣ` and even a SINGLE `(r + 1)`-tuple has `Δ_{m → k}(t) ≠ 0`, NO `c ≠ 0` can make
     `p_{m,k,c}` an arc in `ℙ^r(F)`.
   - `perturbedRNC_not_isArc_of_coprime_finField`: Over ANY finite field `F` with
     `Nat.Coprime (k - m) (Fintype.card F - 1)`, surjectivity is automatic — explaining both
     the universal degeneration over `𝔽_25` / `𝔽_27` and why Glynn's `k = 6, m = 2` over `𝔽_9`
     escapes only because `gcd(6 - 2, 9 - 1) = 4 > 1`.
-/

namespace FiniteFieldFermat.Stage35

open scoped Matrix BigOperators
open FiniteFieldFermat.Stage15

section MultiTwistedVeronese

variable {F : Type*} [Field F]

/-- The degree-`d` multi-Frobenius twisted Veronese matrix of `N` points
`p : Fin N → Fin (r + 1) → F` with automorphism tuple `σs : Fin d → (F ≃+* F)`.
Row `α : Fin d → Fin (r + 1)` and column `j : Fin N` has entry
`∏ ℓ : Fin d, σs ℓ (p j (α ℓ))`. -/
def multiTwistedVeroneseMat {d r N : ℕ} (σs : Fin d → (F ≃+* F))
    (p : Fin N → Fin (r + 1) → F) :
    Matrix (Fin d → Fin (r + 1)) (Fin N) F :=
  Matrix.of fun α j => ∏ ℓ : Fin d, σs ℓ (p j (α ℓ))

/-- The degree-`d` multi-Frobenius twisted Veronese dependency subspace:
weights `lam : Fin N → F` satisfying
`∑ j : Fin N, lam j * ∏ ℓ : Fin d, σs ℓ (p j (α ℓ)) = 0`
for every `α : Fin d → Fin (r + 1)`. -/
noncomputable def multiTwistedVeroneseDep {d r N : ℕ} (σs : Fin d → (F ≃+* F))
    (p : Fin N → Fin (r + 1) → F) : Submodule F (Fin N → F) :=
  LinearMap.ker (Matrix.mulVecLin (multiTwistedVeroneseMat σs p))

lemma mem_multiTwistedVeroneseDep_iff {d r N : ℕ} (σs : Fin d → (F ≃+* F))
    (p : Fin N → Fin (r + 1) → F) (lam : Fin N → F) :
    lam ∈ multiTwistedVeroneseDep σs p ↔
      ∀ α : Fin d → Fin (r + 1),
        ∑ j : Fin N, lam j * ∏ ℓ : Fin d, σs ℓ (p j (α ℓ)) = 0 := by
  simp only [multiTwistedVeroneseDep, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, multiTwistedVeroneseMat, Matrix.of_apply, funext_iff,
    Pi.zero_apply]
  constructor
  · intro h α
    simpa [mul_comm] using h α
  · intro h α
    simpa [mul_comm] using h α

/-- **Backward Cross-Verification with Stage 15**:
At degree `d = 2` with automorphism pair `![RingEquiv.refl F, σ]`,
`multiTwistedVeroneseDep` is identically equal to Stage 15's `twistedVeroneseDep σ p`. -/
theorem multiTwistedVeroneseDep_two_eq_twistedVeroneseDep (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    multiTwistedVeroneseDep ![RingEquiv.refl F, σ] p = twistedVeroneseDep σ p := by
  ext lam
  rw [mem_multiTwistedVeroneseDep_iff]
  simp only [twistedVeroneseDep, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, twistedVeroneseMat, Matrix.of_apply, funext_iff,
    Pi.zero_apply, Prod.forall]
  constructor
  · intro h a b
    have h1 := h ![a, b]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RingEquiv.refl_apply] at h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  · intro h α
    have h1 := h (α 0) (α 1)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RingEquiv.refl_apply]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1

/-- **Multilinear Vanishing Characterization (`G1`)**:
`lam ∈ multiTwistedVeroneseDep σs p` if and only if for every `d`-tuple of linear forms
`L : Fin d → (Fin (r + 1) → F) →ₗ[F] F`,
`∑ j : Fin N, lam j * ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a)) = 0`. -/
theorem multiTwistedVeroneseDep_multilinear_vanish {d r N : ℕ}
    (σs : Fin d → (F ≃+* F)) (p : Fin N → Fin (r + 1) → F) (lam : Fin N → F) :
    lam ∈ multiTwistedVeroneseDep σs p ↔
      ∀ L : Fin d → (Fin (r + 1) → F) →ₗ[F] F,
        ∑ j : Fin N, lam j * ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a)) = 0 := by
  rw [mem_multiTwistedVeroneseDep_iff]
  constructor
  · intro h L
    have hexp : ∀ j : Fin N,
        ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a)) =
          ∑ α : Fin d → Fin (r + 1),
            (∏ ℓ : Fin d, L ℓ (Pi.single (α ℓ) 1)) * (∏ ℓ : Fin d, σs ℓ (p j (α ℓ))) := by
      intro j
      have hL : ∀ ℓ : Fin d,
          L ℓ (fun a => σs ℓ (p j a)) =
            ∑ a : Fin (r + 1), L ℓ (Pi.single a 1) * σs ℓ (p j a) := by
        intro ℓ
        have hv : (fun a : Fin (r + 1) => σs ℓ (p j a)) =
            ∑ a : Fin (r + 1), σs ℓ (p j a) • (Pi.single a (1 : F) : Fin (r + 1) → F) := by
          ext b
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [LinearMap.map_smul, smul_eq_mul, mul_comm]
      calc
        ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a))
            = ∏ ℓ : Fin d, ∑ a : Fin (r + 1), L ℓ (Pi.single a 1) * σs ℓ (p j a) := by
              refine Finset.prod_congr rfl fun ℓ _ => hL ℓ
        _ = ∑ α : Fin d → Fin (r + 1),
              ∏ ℓ : Fin d, (L ℓ (Pi.single (α ℓ) 1) * σs ℓ (p j (α ℓ))) := by
              rw [Fintype.prod_sum]
        _ = ∑ α : Fin d → Fin (r + 1),
              (∏ ℓ : Fin d, L ℓ (Pi.single (α ℓ) 1)) * (∏ ℓ : Fin d, σs ℓ (p j (α ℓ))) := by
              refine Finset.sum_congr rfl fun α _ => Finset.prod_mul_distrib
    calc
      ∑ j : Fin N, lam j * ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a))
          = ∑ j : Fin N, ∑ α : Fin d → Fin (r + 1),
              (∏ ℓ : Fin d, L ℓ (Pi.single (α ℓ) 1)) *
                (lam j * ∏ ℓ : Fin d, σs ℓ (p j (α ℓ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hexp j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin d → Fin (r + 1),
            (∏ ℓ : Fin d, L ℓ (Pi.single (α ℓ) 1)) *
              (∑ j : Fin N, lam j * ∏ ℓ : Fin d, σs ℓ (p j (α ℓ))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun α _ => ?_
            rw [h α, mul_zero]
  · intro h α
    let L : Fin d → (Fin (r + 1) → F) →ₗ[F] F :=
      fun ℓ => LinearMap.proj (α ℓ)
    simpa [L] using h L

/-- **Degree-Contraction Theorem (`G1` Degree Reduction `d + 1 → d`)**:
Evaluating the last factor of a degree-`(d + 1)` twisted Veronese dependency at any linear
form `L` produces a degree-`d` twisted Veronese dependency with rescaled weights
`j ↦ lam j * L (σs (Fin.last d) (p j))`. -/
theorem multiTwistedVeroneseDep_contraction {d r N : ℕ}
    (σs : Fin (d + 1) → (F ≃+* F)) (p : Fin N → Fin (r + 1) → F)
    {lam : Fin N → F} (hlam : lam ∈ multiTwistedVeroneseDep σs p)
    (L : (Fin (r + 1) → F) →ₗ[F] F) :
    (fun j : Fin N => lam j * L (fun a => σs (Fin.last d) (p j a))) ∈
      multiTwistedVeroneseDep (fun ℓ : Fin d => σs ℓ.castSucc) p := by
  rw [multiTwistedVeroneseDep_multilinear_vanish] at hlam ⊢
  intro L'
  let Lfull : Fin (d + 1) → (Fin (r + 1) → F) →ₗ[F] F :=
    Fin.snoc L' L
  have h0 := hlam Lfull
  convert h0 using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Lfull, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Helper: applying a field automorphism coordinatewise preserves `LinearIndependent`. -/
private lemma linearIndependent_map_ringEquiv {ι : Type*} {r : ℕ}
    (σ : F ≃+* F) {v : ι → Fin (r + 1) → F}
    (hv : LinearIndependent F v) :
    LinearIndependent F (fun i a => σ (v i a)) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s g hg i hi
  have hpre : ∑ j ∈ s, (σ.symm (g j)) • v j = 0 := by
    ext a
    have ha := congr_fun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
    apply σ.injective
    rw [map_sum, map_zero]
    convert ha using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, σ.apply_symm_apply]
  have h0 := hv s (fun j => σ.symm (g j)) hpre i hi
  have h1 := congr_arg σ h0
  simpa using h1

/-- Helper: given a finset `S` of vectors and an extra vector `v₀ ∉ S` such that
`insert v₀ S` is linearly independent, there is a linear form vanishing on `S`
and nonzero on `v₀`. -/
private lemma exists_linearForm_vanish_on_ne_zero [DecidableEq F] {r : ℕ}
    {S : Finset (Fin (r + 1) → F)} {v₀ : Fin (r + 1) → F} (hv₀ : v₀ ∉ S)
    (hli : LinearIndependent F (fun x : (insert v₀ S : Finset (Fin (r + 1) → F)) => x.1)) :
    ∃ L : (Fin (r + 1) → F) →ₗ[F] F, (∀ u ∈ S, L u = 0) ∧ L v₀ ≠ 0 := by
  let W : Submodule F (Fin (r + 1) → F) := Submodule.span F (S : Set (Fin (r + 1) → F))
  have hnotmem : v₀ ∉ W := by
    intro hmem
    rw [Submodule.mem_span_finset] at hmem
    rcases hmem with ⟨c, _, hcsum⟩
    have hli' := (linearIndependent_iff').1 hli
    let T : Finset (Fin (r + 1) → F) := insert v₀ S
    let t : Finset T := Finset.univ
    let g : T → F := fun x => if x.1 = v₀ then -1 else c x.1
    have hsum : ∑ x ∈ t, g x • x.1 = 0 := by
      have h1 : ∑ x ∈ t, g x • x.1 =
          ∑ u ∈ T, (if u = v₀ then (-1 : F) else c u) • u := by
        simpa [t, g] using
          (Finset.sum_attach T (fun u => (if u = v₀ then (-1 : F) else c u) • u))
      rw [h1, Finset.sum_insert hv₀]
      simp only [↓reduceIte]
      have hrest : ∑ u ∈ S, (if u = v₀ then (-1 : F) else c u) • u = ∑ u ∈ S, c u • u := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : u ≠ v₀ := fun h => hv₀ (h ▸ hu)
        simp [hne]
      rw [hrest, hcsum]
      simp
    have hzero := hli' t g hsum ⟨v₀, Finset.mem_insert_self v₀ S⟩ (Finset.mem_univ _)
    simp [g] at hzero
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW' : (Fin (r + 1) → F) →ₗ[F] W' := W'.projectionOnto W hcompl.symm
  have hker_eq : LinearMap.ker projW' = W := Submodule.ker_projectionOnto hcompl.symm
  have hpv₀ : (projW' v₀ : Fin (r + 1) → F) ≠ 0 := by
    intro h0
    have h0' : projW' v₀ = 0 := Subtype.ext h0
    have hvW : v₀ ∈ W := hker_eq ▸ h0'
    exact hnotmem hvW
  have ⟨a, ha⟩ : ∃ a : Fin (r + 1), (projW' v₀ : Fin (r + 1) → F) a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpv₀ (funext hall)
  refine ⟨(LinearMap.proj a).comp (W'.subtype.comp projW'), ?_, ?_⟩
  · intro u hu
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
    have huW : u ∈ W := Submodule.subset_span hu
    have hpu : projW' u = 0 := LinearMap.mem_ker.1 (hker_eq.symm ▸ huW)
    simp [hpu]
  · simpa [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply] using ha

/-- **Sharp `G1` Support Lower Bound (`d * r + 2 ≤ |supp(lam)|`)**:
For any `N`-arc `p` in `ℙ^r(F)`, any degree `d ≥ 1`, and any `d`-tuple of field
automorphisms `σs`, every nonzero `lam ∈ multiTwistedVeroneseDep σs p` has support of
cardinality at least `d * r + 2`. -/
theorem multiTwistedVeroneseDep_support_card_ge [DecidableEq F] {d r N : ℕ}
    (σs : Fin d → (F ≃+* F)) {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin N → F} (hlam : lam ∈ multiTwistedVeroneseDep σs p) (hne : lam ≠ 0) :
    d * r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card := by
  let supp : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => lam j ≠ 0)
  by_contra hlt
  push Not at hlt
  have hsupp_ne : supp.Nonempty := by
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, lam j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    exact ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩⟩
  obtain ⟨j₀, hj₀_mem⟩ := hsupp_ne
  have hj₀ : lam j₀ ≠ 0 := (Finset.mem_filter.1 hj₀_mem).2
  let rest : Finset (Fin N) := supp.erase j₀
  have hrest_card : rest.card ≤ d * r := by
    have hcard : rest.card + 1 = supp.card := Finset.card_erase_add_one hj₀_mem
    change supp.card < d * r + 2 at hlt
    omega
  let e : Fin rest.card ≃ rest := (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
  let B : Fin d → Finset (Fin N) := fun ℓ =>
    (Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1)).image (fun k => (e k).1)
  have hB_cover : ∀ j ∈ rest, ∃ ℓ : Fin d, j ∈ B ℓ := by
    intro j hj
    by_cases hr0 : r = 0
    · exfalso
      rw [hr0, mul_zero] at hrest_card
      have hpos : 0 < rest.card := Finset.card_pos.2 ⟨j, hj⟩
      omega
    · let k : Fin rest.card := e.symm ⟨j, hj⟩
      have hk_div : k.1 / r < d := by
        have hklt : k.1 < d * r := lt_of_lt_of_le k.2 hrest_card
        exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hklt)
      refine ⟨⟨k.1 / r, hk_div⟩, Finset.mem_image.2 ⟨k, ?_, by simp [k]⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hB_sub : ∀ ℓ : Fin d, B ℓ ⊆ rest := by
    intro ℓ j hj
    rcases Finset.mem_image.1 hj with ⟨k, _, rfl⟩
    exact (e k).2
  have hB_card : ∀ ℓ : Fin d, (B ℓ).card ≤ r := by
    intro ℓ
    calc
      (B ℓ).card ≤ (Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1)).card :=
        Finset.card_image_le
      _ ≤ r := by
        by_cases hr0 : r = 0
        · have h0 : rest.card = 0 := by rw [hr0, mul_zero] at hrest_card; omega
          have hcard0 : (Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1)).card = 0 := by
            refine Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun k _ => ?_)
            exact Nat.not_lt_zero k.1 (h0 ▸ k.2)
          omega
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hinj : Set.InjOn (fun k : Fin rest.card => (⟨k.1 % r, Nat.mod_lt _ hrpos⟩ : Fin r))
              (Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1) : Set (Fin rest.card)) := by
            intro k1 hk1 k2 hk2 heq
            have h1 : k1.1 / r = ℓ.1 := (Finset.mem_filter.1 hk1).2
            have h2 : k2.1 / r = ℓ.1 := (Finset.mem_filter.1 hk2).2
            have hm : k1.1 % r = k2.1 % r := congr_arg Fin.val heq
            ext
            have hd1 := (Nat.div_add_mod k1.1 r).symm
            have hd2 := (Nat.div_add_mod k2.1 r).symm
            rw [h1, hm] at hd1
            rw [h2] at hd2
            omega
          calc
            (Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1)).card
                = ((Finset.univ.filter (fun k : Fin rest.card => k.1 / r = ℓ.1)).image
                    (fun k : Fin rest.card => (⟨k.1 % r, Nat.mod_lt _ hrpos⟩ : Fin r))).card :=
                  (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = r := Fintype.card_fin r
  have hexL : ∀ ℓ : Fin d, ∃ L : (Fin (r + 1) → F) →ₗ[F] F,
      (∀ j ∈ B ℓ, L (fun a => σs ℓ (p j a)) = 0) ∧ L (fun a => σs ℓ (p j₀ a)) ≠ 0 := by
    intro ℓ
    let S_idx : Finset (Fin N) := insert j₀ (B ℓ)
    have hj₀_not_B : j₀ ∉ B ℓ := fun h => (Finset.mem_erase.1 (hB_sub ℓ h)).1 rfl
    have hScard : S_idx.card ≤ r + 1 := by
      rw [Finset.card_insert_of_notMem hj₀_not_B]
      exact Nat.add_le_add_right (hB_card ℓ) 1
    have hli_p : LinearIndependent F (fun j : S_idx => p j.1) := harc S_idx hScard
    have hli_σ : LinearIndependent F (fun j : S_idx => fun a => σs ℓ (p j.1 a)) :=
      linearIndependent_map_ringEquiv (σs ℓ) hli_p
    let f : Fin N → (Fin (r + 1) → F) := fun j a => σs ℓ (p j a)
    have hf_inj : Set.InjOn f S_idx := by
      intro j1 hj1 j2 hj2 heq
      have := hli_σ.injective (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j2, hj2⟩) heq
      exact congr_arg Subtype.val this
    have hv₀_not : f j₀ ∉ (B ℓ).image f := by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨j, hjB, hfj⟩
      have heq : j = j₀ := hf_inj (Finset.mem_insert_of_mem hjB) (Finset.mem_insert_self _ _) hfj
      exact hj₀_not_B (heq ▸ hjB)
    have himg : insert (f j₀) ((B ℓ).image f) = S_idx.image f := by
      simp [S_idx, Finset.image_insert]
    have hli_img : LinearIndependent F
        (fun x : (insert (f j₀) ((B ℓ).image f) : Finset (Fin (r + 1) → F)) => x.1) := by
      let eqv : S_idx ≃ (insert (f j₀) ((B ℓ).image f) : Finset (Fin (r + 1) → F)) :=
        (Equiv.ofBijective
          (fun j : S_idx => (⟨f j.1, himg ▸ Finset.mem_image_of_mem f j.2⟩ :
            (insert (f j₀) ((B ℓ).image f) : Finset (Fin (r + 1) → F))))
          ⟨fun j1 j2 h => Subtype.ext (hf_inj j1.2 j2.2 (congr_arg Subtype.val h)),
           fun y => by
             have hy : y.1 ∈ S_idx.image f := himg ▸ y.2
             rcases Finset.mem_image.1 hy with ⟨j, hj, hfj⟩
             exact ⟨⟨j, hj⟩, Subtype.ext hfj⟩⟩)
      have hcomp : (fun x : (insert (f j₀) ((B ℓ).image f) : Finset (Fin (r + 1) → F)) => x.1) =
          (fun j : S_idx => f j.1) ∘ eqv.symm := by
        ext x a
        have hx := congr_arg Subtype.val (eqv.apply_symm_apply x)
        exact (congr_fun hx a).symm
      rw [hcomp]
      exact hli_σ.comp eqv.symm eqv.symm.injective
    obtain ⟨L, hL0, hLv⟩ := exists_linearForm_vanish_on_ne_zero hv₀_not hli_img
    exact ⟨L, fun j hj => hL0 (f j) (Finset.mem_image_of_mem f hj), hLv⟩
  choose L hL0 hLv using hexL
  have hvan := (multiTwistedVeroneseDep_multilinear_vanish σs p lam).1 hlam L
  have hsingle : ∑ j : Fin N, lam j * ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j a)) =
      lam j₀ * ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j₀ a)) := by
    refine Finset.sum_eq_single j₀ ?_ (fun h => (h (Finset.mem_univ _)).elim)
    intro j _ hne_j
    by_cases hj : lam j = 0
    · simp [hj]
    · have hj_rest : j ∈ rest :=
        Finset.mem_erase.2 ⟨hne_j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
      obtain ⟨ℓ, hℓ⟩ := hB_cover j hj_rest
      have hprod0 : ∏ ℓ' : Fin d, L ℓ' (fun a => σs ℓ' (p j a)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ) (hL0 ℓ j hℓ)
      simp [hprod0]
  rw [hsingle] at hvan
  have hprod_ne : ∏ ℓ : Fin d, L ℓ (fun a => σs ℓ (p j₀ a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun ℓ _ => hLv ℓ
  exact mul_ne_zero hj₀ hprod_ne hvan

/-- **General `d * r + 2` Boundary (`G1` Upgrade of Stage 30)**:
If `N ≤ d * r + 1`, then `multiTwistedVeroneseDep σs p = ⊥` for every `N`-arc `p`
and every `d`-tuple of automorphisms `σs`. -/
theorem multiTwistedVeroneseDep_eq_bot_of_lt {d r N : ℕ} (σs : Fin d → (F ≃+* F))
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : N ≤ d * r + 1) :
    multiTwistedVeroneseDep σs p = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro lam hlam
  by_contra hne
  have hge := multiTwistedVeroneseDep_support_card_ge σs harc hlam hne
  have hle : (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card ≤ N := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0))
  omega

/-- **Automatic Nowhere-Zero at `N = d * r + 2` (`G1` Upgrade of Stage 16)**:
At the sharp threshold `N = d * r + 2`, every nonzero `lam ∈ multiTwistedVeroneseDep σs p`
is nowhere-zero. -/
theorem multiTwistedVeroneseDep_nowhere_zero_of_card_eq {d r : ℕ} (σs : Fin d → (F ≃+* F))
    {p : Fin (d * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (d * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (d * r + 2) → F}
    (hlam : lam ∈ multiTwistedVeroneseDep σs p) (hne : lam ≠ 0) :
    ∀ j : Fin (d * r + 2), lam j ≠ 0 := by
  classical
  have hge := multiTwistedVeroneseDep_support_card_ge σs harc hlam hne
  have heq : Finset.univ.filter (fun j : Fin (d * r + 2) => lam j ≠ 0) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle : (Finset.univ.filter (fun j : Fin (d * r + 2) => lam j ≠ 0)).card ≤ d * r + 2 := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin (d * r + 2) => lam j ≠ 0))
    simpa using le_antisymm hle hge
  intro j
  have hj : j ∈ Finset.univ.filter (fun j : Fin (d * r + 2) => lam j ≠ 0) := by
    rw [heq]; exact Finset.mem_univ j
  exact (Finset.mem_filter.1 hj).2

/-- **Universal `N - (d * r + 1)` Dimension Upper Bound (`G1` Upgrade of Stage 17)**:
For any `N`-arc `p` in `ℙ^r(F)` with `d * r + 1 ≤ N`, the dimension of
`multiTwistedVeroneseDep σs p` is at most `N - (d * r + 1)`. -/
theorem finrank_multiTwistedVeroneseDep_le_sub {d r N : ℕ} (σs : Fin d → (F ≃+* F))
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : d * r + 1 ≤ N) :
    Module.finrank F (multiTwistedVeroneseDep σs p) ≤ N - (d * r + 1) := by
  classical
  let m : ℕ := N - (d * r + 1)
  let restr : multiTwistedVeroneseDep σs p →ₗ[F] (Fin m → F) :=
    { toFun := fun v i => v.1 ⟨d * r + 1 + i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restr := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    ext j
    by_contra hne
    have hv_ne : v.1 ≠ 0 := fun h0 => hne (congr_fun h0 j)
    have hge := multiTwistedVeroneseDep_support_card_ge σs harc v.2 hv_ne
    have hsub : Finset.univ.filter (fun k : Fin N => v.1 k ≠ 0) ⊆
        Finset.univ.filter (fun k : Fin N => k.1 < d * r + 1) := by
      intro k hk
      have hvk : v.1 k ≠ 0 := (Finset.mem_filter.1 hk).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_contra hge_k
      push Not at hge_k
      have hlt_m : k.1 - (d * r + 1) < m := by omega
      have hzero : restr v ⟨k.1 - (d * r + 1), hlt_m⟩ = 0 := congr_fun hv ⟨k.1 - (d * r + 1), hlt_m⟩
      dsimp only [restr, LinearMap.coe_mk, AddHom.coe_mk] at hzero
      have hk_eq : (⟨d * r + 1 + (k.1 - (d * r + 1)), by omega⟩ : Fin N) = k := by
        ext; dsimp only; omega
      rw [hk_eq] at hzero
      exact hvk hzero
    have hcard_le : (Finset.univ.filter (fun k : Fin N => k.1 < d * r + 1)).card ≤ d * r + 1 := by
      let f : Fin (d * r + 1) → Fin N := fun a => ⟨a.1, by omega⟩
      have hsub_img : Finset.univ.filter (fun k : Fin N => k.1 < d * r + 1) ⊆
          Finset.univ.image f := by
        intro k hk
        have hlt : k.1 < d * r + 1 := (Finset.mem_filter.1 hk).2
        exact Finset.mem_image.2 ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩
      calc
        (Finset.univ.filter (fun k : Fin N => k.1 < d * r + 1)).card
            ≤ (Finset.univ.image f).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Fin (d * r + 1))).card := Finset.card_image_le
        _ = d * r + 1 := Fintype.card_fin (d * r + 1)
    have hle := le_trans (Finset.card_le_card hsub) hcard_le
    omega
  calc
    Module.finrank F (multiTwistedVeroneseDep σs p)
        ≤ Module.finrank F (Fin m → F) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = m := Module.finrank_fin_fun F

/-- **Linear-Map Covariance (`G1` Upgrade of Stage 19 / Stage 32)**:
Any linear map `M : (Fin (r + 1) → F) →ₗ[F] (Fin (s + 1) → F)` preserves
`multiTwistedVeroneseDep σs`. -/
theorem multiTwistedVeroneseDep_map_linear {d r s N : ℕ} (σs : Fin d → (F ≃+* F))
    (p : Fin N → Fin (r + 1) → F)
    (M : (Fin (r + 1) → F) →ₗ[F] (Fin (s + 1) → F)) :
    multiTwistedVeroneseDep σs p ≤ multiTwistedVeroneseDep σs (fun j => M (p j)) := by
  intro lam hlam
  rw [multiTwistedVeroneseDep_multilinear_vanish] at hlam ⊢
  intro L
  let L' : Fin d → (Fin (r + 1) → F) →ₗ[F] F := fun ℓ =>
    { toFun := fun v => L ℓ (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * v a)
      map_add' := fun u v => by
        have h : (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * (u + v) a) =
            (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * u a) +
            (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * v a) := by
          ext b; simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [h, map_add]
      map_smul' := fun c u => by
        have h : (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * (c • u) a) =
            c • (fun b => ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * u a) := by
          ext b
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        simpa [Pi.smul_apply, smul_eq_mul] using (congr_arg (L ℓ) h).trans (LinearMap.map_smul (L ℓ) c _) }
  have hM : ∀ (ℓ : Fin d) (j : Fin N) (b : Fin (s + 1)),
      σs ℓ (M (p j) b) = ∑ a : Fin (r + 1), σs ℓ (M (Pi.single a 1) b) * σs ℓ (p j a) := by
    intro ℓ j b
    have hp : p j = ∑ a : Fin (r + 1), p j a • (Pi.single a (1 : F) : Fin (r + 1) → F) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hp]
    rw [map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
  have h0 := hlam L'
  convert h0 using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  exact congr_arg (L ℓ) (funext fun b => hM ℓ j b)

/-- **Point-Projection Preservation (`G1` Upgrade of Stage 19)**:
For any linear projection `π : (Fin (r + 1) → F) →ₗ[F] (Fin (s + 1) → F)` killing `p j₀`
(with `d ≥ 1`), restricting any `lam ∈ multiTwistedVeroneseDep σs p` to the remaining
points `j ≠ j₀` yields a dependency in `multiTwistedVeroneseDep σs` of the projected points. -/
theorem multiTwistedVeroneseDep_project_point {d r s N : ℕ} (hd : 1 ≤ d)
    (σs : Fin d → (F ≃+* F)) (p : Fin (N + 1) → Fin (r + 1) → F)
    (j₀ : Fin (N + 1)) (π : (Fin (r + 1) → F) →ₗ[F] (Fin (s + 1) → F))
    (hπ : π (p j₀) = 0)
    {lam : Fin (N + 1) → F} (hlam : lam ∈ multiTwistedVeroneseDep σs p) :
    (fun i : Fin N => lam (j₀.succAbove i)) ∈
      multiTwistedVeroneseDep σs (fun i : Fin N => π (p (j₀.succAbove i))) := by
  have hmap := multiTwistedVeroneseDep_map_linear σs p π hlam
  rw [mem_multiTwistedVeroneseDep_iff] at hmap ⊢
  intro α
  have h0 := hmap α
  rw [Fin.sum_univ_succAbove _ j₀] at h0
  have hterm0 : lam j₀ * ∏ ℓ : Fin d, σs ℓ (π (p j₀) (α ℓ)) = 0 := by
    have hℓ0 : Fin d := ⟨0, hd⟩
    have hprod0 : ∏ ℓ : Fin d, σs ℓ (π (p j₀) (α ℓ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ hℓ0) ?_
      rw [hπ, Pi.zero_apply, map_zero]
    rw [hprod0, mul_zero]
  rw [hterm0, zero_add] at h0
  exact h0

end MultiTwistedVeronese

section ProjectionGluing

variable {F : Type*} [Field F]

/-- Coordinate-drop linear projection `Fin (r + 2) → F` to `Fin (r + 1) → F` omitting
coordinate `k : Fin (r + 2)`. -/
def dropCoordLin {r : ℕ} (k : Fin (r + 2)) :
    (Fin (r + 2) → F) →ₗ[F] (Fin (r + 1) → F) where
  toFun v i := v (k.succAbove i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Universal `(d + 1)`-Projection Gluing Theorem (`G3 + G1` Unified)**:
In `ℙ^{r + 1}(F)` with `d ≤ r + 1`, suppose `d + 1` distinct points `p (idx k)` (`k : Fin (d + 1)`)
are the standard basis vectors `Pi.single (coord k) 1` for `d + 1` distinct coordinates
`coord : Fin (d + 1) ↪ Fin (r + 2)`.
Then for **any** `d`-tuple of automorphisms `σs` (`d ≥ 1`) and **any** weight vector `lam`:
`lam ∈ multiTwistedVeroneseDep σs p` **if and only if** for every `k : Fin (d + 1)`,
the restriction of `lam` to `j ≠ idx k` lies in `multiTwistedVeroneseDep σs` of the
coordinate-drop projection `dropCoordLin (coord k)`!

*Proof idea*: By the Pigeonhole Principle, any `d`-tuple of coordinates
`α : Fin d → Fin (r + 2)` misses at least one `coord k` (`k : Fin (d + 1)`), so the
`α`-equation of `multiTwistedVeroneseDep σs p` appears verbatim in the `k`-th projection. -/
theorem multiTwistedVeroneseDep_iff_dropCoord_projections {d r N : ℕ}
    (hd : 1 ≤ d) (σs : Fin d → (F ≃+* F))
    (p : Fin (N + 1) → Fin (r + 2) → F)
    (idx : Fin (d + 1) → Fin (N + 1))
    (coord : Fin (d + 1) ↪ Fin (r + 2))
    (hbasis : ∀ k : Fin (d + 1), p (idx k) = Pi.single (coord k) 1)
    (lam : Fin (N + 1) → F) :
    lam ∈ multiTwistedVeroneseDep σs p ↔
      ∀ k : Fin (d + 1),
        (fun i : Fin N => lam ((idx k).succAbove i)) ∈
          multiTwistedVeroneseDep σs
            (fun i : Fin N => dropCoordLin (coord k) (p ((idx k).succAbove i))) := by
  constructor
  · intro hlam k
    refine multiTwistedVeroneseDep_project_point hd σs p (idx k) (dropCoordLin (coord k)) ?_ hlam
    ext i
    simp [dropCoordLin, hbasis k, Fin.succAbove_ne (coord k) i]
  · intro hproj
    rw [mem_multiTwistedVeroneseDep_iff]
    intro α
    have hex_k : ∃ k : Fin (d + 1), ∀ ℓ : Fin d, α ℓ ≠ coord k := by
      by_contra hall
      push Not at hall
      let S : Finset (Fin (r + 2)) := Finset.univ.image α
      have hS_le : S.card ≤ d := by
        calc
          S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
          _ = d := Fintype.card_fin d
      have hC_sub : Finset.univ.image coord ⊆ S := by
        intro c hc
        rcases Finset.mem_image.1 hc with ⟨k, _, rfl⟩
        rcases hall k with ⟨ℓ, hℓ⟩
        exact Finset.mem_image.2 ⟨ℓ, Finset.mem_univ _, hℓ⟩
      have hC_card : (Finset.univ.image coord).card = d + 1 := by
        rw [Finset.card_image_of_injective _ coord.injective, Finset.card_fin]
      have := Finset.card_le_card hC_sub
      omega
    obtain ⟨k, hk⟩ := hex_k
    have hlift : ∀ ℓ : Fin d, ∃ β : Fin (r + 1), (coord k).succAbove β = α ℓ := fun ℓ =>
      Fin.exists_succAbove_eq (hk ℓ)
    choose β hβ using hlift
    have hk_eq := (mem_multiTwistedVeroneseDep_iff σs _ _).1 (hproj k) β
    rw [Fin.sum_univ_succAbove _ (idx k)]
    have hterm0 : lam (idx k) * ∏ ℓ : Fin d, σs ℓ (p (idx k) (α ℓ)) = 0 := by
      have hℓ0 : Fin d := ⟨0, hd⟩
      have hprod0 : ∏ ℓ : Fin d, σs ℓ (p (idx k) (α ℓ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ hℓ0) ?_
        simp [hbasis k, hk hℓ0]
      rw [hprod0, mul_zero]
    rw [hterm0, zero_add]
    convert hk_eq using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun ℓ _ => ?_
    simp only [dropCoordLin, LinearMap.coe_mk, AddHom.coe_mk, hβ ℓ]

/-- **Coordinate-Free Three-Projection Gluing Theorem (`G3` for Stage 15 `twistedVeroneseDep`)**:
In ANY projective space `ℙ^{r + 1}(F)` (`r ≥ 1`, i.e., ambient dimension `r + 2 ≥ 3`),
given ANY `N + 1` points `p` and ANY linear equivalence `E` sending 3 points
`p i₀, p i₁, p i₂` to distinct standard basis vectors `e_{c₀}, e_{c₁}, e_{c₂}` (which
always exists for any 3 distinct points of an arc!), a weight vector `lam` lies in
Stage 15's `twistedVeroneseDep σ p` **if and only if** its restrictions to the 3
induced projections `π_k = dropCoordLin c_k ∘ E` each lie in `twistedVeroneseDep σ`! -/
theorem twistedVeroneseDep_three_projection_gluing (σ : F ≃+* F) {r N : ℕ}
    (p : Fin (N + 1) → Fin (r + 2) → F)
    (E : (Fin (r + 2) → F) ≃ₗ[F] (Fin (r + 2) → F))
    (idx : Fin 3 → Fin (N + 1))
    (coord : Fin 3 ↪ Fin (r + 2))
    (hbasis : ∀ k : Fin 3, E (p (idx k)) = Pi.single (coord k) 1)
    (lam : Fin (N + 1) → F) :
    lam ∈ twistedVeroneseDep σ p ↔
      ∀ k : Fin 3,
        (fun i : Fin N => lam ((idx k).succAbove i)) ∈
          twistedVeroneseDep σ
            (fun i : Fin N => dropCoordLin (coord k) (E (p ((idx k).succAbove i)))) := by
  have heqE : twistedVeroneseDep σ p = twistedVeroneseDep σ (fun j => E (p j)) := by
    apply le_antisymm
    · rw [← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep,
          ← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      exact multiTwistedVeroneseDep_map_linear ![RingEquiv.refl F, σ] p E.toLinearMap
    · rw [← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep,
          ← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
      have h := multiTwistedVeroneseDep_map_linear ![RingEquiv.refl F, σ]
        (fun j => E (p j)) E.symm.toLinearMap
      simpa using h
  rw [heqE, ← multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]
  have hglue := multiTwistedVeroneseDep_iff_dropCoord_projections (d := 2) (by omega)
    ![RingEquiv.refl F, σ] (fun j => E (p j)) idx coord hbasis lam
  rw [hglue]
  refine forall_congr' fun k => ?_
  rw [multiTwistedVeroneseDep_two_eq_twistedVeroneseDep]

end ProjectionGluing

section PerturbedRNCDegeneration

variable {F : Type*} [Field F]

/-- Single-coordinate monomial perturbation of the affine Rational Normal Curve `RNC_r`:
`t ↦ (1, t, ..., t^m + c * t^k, ..., t^r)` where coordinate `m : Fin (r + 1)` is perturbed
by `c * t ^ k`. -/
def perturbedRNC {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (c : F) (t : F) : Fin (r + 1) → F :=
  fun j => if j = m then t ^ m.1 + c * t ^ k else t ^ j.1

/-- The pure-monomial matrix obtained by replacing column `m` of the Vandermonde matrix
`Matrix.vandermonde t` with the `k`-th power column `i ↦ (t i) ^ k`. -/
def perturbedColMat {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (t : Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun i j => if j = m then (t i) ^ k else (t i) ^ j.1

/-- The matrix whose rows are `perturbedRNC m k c (t i)`. -/
def perturbedRNCMat {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (c : F) (t : Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun i j => perturbedRNC m k c (t i) j

/-- Column-linearity splitting:
`det (perturbedRNCMat m k c t) = det (Matrix.vandermonde t) + c * det (perturbedColMat m k t)`. -/
private lemma det_perturbedRNCMat_eq {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (c : F)
    (t : Fin (r + 1) → F) :
    (perturbedRNCMat m k c t).det =
      (Matrix.vandermonde t).det + c * (perturbedColMat m k t).det := by
  have hcol : (perturbedRNCMat m k c t)ᵀ =
      (Matrix.vandermonde t)ᵀ.updateRow m
        ((fun i : Fin (r + 1) => (t i) ^ m.1) + c • (fun i : Fin (r + 1) => (t i) ^ k)) := by
    ext j i
    by_cases hjm : j = m
    · subst hjm
      simp [perturbedRNCMat, perturbedRNC, Matrix.updateRow_self]
    · simp [perturbedRNCMat, perturbedRNC, hjm, Matrix.vandermonde]
  rw [← Matrix.det_transpose, hcol, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have h1 : (Matrix.vandermonde t)ᵀ.updateRow m (fun i => (t i) ^ m.1) = (Matrix.vandermonde t)ᵀ := by
    ext j i
    by_cases hjm : j = m
    · subst hjm; simp [Matrix.updateRow_self, Matrix.vandermonde]
    · simp [hjm]
  have h2 : (Matrix.vandermonde t)ᵀ.updateRow m (fun i => (t i) ^ k) = (perturbedColMat m k t)ᵀ := by
    ext j i
    by_cases hjm : j = m
    · subst hjm; simp [Matrix.updateRow_self, perturbedColMat]
    · simp [perturbedColMat, hjm, Matrix.vandermonde]
  rw [h1, h2, Matrix.det_transpose, Matrix.det_transpose]

/-- Scaling homogeneity of `Matrix.vandermonde (fun i => α * t i)`. -/
private lemma det_vandermonde_smul {r : ℕ} (α : F) (t : Fin (r + 1) → F) :
    (Matrix.vandermonde (fun i => α * t i)).det =
      α ^ (∑ j : Fin (r + 1), j.1) * (Matrix.vandermonde t).det := by
  have h : Matrix.vandermonde (fun i => α * t i) =
      Matrix.vandermonde t * Matrix.diagonal (fun j : Fin (r + 1) => α ^ j.1) := by
    ext i j
    simp [Matrix.vandermonde, Matrix.mul_diagonal, mul_pow, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, mul_comm]

/-- Scaling homogeneity of `perturbedColMat m k (fun i => α * t i)`. -/
private lemma det_perturbedColMat_smul {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (hk : m.1 ≤ k)
    (α : F) (t : Fin (r + 1) → F) :
    (perturbedColMat m k (fun i => α * t i)).det =
      α ^ (∑ j : Fin (r + 1), j.1) * α ^ (k - m.1) * (perturbedColMat m k t).det := by
  let exp : Fin (r + 1) → ℕ := fun j => if j = m then k else j.1
  have h : perturbedColMat m k (fun i => α * t i) =
      perturbedColMat m k t * Matrix.diagonal (fun j : Fin (r + 1) => α ^ exp j) := by
    ext i j
    by_cases hjm : j = m
    · subst hjm
      simp [perturbedColMat, Matrix.mul_diagonal, exp, mul_pow, mul_comm]
    · simp [perturbedColMat, Matrix.mul_diagonal, exp, hjm, mul_pow, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ j : Fin (r + 1), exp j = (∑ j : Fin (r + 1), j.1) + (k - m.1) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (r + 1))) exp (Finset.mem_univ m)
    have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin (r + 1)))
      (fun j : Fin (r + 1) => j.1) (Finset.mem_univ m)
    have hrest : ∑ j ∈ Finset.univ.erase m, exp j = ∑ j ∈ Finset.univ.erase m, j.1 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ m := (Finset.mem_erase.1 hj).1
      simp [exp, hne]
    have hexpm : exp m = k := by simp [exp]
    omega
  rw [hsum, pow_add]
  ring

/-- **Exact Vandermonde-Ratio Homogeneity Identity (`G5`)**:
Scaling any `(r + 1)`-tuple `t` by `α` multiplies the Vandermonde term by `α ^ (∑ j, j)`
and the perturbed term by `α ^ (∑ j, j) * α ^ (k - m)`. -/
theorem perturbedRNC_det_scaling {r : ℕ} (m : Fin (r + 1)) (k : ℕ) (hk : m.1 ≤ k)
    (c α : F) (t : Fin (r + 1) → F) :
    (perturbedRNCMat m k c (fun i => α * t i)).det =
      α ^ (∑ j : Fin (r + 1), j.1) *
        ((Matrix.vandermonde t).det + c * α ^ (k - m.1) * (perturbedColMat m k t).det) := by
  rw [det_perturbedRNCMat_eq, det_vandermonde_smul, det_perturbedColMat_smul m k hk]
  ring

/-- **Universal `G5` Degeneration Theorem (Arbitrary Field `F`, Arbitrary `r`, `m`, `k`)**:
Suppose `m ≤ k`, the power map `x ↦ x ^ (k - m)` is surjective on `Fˣ`, and there exists
even a SINGLE injective `(r + 1)`-tuple `t : Fin (r + 1) → F` whose perturbed Vandermonde
determinant `(perturbedColMat m k t).det` is nonzero.
Then for **every** nonzero `c : F`, there exists an injective `(r + 1)`-tuple `t'` on which
`perturbedRNC m k c` is linearly dependent — i.e., `perturbedRNC m k c` is **never an arc**
in `ℙ^r(F)`. -/
theorem perturbedRNC_not_isArc_of_power_surjective {r : ℕ} (m : Fin (r + 1)) (k : ℕ)
    (hk : m.1 ≤ k)
    (hsurj : Function.Surjective (fun x : Fˣ => x ^ (k - m.1)))
    {t : Fin (r + 1) → F} (ht : Function.Injective t)
    (hcol : (perturbedColMat m k t).det ≠ 0)
    {c : F} (hc : c ≠ 0) :
    ∃ t' : Fin (r + 1) → F, Function.Injective t' ∧
      ¬ LinearIndependent F (fun i : Fin (r + 1) => perturbedRNC m k c (t' i)) := by
  have hvand : (Matrix.vandermonde t).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  have htarget_ne : -((Matrix.vandermonde t).det) / (c * (perturbedColMat m k t).det) ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.2 hvand) (mul_ne_zero hc hcol)
  obtain ⟨αu, hαu⟩ := hsurj (Units.mk0 _ htarget_ne)
  let α : F := (αu : F)
  have hα_ne : α ≠ 0 := αu.ne_zero
  have hα_pow : α ^ (k - m.1) = -((Matrix.vandermonde t).det) / (c * (perturbedColMat m k t).det) := by
    have hval := congr_arg (fun u : Fˣ => (u : F)) hαu
    simpa [α] using hval
  refine ⟨fun i => α * t i, fun i j hij => ht (mul_left_cancel₀ hα_ne hij), ?_⟩
  intro hli
  have hdet_zero : (perturbedRNCMat m k c (fun i => α * t i)).det = 0 := by
    rw [perturbedRNC_det_scaling m k hk c α t, hα_pow]
    have hdenom : c * (perturbedColMat m k t).det ≠ 0 := mul_ne_zero hc hcol
    have hinner : (Matrix.vandermonde t).det +
        c * (-((Matrix.vandermonde t).det) / (c * (perturbedColMat m k t).det)) *
          (perturbedColMat m k t).det = 0 := by
      field_simp [hdenom]
      ring
    rw [hinner, mul_zero]
  have hdetT : (perturbedRNCMat m k c (fun i => α * t i))ᵀ.det = 0 := by
    rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  have hsum : ∑ i : Fin (r + 1), v i • perturbedRNC m k c (α * t i) = 0 := by
    ext j
    have hj := congr_fun hv_mul j
    simpa [Matrix.mulVec, dotProduct, perturbedRNCMat, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm] using hj
  have hli' := (linearIndependent_iff').1 hli Finset.univ v hsum
  apply hv_ne
  ext i
  exact hli' i (Finset.mem_univ i)

/-- **Finite-Field Coprime `G5` Obstruction**:
Over ANY finite field `F` with `Nat.Coprime (k - m) (Fintype.card F - 1)`, the power map
`x ↦ x ^ (k - m)` is automatically surjective on `Fˣ`. Consequently, any single witness
`(r + 1)`-tuple with `(perturbedColMat m k t).det ≠ 0` kills **all** `c ≠ 0` simultaneously.
(This directly covers every coprime exponent over `𝔽_25` and `𝔽_27`, while isolating why
Glynn's `k = 6, m = 2` over `𝔽_9` escapes only because `gcd(6 - 2, 9 - 1) = 4 > 1`.) -/
theorem perturbedRNC_not_isArc_of_coprime_finField [Fintype F] {r : ℕ}
    (m : Fin (r + 1)) (k : ℕ) (hk : m.1 ≤ k)
    (hcop : Nat.Coprime (k - m.1) (Fintype.card F - 1))
    {t : Fin (r + 1) → F} (ht : Function.Injective t)
    (hcol : (perturbedColMat m k t).det ≠ 0)
    {c : F} (hc : c ≠ 0) :
    ∃ t' : Fin (r + 1) → F, Function.Injective t' ∧
      ¬ LinearIndependent F (fun i : Fin (r + 1) => perturbedRNC m k c (t' i)) := by
  classical
  have hsurj : Function.Surjective (fun x : Fˣ => x ^ (k - m.1)) := by
    have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
    have hcop' : Nat.Coprime (k - m.1) (Fintype.card Fˣ) := hcard ▸ hcop
    intro y
    have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with hn1 | hn1
    · have : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (le_of_eq hn1.symm)
      exact ⟨1, Subsingleton.elim _ _⟩
    · let n : ℕ := Fintype.card Fˣ
      have : NeZero n := ⟨Nat.pos_iff_ne_zero.1 hpos⟩
      have : Fact (1 < n) := ⟨hn1⟩
      have hu : IsUnit ((k - m.1 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime (k - m.1) n).2 hcop'
      let u0 : ℕ := ((hu.unit⁻¹ : (ZMod n)ˣ) : ZMod n).val
      have hmod : ((k - m.1) * u0) % n = 1 := by
        have h1 : (((k - m.1) * u0 : ℕ) : ZMod n) = (1 : ZMod n) := by
          push_cast
          simp [u0]
        have h2 := congr_arg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one] at h2
        exact h2
      have hdiv := Nat.div_add_mod ((k - m.1) * u0) n
      have huv : (k - m.1) * u0 = n * (((k - m.1) * u0) / n) + 1 := by omega
      refine ⟨y ^ u0, ?_⟩
      dsimp only
      rw [← pow_mul, mul_comm, huv, pow_add, pow_mul, pow_card_eq_one, one_pow, one_mul, pow_one]
  exact perturbedRNC_not_isArc_of_power_surjective m k hk hsurj ht hcol hc

end PerturbedRNCDegeneration

end FiniteFieldFermat.Stage35
