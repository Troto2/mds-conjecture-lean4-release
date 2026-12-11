import FiniteFieldFermat.Stage14OddQP3MDSClosure

/-!
# Stage 15: Arbitrary-Automorphism (Frobenius-Twisted) Veronese-2, Projection Preservation,
# and Generalized E3 Automatic Nowhere-Zero & Pure-Rank Gale Characterization

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero warnings, standard axioms only):

Motivated by our finite-field discovery on Glynn's non-RNC `10`-arc in `P^4(F_9)` — which
escapes ordinary Veronese-2 (`ker_dim = 0`) yet lies in the `1`-dimensional nowhere-zero kernel
`λ = (1, ..., 1)` of the Frobenius-twisted Veronese matrix `x_a * x_b^3` (`σ(t) = t^3`) — we
generalize Stage 12's Veronese-2 theory and Stage 13's E3 theorem to **arbitrary field
automorphisms `σ : F ≃+* F`**:

1. **Section 1 — Universal `σ`-Twisted Veronese Matrix & Sesquilinear Vanishing (`TwistedVeronese`)**:
   - `twistedVeroneseMat σ p` & `twistedVeroneseDep σ p`: The `(r+1)^2 × N` matrix with entries
     `p j a * σ (p j b)` and its kernel.
   - `twistedVeroneseDep_sesquilinear_vanish`: Every `lam ∈ twistedVeroneseDep σ p` satisfies
     `∑ j, lam j * L₁ (p j) * σ (L₂ (p j)) = 0` for all linear forms `L₁, L₂`.
   - `twistedVeroneseDep_support_card_ge_r_add_two`: On any arc `p`, every nonzero
     `lam ∈ twistedVeroneseDep σ p` has support size `≥ r + 2`.
   - `twistedVeroneseDep_dropCoord_of_basis`: Coordinate projection away from a basis vertex
     preserves `twistedVeroneseDep σ` on the remaining points (explaining why projecting Glynn's
     `10`-arc to `P^3(F_9)` retains `ker_dim = 1`).

2. **Section 2 — Generalized E3: `σ`-Twisted Hadamard-Pair Matrix & Automatic Nowhere-Zero (`TwistedE3`)**:
   - `twistedDiagPair σ c x y := ∑ u, c u * x u * σ (y u)` and `twistedHadamardPairMat σ p`.
   - `TwistedGaleSelfDual σ r p`: Existence of nowhere-zero `c` making `p 0, ..., p r` pairwise
     `twistedDiagPair σ c`-orthogonal (`σ = RingEquiv.refl F` recovers `GaleSelfDualGen r p`).
   - `ker_twistedHadamardPairMat_nowhere_zero_of_arc`: **Generalized E3 Automatic Nowhere-Zero** —
     on any `(2r + 2)`-simplex-arc `E ∪ P`, every nonzero `c ∈ ker (twistedHadamardPairMat σ p)`
     is automatically nowhere-zero, and every self-pairing `twistedDiagPair σ c (p m) (p m) ≠ 0`.
   - `twistedGaleSelfDual_iff_ker_twistedHadamardPairMat_nontrivial` &
     `twistedGaleSelfDual_iff_rank_twistedHadamardPairMat_le`: Exact equivalence with the pure
     linear-algebraic rank inequality `rank(twistedHadamardPairMat σ p) ≤ r`.

3. **Section 3 — Exact Equivalence `TwistedGaleSelfDual σ ↔ Nowhere-Zero twistedVeroneseDep σ`**:
   - `twistedGaleSelfDual_iff_twistedVeroneseDep_nowhere_zero`: Via `mul_eq_one_comm`,
     `TwistedGaleSelfDual σ r p` holds if and only if `simplexUnion p` admits a nowhere-zero
     `lam ∈ twistedVeroneseDep σ (simplexUnion p)` (all `r`, all fields `F`, all `σ : F ≃+* F`).
-/

namespace FiniteFieldFermat.Stage15

open scoped BigOperators Matrix
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage10
open FiniteFieldFermat.Stage11
open FiniteFieldFermat.Stage12
open FiniteFieldFermat.Stage13

/-! ## Section 1: Universal `σ`-Twisted Veronese Matrix & Sesquilinear Vanishing -/

section TwistedVeronese

variable {F : Type*} [Field F]

/-- The `σ`-twisted Veronese matrix `V_{1,σ}(p)` of size `(r + 1)^2 × N`, with entries
    `((a, b), j) ↦ p j a * σ (p j b)`. -/
def twistedVeroneseMat (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Matrix (Fin (r + 1) × Fin (r + 1)) (Fin N) F :=
  Matrix.of fun ab j => p j ab.1 * σ (p j ab.2)

/-- The `σ`-twisted Veronese dependence space `ker (twistedVeroneseMat σ p).mulVecLin`. -/
noncomputable def twistedVeroneseDep (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Submodule F (Fin N → F) :=
  LinearMap.ker (twistedVeroneseMat σ p).mulVecLin

lemma mem_twistedVeroneseDep_iff (σ : F ≃+* F) {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    {lam : Fin N → F} :
    lam ∈ twistedVeroneseDep σ p ↔
      ∀ a b : Fin (r + 1), ∑ j : Fin N, lam j * (p j a * σ (p j b)) = 0 := by
  rw [twistedVeroneseDep, LinearMap.mem_ker]
  constructor
  · intro h a b
    have hq := congr_fun h (a, b)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twistedVeroneseMat,
      Matrix.of_apply, Pi.zero_apply] at hq
    convert hq using 1
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro h
    ext ⟨a, b⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twistedVeroneseMat,
      Matrix.of_apply, Pi.zero_apply]
    convert h a b using 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Universal Sesquilinear Vanishing for `σ`-Twisted Veronese Dependencies**:
    For ANY `σ : F ≃+* F`, ANY `lam ∈ twistedVeroneseDep σ p`, and ANY two linear forms
    `L₁, L₂ : (Fin (r + 1) → F) →ₗ[F] F`, we have
    `∑ j, lam j * L₁ (p j) * σ (L₂ (p j)) = 0`. -/
theorem twistedVeroneseDep_sesquilinear_vanish (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F} {lam : Fin N → F}
    (hlam : lam ∈ twistedVeroneseDep σ p)
    (L₁ L₂ : (Fin (r + 1) → F) →ₗ[F] F) :
    ∑ j : Fin N, lam j * L₁ (p j) * σ (L₂ (p j)) = 0 := by
  let c₁ : Fin (r + 1) → F := fun a => L₁ (Pi.single a 1)
  let c₂ : Fin (r + 1) → F := fun b => σ (L₂ (Pi.single b 1))
  have hexp₁ : ∀ v : Fin (r + 1) → F, L₁ v = ∑ a : Fin (r + 1), v a * c₁ a := by
    intro v
    have hv : v = ∑ a : Fin (r + 1), v a • Pi.single a (1 : F) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [c₁, map_sum, map_smul, smul_eq_mul]
  have hexp₂ : ∀ v : Fin (r + 1) → F, σ (L₂ v) = ∑ b : Fin (r + 1), σ (v b) * c₂ b := by
    intro v
    have hv : v = ∑ b : Fin (r + 1), v b • Pi.single b (1 : F) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [c₂, map_sum, map_smul, map_mul, smul_eq_mul]
  have hterm : ∀ j : Fin N,
      lam j * L₁ (p j) * σ (L₂ (p j)) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (c₁ a * c₂ b) * (lam j * (p j a * σ (p j b))) := by
    intro j
    rw [hexp₁ (p j), hexp₂ (p j)]
    calc (lam j * ∑ a : Fin (r + 1), p j a * c₁ a) * ∑ b : Fin (r + 1), σ (p j b) * c₂ b
        = (∑ a : Fin (r + 1), lam j * (p j a * c₁ a)) * ∑ b : Fin (r + 1), σ (p j b) * c₂ b := by
            congr 1
            rw [Finset.mul_sum]
      _ = ∑ a : Fin (r + 1), (lam j * (p j a * c₁ a)) * ∑ b : Fin (r + 1), σ (p j b) * c₂ b := by
            rw [Finset.sum_mul]
      _ = ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
            (c₁ a * c₂ b) * (lam j * (p j a * σ (p j b))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
  have hrew : ∑ j : Fin N, lam j * L₁ (p j) * σ (L₂ (p j)) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (c₁ a * c₂ b) * (∑ j : Fin N, lam j * (p j a * σ (p j b))) := by
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  rw [hrew]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [(mem_twistedVeroneseDep_iff σ).mp hlam a b, mul_zero]

/-- **Universal Arc Support Lower Bound for `σ`-Twisted Veronese Dependencies**:
    On any arc `p : Fin N → Fin (r + 1) → F` (every `≤ r + 1` points linearly independent),
    every nonzero `lam ∈ twistedVeroneseDep σ p` has support size `≥ r + 2`. -/
theorem twistedVeroneseDep_support_card_ge_r_add_two [DecidableEq F] (σ : F ≃+* F)
    {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0) :
    r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card := by
  generalize hsupp : Finset.univ.filter (fun j : Fin N => lam j ≠ 0) = supp
  have hmem_supp : ∀ j : Fin N, lam j ≠ 0 → j ∈ supp := fun j hj => by
    rw [← hsupp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  by_contra hlt
  have hle : supp.card ≤ r + 1 := by omega
  have hli : LinearIndependent F (fun j : supp => p j.1) := harc supp hle
  have hne_exists : ∃ j₀ : Fin N, lam j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hne_exists with ⟨j₀, hj₀⟩
  have hj₀_mem : j₀ ∈ supp := hmem_supp j₀ hj₀
  let S₀ : Set supp := {j : supp | j ≠ ⟨j₀, hj₀_mem⟩}
  let W : Submodule F (Fin (r + 1) → F) :=
    Submodule.span F ((fun j : supp => p j.1) '' S₀)
  have hnotmem : p j₀ ∉ W :=
    hli.notMem_span_image (s := S₀) (x := ⟨j₀, hj₀_mem⟩) (by simp [S₀])
  obtain ⟨L, hLj₀, hLW⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  have hvan : ∑ j : Fin N, lam j * L (p j) * σ (L (p j)) = 0 :=
    twistedVeroneseDep_sesquilinear_vanish σ hlam L L
  have hsum_single : ∑ j : Fin N, lam j * L (p j) * σ (L (p j)) =
      lam j₀ * L (p j₀) * σ (L (p j₀)) := by
    refine Finset.sum_eq_single j₀ ?_ (fun h => absurd (Finset.mem_univ j₀) h)
    intro j _ hjj₀
    by_cases hjs : lam j = 0
    · simp [hjs]
    · have hj_mem : j ∈ supp := hmem_supp j hjs
      have hpjW : p j ∈ W := by
        apply Submodule.subset_span
        refine ⟨⟨j, hj_mem⟩, ?_, rfl⟩
        simp [S₀, Subtype.ext_iff, hjj₀]
      have hLj0 : L (p j) = 0 := LinearMap.mem_ker.mp (hLW hpjW)
      simp [hLj0]
  rw [hsum_single] at hvan
  have hσLj₀ : σ (L (p j₀)) ≠ 0 := by
    intro h0
    exact hLj₀ (σ.injective (h0.trans (map_zero σ).symm))
  have hmul_ne : lam j₀ * L (p j₀) * σ (L (p j₀)) ≠ 0 := by
    rw [mul_assoc]
    exact mul_ne_zero hj₀ (mul_ne_zero hLj₀ hσLj₀)
  exact hmul_ne hvan

/-- **Projection Preservation of `σ`-Twisted Veronese Dependencies**:
    If `p j₀` is a scalar multiple of the `k`-th standard basis vector `stdBasisVec (r + 1) k`,
    then dropping the `k`-th coordinate from all remaining points `j ≠ j₀` preserves any
    `lam ∈ twistedVeroneseDep σ p` (restricted to `j ≠ j₀`). -/
theorem twistedVeroneseDep_dropCoord_of_basis (σ : F ≃+* F) {r N : ℕ}
    {p : Fin (N + 1) → Fin (r + 2) → F} {j₀ : Fin (N + 1)} {k : Fin (r + 2)} {c : F}
    (hbasis : p j₀ = c • stdBasisVec (r + 1) k)
    {lam : Fin (N + 1) → F} (hlam : lam ∈ twistedVeroneseDep σ p) :
    (fun j : Fin N => lam (j₀.succAbove j)) ∈
      twistedVeroneseDep σ (fun j : Fin N => dropCoord k (p (j₀.succAbove j))) := by
  rw [mem_twistedVeroneseDep_iff] at hlam ⊢
  intro a b
  have h0 := hlam (k.succAbove a) (k.succAbove b)
  rw [Fin.sum_univ_succAbove _ j₀] at h0
  have hj₀_zero : p j₀ (k.succAbove a) = 0 := by
    rw [hbasis]
    simp [stdBasisVec, Fin.succAbove_ne]
  simp only [hj₀_zero, zero_mul, mul_zero, zero_add] at h0
  simpa [dropCoord] using h0

end TwistedVeronese

/-! ## Section 2: Generalized E3 — `σ`-Twisted Hadamard-Pair Matrix & Automatic Nowhere-Zero -/

section TwistedE3

variable {F : Type*} [Field F]

/-- The `σ`-twisted diagonal sesquilinear pairing `⟨x, y⟩_{c,σ} := ∑ u, c u * x u * σ (y u)`. -/
def twistedDiagPair (σ : F ≃+* F) {r : ℕ} (c x y : Fin (r + 1) → F) : F :=
  ∑ u : Fin (r + 1), c u * x u * σ (y u)

/-- The `σ`-twisted pairwise Hadamard matrix `H_{pair,σ}(p)` with rows indexed by ordered distinct
    pairs `m ≠ n` in `Fin (r + 1)` and entries `((m, n), u) ↦ p m u * σ (p n u)`. -/
def twistedHadamardPairMat (σ : F ≃+* F) {r : ℕ} (p : Fin (r + 1) → Fin (r + 1) → F) :
    Matrix { pair : Fin (r + 1) × Fin (r + 1) // pair.1 ≠ pair.2 } (Fin (r + 1)) F :=
  Matrix.of fun pair u => p pair.1.1 u * σ (p pair.1.2 u)

/-- Membership in `ker (twistedHadamardPairMat σ p).mulVecLin` is equivalent to pairwise
    `twistedDiagPair σ c`-orthogonality of `p 0, ..., p r`. -/
lemma mem_ker_twistedHadamardPairMat_iff (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F} {c : Fin (r + 1) → F} :
    c ∈ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin ↔
      ∀ m n : Fin (r + 1), m ≠ n → twistedDiagPair σ c (p m) (p n) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hker m n hmn
    have h := congr_fun hker ⟨(m, n), hmn⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twistedHadamardPairMat,
      Matrix.of_apply, Pi.zero_apply] at h
    simp only [twistedDiagPair]
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => by ring
  · intro horth
    ext ⟨⟨m, n⟩, hmn⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, twistedHadamardPairMat,
      Matrix.of_apply, Pi.zero_apply]
    have h := horth m n hmn
    simp only [twistedDiagPair] at h
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => by ring

/-- **Generalized `σ`-Twisted Gale Self-Duality**:
    `p 0, ..., p r` admit a nowhere-zero diagonal weight `c` making them pairwise
    `twistedDiagPair σ c`-orthogonal. -/
def TwistedGaleSelfDual (σ : F ≃+* F) (r : ℕ) (p : Fin (r + 1) → Fin (r + 1) → F) : Prop :=
  ∃ c : Fin (r + 1) → F, (∀ u, c u ≠ 0) ∧
    ∀ m n : Fin (r + 1), m ≠ n → twistedDiagPair σ c (p m) (p n) = 0

/-- At `σ = RingEquiv.refl F`, `TwistedGaleSelfDual` recovers `GaleSelfDualGen` verbatim. -/
theorem twistedGaleSelfDual_refl_iff {r : ℕ} {p : Fin (r + 1) → Fin (r + 1) → F} :
    TwistedGaleSelfDual (RingEquiv.refl F) r p ↔ GaleSelfDualGen r p := by
  rw [galeSelfDualGen_iff_matrix_diag]
  constructor
  · rintro ⟨c, hc_nz, horth⟩
    refine ⟨c, hc_nz, fun m n hmn => ?_⟩
    have h := horth m n hmn
    simp only [twistedDiagPair, RingEquiv.refl_apply] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply]
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]; ring
    · intro w _ hwu; simp [hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · rintro ⟨c, hc_nz, hoff⟩
    refine ⟨c, hc_nz, fun m n hmn => ?_⟩
    have h := hoff m n hmn
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply] at h
    simp only [twistedDiagPair, RingEquiv.refl_apply]
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]; ring
    · intro w _ hwu; simp [hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Helper: If `c ∈ ker (twistedHadamardPairMat σ p).mulVecLin` is nonzero and `p` satisfies the
    arc hypotheses, then every diagonal self-pairing `twistedDiagPair σ c (p m) (p m)` is nonzero. -/
theorem twistedDiagPair_self_ne_zero_of_ker (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0)
    {c : Fin (r + 1) → F}
    (hc_ker : c ∈ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin)
    (hc_ne : c ≠ 0) :
    ∀ m : Fin (r + 1), twistedDiagPair σ c (p m) (p m) ≠ 0 := by
  classical
  have horth := (mem_ker_twistedHadamardPairMat_iff σ).mp hc_ker
  intro m₀ hm₀
  let S_nz : Finset (Fin (r + 1)) := Finset.univ.filter (fun u => c u ≠ 0)
  have hS_nonempty : S_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc_ne
    ext u
    by_contra hcu
    have : u ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
    rw [hemp] at this
    exact Finset.notMem_empty u this
  let Z : Finset (Fin (r + 1)) := Finset.univ \ S_nz
  have hZ_card : Z.card ≤ r := by
    have hcard : Z.card = (Finset.univ : Finset (Fin (r + 1))).card - S_nz.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ S_nz)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hpos : 1 ≤ S_nz.card := Finset.card_pos.mpr hS_nonempty
    omega
  obtain ⟨u₁, hu₁_notZ, hpm₀_u₁⟩ := harc_sub Z hZ_card m₀
  have hu₁_S : u₁ ∈ S_nz := by
    by_contra hnot
    exact hu₁_notZ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, hnot⟩)
  have hcu₁ : c u₁ ≠ 0 := (Finset.mem_filter.mp hu₁_S).2
  let w : Fin (r + 1) → F := fun u => σ.symm (c u * p m₀ u)
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 u₁
    have h2 : c u₁ * p m₀ u₁ = 0 := σ.symm.injective (h1.trans (map_zero σ.symm).symm)
    exact mul_ne_zero hcu₁ hpm₀_u₁ h2
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun u j => p j u
  have hPt_w : Pᵀ.mulVec w = 0 := by
    ext m
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, Matrix.of_apply, w,
      Pi.zero_apply]
    have hm : twistedDiagPair σ c (p m₀) (p m) = 0 := by
      by_cases heq : m₀ = m
      · subst heq; exact hm₀
      · exact horth m₀ m heq
    have hsymm : σ.symm (twistedDiagPair σ c (p m₀) (p m)) = 0 := by
      rw [hm, map_zero]
    simp only [twistedDiagPair, map_sum, map_mul, RingEquiv.symm_apply_apply] at hsymm
    convert hsymm using 1
    refine Finset.sum_congr rfl fun u _ => by rw [map_mul]; ring
  have hPt_unit : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP
  have hdet0 : Pᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hPt_w⟩
  exact isUnit_iff_ne_zero.mp hPt_unit hdet0

/-- **Generalized E3 Automatic Nowhere-Zero Theorem (All `r`, All Fields `F`, All `σ : F ≃+* F`)**:
    On any `(2r + 2)`-simplex-arc `E ∪ P`, EVERY nonzero vector
    `c ∈ ker (twistedHadamardPairMat σ p).mulVecLin` is **automatically nowhere-zero**. -/
theorem ker_twistedHadamardPairMat_nowhere_zero_of_arc (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0)
    {c : Fin (r + 1) → F}
    (hc_ker : c ∈ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin)
    (hc_ne : c ≠ 0) :
    ∀ u : Fin (r + 1), c u ≠ 0 := by
  classical
  have horth := (mem_ker_twistedHadamardPairMat_iff σ).mp hc_ker
  have hiso := twistedDiagPair_self_ne_zero_of_ker σ hP harc_sub hc_ker hc_ne
  intro u₀ hu₀
  let S_nz : Finset (Fin (r + 1)) := Finset.univ.filter (fun u => c u ≠ 0)
  have hu₀_not : u₀ ∉ S_nz := by simp [S_nz, hu₀]
  have hS_lt : S_nz.card < r + 1 := by
    have hsub : S_nz ⊆ Finset.univ.erase u₀ := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hu₀_not (h ▸ hu), Finset.mem_univ u⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin] at hle
    omega
  let q : Fin (r + 1) → (S_nz → F) := fun m u => p m u.1
  have hq_li : LinearIndependent F q := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum m₀
    have hpair : ∑ u : S_nz, c u.1 * (∑ m : Fin (r + 1), α m • q m) u * σ (q m₀ u) = 0 := by
      rw [hsum]; simp
    have hswap :
        (∑ u : S_nz, c u.1 * (∑ m : Fin (r + 1), α m • q m) u * σ (q m₀ u)) =
        ∑ m : Fin (r + 1), α m * twistedDiagPair σ c (p m) (p m₀) := by
      have hinner : ∀ m : Fin (r + 1),
          twistedDiagPair σ c (p m) (p m₀) = ∑ u : S_nz, c u.1 * p m u.1 * σ (p m₀ u.1) := by
        intro m
        simp only [twistedDiagPair]
        rw [← Finset.sum_subset (Finset.subset_univ S_nz)]
        · exact (Finset.sum_attach S_nz (fun u => c u * p m u * σ (p m₀ u))).symm
        · intro u _ hu
          have hcu : c u = 0 := by
            by_contra hne
            exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
          simp [hcu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hinner m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by simp [q]; ring
    rw [hswap] at hpair
    have hsingle : (∑ m : Fin (r + 1), α m * twistedDiagPair σ c (p m) (p m₀)) =
        α m₀ * twistedDiagPair σ c (p m₀) (p m₀) := by
      refine Finset.sum_eq_single m₀ ?_ (fun h => absurd (Finset.mem_univ m₀) h)
      intro m _ hmm₀
      rw [horth m m₀ hmm₀, mul_zero]
    rw [hsingle] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (hiso m₀)
  have hle := hq_li.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hle
  omega

/-- **Generalized E3 Kernel Characterization**: Under the arc hypotheses, `TwistedGaleSelfDual σ r p`
    holds if and only if `ker (twistedHadamardPairMat σ p).mulVecLin ≠ ⊥`. -/
theorem twistedGaleSelfDual_iff_ker_twistedHadamardPairMat_nontrivial (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0) :
    TwistedGaleSelfDual σ r p ↔ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin ≠ ⊥ := by
  constructor
  · rintro ⟨c, hc_nz, horth⟩ hbot
    have hc_ker : c ∈ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin :=
      (mem_ker_twistedHadamardPairMat_iff σ).mpr horth
    rw [hbot, Submodule.mem_bot] at hc_ker
    exact hc_nz 0 (congr_fun hc_ker 0)
  · intro hne
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨c, ker_twistedHadamardPairMat_nowhere_zero_of_arc σ hP harc_sub hc_ker hc_ne,
      (mem_ker_twistedHadamardPairMat_iff σ).mp hc_ker⟩

/-- **Generalized E3 Pure-Rank Characterization**: Under the arc hypotheses,
    `TwistedGaleSelfDual σ r p` is EXACTLY equivalent to the pure matrix rank inequality
    `rank(twistedHadamardPairMat σ p) ≤ r`! -/
theorem twistedGaleSelfDual_iff_rank_twistedHadamardPairMat_le (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0) :
    TwistedGaleSelfDual σ r p ↔
      Module.finrank F (LinearMap.range (twistedHadamardPairMat σ p).mulVecLin) ≤ r := by
  rw [twistedGaleSelfDual_iff_ker_twistedHadamardPairMat_nontrivial σ hP harc_sub]
  have hrn := LinearMap.finrank_range_add_finrank_ker (twistedHadamardPairMat σ p).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  constructor
  · intro hne
    have hpos : 0 < Module.finrank F (LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        (let ⟨c, hc, hcn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; ⟨⟨c, hc⟩, by simpa using hcn⟩)
    omega
  · intro hrle hbot
    have hker0 : Module.finrank F (LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin) = 0 := by
      rw [hbot, finrank_bot]
    omega

end TwistedE3

/-! ## Section 3: Exact Equivalence `TwistedGaleSelfDual σ ↔ Nowhere-Zero twistedVeroneseDep σ` -/

section TwistedGaleVeroneseEquiv

variable {F : Type*} [Field F]

/-- **Exact Equivalence Between `σ`-Twisted Gale Self-Duality and Nowhere-Zero `σ`-Twisted Veronese**:
    For ANY `r`, ANY field `F`, ANY `σ : F ≃+* F`, and ANY `(2r + 2)`-simplex-arc `E ∪ P`,
    `TwistedGaleSelfDual σ r p` holds if and only if `simplexUnion p` admits a nowhere-zero
    `lam ∈ twistedVeroneseDep σ (simplexUnion p)`. -/
theorem twistedGaleSelfDual_iff_twistedVeroneseDep_nowhere_zero (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0) :
    TwistedGaleSelfDual σ r p ↔
      ∃ lam ∈ twistedVeroneseDep σ (simplexUnion p), ∀ j : Fin ((r + 1) + (r + 1)), lam j ≠ 0 := by
  let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun u j => p j u
  let Pσ : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun u j => σ (p j u)
  constructor
  · rintro ⟨c, hc_nz, horth⟩
    have hc_ker : c ∈ LinearMap.ker (twistedHadamardPairMat σ p).mulVecLin :=
      (mem_ker_twistedHadamardPairMat_iff σ).mpr horth
    have hc_ne : c ≠ 0 := fun h0 => hc_nz 0 (congr_fun h0 0)
    let d : Fin (r + 1) → F := fun m => twistedDiagPair σ c (p m) (p m)
    have hd_nz : ∀ m, d m ≠ 0 := twistedDiagPair_self_ne_zero_of_ker σ hP harc_sub hc_ker hc_ne
    -- Matrix identity: `(diag(d⁻¹) * Pᵀ) * (diag(c) * Pσ) = 1`
    have hAB : (Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ) * (Matrix.diagonal c * Pσ) = 1 := by
      ext m n
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
      have hmid : ∀ k : Fin (r + 1),
          (Pᵀ * (Matrix.diagonal c * Pσ)) k n = if k = n then d n else 0 := by
        intro k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, Pσ,
          Matrix.of_apply]
        have hsum : (∑ u : Fin (r + 1), p k u * ∑ v : Fin (r + 1), (if u = v then c u else 0) * σ (p n v)) =
            twistedDiagPair σ c (p k) (p n) := by
          simp only [twistedDiagPair]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single u]
          · simp only [↓reduceIte]; ring
          · intro v _ hvu; simp [Ne.symm hvu]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        rw [hsum]
        by_cases hkn : k = n
        · subst hkn; simp [d]
        · simp [hkn, horth k n hkn]
      simp only [Matrix.diagonal_apply]
      rw [Finset.sum_eq_single m]
      · simp only [↓reduceIte]; rw [hmid m]
        by_cases hmn : m = n
        · subst hmn; simp [inv_mul_cancel₀ (hd_nz m)]
        · simp [hmn]
      · intro k _ hkm; simp [Ne.symm hkm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hBA : (Matrix.diagonal c * Pσ) * (Matrix.diagonal (fun m => (d m)⁻¹) * Pᵀ) = 1 :=
      mul_eq_one_comm.mp hAB
    have hpair : ∀ a b : Fin (r + 1),
        ∑ m : Fin (r + 1), (d m)⁻¹ * (p m a * σ (p m b)) = if a = b then (c a)⁻¹ else 0 := by
      intro a b
      have hba := congr_fun (congr_fun hBA b) a
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply] at hba
      simp only [Matrix.diagonal_apply] at hba
      rw [Finset.sum_eq_single b] at hba
      · simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          P, Pσ, Matrix.of_apply] at hba
        have hsum : (∑ m : Fin (r + 1), σ (p m b) *
            ∑ k : Fin (r + 1), (if m = k then (d m)⁻¹ else 0) * p k a) =
            ∑ m : Fin (r + 1), (d m)⁻¹ * (p m a * σ (p m b)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; ring
          · intro k _ hkm; simp [Ne.symm hkm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hsum] at hba
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte] at hba ⊢
          exact eq_inv_of_mul_eq_one_right hba
        · have hba' : b ≠ a := Ne.symm hab
          simp only [hba', ↓reduceIte, hab] at hba ⊢
          exact (mul_eq_zero.mp hba).resolve_left (hc_nz b)
      · intro k _ hkb; simp [Ne.symm hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    let lam : Fin ((r + 1) + (r + 1)) → F :=
      Fin.addCases (fun u => -((c u)⁻¹)) (fun m => (d m)⁻¹)
    refine ⟨lam, ?_, ?_⟩
    · rw [mem_twistedVeroneseDep_iff]
      intro a b
      rw [Fin.sum_univ_add]
      have hleft : (∑ u : Fin (r + 1),
          lam (Fin.castAdd (r + 1) u) *
            (simplexUnion p (Fin.castAdd (r + 1) u) a * σ (simplexUnion p (Fin.castAdd (r + 1) u) b))) =
          if a = b then -((c a)⁻¹) else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b
          · subst hab; simp [lam, simplexUnion, stdBasisVec]
          · simp [lam, simplexUnion, stdBasisVec, Ne.symm hab, hab]
        · intro u _ hua
          simp [simplexUnion, stdBasisVec, hua]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hright : (∑ m : Fin (r + 1),
          lam (Fin.natAdd (r + 1) m) *
            (simplexUnion p (Fin.natAdd (r + 1) m) a * σ (simplexUnion p (Fin.natAdd (r + 1) m) b))) =
          ∑ m : Fin (r + 1), (d m)⁻¹ * (p m a * σ (p m b)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [lam, simplexUnion, Fin.addCases_right]
      rw [hleft, hright, hpair a b]
      by_cases hab : a = b <;> simp [hab]
    · intro j
      refine Fin.addCases (fun u => ?_) (fun m => ?_) j
      · simp only [lam, Fin.addCases_left]
        exact neg_ne_zero.mpr (inv_ne_zero (hc_nz u))
      · simp only [lam, Fin.addCases_right]
        exact inv_ne_zero (hd_nz m)
  · rintro ⟨lam, hlam, hlam_nz⟩
    rw [mem_twistedVeroneseDep_iff] at hlam
    let a : Fin (r + 1) → F := fun u => -(lam (Fin.castAdd (r + 1) u))
    let b : Fin (r + 1) → F := fun m => lam (Fin.natAdd (r + 1) m)
    have ha_nz : ∀ u, a u ≠ 0 := fun u => neg_ne_zero.mpr (hlam_nz _)
    have hb_nz : ∀ m, b m ≠ 0 := fun m => hlam_nz _
    have hpair : ∀ u v : Fin (r + 1),
        ∑ m : Fin (r + 1), b m * (p m u * σ (p m v)) = if u = v then a u else 0 := by
      intro u v
      have h0 := hlam u v
      rw [Fin.sum_univ_add] at h0
      have hL : (∑ x : Fin (r + 1),
          lam (Fin.castAdd (r + 1) x) *
            (simplexUnion p (Fin.castAdd (r + 1) x) u * σ (simplexUnion p (Fin.castAdd (r + 1) x) v))) =
          if u = v then -(a u) else 0 := by
        rw [Finset.sum_eq_single u]
        · by_cases huv : u = v
          · subst huv; simp [a, simplexUnion, stdBasisVec]
          · simp [simplexUnion, stdBasisVec, Ne.symm huv, huv]
        · intro x _ hxu
          simp [simplexUnion, stdBasisVec, hxu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      have hR : (∑ m : Fin (r + 1),
          lam (Fin.natAdd (r + 1) m) *
            (simplexUnion p (Fin.natAdd (r + 1) m) u * σ (simplexUnion p (Fin.natAdd (r + 1) m) v))) =
          ∑ m : Fin (r + 1), b m * (p m u * σ (p m v)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [b, simplexUnion, Fin.addCases_right]
      rw [hL, hR] at h0
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte] at h0 ⊢
        exact eq_of_sub_eq_zero (by rw [← h0]; ring)
      · simp only [huv, ↓reduceIte, zero_add] at h0 ⊢
        exact h0
    -- Matrix identity: `(diag(a⁻¹) * P) * (diag(b) * Pσᵀ) = 1`
    have hAB : (Matrix.diagonal (fun u => (a u)⁻¹) * P) * (Matrix.diagonal b * Pσᵀ) = 1 := by
      ext u v
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply]
      have hmid : ∀ k : Fin (r + 1),
          (P * (Matrix.diagonal b * Pσᵀ)) k v = if k = v then a k else 0 := by
        intro k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P, Pσ,
          Matrix.of_apply]
        have hsum : (∑ m : Fin (r + 1), p m k *
            ∑ j : Fin (r + 1), (if m = j then b m else 0) * σ (p j v)) =
            ∑ m : Fin (r + 1), b m * (p m k * σ (p m v)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte]; ring
          · intro j _ hjm; simp [Ne.symm hjm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hsum, hpair k v]
      simp only [Matrix.diagonal_apply]
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]; rw [hmid u]
        by_cases huv : u = v
        · subst huv; simp [inv_mul_cancel₀ (ha_nz u)]
        · simp [huv]
      · intro k _ hku; simp [Ne.symm hku]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hBA : (Matrix.diagonal b * Pσᵀ) * (Matrix.diagonal (fun u => (a u)⁻¹) * P) = 1 :=
      mul_eq_one_comm.mp hAB
    refine ⟨fun u => (a u)⁻¹, fun u => inv_ne_zero (ha_nz u), fun m n hmn => ?_⟩
    have hnm := congr_fun (congr_fun hBA n) m
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply] at hnm
    simp only [Matrix.diagonal_apply] at hnm
    rw [Finset.sum_eq_single n] at hnm
    · have hmn' : n ≠ m := Ne.symm hmn
      simp only [↓reduceIte, hmn', Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        P, Pσ, Matrix.of_apply] at hnm
      have hsum : (∑ u : Fin (r + 1), σ (p n u) *
          ∑ v : Fin (r + 1), (if u = v then (a u)⁻¹ else 0) * p m v) =
          twistedDiagPair σ (fun u => (a u)⁻¹) (p m) (p n) := by
        simp only [twistedDiagPair]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]; ring
        · intro v _ hvu; simp [Ne.symm hvu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      rw [hsum] at hnm
      exact (mul_eq_zero.mp hnm).resolve_left (hb_nz n)
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro hn; exact absurd (Finset.mem_univ n) hn

end TwistedGaleVeroneseEquiv

end FiniteFieldFermat.Stage15
