import FiniteFieldFermat.Stage12RouteBAndRouteC

/-!
# Stage 13: Elementary MDS & Lucas Poset Theorems (E3, E4, E5)

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms only):

1. **Section 1 — E3: Automatic Nowhere-Zero Lemma & Pure-Rank Gale Characterization
   (`E3AutomaticNowhereZero`)**:
   - `hadamardPairMat p`: The full pairwise Hadamard matrix with rows `p m ⊙ p n` (`m < n`).
   - `mem_ker_hadamardPairMat_iff`: `c ∈ ker (hadamardPairMat p).mulVecLin ↔ ∀ m ≠ n, diagPair c (p m) (p n) = 0`.
   - `ker_hadamardPairMat_nowhere_zero_of_arc`: Over ANY field `F` and ANY `r`, on a simplex-arc
     `E ∪ P`, **every nonzero `c ∈ ker (hadamardPairMat p).mulVecLin` is automatically nowhere-zero**
     (`∀ u, c u ≠ 0`).
   - `galeSelfDualGen_iff_ker_hadamardPairMat_nontrivial`: `GaleSelfDualGen r p` holds iff
     `ker (hadamardPairMat p).mulVecLin ≠ ⊥`.
   - `galeSelfDualGen_iff_rank_hadamardPairMat_le`: **Exact Pure-Rank Characterization** —
     `GaleSelfDualGen r p ↔ finrank F (range (hadamardPairMat p).mulVecLin) ≤ r`.

2. **Section 2 — E4: Arbitrary-Dimension Two-Projection Cremona Gluing & MDS Reduction
   (`E4TwoProjectionGluing`)**:
   - `dropCoord k x`: Linear central projection from the `k`-th standard basis vector `e_k`
     (`P^(r+1)(F) ⇢ P^r(F)`, `r ≥ 2`).
   - `two_projection_cremona_gluing`: For ALL `r ≥ 2` (ambient dimension `r + 1 ≥ 3`) and ALL
     fields `F`, if two distinct coordinate projections `dropCoord k₀` and `dropCoord k₁` of
     `{p₁, p₂}` satisfy affine Cremona collinearity, then `{p₁, p₂}` satisfies global Cremona
     collinearity in `P^(r+1)(F)`.
   - `two_projection_onRNC_implies_r_plus_4_onRNC`: If a simplex-normalized `((r + 1) + 4)`-arc `T`
     in `P^(r+1)(F)` has two coordinate projections `dropCoord k₀` and `dropCoord k₁` lying on
     `RNC_r`, then `T` itself lies on `RNC_{r+1}` (`OnRNCOn T v`).
   - `two_projection_mds_induction_step`: End-to-end finite-field MDS induction step
     (`r → r + 1`, ALL `r ≥ 2`, ANY finite field `F`): if every `((r + 1) + 4)`-subarc of an
     arc `S` in `P^(r+1)(F)` has two coordinate projections on `RNC_r`, then
     `S.card ≤ Fintype.card F + 1`.

3. **Section 3 — E5: Base-`p` Lucas Dominance Poset, Closed-Form Optimal Chain & Zero-Gap
   Antichain Strong Duality (`E5LucasPosetOptimalChain`)**:
   - `digitDom p a b`: Base-`p` digitwise dominance partial order (`∀ k, (a / p^k) % p ≤ (b / p^k) % p`).
   - `digitDom_refl`, `digitDom_trans`, `digitDom_antisymm`: Partial-order axioms for `2 ≤ p`.
   - `lucas_choose_not_dvd_iff_digitDom`: For any prime `p` and `a, b : ℕ`,
     `¬ (p ∣ Nat.choose b a) ↔ digitDom p a b`.
   - `digitSum p n`: Base-`p` sum of digits `(Nat.digits p n).sum`.
   - `digitSum_lt_of_digitDom_ne`: Strict monotonicity of `digitSum` on `digitDom`, proving every
     digit-sum level set `A_k = {x < m | digitSum p x = k}` is an antichain.
   - `optChainElem p k`: Explicit closed-form optimal element
     `((k % (p - 1)) + 1) * p ^ (k / (p - 1)) - 1`.
   - `digitSum_optChainElem`, `optChainElem_le_of_digitSum_eq`, `optChainElem_digitDom_mono`:
     `optChainElem p k` is the unique minimum integer of digit sum `k` and forms a strict chain
     in `digitDom p`.
   - `e5_optimal_chain_strong_duality`: For ANY `p ≥ 2`, ANY `m ≥ 1`, and ANY non-increasing
     weight `f : ℕ → ℕ`, the closed-form chain `C* = image (optChainElem p) (range (K + 1))`
     achieves the exact global maximum weight over ALL `digitDom p`-chains in `range m`,
     matching the level-antichain dual bound with zero integrality gap.
-/

namespace FiniteFieldFermat.Stage13

open scoped BigOperators Matrix
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage4T2Rigidity
open FiniteFieldFermat.Stage5
open FiniteFieldFermat.Stage10
open FiniteFieldFermat.Stage12

/-! ## Section 1: E3 — Automatic Nowhere-Zero Lemma & Pure-Rank Gale Characterization -/

section E3AutomaticNowhereZero

variable {F : Type*} [Field F]

/-- The full pairwise Hadamard pairing matrix `H_pair(p)` with rows indexed by ordered pairs
    `m < n` in `Fin (r + 1)` and entries `(H_pair p) ⟨(m, n), _⟩ u = p m u * p n u`. -/
def hadamardPairMat {r : ℕ} (p : Fin (r + 1) → Fin (r + 1) → F) :
    Matrix { pair : Fin (r + 1) × Fin (r + 1) // pair.1 < pair.2 } (Fin (r + 1)) F :=
  Matrix.of fun pair u => p pair.1.1 u * p pair.1.2 u

/-- Membership in `ker (hadamardPairMat p).mulVecLin` is equivalent to pairwise
    `diagPair c`-orthogonality of `p 0, ..., p r`. -/
lemma mem_ker_hadamardPairMat_iff {r : ℕ} {p : Fin (r + 1) → Fin (r + 1) → F}
    {c : Fin (r + 1) → F} :
    c ∈ LinearMap.ker (hadamardPairMat p).mulVecLin ↔
      ∀ m n : Fin (r + 1), m ≠ n → diagPair c (p m) (p n) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hker m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h := congr_fun hker ⟨(m, n), hlt⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hadamardPairMat,
        Matrix.of_apply, Pi.zero_apply] at h
      simp only [diagPair]
      convert h using 1
      refine Finset.sum_congr rfl fun u _ => by ring
    · have h := congr_fun hker ⟨(n, m), hgt⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hadamardPairMat,
        Matrix.of_apply, Pi.zero_apply] at h
      simp only [diagPair]
      convert h using 1
      refine Finset.sum_congr rfl fun u _ => by ring
  · intro horth
    ext ⟨⟨m, n⟩, hlt⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hadamardPairMat,
      Matrix.of_apply, Pi.zero_apply]
    have h := horth m n (ne_of_lt hlt)
    simp only [diagPair] at h
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => by ring

/-- **E3 Automatic Nowhere-Zero Theorem (All `r`, All Fields `F`)**:
    On any `(2r + 2)`-simplex-arc `E ∪ P` (i.e. `P` is invertible and no point `p m` lies in a
    proper coordinate subspace spanned by `≤ r` standard basis vectors), EVERY nonzero vector
    `c ∈ ker (hadamardPairMat p).mulVecLin` is **automatically nowhere-zero** (`∀ u, c u ≠ 0`). -/
theorem ker_hadamardPairMat_nowhere_zero_of_arc {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0)
    {c : Fin (r + 1) → F}
    (hc_ker : c ∈ LinearMap.ker (hadamardPairMat p).mulVecLin)
    (hc_ne : c ≠ 0) :
    ∀ u : Fin (r + 1), c u ≠ 0 := by
  classical
  have horth : ∀ m n : Fin (r + 1), m ≠ n → diagPair c (p m) (p n) = 0 :=
    mem_ker_hadamardPairMat_iff.mp hc_ker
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
  have hS_nonempty : S_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc_ne
    ext u
    by_contra hcu
    have : u ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
    rw [hemp] at this
    exact Finset.notMem_empty u this
  by_cases hiso : ∃ m₀ : Fin (r + 1), diagPair c (p m₀) (p m₀) = 0
  · -- Case 2: Some `p m₀` is isotropic for `diagPair c`.
    -- Then `L(v) := ∑ u, c u * p m₀ u * v u` is a nonzero linear functional vanishing on the basis `p`.
    rcases hiso with ⟨m₀, hm₀⟩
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
    let w : Fin (r + 1) → F := fun u => c u * p m₀ u
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congr_fun h0 u₁
      exact mul_ne_zero hcu₁ hpm₀_u₁ this
    let P : Matrix (Fin (r + 1)) (Fin (r + 1)) F := Matrix.of fun u j => p j u
    have hPt_w : Pᵀ.mulVec w = 0 := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, Matrix.of_apply, w,
        Pi.zero_apply]
      have hm : diagPair c (p m₀) (p m) = 0 := by
        by_cases heq : m₀ = m
        · subst heq; exact hm₀
        · exact horth m₀ m heq
      simp only [diagPair] at hm
      convert hm using 1
      refine Finset.sum_congr rfl fun u _ => by ring
    have hPt_unit : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP
    have hdet0 : Pᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hPt_w⟩
    exact isUnit_iff_ne_zero.mp hPt_unit hdet0
  · -- Case 1: Every `p m` is non-isotropic for `diagPair c`.
    push Not at hiso
    let q : Fin (r + 1) → (S_nz → F) := fun m u => p m u.1
    have hq_li : LinearIndependent F q := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum m₀
      have hpair : ∑ u : S_nz, c u.1 * (∑ m : Fin (r + 1), α m • q m) u * q m₀ u = 0 := by
        rw [hsum]; simp
      have hswap :
          (∑ u : S_nz, c u.1 * (∑ m : Fin (r + 1), α m • q m) u * q m₀ u) =
          ∑ m : Fin (r + 1), α m * diagPair c (p m) (p m₀) := by
        have hinner : ∀ m : Fin (r + 1),
            diagPair c (p m) (p m₀) = ∑ u : S_nz, c u.1 * p m u.1 * p m₀ u.1 := by
          intro m
          simp only [diagPair]
          rw [← Finset.sum_subset (Finset.subset_univ S_nz)]
          · exact (Finset.sum_attach S_nz (fun u => c u * p m u * p m₀ u)).symm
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
      have hsingle : (∑ m : Fin (r + 1), α m * diagPair c (p m) (p m₀)) =
          α m₀ * diagPair c (p m₀) (p m₀) := by
        refine Finset.sum_eq_single m₀ ?_ (fun h => absurd (Finset.mem_univ m₀) h)
        intro m _ hmm₀
        rw [horth m m₀ hmm₀, mul_zero]
      rw [hsingle] at hpair
      exact (mul_eq_zero.mp hpair).resolve_right (hiso m₀)
    have hle := hq_li.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_pi_fintype, Module.finrank_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hle
    omega

/-- **E3 Kernel Characterization**: Under the arc hypotheses, `GaleSelfDualGen r p` holds
    if and only if `ker (hadamardPairMat p).mulVecLin ≠ ⊥`. -/
theorem galeSelfDualGen_iff_ker_hadamardPairMat_nontrivial {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0) :
    GaleSelfDualGen r p ↔ LinearMap.ker (hadamardPairMat p).mulVecLin ≠ ⊥ := by
  constructor
  · intro hgale
    rw [galeSelfDualGen_iff_matrix_diag] at hgale
    rcases hgale with ⟨c, hc_nz, hoff⟩
    have hc_ker : c ∈ LinearMap.ker (hadamardPairMat p).mulVecLin := by
      rw [mem_ker_hadamardPairMat_iff]
      intro m n hmn
      have h := hoff m n hmn
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Matrix.of_apply] at h
      simp only [diagPair]
      convert h using 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte]; ring
      · intro w _ hwu; simp [hwu]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    intro hbot
    rw [hbot, Submodule.mem_bot] at hc_ker
    exact hc_nz 0 (congr_fun hc_ker 0)
  · intro hne
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hc_nz : ∀ u, c u ≠ 0 :=
      ker_hadamardPairMat_nowhere_zero_of_arc hP harc_sub hc_ker hc_ne
    have horth := mem_ker_hadamardPairMat_iff.mp hc_ker
    rw [galeSelfDualGen_iff_matrix_diag]
    refine ⟨c, hc_nz, fun m n hmn => ?_⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply]
    have h := horth m n hmn
    simp only [diagPair] at h
    convert h using 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]; ring
    · intro w _ hwu; simp [hwu]
    · intro hu; exact absurd (Finset.mem_univ u) hu

/-- **E3 Pure-Rank Gale Characterization**: Under the arc hypotheses, `GaleSelfDualGen r p` is
    EXACTLY equivalent to the pure matrix rank inequality `rank(H_pair(p)) ≤ r`! -/
theorem galeSelfDualGen_iff_rank_hadamardPairMat_le {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (hP : IsUnit (Matrix.of (fun u j => p j u)).det)
    (harc_sub : ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r → ∀ m : Fin (r + 1), ∃ u, u ∉ Z ∧ p m u ≠ 0) :
    GaleSelfDualGen r p ↔
      Module.finrank F (LinearMap.range (hadamardPairMat p).mulVecLin) ≤ r := by
  rw [galeSelfDualGen_iff_ker_hadamardPairMat_nontrivial hP harc_sub]
  have hrn := LinearMap.finrank_range_add_finrank_ker (hadamardPairMat p).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  constructor
  · intro hne
    have hpos : 0 < Module.finrank F (LinearMap.ker (hadamardPairMat p).mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        (let ⟨c, hc, hcn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; ⟨⟨c, hc⟩, by simpa using hcn⟩)
    omega
  · intro hle hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    omega

end E3AutomaticNowhereZero

/-! ## Section 2: E4 — Arbitrary-Dimension Two-Projection Cremona Gluing & MDS Reduction -/

section E4TwoProjectionGluing

variable {F : Type*} [Field F]

/-- Linear central projection from the `k`-th standard basis vector `e_k`, dropping coordinate `k`
    (`P^(r+1)(F) ⇢ P^r(F)`). -/
def dropCoord {r : ℕ} (k : Fin (r + 2)) (x : Fin (r + 2) → F) : Fin (r + 1) → F :=
  fun i => x (k.succAbove i)

/-- **E4 Core Algebraic Gluing Lemma (All `r ≥ 2`, Ambient Dimension `r + 1 ≥ 3`, All Fields `F`)**:
    Given `p₁, p₂ : Fin (r + 2) → F` with `p₁` injective, and two distinct coordinate indices
    `k₀ ≠ k₁`: if `cremonaInv (dropCoord k₀ p₂)` is an affine combination of `1` and
    `cremonaInv (dropCoord k₀ p₁)` AND `cremonaInv (dropCoord k₁ p₂)` is an affine combination
    of `1` and `cremonaInv (dropCoord k₁ p₁)`, then there exist global `α, β ∈ F` such that
    `cremonaInv p₂ u = α + β * cremonaInv p₁ u` for ALL `u : Fin (r + 2)`. -/
theorem two_projection_cremona_gluing {r : ℕ} (hr2 : 2 ≤ r)
    {p₁ p₂ : Fin (r + 2) → F}
    (hp₁_inj : Function.Injective p₁)
    {k₀ k₁ : Fin (r + 2)} (hk : k₀ ≠ k₁)
    (hproj₀ : ∃ α₀ β₀ : F, ∀ i : Fin (r + 1),
      cremonaInv (dropCoord k₀ p₂) i = α₀ + β₀ * cremonaInv (dropCoord k₀ p₁) i)
    (hproj₁ : ∃ α₁ β₁ : F, ∀ i : Fin (r + 1),
      cremonaInv (dropCoord k₁ p₂) i = α₁ + β₁ * cremonaInv (dropCoord k₁ p₁) i) :
    ∃ α β : F, ∀ u : Fin (r + 2), cremonaInv p₂ u = α + β * cremonaInv p₁ u := by
  rcases hproj₀ with ⟨α₀, β₀, h₀⟩
  rcases hproj₁ with ⟨α₁, β₁, h₁⟩
  have h0_u : ∀ u : Fin (r + 2), u ≠ k₀ → cremonaInv p₂ u = α₀ + β₀ * cremonaInv p₁ u := by
    intro u hu
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hu
    simpa [dropCoord, cremonaInv] using h₀ i
  have h1_u : ∀ u : Fin (r + 2), u ≠ k₁ → cremonaInv p₂ u = α₁ + β₁ * cremonaInv p₁ u := by
    intro u hu
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hu
    simpa [dropCoord, cremonaInv] using h₁ i
  let S : Finset (Fin (r + 2)) := (Finset.univ.erase k₀).erase k₁
  have hScard : 2 ≤ S.card := by
    have hk₁_mem : k₁ ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₁⟩
    rw [Finset.card_erase_of_mem hk₁_mem, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u₁, hu₁S, u₂, hu₂S, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hu₁_k₁ : u₁ ≠ k₁ := (Finset.mem_erase.mp hu₁S).1
  have hu₁_k₀ : u₁ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁S).2).1
  have hu₂_k₁ : u₂ ≠ k₁ := (Finset.mem_erase.mp hu₂S).1
  have hu₂_k₀ : u₂ ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu₂S).2).1
  have heq₁ : α₀ + β₀ * cremonaInv p₁ u₁ = α₁ + β₁ * cremonaInv p₁ u₁ :=
    (h0_u u₁ hu₁_k₀).symm.trans (h1_u u₁ hu₁_k₁)
  have heq₂ : α₀ + β₀ * cremonaInv p₁ u₂ = α₁ + β₁ * cremonaInv p₁ u₂ :=
    (h0_u u₂ hu₂_k₀).symm.trans (h1_u u₂ hu₂_k₁)
  have hdiff_x : cremonaInv p₁ u₁ - cremonaInv p₁ u₂ ≠ 0 := by
    intro h0
    have hinv : (p₁ u₁)⁻¹ = (p₁ u₂)⁻¹ := sub_eq_zero.mp h0
    have hEq : p₁ u₁ = p₁ u₂ := inv_injective hinv
    exact hu₁₂ (hp₁_inj hEq)
  have hβ_eq : β₀ = β₁ := by
    have hsub : (β₀ - β₁) * (cremonaInv p₁ u₁ - cremonaInv p₁ u₂) = 0 := by
      linear_combination heq₁ - heq₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff_x)
  have hα_eq : α₀ = α₁ := by
    subst hβ_eq
    linear_combination heq₁
  refine ⟨α₀, β₀, fun u => ?_⟩
  by_cases hu : u = k₀
  · rw [hu, h1_u k₀ hk, hα_eq, hβ_eq]
  · exact h0_u u hu

/-- **E4 Local `((r + 1) + 4)`-Arc Two-Projection RNC Gluing Theorem (All `r ≥ 2`, All Fields `F`)**:
    If a simplex-normalized `((r + 1) + 4)`-arc `T = {e_0, ..., e_{r+1}, p₀, p₁, p₂}` in
    `P^(r+1)(F)` has two coordinate projections `dropCoord k₀` and `dropCoord k₁` (`k₀ ≠ k₁`)
    that both lie on `RNC_r`, then `T` itself lies on `RNC_{r+1}` (`OnRNCOn T v`). -/
theorem two_projection_onRNC_implies_r_plus_4_onRNC {X : Type*} [DecidableEq X]
    {r : ℕ} (hr2 : 2 ≤ r)
    {T : Finset X} {v : X → (Fin (r + 2) → F)}
    (e : Fin (r + 2) → X) (p₀ p₁ p₂ : X)
    (he_mem : ∀ k, e k ∈ T) (hp₀_mem : p₀ ∈ T) (hp₁_mem : p₁ ∈ T) (hp₂_mem : p₂ ∈ T)
    (he_inj : Function.Injective e)
    (hp₀_ne_e : ∀ k, p₀ ≠ e k) (hp₁_ne_e : ∀ k, p₁ ≠ e k) (hp₂_ne_e : ∀ k, p₂ ≠ e k)
    (he_std : ∀ k, ∃ c : F, c ≠ 0 ∧ v (e k) = c • stdBasisVec (r + 1) k)
    (hp₀ : v p₀ = allOnesVec (r + 1))
    (hp₁_nz : ∀ u, v p₁ u ≠ 0) (hp₂_nz : ∀ u, v p₂ u ≠ 0)
    (hp₁_inj : Function.Injective (v p₁))
    (hT_sub : ∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂)
    {k₀ k₁ : Fin (r + 2)} (hk : k₀ ≠ k₁)
    (hrnc₀ : OnRNCOn (T.erase (e k₀)) (fun x => dropCoord k₀ (v x)))
    (hrnc₁ : OnRNCOn (T.erase (e k₁)) (fun x => dropCoord k₁ (v x))) :
    OnRNCOn T v := by
  have hextract : ∀ k : Fin (r + 2),
      OnRNCOn (T.erase (e k)) (fun x => dropCoord k (v x)) →
      ∃ α β : F, ∀ i : Fin (r + 1),
        cremonaInv (dropCoord k (v p₂)) i = α + β * cremonaInv (dropCoord k (v p₁)) i := by
    intro k hrnc_k
    let e' : Fin (r + 1) → X := fun i => e (k.succAbove i)
    have he'_mem : ∀ i, e' i ∈ T.erase (e k) := fun i =>
      Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne k i (he_inj h), he_mem _⟩
    have hp₀'_mem : p₀ ∈ T.erase (e k) := Finset.mem_erase.mpr ⟨hp₀_ne_e k, hp₀_mem⟩
    have hp₁'_mem : p₁ ∈ T.erase (e k) := Finset.mem_erase.mpr ⟨hp₁_ne_e k, hp₁_mem⟩
    have hp₂'_mem : p₂ ∈ T.erase (e k) := Finset.mem_erase.mpr ⟨hp₂_ne_e k, hp₂_mem⟩
    have he'_std : ∀ i, ∃ c : F, c ≠ 0 ∧ dropCoord k (v (e' i)) = c • stdBasisVec r i := by
      intro i
      rcases he_std (k.succAbove i) with ⟨c, hc, hEq⟩
      refine ⟨c, hc, ?_⟩
      ext j
      simp only [dropCoord, e', hEq, Pi.smul_apply, smul_eq_mul, stdBasisVec, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : k.succAbove j ≠ k.succAbove i := fun h => hji (Fin.succAbove_right_injective h)
        simp [hji, hne]
    have hp₀'_ones : ∃ c : F, c ≠ 0 ∧ dropCoord k (v p₀) = c • allOnesVec r := by
      refine ⟨1, one_ne_zero, ?_⟩
      ext j; simp [dropCoord, hp₀, allOnesVec]
    obtain ⟨a, _ha_inj, ha_col⟩ :=
      onRNC_implies_cremona_collinear (by omega : 1 ≤ r) e' p₀
        he'_mem hp₀'_mem he'_std hp₀'_ones hrnc_k
    obtain ⟨s₁, t₁, hcol₁⟩ := ha_col p₁ hp₁'_mem (fun i => hp₁_nz _)
    obtain ⟨s₂, t₂, hcol₂⟩ := ha_col p₂ hp₂'_mem (fun i => hp₂_nz _)
    have ht₁_ne : t₁ ≠ 0 := by
      intro ht0
      have h01 : (⟨0, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; simp at this
      have heq0 := hcol₁ ⟨0, by omega⟩
      have heq1 := hcol₁ ⟨1, by omega⟩
      rw [ht0, zero_mul, add_zero] at heq0 heq1
      have hinv : (dropCoord k (v p₁) ⟨0, by omega⟩)⁻¹ =
          (dropCoord k (v p₁) ⟨1, by omega⟩)⁻¹ := heq0.trans heq1.symm
      have hvp := inv_injective hinv
      exact h01 (Fin.succAbove_right_injective (hp₁_inj hvp))
    refine ⟨s₂ - t₂ * t₁⁻¹ * s₁, t₂ * t₁⁻¹, fun i => ?_⟩
    have h1 := hcol₁ i
    have h2 := hcol₂ i
    have ha_val : a i = t₁⁻¹ * (cremonaInv (dropCoord k (v p₁)) i - s₁) := by
      have : t₁ * a i = cremonaInv (dropCoord k (v p₁)) i - s₁ := by linear_combination -h1
      rw [← this, inv_mul_cancel_left₀ ht₁_ne]
    rw [h2, ha_val]; ring
  obtain ⟨α, β, hglob⟩ := two_projection_cremona_gluing hr2 hp₁_inj hk
    (hextract k₀ hrnc₀) (hextract k₁ hrnc₁)
  have hcrem_inj : Function.Injective (cremonaInv (v p₁)) := by
    intro u₁ u₂ h
    exact hp₁_inj (inv_injective h)
  refine cremona_collinear_implies_onRNC e p₀ he_std ⟨1, one_ne_zero, by simp [hp₀]⟩ hcrem_inj ?_
  intro x hx hxe hxp₀
  rcases hT_sub x hx with ⟨k, rfl⟩ | rfl | rfl | rfl
  · exact absurd rfl (hxe k)
  · exact absurd rfl hxp₀
  · exact ⟨hp₁_nz, 0, 1, fun i => by ring⟩
  · exact ⟨hp₂_nz, α, β, hglob⟩

/-- **E4 End-to-End Finite-Field MDS Induction Step (`r → r + 1`, All `r ≥ 2`, Any Finite Field `F`)**:
    If an arc `S` in `P^(r+1)(F)` (`|S| ≥ (r + 1) + 4`) has the property that every
    `((r + 1) + 4)`-subarc `T ⊆ S` (in simplex-normalized coordinates) has two coordinate
    projections `dropCoord k₀, dropCoord k₁` lying on `RNC_r`, then
    `S.card ≤ Fintype.card F + 1`. -/
theorem two_projection_mds_induction_step {X : Type*} [LinearOrder X] [Fintype F]
    {r : ℕ} (hr2 : 2 ≤ r)
    {S : Finset X} {v : X → (Fin (r + 2) → F)}
    (hv : IsArcOn S v) (hScard : (r + 1) + 4 ≤ S.card)
    (hlocal : ∀ T : Finset X, T ⊆ S → T.card = (r + 1) + 4 →
      ∃ M : Matrix (Fin (r + 2)) (Fin (r + 2)) F, IsUnit M.det ∧
        ∃ (e : Fin (r + 2) → X) (p₀ p₁ p₂ : X),
          (∀ k, e k ∈ T) ∧ p₀ ∈ T ∧ p₁ ∈ T ∧ p₂ ∈ T ∧
          Function.Injective e ∧
          (∀ k, p₀ ≠ e k) ∧ (∀ k, p₁ ≠ e k) ∧ (∀ k, p₂ ≠ e k) ∧
          (∀ k, ∃ c : F, c ≠ 0 ∧ M.mulVec (v (e k)) = c • stdBasisVec (r + 1) k) ∧
          M.mulVec (v p₀) = allOnesVec (r + 1) ∧
          (∀ u, M.mulVec (v p₁) u ≠ 0) ∧
          (∀ u, M.mulVec (v p₂) u ≠ 0) ∧
          Function.Injective (M.mulVec (v p₁)) ∧
          (∀ x ∈ T, (∃ k, x = e k) ∨ x = p₀ ∨ x = p₁ ∨ x = p₂) ∧
          ∃ (k₀ k₁ : Fin (r + 2)), k₀ ≠ k₁ ∧
            OnRNCOn (T.erase (e k₀)) (fun x => dropCoord k₀ (M.mulVec (v x))) ∧
            OnRNCOn (T.erase (e k₁)) (fun x => dropCoord k₁ (M.mulVec (v x)))) :
    S.card ≤ Fintype.card F + 1 := by
  refine local_rnc_implies_mds_bound (by omega : 2 ≤ r + 1) hv hScard (fun T hTS hTcard => ?_)
  rcases hlocal T hTS hTcard with
    ⟨M, hM, e, p₀, p₁, p₂, he_mem, hp₀_mem, hp₁_mem, hp₂_mem, he_inj,
      hp₀_ne_e, hp₁_ne_e, hp₂_ne_e, he_std, hp₀, hp₁_nz, hp₂_nz, hp₁_inj, hT_sub,
      k₀, k₁, hk, hrnc₀, hrnc₁⟩
  have hRNC_M : OnRNCOn T (fun x => M.mulVec (v x)) :=
    two_projection_onRNC_implies_r_plus_4_onRNC hr2 e p₀ p₁ p₂
      he_mem hp₀_mem hp₁_mem hp₂_mem he_inj hp₀_ne_e hp₁_ne_e hp₂_ne_e
      he_std hp₀ hp₁_nz hp₂_nz hp₁_inj hT_sub hk hrnc₀ hrnc₁
  rcases hRNC_M with ⟨N, hN, hN_pts⟩
  refine ⟨M⁻¹ * N, ?_, fun x hx => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hM.ringInverse.mul hN
  · rcases hN_pts x hx with ⟨st, c, hst, hc, hEq⟩
    refine ⟨st, c, hst, hc, ?_⟩
    have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
    calc v x = (1 : Matrix (Fin (r + 2)) (Fin (r + 2)) F).mulVec (v x) := by simp
      _ = (M⁻¹ * M).mulVec (v x) := by rw [hM_inv]
      _ = M⁻¹.mulVec (M.mulVec (v x)) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec (c • N.mulVec (veroneseVec (r + 1) st)) := by dsimp only at hEq; rw [hEq]
      _ = c • (M⁻¹ * N).mulVec (veroneseVec (r + 1) st) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]

end E4TwoProjectionGluing

/-! ## Section 3: E5 — Base-`p` Lucas Dominance Poset, Closed-Form Optimal Chain & Strong Duality -/

section E5LucasPosetOptimalChain

/-- Base-`p` digitwise dominance relation: `digitDom p a b` holds iff every base-`p` digit of `a`
    is `≤` the corresponding base-`p` digit of `b`. -/
def digitDom (p a b : ℕ) : Prop :=
  ∀ k : ℕ, (a / p ^ k) % p ≤ (b / p ^ k) % p

lemma digitDom_refl (p a : ℕ) : digitDom p a a := fun _ => le_rfl

lemma digitDom_trans {p a b c : ℕ} (hab : digitDom p a b) (hbc : digitDom p b c) :
    digitDom p a c := fun k => le_trans (hab k) (hbc k)

lemma digitDom_step {p a b : ℕ} (hab : digitDom p a b) :
    a % p ≤ b % p ∧ digitDom p (a / p) (b / p) := by
  refine ⟨by simpa using hab 0, fun k => ?_⟩
  have h := hab (k + 1)
  rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h

lemma digitDom_of_step {p a b : ℕ} (hmod : a % p ≤ b % p) (hdiv : digitDom p (a / p) (b / p)) :
    digitDom p a b := by
  intro k
  cases k with
  | zero => simpa using hmod
  | succ k =>
    have h := hdiv k
    rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

lemma digitDom_le {p : ℕ} (hp : 2 ≤ p) : ∀ {a b : ℕ}, digitDom p a b → a ≤ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    by_cases ha : a = 0
    · omega
    · obtain ⟨hmod, hdiv⟩ := digitDom_step hab
      have hlt : a / p < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hdiv_le : a / p ≤ b / p := ih (a / p) hlt hdiv
      have hmul : p * (a / p) ≤ p * (b / p) := Nat.mul_le_mul_left p hdiv_le
      have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
      have h2 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
      omega

lemma digitDom_antisymm {p : ℕ} (hp : 2 ≤ p) {a b : ℕ}
    (hab : digitDom p a b) (hba : digitDom p b a) : a = b :=
  le_antisymm (digitDom_le hp hab) (digitDom_le hp hba)

/-- **Exact Lucas Poset Characterization**: For any prime `p` and `a, b : ℕ`,
    `¬ (p ∣ Nat.choose b a) ↔ digitDom p a b`. -/
theorem lucas_choose_not_dvd_iff_digitDom {p : ℕ} (hp : p.Prime) :
    ∀ {a b : ℕ}, ¬ (p ∣ Nat.choose b a) ↔ digitDom p a b := by
  have : Fact p.Prime := ⟨hp⟩
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha
      simp only [Nat.choose_zero_right, digitDom]
      refine ⟨fun _ k => by simp, fun _ h => ?_⟩
      exact hp.not_dvd_one h
    · have hlt : a / p < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) hp.one_lt
      have hmod_eq : Nat.choose b a ≡
          Nat.choose (b % p) (a % p) * Nat.choose (b / p) (a / p) [MOD p] :=
        Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := b) (k := a) (p := p)
      have hlucas : (Nat.choose b a : ZMod p) =
          (Nat.choose (b / p) (a / p) : ZMod p) * (Nat.choose (b % p) (a % p) : ZMod p) := by
        have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_eq
        rw [Nat.cast_mul, mul_comm] at h
        exact h
      have hdvd_iff : ¬ (p ∣ Nat.choose b a) ↔
          ¬ (p ∣ Nat.choose (b / p) (a / p)) ∧ ¬ (p ∣ Nat.choose (b % p) (a % p)) := by
        rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
          hlucas]
        exact mul_ne_zero_iff
      have hsmall : ¬ (p ∣ Nat.choose (b % p) (a % p)) ↔ a % p ≤ b % p := by
        constructor
        · intro hndvd
          by_contra hgt
          push Not at hgt
          rw [Nat.choose_eq_zero_of_lt hgt] at hndvd
          exact hndvd (dvd_zero p)
        · intro hle hdvd
          have hfact : p ∣ (b % p).factorial := by
            have hmul := Nat.choose_mul_factorial_mul_factorial hle
            have : p ∣ Nat.choose (b % p) (a % p) * (a % p).factorial * (b % p - a % p).factorial :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
            rwa [hmul] at this
          have hle_b : p ≤ b % p := (hp.dvd_factorial).mp hfact
          exact not_le_of_gt (Nat.mod_lt b hp.pos) hle_b
      rw [hdvd_iff, ih (a / p) hlt, hsmall]
      exact ⟨fun ⟨hd, hm⟩ => digitDom_of_step hm hd, fun h => ⟨(digitDom_step h).2, (digitDom_step h).1⟩⟩

/-- Base-`p` sum of digits of `n`. -/
def digitSum (p n : ℕ) : ℕ :=
  (Nat.digits p n).sum

lemma digitSum_zero (p : ℕ) : digitSum p 0 = 0 := by
  simp [digitSum]

lemma digitSum_step {p n : ℕ} (hp : 2 ≤ p) (hn : n ≠ 0) :
    digitSum p n = n % p + digitSum p (n / p) := by
  simp only [digitSum]
  rw [Nat.digits_def' (by omega : 1 < p) (Nat.pos_of_ne_zero hn), List.sum_cons]

lemma digitSum_pos_of_ne_zero {p : ℕ} (hp : 2 ≤ p) :
    ∀ {b : ℕ}, b ≠ 0 → 0 < digitSum p b := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb
    rw [digitSum_step hp hb]
    by_cases hbm : b % p = 0
    · have hbd : b / p ≠ 0 := by
        have h1 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
        intro h0; rw [h0, hbm] at h1; simp at h1; exact hb h1
      have hlt : b / p < b := Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by omega)
      have := ih (b / p) hlt hbd
      omega
    · omega

/-- Strict monotonicity of `digitSum` along `digitDom`: `a <_p b → digitSum p a < digitSum p b`. -/
theorem digitSum_lt_of_digitDom_ne {p : ℕ} (hp : 2 ≤ p) :
    ∀ {a b : ℕ}, digitDom p a b → a ≠ b → digitSum p a < digitSum p b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab hne
    by_cases ha : a = 0
    · subst ha
      rw [digitSum_zero]
      exact digitSum_pos_of_ne_zero hp hne.symm
    · have hb : b ≠ 0 := by
        intro hb0; subst hb0
        have := digitDom_le hp hab; omega
      obtain ⟨hmod, hdiv⟩ := digitDom_step hab
      rw [digitSum_step hp ha, digitSum_step hp hb]
      have hlt : a / p < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      by_cases hdeq : a / p = b / p
      · have hmlt : a % p < b % p := by
          have : a % p ≠ b % p := by
            intro hm
            apply hne
            have h1 : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
            have h2 : b = p * (b / p) + b % p := (Nat.div_add_mod b p).symm
            rw [hdeq, hm] at h1
            exact h1.trans h2.symm
          omega
        rw [hdeq]; omega
      · have := ih (a / p) hlt hdiv hdeq
        omega

/-- **Closed-Form E5 Optimal Chain Element**:
    `optChainElem p k = ((k % (p - 1)) + 1) * p ^ (k / (p - 1)) - 1`, the unique smallest
    non-negative integer whose base-`p` digit sum equals `k`. -/
def optChainElem (p k : ℕ) : ℕ :=
  (k % (p - 1) + 1) * p ^ (k / (p - 1)) - 1

lemma optChainElem_div_mod {p k : ℕ} (hp : 2 ≤ p) (hk : p - 1 ≤ k) :
    optChainElem p k % p = p - 1 ∧ optChainElem p k / p = optChainElem p (k - (p - 1)) := by
  have hp1 : 0 < p - 1 := by omega
  have hq_pos : 1 ≤ k / (p - 1) := Nat.div_pos hk hp1
  set q := k / (p - 1)
  set u := k % (p - 1)
  have hq_eq : q = (q - 1) + 1 := by omega
  have hpow : p ^ q = p ^ (q - 1) * p := by
    conv_lhs => rw [hq_eq, pow_succ]
  have hpos : 1 ≤ (u + 1) * p ^ (q - 1) :=
    Nat.mul_pos (Nat.succ_pos u) (Nat.pow_pos (by omega : 0 < p))
  have hpos2 : 1 ≤ (u + 1) * (p ^ (q - 1) * p) :=
    Nat.mul_pos (Nat.succ_pos u) (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hval : optChainElem p k =
      p * ((u + 1) * p ^ (q - 1) - 1) + (p - 1) := by
    change (u + 1) * p ^ q - 1 = p * ((u + 1) * p ^ (q - 1) - 1) + (p - 1)
    rw [hpow]
    zify [hpos, hpos2, show 1 ≤ p by omega]
    ring
  have hsub_mod : (k - (p - 1)) % (p - 1) = u := by
    have h : k = (k - (p - 1)) + (p - 1) := by omega
    conv_rhs => unfold u; rw [h, Nat.add_mod_right]
  have hsub_div : (k - (p - 1)) / (p - 1) = q - 1 := by
    have h : k = (k - (p - 1)) + (p - 1) := by omega
    have h1 : q = (k - (p - 1)) / (p - 1) + 1 := by
      unfold q; conv_lhs => rw [h]
      rw [Nat.add_div_right _ hp1]
    omega
  rw [hval]
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega), add_zero]
    unfold optChainElem
    rw [hsub_mod, hsub_div]

/-- `digitSum p (optChainElem p k) = k` for all `2 ≤ p` and `k : ℕ`. -/
theorem digitSum_optChainElem {p : ℕ} (hp : 2 ≤ p) :
    ∀ k : ℕ, digitSum p (optChainElem p k) = k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < p - 1
    · have hdiv : k / (p - 1) = 0 := Nat.div_eq_of_lt hk
      have hmod : k % (p - 1) = k := Nat.mod_eq_of_lt hk
      have heq : optChainElem p k = k := by
        unfold optChainElem; rw [hdiv, hmod]; simp
      rw [heq]
      by_cases hk0 : k = 0
      · subst hk0; exact digitSum_zero p
      · rw [digitSum_step hp hk0, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega),
          digitSum_zero, add_zero]
    · push Not at hk
      obtain ⟨hmod, hdiv⟩ := optChainElem_div_mod hp hk
      have hne : optChainElem p k ≠ 0 := by
        intro h0; rw [h0] at hmod; simp at hmod; omega
      rw [digitSum_step hp hne, hmod, hdiv, ih (k - (p - 1)) (by omega)]
      omega

/-- **Uniqueness of Minimum**: For any `2 ≤ p` and any `x : ℕ`, `optChainElem p (digitSum p x) ≤ x`. -/
theorem optChainElem_le_of_digitSum_eq {p : ℕ} (hp : 2 ≤ p) :
    ∀ x : ℕ, optChainElem p (digitSum p x) ≤ x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx
      simp [digitSum_zero, optChainElem]
    · rw [digitSum_step hp hx]
      set k := x % p + digitSum p (x / p)
      have hlt_x : x / p < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by omega)
      have hih : optChainElem p (digitSum p (x / p)) ≤ x / p := ih (x / p) hlt_x
      have hx_eq : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
      by_cases hk : k < p - 1
      · have hdiv : k / (p - 1) = 0 := Nat.div_eq_of_lt hk
        have hmod : k % (p - 1) = k := Nat.mod_eq_of_lt hk
        have hopt : optChainElem p k = k := by
          unfold optChainElem; rw [hdiv, hmod]; simp
        rw [hopt]
        have hle_ds : digitSum p (x / p) ≤ x / p := by
          have h1 : digitSum p (x / p) < p - 1 := by omega
          have h2 : optChainElem p (digitSum p (x / p)) = digitSum p (x / p) := by
            unfold optChainElem
            rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]; simp
          omega
        have hpx : x / p ≤ p * (x / p) := Nat.le_mul_of_pos_left (x / p) (by omega)
        omega
      · push Not at hk
        obtain ⟨hmod_opt, hdiv_opt⟩ := optChainElem_div_mod hp hk
        have hopt_eq : optChainElem p k = p * optChainElem p (k - (p - 1)) + (p - 1) := by
          have := (Nat.div_add_mod (optChainElem p k) p).symm
          rw [hdiv_opt, hmod_opt] at this
          exact this
        have hxm : x % p ≤ p - 1 := by
          have := Nat.mod_lt x (by omega : 0 < p); omega
        have hk_sub_le : k - (p - 1) ≤ digitSum p (x / p) := by omega
        have hmono_le : ∀ a b : ℕ, a ≤ b → optChainElem p a ≤ optChainElem p b := by
          intro a b hab
          have hsucc : ∀ n : ℕ, optChainElem p n ≤ optChainElem p (n + 1) := by
            intro n
            unfold optChainElem
            by_cases hm : n % (p - 1) + 1 < p - 1
            · have hd : (n + 1) / (p - 1) = n / (p - 1) := by
                have h1 : n + 1 = (p - 1) * (n / (p - 1)) + (n % (p - 1) + 1) := by
                  have := Nat.div_add_mod n (p - 1); omega
                conv_lhs => rw [h1]
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hm, add_zero]
              have hmd : (n + 1) % (p - 1) = n % (p - 1) + 1 := by
                have h1 : n + 1 = (p - 1) * (n / (p - 1)) + (n % (p - 1) + 1) := by
                  have := Nat.div_add_mod n (p - 1); omega
                conv_lhs => rw [h1]
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
              rw [hd, hmd]
              have : (n % (p - 1) + 1) * p ^ (n / (p - 1)) ≤
                  (n % (p - 1) + 1 + 1) * p ^ (n / (p - 1)) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · have hm_eq : n % (p - 1) + 1 = p - 1 := by
                have := Nat.mod_lt n (by omega : 0 < p - 1); omega
              have h1 : n + 1 = (p - 1) * (n / (p - 1) + 1) := by
                have hdm := Nat.div_add_mod n (p - 1)
                rw [Nat.mul_add, mul_one]; omega
              have hd : (n + 1) / (p - 1) = n / (p - 1) + 1 := by
                rw [h1, Nat.mul_div_right _ (by omega)]
              have hmd : (n + 1) % (p - 1) = 0 := by
                rw [h1, Nat.mul_mod_right]
              rw [hd, hmd, hm_eq, pow_succ]
              have hle_p : (p - 1) * p ^ (n / (p - 1)) ≤ p ^ (n / (p - 1)) * p := by
                rw [mul_comm (p ^ (n / (p - 1))) p]
                exact Nat.mul_le_mul_right _ (by omega)
              omega
          induction hab with
          | refl => exact le_rfl
          | step _ ih' => exact le_trans ih' (hsucc _)
        by_cases hxm_eq : x % p = p - 1
        · have hk_eq : k - (p - 1) = digitSum p (x / p) := by omega
          have hmul : p * optChainElem p (digitSum p (x / p)) ≤ p * (x / p) :=
            Nat.mul_le_mul_left p hih
          rw [hopt_eq, hk_eq]
          conv_rhs => rw [hx_eq, hxm_eq]
          omega
        · have hk_lt : k - (p - 1) < digitSum p (x / p) := by omega
          have hstrict : optChainElem p (k - (p - 1)) < optChainElem p (digitSum p (x / p)) := by
            by_contra hge
            push Not at hge
            have heq := le_antisymm (hmono_le _ _ hk_sub_le) hge
            have hds := congr_arg (digitSum p) heq
            rw [digitSum_optChainElem hp, digitSum_optChainElem hp] at hds
            omega
          have hstep_le : optChainElem p (k - (p - 1)) + 1 ≤ x / p := by omega
          have hmul : p * (optChainElem p (k - (p - 1)) + 1) ≤ p * (x / p) :=
            Nat.mul_le_mul_left p hstep_le
          rw [Nat.mul_add, mul_one] at hmul
          rw [hopt_eq, hx_eq]
          omega

/-- **Strict Chain Property**: `optChainElem p k` is `digitDom p`-monotone in `k`. -/
theorem optChainElem_digitDom_mono {p : ℕ} (hp : 2 ≤ p) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → digitDom p (optChainElem p k₁) (optChainElem p k₂) := by
  have hstep : ∀ k : ℕ, digitDom p (optChainElem p k) (optChainElem p (k + 1)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk : k + 1 < p - 1
      · have h1 : optChainElem p k = k := by
          unfold optChainElem
          rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
        have h2 : optChainElem p (k + 1) = k + 1 := by
          unfold optChainElem
          rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; simp
        rw [h1, h2]
        refine digitDom_of_step ?_ ?_
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
          exact digitDom_refl p 0
      · by_cases hk0 : k < p - 1
        · have h1 : optChainElem p k = k := by
            unfold optChainElem
            rw [Nat.div_eq_of_lt hk0, Nat.mod_eq_of_lt hk0]; simp
          have h2 : optChainElem p (k + 1) = p - 1 := by
            have hk1 : k + 1 = p - 1 := by omega
            rw [hk1]
            unfold optChainElem
            rw [Nat.div_self (by omega), Nat.mod_self]; simp
          rw [h1, h2]
          refine digitDom_of_step ?_ ?_
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
            exact digitDom_refl p 0
        · push Not at hk0
          obtain ⟨hm1, hd1⟩ := optChainElem_div_mod hp hk0
          obtain ⟨hm2, hd2⟩ := optChainElem_div_mod hp (by omega : p - 1 ≤ k + 1)
          refine digitDom_of_step (by rw [hm1, hm2]) ?_
          rw [hd1, hd2]
          have hsub : k + 1 - (p - 1) = (k - (p - 1)) + 1 := by omega
          rw [hsub]
          exact ih (k - (p - 1)) (by omega)
  intro k₁ k₂ hle
  induction hle with
  | refl => exact digitDom_refl p _
  | step _ ih => exact digitDom_trans ih (hstep _)

/-- **E5 Main Theorem (Closed-Form Optimal Chain & Zero-Gap Antichain Strong Duality)**:
    For ANY `p ≥ 2`, ANY `m ≥ 1`, ANY non-increasing weight `f : ℕ → ℕ`
    (corresponding to non-decreasing tier weights `w_j = f (m - 1 - j)`), and
    `K = max_{x < m} digitSum p x`:
    1. Every pairwise `digitDom p`-comparable subset (chain) `C ⊆ range m` satisfies
       `∑ x ∈ C, f x ≤ ∑ k ∈ range (K + 1), f (optChainElem p k)`.
    2. The explicit closed-form chain `C* := (range (K + 1)).image (optChainElem p)` lies in
       `range m`, is pairwise `digitDom p`-comparable, has cardinality `K + 1`, and achieves
       **exact equality** `∑ x ∈ C*, f x = ∑ k ∈ range (K + 1), f (optChainElem p k)`. -/
theorem e5_optimal_chain_strong_duality {p m : ℕ} (hp : 2 ≤ p)
    (f : ℕ → ℕ) (hf_anti : ∀ a b, a ≤ b → f b ≤ f a)
    (K : ℕ) (hK_max : ∀ x < m, digitSum p x ≤ K)
    (hK_att : ∃ x < m, digitSum p x = K) :
    let Cstar : Finset ℕ := (Finset.range (K + 1)).image (optChainElem p)
    (∀ C ⊆ Finset.range m,
      (∀ x ∈ C, ∀ y ∈ C, digitDom p x y ∨ digitDom p y x) →
      ∑ x ∈ C, f x ≤ ∑ k ∈ Finset.range (K + 1), f (optChainElem p k)) ∧
    Cstar ⊆ Finset.range m ∧
    (∀ x ∈ Cstar, ∀ y ∈ Cstar, digitDom p x y ∨ digitDom p y x) ∧
    Cstar.card = K + 1 ∧
    ∑ x ∈ Cstar, f x = ∑ k ∈ Finset.range (K + 1), f (optChainElem p k) := by
  intro Cstar
  have hopt_inj : Function.Injective (optChainElem p) := by
    intro k₁ k₂ h
    have hds := congr_arg (digitSum p) h
    rwa [digitSum_optChainElem hp, digitSum_optChainElem hp] at hds
  have hCstar_sub : Cstar ⊆ Finset.range m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    rcases hK_att with ⟨xK, hxK_lt, hxK_ds⟩
    have hdom : digitDom p (optChainElem p k) (optChainElem p K) :=
      optChainElem_digitDom_mono hp (by omega)
    have hle1 : optChainElem p k ≤ optChainElem p K := digitDom_le hp hdom
    have hle2 : optChainElem p K ≤ xK := by
      rw [← hxK_ds]; exact optChainElem_le_of_digitSum_eq hp xK
    omega
  refine ⟨?_, hCstar_sub, ?_, ?_, ?_⟩
  · -- Part 1: Antichain dual upper bound for ANY chain `C ⊆ range m`
    intro C hCsub hCchain
    have hinjOn : Set.InjOn (digitSum p) C := by
      intro x hx y hy hds
      by_contra hne
      rcases hCchain x hx y hy with hxy | hyx
      · exact absurd hds (ne_of_lt (digitSum_lt_of_digitDom_ne hp hxy hne))
      · exact absurd hds.symm (ne_of_lt (digitSum_lt_of_digitDom_ne hp hyx (Ne.symm hne)))
    have himg_sub : C.image (digitSum p) ⊆ Finset.range (K + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hxC, rfl⟩
      rw [Finset.mem_range]
      have hx_lt : x < m := Finset.mem_range.mp (hCsub hxC)
      have := hK_max x hx_lt
      omega
    calc ∑ x ∈ C, f x
        ≤ ∑ x ∈ C, f (optChainElem p (digitSum p x)) := by
          refine Finset.sum_le_sum fun x _ => hf_anti _ _ (optChainElem_le_of_digitSum_eq hp x)
      _ = ∑ k ∈ C.image (digitSum p), f (optChainElem p k) := by
          rw [Finset.sum_image (fun x hx y hy h => hinjOn hx hy h)]
      _ ≤ ∑ k ∈ Finset.range (K + 1), f (optChainElem p k) :=
          Finset.sum_le_sum_of_subset himg_sub
  · -- Part 2: `Cstar` is a chain
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨k₂, _, rfl⟩
    rcases le_total k₁ k₂ with hle | hle
    · exact Or.inl (optChainElem_digitDom_mono hp hle)
    · exact Or.inr (optChainElem_digitDom_mono hp hle)
  · -- Part 3: `Cstar.card = K + 1`
    rw [Finset.card_image_of_injective _ hopt_inj, Finset.card_range]
  · -- Part 4: Exact equality `∑ x ∈ Cstar, f x = ∑ k ∈ range (K + 1), f (optChainElem p k)`
    rw [Finset.sum_image (fun _ _ _ _ h => hopt_inj h)]

end E5LucasPosetOptimalChain

end FiniteFieldFermat.Stage13
