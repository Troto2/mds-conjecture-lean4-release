import Mathlib

/-!
# Stage 42: Rank-3 Hermitian/Frobenius Curves and Multi-Twist Intersection Arc Caps on 𝔽_{p^h} (h ≥ 3)

This module generalizes Stage 39's rank-2 `(1, σ)`-twisted pencil planar arc cap (`|A| ≤ 2(q₀ + 1)`)
in two complementary elementary algebraic directions:

1. **Nondegenerate (Rank-3) Hermitian / Frobenius Curves**:
   - Congruence invariance (`twisted_bilinear_congruence`).
   - Pure cross-product / BAC-CAB proof of rank-3 Hermitian polar-line tangent uniqueness
     (`rank3_hermitian_polar_line_tangent_uniqueness`, zero dimension theory).
   - Universal base-`q₀` monomial-independence cap for ANY nondegenerate conic intersecting ANY
     nonzero `(1, σ)`-curve of rank 1, 2, or 3 (`projective_conic_twisted_curve_cap`, `≤ 2(q₀ + 1)`).
   - Elementary line-section degree cap (`line_twisted_curve_section_cap`, `≤ q₀ + 1`).

2. **Multi-Twist Intersections and Odd-Degree Extension Collapse on `𝔽_{p^h}` (`h ≥ 3`)**:
   - Frobenius-transpose twist duality (`frobenius_transpose_twist_duality` and
     `cubic_extension_twist_duality`): on `𝔽_{p^h}`, every `(1, σ^{h-k})`-curve equals the
     `(1, σ^k)`-curve with matrix `σ^k(M)^T`.
   - General cross-product quadratic elimination for two `(1, σ)`-curves
     (`two_twisted_curves_cross_product_elimination`).
   - Multi-twist pencil GCD cap (`multi_twist_pencil_gcd_arc_cap`, `|A| ≤ 2 · gcd(q₁ + 1, q₂ + 1)`)
     and universal constant-4 cap for consecutive Frobenius twists `(q₀, q₀²)` with `q₀ ≥ 1`
     (`multi_twist_consecutive_frobenius_universal_four_cap`, `|A| ≤ 4`).
   - Odd-degree extension collapse (`odd_degree_extension_twisted_pencil_universal_four_cap`):
     since `(q₀ + 1) ∣ (q₀^(2m+1) + 1)`, even a single `(1, σ)`-pencil over `𝔽_{q₀^(2m+1)}`
     forces `y^2 = c^K` and hence `|A| ≤ 4`.
   - Two linearly independent diagonal rank-3 `(1, σ)`-curves (`two_diagonal_rank3_curves_arc_cap`)
     and dual-twist `(1, σ) ∩ (1, σ²)` diagonal rank-3 curves on `𝔽_{p^3}`
     (`cubic_extension_dual_twist_diagonal_arc_cap`).
   - Exact Artin–Schreier–Hermitian multi-twist rigidity on `𝔽_{p^3}`
     (`artin_schreier_cubic_dual_twist_rigidity`, intersection collapses to `{(0, 0)}`).
   - Strict sub-MDS arithmetic separation for all `q₀ ≥ 3, h ≥ 3`
     (`sub_mds_extension_field_separation`: `4 < 2(q₀ + 1) < (q₀ + 1)² < q₀^h - 1`).
-/

namespace FiniteFieldFermat.Stage42

section Rank2TwistedPencilCore

variable {K : Type*} [Field K]

/-- Affine planar arc condition on `A ⊂ K × K`: no three distinct points of `A` are
collinear in `𝔸²(K) ⊂ ℙ²(K)`. -/
def IsAffinePlanarArc (A : Finset (K × K)) : Prop :=
  ∀ p₁ ∈ A, ∀ p₂ ∈ A, ∀ p₃ ∈ A,
    p₁ ≠ p₂ → p₂ ≠ p₃ → p₁ ≠ p₃ →
      (p₂.1 - p₁.1) * (p₃.2 - p₁.2) ≠ (p₂.2 - p₁.2) * (p₃.1 - p₁.1)

/-- **Vertical Fiber Bound (`≤ 2`) for Any Planar Arc**:
In any affine planar arc `A ⊂ K × K`, every vertical line `y = y₀` meets `A` in at most
`2` points. -/
theorem planar_arc_fiber_card_le_two [DecidableEq K] {A : Finset (K × K)}
    (hA : IsAffinePlanarArc A) (y₀ : K) :
    (A.filter (fun p => p.1 = y₀)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  rw [Finset.card_eq_three] at hs_card
  rcases hs_card with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
  have hm1 := Finset.mem_filter.1 (hs_sub (Finset.mem_insert_self p₁ {p₂, p₃}))
  have hm2 := Finset.mem_filter.1 (hs_sub (Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ {p₃})))
  have hm3 := Finset.mem_filter.1 (hs_sub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃))))
  have hcol := hA p₁ hm1.1 p₂ hm2.1 p₃ hm3.1 h12 h23 h13
  rw [hm1.2, hm2.2, hm3.2, sub_self, zero_mul, mul_zero] at hcol
  exact hcol rfl

/-- **Rank-2 `(1, σ)`-Twisted Pencil Planar Arc Cap**:
If every point `(y, z)` of a planar arc `A ⊂ K × K` has its first coordinate `y`
contained in a finite set `S` (for example, the norm fiber `{y ∈ K : y * σ(y) = c}`
cut out by a rank-2 `(1, σ)`-bilinear form `a * x₀ * σ(x₀) + b * x₁ * σ(x₁) = 0`),
then `|A| ≤ 2 * |S|`. -/
theorem twisted_pencil_planar_arc_card_le [DecidableEq K] {A : Finset (K × K)}
    {S : Finset K} (hA : IsAffinePlanarArc A)
    (hproj : ∀ p ∈ A, p.1 ∈ S) :
    A.card ≤ 2 * S.card := by
  have hcard : A.card = ∑ y ∈ S, (A.filter (fun p => p.1 = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hp => ⟨p.1, hproj p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    · intro y₁ _ y₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
  rw [hcard]
  calc
    ∑ y ∈ S, (A.filter (fun p => p.1 = y)).card
        ≤ ∑ _y ∈ S, 2 := Finset.sum_le_sum fun y _ => planar_arc_fiber_card_le_two hA y
    _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Frobenius Norm Fiber Bound (`≤ q₀ + 1`)**:
Over any field `K`, for any `q₀ ≥ 1` and any `c ∈ K`, any finite set `S ⊂ K` of
solutions to `y ^ (q₀ + 1) = c` has cardinality at most `q₀ + 1`. -/
theorem frobenius_norm_fiber_card_le [DecidableEq K] {q₀ : ℕ} {c : K}
    {S : Finset K} (hS : ∀ y ∈ S, y ^ (q₀ + 1) = c) :
    S.card ≤ q₀ + 1 := by
  classical
  let P : Polynomial K := Polynomial.X ^ (q₀ + 1) - Polynomial.C c
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff (q₀ + 1) = 0 := by rw [h0]; simp
    have h1 : P.coeff (q₀ + 1) = 1 := by
      dsimp only [P]
      simp
    exact one_ne_zero (h1.symm.trans hcoeff)
  have hdeg : P.natDegree ≤ q₀ + 1 := by
    dsimp only [P]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le _) (by simp))
  have hsub : S.val ⊆ P.roots := by
    intro y hy
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp only [P]
    simp [hS y hy]
  calc
    S.card = S.val.card := rfl
    _ ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.2 hsub)
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ q₀ + 1 := hdeg

/-- **Frobenius `(1, σ)`-Twisted Pencil Arc Cap & Exact Saturation Obstruction**:
Let `A ⊂ K × K` be a planar arc lying on the Frobenius `(1, σ)`-pencil
`y ^ (q₀ + 1) = c`.
1. `|A| ≤ 2 * (q₀ + 1)`.
2. **Exact Saturation Obstruction**: If `|A| = 2 * (q₀ + 1)` (as occurs for Glynn's
   projected complete 8-arc in `ℙ²(𝔽₉)` where `q₀ = 3` and `2(q₀ + 1) = 8`), then **no**
   point `q = (y, z) ∉ A` with `y ^ (q₀ + 1) = c` can extend `A` to a planar arc
   `insert q A`. -/
theorem frobenius_twisted_pencil_arc_cap_and_saturation [DecidableEq K] {q₀ : ℕ} {c : K}
    {A : Finset (K × K)} (hA : IsAffinePlanarArc A)
    (hcurve : ∀ p ∈ A, p.1 ^ (q₀ + 1) = c) :
    A.card ≤ 2 * (q₀ + 1) ∧
    (A.card = 2 * (q₀ + 1) →
      ∀ q : K × K, q ∉ A → q.1 ^ (q₀ + 1) = c → ¬ IsAffinePlanarArc (insert q A)) := by
  have hcap : ∀ {B : Finset (K × K)}, IsAffinePlanarArc B →
      (∀ p ∈ B, p.1 ^ (q₀ + 1) = c) → B.card ≤ 2 * (q₀ + 1) := by
    intro B hB hBc
    let S : Finset K := B.image Prod.fst
    have hS_bound : S.card ≤ q₀ + 1 :=
      frobenius_norm_fiber_card_le fun y hy => by
        rcases Finset.mem_image.1 hy with ⟨p, hp, rfl⟩
        exact hBc p hp
    have hB_bound : B.card ≤ 2 * S.card :=
      twisted_pencil_planar_arc_card_le hB fun p hp => Finset.mem_image_of_mem Prod.fst hp
    omega
  refine ⟨hcap hA hcurve, ?_⟩
  intro hsat q hq_not hqc hExt
  have hExt_curve : ∀ p ∈ insert q A, p.1 ^ (q₀ + 1) = c := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hpA
    · exact hqc
    · exact hcurve p hpA
  have hle := hcap hExt hExt_curve
  rw [Finset.card_insert_of_notMem hq_not, hsat] at hle
  omega

/-- **Arithmetic Separation: `q₀ = 3` (`𝔽₉`) Is the Unique Odd-Prime Saturation Point**:
For `q₀ = 3`, the `(1, σ)`-twisted pencil cap `2(q₀ + 1) = 8` matches the MDS planar
projection size `q₀² - 1 = 8` (allowing Glynn's 10-arc in `ℙ⁴(𝔽₉)` to exist with
complete 8-arc projections). For **every** `q₀ ≥ 4` (including all odd extension fields
`𝔽₂₅, 𝔽₄₉, 𝔽₈₁, ...`), `2(q₀ + 1) < q₀² - 1`, so no `(1, σ)`-twisted Fermat pencil can
support a planar `(q - 1)`-arc. -/
theorem frobenius_twisted_pencil_sub_mds_bound :
    (2 * (3 + 1) = 3 ^ 2 - 1) ∧ ∀ q₀ : ℕ, 4 ≤ q₀ → 2 * (q₀ + 1) < q₀ ^ 2 - 1 := by
  refine ⟨by norm_num, fun q₀ hq => ?_⟩
  have hsq : q₀ ^ 2 = q₀ * q₀ := sq q₀
  have h4q : 4 * q₀ ≤ q₀ * q₀ := Nat.mul_le_mul_right q₀ hq
  omega


end Rank2TwistedPencilCore


open Polynomial Finset Matrix

/-! ## Section 1: `(1, σ)`-Bilinear Forms, Congruence, and 3D Vector Algebra -/

/-- The `(1, σ)`-twisted bilinear form `uᵀ M σ(v)` on `K³`. -/
def twistedBilinearForm {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 3) (Fin 3) K) (σ : K →+* K) (u v : Fin 3 → K) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, M i j * u i * σ (v j)

/-- Standard 3D dot product on `Fin 3 → K`. -/
def dot3 {K : Type*} [CommRing K] (a b : Fin 3 → K) : K :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- Standard 3D cross product on `Fin 3 → K`. -/
def cross3 {K : Type*} [CommRing K] (a b : Fin 3 → K) : Fin 3 → K :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Antisymmetry of the 3D cross product. -/
lemma cross3_anticomm {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    cross3 b a = fun i => -(cross3 a b i) := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Vector triple product identity (BAC-CAB) on `Fin 3 → K`. -/
lemma cross3_cross3_eq {K : Type*} [CommRing K] (x a b : Fin 3 → K) :
    cross3 x (cross3 a b) = fun i => dot3 x b * a i - dot3 x a * b i := by
  ext i
  fin_cases i <;> simp [cross3, dot3] <;> ring

/-- `twistedBilinearForm M σ u v` equals `dot3 (Mᵀ *ᵥ u) (σ ∘ v)`. -/
lemma twistedBilinearForm_eq_dot3 {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (σ : K →+* K) (u v : Fin 3 → K) :
    twistedBilinearForm M σ u v = dot3 (M.transpose.mulVec u) (fun j => σ (v j)) := by
  simp only [twistedBilinearForm, dot3, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Fin.sum_univ_three]
  ring

/-- Congruence invariance of `(1, σ)`-bilinear forms under linear change of coordinates `P`. -/
theorem twisted_bilinear_congruence {K : Type*} [CommRing K]
    (M P : Matrix (Fin 3) (Fin 3) K) (σ : K →+* K) (u v : Fin 3 → K) :
    twistedBilinearForm M σ (P.mulVec u) (P.mulVec v) =
      twistedBilinearForm (P.transpose * M * P.map σ) σ u v := by
  simp only [twistedBilinearForm, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply, Fin.sum_univ_three, map_add, map_mul]
  ring

/-! ## Section 2: Frobenius-Transpose Twist Duality and Cross-Product Elimination -/

/-- On any field with `σ^[h] = id`, every `(1, σ^{h-k})`-curve coincides with the
`(1, σ^k)`-curve of the Frobenius-twisted transposed matrix `σ^k(M)ᵀ`. -/
theorem frobenius_transpose_twist_duality {K : Type*} [Field K]
    (σ : K →+* K) {h k : ℕ} (hk : k ≤ h)
    (hσ : ∀ x : K, (σ.comp^[h] (RingHom.id K)) x = x)
    (M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    twistedBilinearForm M (σ.comp^[h - k] (RingHom.id K)) v v = 0 ↔
      twistedBilinearForm ((M.map (σ.comp^[k] (RingHom.id K))).transpose)
        (σ.comp^[k] (RingHom.id K)) v v = 0 := by
  have hcomp : ∀ (a b : ℕ) (x : K),
      (σ.comp^[a] (RingHom.id K)) ((σ.comp^[b] (RingHom.id K)) x) =
        (σ.comp^[a + b] (RingHom.id K)) x := by
    intro a b x
    induction a with
    | zero => simp
    | succ a ih =>
      simp only [Function.iterate_succ_apply', RingHom.comp_apply, ih, Nat.succ_add]
  have hmap :
      (σ.comp^[k] (RingHom.id K))
        (twistedBilinearForm M (σ.comp^[h - k] (RingHom.id K)) v v) =
      twistedBilinearForm ((M.map (σ.comp^[k] (RingHom.id K))).transpose)
        (σ.comp^[k] (RingHom.id K)) v v := by
    simp only [twistedBilinearForm, map_sum, map_mul, Matrix.transpose_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hcomp k (h - k) (v i), Nat.add_sub_cancel' hk, hσ (v i)]
    ring
  constructor
  · intro h0
    rw [← hmap, h0, map_zero]
  · intro h0
    rw [← hmap] at h0
    exact (RingHom.injective (σ.comp^[k] (RingHom.id K))) (by rw [h0, map_zero])

/-- Specialization of Frobenius-transpose twist duality to cubic extensions `𝔽_{p^3}` (`h = 3, k = 1`):
every `(1, σ²)`-curve equals the `(1, σ)`-curve of `σ(M)ᵀ`. -/
theorem cubic_extension_twist_duality {K : Type*} [Field K]
    (σ : K →+* K) (hσ3 : ∀ x : K, σ (σ (σ x)) = x)
    (M : Matrix (Fin 3) (Fin 3) K) (v : Fin 3 → K) :
    twistedBilinearForm M (σ.comp σ) v v = 0 ↔
      twistedBilinearForm ((M.map σ).transpose) σ v v = 0 := by
  have h3 : ∀ x : K, (σ.comp^[3] (RingHom.id K)) x = x := by
    intro x
    simpa [Function.iterate_succ_apply', RingHom.comp_apply] using hσ3 x
  simpa [Function.iterate_succ_apply', RingHom.comp_apply] using
    frobenius_transpose_twist_duality σ (h := 3) (k := 1) (by omega) h3 M v

/-- Cross-product quadratic elimination: at every common zero `v` of two `(1, σ)`-bilinear curves
`M₁` and `M₂`, the twisted vector `σ(v)` is collinear with the quadratic vector
`(M₁ᵀ v) × (M₂ᵀ v)`. -/
theorem two_twisted_curves_cross_product_elimination {K : Type*} [CommRing K]
    (M₁ M₂ : Matrix (Fin 3) (Fin 3) K) (σ : K →+* K) (v : Fin 3 → K)
    (h1 : twistedBilinearForm M₁ σ v v = 0)
    (h2 : twistedBilinearForm M₂ σ v v = 0) :
    cross3 (fun j => σ (v j)) (cross3 (M₁.transpose.mulVec v) (M₂.transpose.mulVec v)) = 0 := by
  rw [twistedBilinearForm_eq_dot3] at h1 h2
  have h1' : dot3 (fun j => σ (v j)) (M₁.transpose.mulVec v) = 0 := by
    simpa [dot3, mul_comm] using h1
  have h2' : dot3 (fun j => σ (v j)) (M₂.transpose.mulVec v) = 0 := by
    simpa [dot3, mul_comm] using h2
  rw [cross3_cross3_eq, h1', h2']
  ext i
  simp

/-! ## Section 3: Rank-3 Hermitian Polar-Line Tangent Uniqueness -/

/-- Auxiliary: if `cross3 a b = 0` and `a ≠ 0` over a field `K`, then `b` is a scalar multiple of `a`. -/
lemma proportional_of_cross3_eq_zero {K : Type*} [Field K]
    {a b : Fin 3 → K} (ha : a ≠ 0) (hc : cross3 a b = 0) :
    ∃ c : K, b = fun i => c * a i := by
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross3] using congr_fun hc 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross3] using congr_fun hc 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross3] using congr_fun hc 2
  have hex : ∃ k : Fin 3, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rcases hex with ⟨k, hk⟩
  refine ⟨b k / a k, ?_⟩
  ext i
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hk ⊢
  all_goals
    first
    | exact (div_mul_cancel₀ _ hk).symm
    | (field_simp [hk]; linear_combination hc0)
    | (field_simp [hk]; linear_combination -hc0)
    | (field_simp [hk]; linear_combination hc1)
    | (field_simp [hk]; linear_combination -hc1)
    | (field_simp [hk]; linear_combination hc2)
    | (field_simp [hk]; linear_combination -hc2)

/-- **Rank-3 Hermitian Polar-Line Tangent Uniqueness**:
For a nondegenerate (`M.det ≠ 0`) `σ`-Hermitian form (`σ² = id`, `σ(Mⱼᵢ) = Mᵢⱼ`) on `K³`,
the polar line `u⊥` of any nonzero isotropic point `u` intersects the Hermitian curve ONLY
at scalar multiples of `u` (i.e., `u⊥` is a unique tangent meeting the curve at `[u]` alone). -/
theorem rank3_hermitian_polar_line_tangent_uniqueness {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (σ : K →+* K)
    (hdet : M.det ≠ 0)
    (hσ2 : ∀ x : K, σ (σ x) = x)
    (hHerm : ∀ i j : Fin 3, σ (M j i) = M i j)
    {u w : Fin 3 → K} (hu0 : u ≠ 0)
    (huu : twistedBilinearForm M σ u u = 0)
    (hww : twistedBilinearForm M σ w w = 0)
    (huw : twistedBilinearForm M σ u w = 0) :
    ∃ c : K, w = fun i => c * u i := by
  have hwu : twistedBilinearForm M σ w u = 0 := by
    have hconj : σ (twistedBilinearForm M σ u w) = twistedBilinearForm M σ w u := by
      simp only [twistedBilinearForm, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hHerm i j, hσ2 (w i)]
      ring
    rw [← hconj, huw, map_zero]
  set a : Fin 3 → K := M.transpose.mulVec u with ha_def
  set b : Fin 3 → K := M.transpose.mulVec w with hb_def
  have hdetT : M.transpose.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have ha0 : a ≠ 0 := by
    intro ha
    have hu_zero : u = 0 := by
      have hmul : M.transpose⁻¹.mulVec (M.transpose.mulVec u) = u := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
          Matrix.one_mulVec]
      rw [← hmul, ← ha_def, ha, Matrix.mulVec_zero]
    exact hu0 hu_zero
  by_cases hab : cross3 a b = 0
  · obtain ⟨c, hc⟩ := proportional_of_cross3_eq_zero ha0 hab
    refine ⟨c, ?_⟩
    have hEq : M.transpose.mulVec w = M.transpose.mulVec (c • u) := by
      rw [Matrix.mulVec_smul]
      ext i
      simpa [a, b, Pi.smul_apply, smul_eq_mul] using congr_fun hc i
    have hinv := congr_arg (M.transpose⁻¹.mulVec) hEq
    have hw_eq : w = c • u := by
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT),
        Matrix.one_mulVec] using hinv
    exact hw_eq
  · set cvec : Fin 3 → K := cross3 a b
    have hdot_au : dot3 (fun j => σ (u j)) a = 0 := by
      rw [twistedBilinearForm_eq_dot3] at huu
      simpa [a, dot3, mul_comm] using huu
    have hdot_bu : dot3 (fun j => σ (u j)) b = 0 := by
      rw [twistedBilinearForm_eq_dot3] at hwu
      simpa [b, dot3, mul_comm] using hwu
    have hdot_aw : dot3 (fun j => σ (w j)) a = 0 := by
      rw [twistedBilinearForm_eq_dot3] at huw
      simpa [a, dot3, mul_comm] using huw
    have hdot_bw : dot3 (fun j => σ (w j)) b = 0 := by
      rw [twistedBilinearForm_eq_dot3] at hww
      simpa [b, dot3, mul_comm] using hww
    have hcu : cross3 cvec (fun j => σ (u j)) = 0 := by
      have h1 : cross3 (fun j => σ (u j)) cvec = 0 := by
        rw [cross3_cross3_eq, hdot_bu, hdot_au]
        ext i; simp
      rw [cross3_anticomm, h1]
      ext i; simp
    have hcw : cross3 cvec (fun j => σ (w j)) = 0 := by
      have h1 : cross3 (fun j => σ (w j)) cvec = 0 := by
        rw [cross3_cross3_eq, hdot_bw, hdot_aw]
        ext i; simp
      rw [cross3_anticomm, h1]
      ext i; simp
    obtain ⟨lu, hlu⟩ := proportional_of_cross3_eq_zero hab hcu
    obtain ⟨lw, hlw⟩ := proportional_of_cross3_eq_zero hab hcw
    have hlu_ne : lu ≠ 0 := by
      intro h0
      apply hu0
      ext i
      have hi := congr_fun hlu i
      rw [h0, zero_mul] at hi
      exact (RingHom.injective σ) (by simp [hi])
    refine ⟨σ (lw / lu), ?_⟩
    ext i
    have hσw : σ (w i) = (lw / lu) * σ (u i) := by
      have hi1 := congr_fun hlu i
      have hi2 := congr_fun hlw i
      rw [hi1, hi2]
      field_simp [hlu_ne]
    apply (RingHom.injective σ)
    rw [map_mul, hσ2 (lw / lu), hσw]

/-! ## Section 4: Universal Conic and Line-Section Caps for All Ranks 1, 2, 3 -/

/-- The univariate polynomial `P_M(X) = ∑_{i,j < 3} M_{ij} X^{i + j q₀}` obtained by
restricting a `(1, x^{q₀})`-bilinear form to the rational conic `t ↦ (1, t, t²)`. -/
noncomputable def conicTwistedPoly {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (q₀ : ℕ) : K[X] :=
  ∑ i : Fin 3, ∑ j : Fin 3, C (M i j) * X ^ (i.val + j.val * q₀)

/-- Base-`q₀` monomial independence: for every `q₀ ≥ 3`, the coefficient of `X^{i + j q₀}` in
`conicTwistedPoly M q₀` is literally `M i j`. -/
theorem conic_twisted_curve_poly_coeff {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (i j : Fin 3) :
    (conicTwistedPoly M q₀).coeff (i.val + j.val * q₀) = M i j := by
  have hsum : ∀ (S : Finset (Fin 3)) (f : Fin 3 → K[X]) (n : ℕ),
      (∑ x ∈ S, f x).coeff n = ∑ x ∈ S, (f x).coeff n := fun S f n => by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  simp only [conicTwistedPoly]
  rw [hsum]
  simp_rw [hsum, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      have hne : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
      have hq0 : q₀ ≠ 0 := by omega
      simp [hne.symm, hq0]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    have hne : i'.val ≠ i.val := fun h => hi' (Fin.ext h)
    have hneq : i.val + j.val * q₀ ≠ i'.val + j'.val * q₀ := by
      intro heq
      have hi_lt : i.val < q₀ := lt_of_lt_of_le i.isLt hq₀
      have hi'_lt : i'.val < q₀ := lt_of_lt_of_le i'.isLt hq₀
      have hmod := congr_arg (· % q₀) heq
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hi'_lt] at hmod
      exact hne hmod.symm
    simp [hneq]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma conicTwistedPoly_eval {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (q₀ : ℕ) (t : K) :
    (conicTwistedPoly M q₀).eval t =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * (![(1 : K), t, t ^ 2] i) * (![(1 : K), t, t ^ 2] j) ^ q₀ := by
  simp only [conicTwistedPoly, Fin.sum_univ_three, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← pow_mul]
  ring

lemma conicTwistedPoly_ne_zero {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (hM : M ≠ 0) :
    conicTwistedPoly M q₀ ≠ 0 := by
  have hex : ∃ i j : Fin 3, M i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hM
    ext i j
    exact h i j
  rcases hex with ⟨i, j, hij⟩
  intro h0
  have hc := conic_twisted_curve_poly_coeff M hq₀ i j
  rw [h0, coeff_zero] at hc
  exact hij hc.symm

lemma conicTwistedPoly_natDegree_le {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) (q₀ : ℕ) :
    (conicTwistedPoly M q₀).natDegree ≤ 2 * (q₀ + 1) := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  calc
    (C (M i j) * X ^ (i.val + j.val * q₀)).natDegree
        ≤ (C (M i j)).natDegree + (X ^ (i.val + j.val * q₀)).natDegree := natDegree_mul_le
    _ ≤ 0 + (i.val + j.val * q₀) := by
          rw [natDegree_C]
          exact Nat.add_le_add_left (natDegree_X_pow_le _) 0
    _ ≤ 2 * (q₀ + 1) := by
          have hi : i.val ≤ 2 := Nat.le_of_lt_succ i.isLt
          have hj : j.val ≤ 2 := Nat.le_of_lt_succ j.isLt
          nlinarith

lemma conicTwistedPoly_natDegree_le_of_m22_zero {K : Type*} [CommRing K]
    (M : Matrix (Fin 3) (Fin 3) K) {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (hm22 : M 2 2 = 0) :
    (conicTwistedPoly M q₀).natDegree ≤ 2 * q₀ + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases h22 : i = 2 ∧ j = 2
  · rcases h22 with ⟨rfl, rfl⟩
    simp [hm22]
  · calc
      (C (M i j) * X ^ (i.val + j.val * q₀)).natDegree
          ≤ (C (M i j)).natDegree + (X ^ (i.val + j.val * q₀)).natDegree := natDegree_mul_le
      _ ≤ 0 + (i.val + j.val * q₀) := by
            rw [natDegree_C]
            exact Nat.add_le_add_left (natDegree_X_pow_le _) 0
      _ ≤ 2 * q₀ + 1 := by
            fin_cases i <;> fin_cases j <;> simp at h22 ⊢ <;> omega

/-- **Universal Projective Conic Cap for ALL Nonzero `(1, σ)`-Curves (Ranks 1, 2, AND 3)**:
For every field `K`, every `q₀ ≥ 3`, and every nonzero `3 × 3` matrix `M ≠ 0` (covering all
rank-3 Hermitian and Frobenius curves), the projective conic `{(1, t, t²)} ∪ {(0, 0, 1)}`
intersects the `(1, x^{q₀})`-curve `∑ M_{ij} v_i v_j^{q₀} = 0` in at most `2(q₀ + 1)` points. -/
theorem projective_conic_twisted_curve_cap {K : Type*} [Field K] [DecidableEq K]
    (M : Matrix (Fin 3) (Fin 3) K) {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (hM : M ≠ 0)
    (S : Finset K)
    (hS : ∀ t ∈ S, ∑ i : Fin 3, ∑ j : Fin 3,
      M i j * (![(1 : K), t, t ^ 2] i) * (![(1 : K), t, t ^ 2] j) ^ q₀ = 0) :
    S.card + (if M 2 2 = 0 then 1 else 0) ≤ 2 * (q₀ + 1) := by
  have hPne : conicTwistedPoly M q₀ ≠ 0 := conicTwistedPoly_ne_zero M hq₀ hM
  have hsub : S.val ⊆ (conicTwistedPoly M q₀).roots := by
    intro t ht
    rw [mem_roots hPne, IsRoot.def, conicTwistedPoly_eval]
    exact hS t ht
  have hcard : S.card ≤ (conicTwistedPoly M q₀).natDegree := by
    calc
      S.card = S.val.card := rfl
      _ ≤ (conicTwistedPoly M q₀).roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
      _ ≤ (conicTwistedPoly M q₀).natDegree := card_roots' _
  by_cases hm22 : M 2 2 = 0
  · simp only [hm22, ↓reduceIte]
    have hdeg := conicTwistedPoly_natDegree_le_of_m22_zero M hq₀ hm22
    omega
  · simp only [hm22, ↓reduceIte, add_zero]
    exact hcard.trans (conicTwistedPoly_natDegree_le M q₀)

/-- Elementary line-section degree cap: for any line `u + t w` (`q₀ ≥ 1`) whose
`(1, x^{q₀})`-restriction polynomial is nonzero, the line meets the curve in at most `q₀ + 1`
projective points (counting `w` at infinity when `w` lies on the curve). -/
theorem line_twisted_curve_section_cap {K : Type*} [Field K] [DecidableEq K]
    (M : Matrix (Fin 3) (Fin 3) K) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (u w : Fin 3 → K)
    (hchar : ∀ x y : K, (x + y) ^ q₀ = x ^ q₀ + y ^ q₀)
    (S : Finset K)
    (hS : ∀ t ∈ S, ∑ i : Fin 3, ∑ j : Fin 3,
      M i j * (u i + t * w i) * (u j + t * w j) ^ q₀ = 0)
    (c00 c10 c01 c11 : K)
    (hc00 : c00 = ∑ i : Fin 3, ∑ j : Fin 3, M i j * u i * u j ^ q₀)
    (hc10 : c10 = ∑ i : Fin 3, ∑ j : Fin 3, M i j * w i * u j ^ q₀)
    (hc01 : c01 = ∑ i : Fin 3, ∑ j : Fin 3, M i j * u i * w j ^ q₀)
    (hc11 : c11 = ∑ i : Fin 3, ∑ j : Fin 3, M i j * w i * w j ^ q₀)
    (hPne : C c00 + C c10 * X + C c01 * X ^ q₀ + C c11 * X ^ (q₀ + 1) ≠ 0) :
    S.card + (if c11 = 0 then 1 else 0) ≤ q₀ + 1 := by
  set Q : K[X] := C c00 + C c10 * X + C c01 * X ^ q₀ + C c11 * X ^ (q₀ + 1)
  have heval : ∀ t : K, Q.eval t =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * (u i + t * w i) * (u j + t * w j) ^ q₀ := by
    intro t
    have hexp : ∀ i j : Fin 3,
        M i j * (u i + t * w i) * (u j + t * w j) ^ q₀ =
        M i j * u i * u j ^ q₀ +
        (M i j * w i * u j ^ q₀) * t +
        (M i j * u i * w j ^ q₀) * t ^ q₀ +
        (M i j * w i * w j ^ q₀) * t ^ (q₀ + 1) := by
      intro i j
      rw [hchar (u j) (t * w j), mul_pow, pow_succ]
      ring
    simp only [Q, eval_add, eval_mul, eval_C, eval_X, eval_pow, hc00, hc10, hc01, hc11]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_mul]
  have hsub : S.val ⊆ Q.roots := by
    intro t ht
    rw [mem_roots hPne, IsRoot.def, heval t]
    exact hS t ht
  have hcard : S.card ≤ Q.natDegree := by
    calc
      S.card = S.val.card := rfl
      _ ≤ Q.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
      _ ≤ Q.natDegree := card_roots' _
  have hdeg_base : (C c00 + C c10 * X + C c01 * X ^ q₀).natDegree ≤ q₀ := by
    have h0 : (C c00).natDegree ≤ q₀ := by simp
    have h1 : (C c10 * X).natDegree ≤ q₀ := by
      calc (C c10 * X).natDegree ≤ (C c10).natDegree + X.natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by rw [natDegree_C]; exact Nat.add_le_add_left natDegree_X_le 0
      _ ≤ q₀ := by omega
    have hq : (C c01 * X ^ q₀).natDegree ≤ q₀ := by
      calc (C c01 * X ^ q₀).natDegree ≤ (C c01).natDegree + (X ^ q₀).natDegree := natDegree_mul_le
      _ ≤ 0 + q₀ := by rw [natDegree_C]; exact Nat.add_le_add_left (natDegree_X_pow_le _) 0
      _ = q₀ := by omega
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h0 h1)) hq)
  by_cases hc : c11 = 0
  · simp only [hc, ↓reduceIte]
    have hQ : Q = C c00 + C c10 * X + C c01 * X ^ q₀ := by simp [Q, hc]
    rw [hQ] at hcard
    omega
  · simp only [hc, ↓reduceIte, add_zero]
    have htop : (C c11 * X ^ (q₀ + 1)).natDegree ≤ q₀ + 1 := by
      calc (C c11 * X ^ (q₀ + 1)).natDegree
          ≤ (C c11).natDegree + (X ^ (q₀ + 1)).natDegree := natDegree_mul_le
      _ ≤ 0 + (q₀ + 1) := by rw [natDegree_C]; exact Nat.add_le_add_left (natDegree_X_pow_le _) 0
      _ = q₀ + 1 := by omega
    have hdegQ : Q.natDegree ≤ q₀ + 1 :=
      (natDegree_add_le _ _).trans (max_le (hdeg_base.trans (Nat.le_succ q₀)) htop)
    exact hcard.trans hdegQ

/-! ## Section 5: Multi-Twist Pencil GCD Cap and Odd-Degree Extension Universal Constant-4 Cap -/

/-- General power-fiber bound: in any field `K`, for `d ≥ 1`, `|{y ∈ S : y^d = c}| ≤ d`. -/
lemma pow_fiber_card_le {K : Type*} [Field K] [DecidableEq K]
    (S : Finset K) {d : ℕ} (hd : 0 < d) (c : K)
    (hS : ∀ y ∈ S, y ^ d = c) :
    S.card ≤ d := by
  let P : K[X] := X ^ d - C c
  have hdeg : P.natDegree = d := by
    have h1 : (C c : K[X]).natDegree < (X ^ d : K[X]).natDegree := by
      rw [natDegree_C, natDegree_X_pow]
      exact hd
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hsub : S.val ⊆ P.roots := by
    intro y hy
    rw [mem_roots hPne, IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact hS y hy
  calc
    S.card = S.val.card := rfl
    _ ≤ P.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    _ ≤ P.natDegree := card_roots' P
    _ = d := hdeg

/-- **Multi-Twist Pencil GCD Cap**:
If an affine planar arc `A` lies on two twisted norm pencils `y^(q₁ + 1) = c₁` and
`y^(q₂ + 1) = c₂` (`c₁, c₂ ≠ 0`), then `|A| ≤ 2 · gcd(q₁ + 1, q₂ + 1)`. -/
theorem multi_twist_pencil_gcd_arc_cap {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (hA : IsAffinePlanarArc A)
    (q₁ q₂ : ℕ) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0)
    (hcurve : ∀ p ∈ A, p.1 ^ (q₁ + 1) = c₁ ∧ p.1 ^ (q₂ + 1) = c₂) :
    A.card ≤ 2 * Nat.gcd (q₁ + 1) (q₂ + 1) := by
  let d := Nat.gcd (q₁ + 1) (q₂ + 1)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (q₂ + 1) (Nat.succ_pos q₁)
  let a : ℤ := Nat.gcdA (q₁ + 1) (q₂ + 1)
  let b : ℤ := Nat.gcdB (q₁ + 1) (q₂ + 1)
  have hbez : (d : ℤ) = (q₁ + 1 : ℕ) * a + (q₂ + 1 : ℕ) * b :=
    Nat.gcd_eq_gcd_ab (q₁ + 1) (q₂ + 1)
  let c₀ : K := c₁ ^ a * c₂ ^ b
  let S : Finset K := A.image Prod.fst
  have hS : ∀ y ∈ S, y ^ d = c₀ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have ⟨h1, h2⟩ := hcurve p hp
    have hy0 : p.1 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero q₁)] at h1
      exact hc₁ h1.symm
    have hpow : p.1 ^ (d : ℤ) = c₀ := by
      rw [hbez, zpow_add₀ hy0, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast, zpow_natCast, h1, h2]
    simpa [zpow_natCast] using hpow
  have hScard : S.card ≤ d := pow_fiber_card_le S hd_pos c₀ hS
  have hAcard : A.card ≤ 2 * S.card :=
    twisted_pencil_planar_arc_card_le hA (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  exact hAcard.trans (Nat.mul_le_mul_left 2 hScard)

/-- **Universal Constant-4 Cap for Consecutive Frobenius Twists `(q₀, q₀²)`**:
For EVERY `q₀ ≥ 1` and `c₁ ≠ 0`, any affine planar arc `A` on
`{y^(q₀ + 1) = c₁} ∩ {y^(q₀² + 1) = c₂}` satisfies `|A| ≤ 4` (independent of `p` and `h`). -/
theorem multi_twist_consecutive_frobenius_universal_four_cap {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (hA : IsAffinePlanarArc A)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0)
    (hcurve : ∀ p ∈ A, p.1 ^ (q₀ + 1) = c₁ ∧ p.1 ^ (q₀ ^ 2 + 1) = c₂) :
    A.card ≤ 4 := by
  let S : Finset K := A.image Prod.fst
  have hS : ∀ y ∈ S, y ^ 2 = c₂ / c₁ ^ (q₀ - 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have ⟨h1, h2⟩ := hcurve p hp
    have hmul : p.1 ^ 2 * c₁ ^ (q₀ - 1) = c₂ := by
      rw [← h1, ← pow_mul, ← pow_add]
      have hexp : 2 + (q₀ + 1) * (q₀ - 1) = q₀ ^ 2 + 1 := by
        zify [hq₀]
        ring
      rw [hexp, h2]
    exact eq_div_of_mul_eq (pow_ne_zero (q₀ - 1) hc₁) hmul
  have hScard : S.card ≤ 2 := pow_fiber_card_le S (by omega) (c₂ / c₁ ^ (q₀ - 1)) hS
  have hAcard : A.card ≤ 2 * S.card :=
    twisted_pencil_planar_arc_card_le hA (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  omega

/-- Elementary divisibility: `(q₀ + 1) ∣ (q₀^(2m + 1) + 1)` for all `q₀, m : ℕ`. -/
lemma succ_dvd_odd_pow_add_one (q₀ m : ℕ) :
    ∃ K : ℕ, q₀ ^ (2 * m + 1) + 1 = (q₀ + 1) * K := by
  induction m with
  | zero =>
    exact ⟨1, by ring⟩
  | succ m ih =>
    rcases ih with ⟨K, hK⟩
    by_cases hq : q₀ = 0
    · subst hq
      exact ⟨1, by simp⟩
    · have hq1 : 1 ≤ q₀ := Nat.pos_of_ne_zero hq
      have hK1 : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0, mul_zero] at hK
        omega
      refine ⟨q₀ ^ 2 * K + 1 - q₀, ?_⟩
      have hge : q₀ ≤ q₀ ^ 2 * K + 1 := by nlinarith
      zify [hge] at hK ⊢
      have hpow : (q₀ : ℤ) ^ (2 * (m + 1) + 1) = (q₀ : ℤ) ^ 2 * (q₀ : ℤ) ^ (2 * m + 1) := by
        have : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
        rw [this, pow_add]
      rw [hpow]
      have hK' : (q₀ : ℤ) ^ (2 * m + 1) = ((q₀ : ℤ) + 1) * (K : ℤ) - 1 := by linarith
      rw [hK']
      ring

/-- **Odd-Degree Extension Universal Constant-4 Collapse**:
On ANY odd-degree extension field `𝔽_{q₀^(2m+1)}` (characterized by `∀ y : K, y^(q₀^(2m+1)) = y`,
covering `𝔽_27`, `𝔽_125`, `𝔽_343`, and all `𝔽_{p^{2m+1}}`), even a SINGLE rank-2 `(1, σ)`-twisted
pencil `y^(q₀ + 1) = c` forces `y^2 = c^K` (with zero nonzero hypothesis!), so EVERY affine
planar arc `A` on it satisfies `|A| ≤ 4`. -/
theorem odd_degree_extension_twisted_pencil_universal_four_cap {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (hA : IsAffinePlanarArc A)
    (q₀ m : ℕ) (hfield : ∀ y : K, y ^ (q₀ ^ (2 * m + 1)) = y)
    (c : K) (hcurve : ∀ p ∈ A, p.1 ^ (q₀ + 1) = c) :
    A.card ≤ 4 := by
  obtain ⟨Kexp, hKexp⟩ := succ_dvd_odd_pow_add_one q₀ m
  let S : Finset K := A.image Prod.fst
  have hS : ∀ y ∈ S, y ^ 2 = c ^ Kexp := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    calc
      p.1 ^ 2 = p.1 * p.1 := by ring
      _ = p.1 ^ (q₀ ^ (2 * m + 1)) * p.1 := by rw [hfield p.1]
      _ = p.1 ^ (q₀ ^ (2 * m + 1) + 1) := by rw [← pow_succ]
      _ = p.1 ^ ((q₀ + 1) * Kexp) := by rw [hKexp]
      _ = (p.1 ^ (q₀ + 1)) ^ Kexp := by rw [pow_mul]
      _ = c ^ Kexp := by rw [hcurve p hp]
  have hScard : S.card ≤ 2 := pow_fiber_card_le S (by omega) (c ^ Kexp) hS
  have hAcard : A.card ≤ 2 * S.card :=
    twisted_pencil_planar_arc_card_le hA (fun p hp => Finset.mem_image_of_mem Prod.fst hp)
  omega

/-! ## Section 6: Intersections of Two Rank-3 Diagonal Curves & Artin–Schreier Rigidity -/

/-- **Two Linearly Independent Diagonal Rank-3 `(1, σ)`-Curves**:
Any affine planar arc `A` on the intersection of two diagonal rank-3 `(1, σ)`-curves
`a₀ + a₁ y^(q₀+1) + a₂ z^(q₀+1) = 0` and `b₀ + b₁ y^(q₀+1) + b₂ z^(q₀+1) = 0`
with nonzero minor `Δ = a₁ b₂ - a₂ b₁ ≠ 0` satisfies `|A| ≤ 2(q₀ + 1)` over ANY field `K`. -/
theorem two_diagonal_rank3_curves_arc_cap {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (hA : IsAffinePlanarArc A) (q₀ : ℕ)
    (a₀ a₁ a₂ b₀ b₁ b₂ : K) (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h1 : ∀ p ∈ A, a₀ + a₁ * p.1 ^ (q₀ + 1) + a₂ * p.2 ^ (q₀ + 1) = 0)
    (h2 : ∀ p ∈ A, b₀ + b₁ * p.1 ^ (q₀ + 1) + b₂ * p.2 ^ (q₀ + 1) = 0) :
    A.card ≤ 2 * (q₀ + 1) := by
  let c : K := (a₂ * b₀ - a₀ * b₂) / (a₁ * b₂ - a₂ * b₁)
  have hpencil : ∀ p ∈ A, p.1 ^ (q₀ + 1) = c := by
    intro p hp
    have e1 := h1 p hp
    have e2 := h2 p hp
    have helim : (a₁ * b₂ - a₂ * b₁) * p.1 ^ (q₀ + 1) = a₂ * b₀ - a₀ * b₂ := by
      linear_combination b₂ * e1 - a₂ * e2
    exact eq_div_of_mul_eq hΔ (by rw [mul_comm]; exact helim)
  exact (frobenius_twisted_pencil_arc_cap_and_saturation hA hpencil).1

/-- **Cubic Extension `𝔽_{p^3}` Dual-Twist Diagonal Rank-3 Intersection Cap**:
On any cubic extension (`∀ x, x^(p^3) = x` and `σ(x) = x^p` a ring hom), any affine planar
arc `A` on the intersection of a diagonal `(1, σ)`-curve `a₀ + a₁ y^(p+1) + a₂ z^(p+1) = 0`
and a diagonal `(1, σ²)`-curve `b₀ + b₁ y^(p²+1) + b₂ z^(p²+1) = 0` with
`a₁ b₂^p - a₂ b₁^p ≠ 0` satisfies `|A| ≤ 4` (and hence `|A| ≤ 2(p + 1)`). -/
theorem cubic_extension_dual_twist_diagonal_arc_cap {K : Type*} [Field K] [DecidableEq K]
    (A : Finset (K × K)) (hA : IsAffinePlanarArc A)
    (p : ℕ) (σ : K →+* K) (hσ_pow : ∀ x : K, σ x = x ^ p)
    (hfield : ∀ x : K, x ^ (p ^ 3) = x)
    (a₀ a₁ a₂ b₀ b₁ b₂ : K) (hΔ : a₁ * b₂ ^ p - a₂ * b₁ ^ p ≠ 0)
    (h1 : ∀ q ∈ A, a₀ + a₁ * q.1 ^ (p + 1) + a₂ * q.2 ^ (p + 1) = 0)
    (h2 : ∀ q ∈ A, b₀ + b₁ * q.1 ^ (p ^ 2 + 1) + b₂ * q.2 ^ (p ^ 2 + 1) = 0) :
    A.card ≤ 4 := by
  have h2' : ∀ q ∈ A, b₀ ^ p + b₁ ^ p * q.1 ^ (p + 1) + b₂ ^ p * q.2 ^ (p + 1) = 0 := by
    intro q hq
    have hpow_red : ∀ x : K, (x ^ (p ^ 2 + 1)) ^ p = x ^ (p + 1) := by
      intro x
      calc
        (x ^ (p ^ 2 + 1)) ^ p = x ^ ((p ^ 2 + 1) * p) := by rw [← pow_mul]
        _ = x ^ (p ^ 3 + p) := by ring_nf
        _ = x ^ (p ^ 3) * x ^ p := by rw [pow_add]
        _ = x * x ^ p := by rw [hfield x]
        _ = x ^ (p + 1) := by rw [pow_succ, mul_comm]
    have hσ0 : σ (b₀ + b₁ * q.1 ^ (p ^ 2 + 1) + b₂ * q.2 ^ (p ^ 2 + 1)) = 0 := by
      rw [h2 q hq, map_zero]
    simp only [map_add, map_mul] at hσ0
    simp only [hσ_pow] at hσ0
    rw [hpow_red q.1, hpow_red q.2] at hσ0
    exact hσ0
  let c : K := (a₂ * b₀ ^ p - a₀ * b₂ ^ p) / (a₁ * b₂ ^ p - a₂ * b₁ ^ p)
  have hpencil : ∀ q ∈ A, q.1 ^ (p + 1) = c := by
    intro q hq
    have e1 := h1 q hq
    have e2 := h2' q hq
    have helim : (a₁ * b₂ ^ p - a₂ * b₁ ^ p) * q.1 ^ (p + 1) = a₂ * b₀ ^ p - a₀ * b₂ ^ p := by
      linear_combination b₂ ^ p * e1 - a₂ * e2
    exact eq_div_of_mul_eq hΔ (by rw [mul_comm]; exact helim)
  have hfield3 : ∀ y : K, y ^ (p ^ (2 * 1 + 1)) = y := by
    simpa using hfield
  exact odd_degree_extension_twisted_pencil_universal_four_cap A hA p 1 hfield3 c hpencil

/-- **Artin–Schreier–Hermitian Multi-Twist Rigidity on `𝔽_{p^3}`**:
On any odd-characteristic cubic extension (`σ³ = id`, `2 ≠ 0`), if `c ≠ 1`, then the
intersection of the two rank-3 Artin–Schreier–Hermitian curves `σ(y) + y = z · σ(z)` and
`σ²(y) + y = c · z · σ²(z)` collapses to the single point `(0, 0)`. -/
theorem artin_schreier_cubic_dual_twist_rigidity {K : Type*} [Field K]
    (σ : K →+* K) (hσ3 : ∀ x : K, σ (σ (σ x)) = x) (h2 : (2 : K) ≠ 0)
    {c : K} (hc : c ≠ 1) {y z : K}
    (h1 : σ y + y = z * σ z)
    (h2_eq : σ (σ y) + y = c * (z * σ (σ z))) :
    y = 0 ∧ z = 0 := by
  have h2_trans : y + σ y = σ c * (σ z * z) := by
    have := congr_arg σ h2_eq
    simpa [map_add, map_mul, hσ3] using this
  have hsub : (1 - σ c) * (z * σ z) = 0 := by
    linear_combination h2_trans - h1
  have h1c : (1 : K) - σ c ≠ 0 := by
    intro h0
    have hσc : σ c = 1 := by linear_combination -h0
    have : σ c = σ 1 := by rw [hσc, map_one]
    exact hc (RingHom.injective σ this)
  have hzprod : z * σ z = 0 := (mul_eq_zero.mp hsub).resolve_left h1c
  have hz : z = 0 := by
    rcases mul_eq_zero.mp hzprod with hz0 | hσz0
    · exact hz0
    · exact RingHom.injective σ (by rw [hσz0, map_zero])
  have hy_add : σ y + y = 0 := by
    rw [hz, zero_mul] at h1
    exact h1
  have hσy : σ y = -y := by linear_combination hy_add
  have hy_neg : y = -y := by
    calc
      y = σ (σ (σ y)) := (hσ3 y).symm
      _ = σ (σ (-y)) := by rw [hσy]
      _ = σ (-σ y) := by rw [map_neg]
      _ = σ (-(-y)) := by rw [hσy]
      _ = σ y := by rw [neg_neg]
      _ = -y := hσy
  have h2y : (2 : K) * y = 0 := by linear_combination hy_neg
  exact ⟨(mul_eq_zero.mp h2y).resolve_left h2, hz⟩

/-! ## Section 7: Strict Sub-MDS Separation on Extension Fields `𝔽_{q₀^h}` (`h ≥ 3`) -/

/-- **Strict Sub-MDS Arithmetic Separation for All `q₀ ≥ 3, h ≥ 3`**:
For every `q₀ ≥ 3` and every extension degree `h ≥ 3`, ALL Stage 42 caps sit strictly below
the affine MDS threshold `q₀^h - 1`:
`4 < 2(q₀ + 1) < (q₀ + 1)² < q₀^h - 1`. -/
theorem sub_mds_extension_field_separation {q₀ h : ℕ} (hq₀ : 3 ≤ q₀) (hh : 3 ≤ h) :
    4 < 2 * (q₀ + 1) ∧
    2 * (q₀ + 1) < (q₀ + 1) ^ 2 ∧
    (q₀ + 1) ^ 2 < q₀ ^ h - 1 ∧
    2 * (q₀ + 1) < q₀ ^ h - 1 := by
  have hpow : q₀ ^ 3 ≤ q₀ ^ h := Nat.pow_le_pow_right (by omega) hh
  have hcub : (q₀ + 1) ^ 2 + 1 < q₀ ^ 3 := by nlinarith
  have h2 : 2 * (q₀ + 1) < (q₀ + 1) ^ 2 := by nlinarith
  refine ⟨by omega, h2, by omega, by omega⟩

end FiniteFieldFermat.Stage42
