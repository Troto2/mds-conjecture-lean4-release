import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic
import FiniteFieldFermat.MDSProductSingleton
import FiniteFieldFermat.SegreTangents
import FiniteFieldFermat.MDSDualAndBallLemma

/-!
# `FiniteFieldFermat.BallMDSConjecture`: Ball's (2012) `k ≤ p` MDS Conjecture Theorem & Complete Prime-Field MDS Conjecture

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Formalizes Simeon Ball's landmark 2012 theorem (*"On sets of vectors of a finite vector space in
which every subset of basis size is a basis"*, J. Eur. Math. Soc. 14 (2012), 733–748) via the
canonical determinant tangent function and the all-`+1`-sign simplex identity:

1. **Part 1 — MDS Puncturing & `k = 2` Bound**:
   - `isMDS_puncture`: restricting an `[n, k]` MDS code to any subset `S ⊆ ι` of size `|S| ≥ k`
     yields an `[|S|, k]` MDS code.
   - `no_mds_gt_q_plus_1_dim_2`: over any finite field `𝔽_q`, every `[n, 2]_q` MDS code satisfies
     `n ≤ q + 1`.

2. **Part 2 — Generator Matrix, Plücker Determinant Factorization & Tangent Product**:
   - Extracts a generator matrix `G : Matrix (Fin k) ι K` of an `[n, k]_q` MDS code and proves
     every `k × k` minor on distinct columns is nonzero (`det_cols_ne_zero`).
   - Proves the determinant factorization `detE G E hE r₁ r₂ = d * (u r₁ * v r₂ - v r₁ * u r₂)`
     via `M⁻¹` and direct `Matrix.det_apply` evaluation on `{1, swap}`.
   - Proves the `ℙ¹(𝔽_q)` finite-field tangent product identity: for every `(k - 2)`-subset `E`,
     `g_E(z) = (∏ w ∈ R \ {z}, detE E z w)⁻¹` is a nonzero constant multiple of the `t`-homogeneous
     tangent polynomial `∏ p ∈ T, (u z * p.2 - v z * p.1)` (`|T| = t = q + k - 1 - n`).

3. **Part 3 — All-`+1`-Sign Simplex Identity & Double-Counting Contradiction**:
   - For any `(k + t)`-subset `A ⊆ ι` and `(k - 1)`-subset `H ⊆ A`, defines
     `Φ_A(H) = ((∏ w ∈ ι \ H, detH H w) * (∏ w ∈ A \ H, detH H w))⁻¹ ≠ 0`.
   - Proves the all-`+1`-sign simplex identity `∑ z ∈ A \ E, Φ_A(insert z E) = 0` for every
     `(k - 2)`-subset `E ⊆ A` (valid in every characteristic, using `s^(q+1) = 1` whenever `s^2 = 1`
     and `homogeneous_lagrange_zero_sum` after a `ℙ¹(K)` linear shear).
   - Double-counting over `E ⊆ A` with `|E ∩ C₀| = j` gives `(j + 1) * S_{j+1} + (k - 1 - j) * S_j = 0`,
     with `S_0 = 0` and `S_{k-1} = Φ_A(C₀) ≠ 0`, yielding a contradiction whenever `k ≤ ringChar K`.

4. **Main Theorems**:
   - `ball_mds_conjecture_k_le_char`: for **any** finite field `𝔽_q` (`q = p^h`) and any
     `3 ≤ k ≤ p` with `2k - 3 ≤ q + 2` and `k ≤ q - 1`, every `[n, k]_q` MDS code satisfies
     `n ≤ q + 1`.
   - `ball_mds_conjecture_dual_high_k`: by MDS duality (`dualCode_isMDS`), for **any** finite field
     `𝔽_q` (`q = p^h`) and `q + 2 - p ≤ k ≤ q - 1` with `2(q + 2 - k) - 3 ≤ q + 2`, every `[n, k]_q`
     MDS code satisfies `n ≤ q + 1`.
   - `prime_field_mds_conjecture`: **Complete Prime-Field MDS Conjecture** — for **every** prime
     field `𝔽_p` (`|K| = p = ringChar K`) and **every** `2 ≤ k ≤ p - 1`, every `[n, k]_p` MDS code
     satisfies `n ≤ p + 1`!
-/

noncomputable section

namespace FiniteFieldFermat.BallMDSConjecture

open Matrix
open PermSlices.WeightedFermatBounds
open FiniteFieldFermat
open FiniteFieldFermat.SegreTangents
open FiniteFieldFermat.MDSDualAndBallLemma

/-! ### Part 1: Finite-Field Sign Lemma, MDS Puncturing & `k = 2` MDS Bound -/

/-- Every finite field `K` has prime characteristic `p = ringChar K` with `|K| = p ^ n` (`n ≥ 1`). -/
lemma finite_field_char_prime_and_card (K : Type*) [Field K] [Fintype K] :
    Nat.Prime (ringChar K) ∧ ∃ n : ℕ+, Fintype.card K = (ringChar K) ^ (n : ℕ) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp_ne : p ≠ 0 := by
    intro h0
    subst h0
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hprime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp_ne
  have hrc : ringChar K = p := CharP.ringChar_of_prime_eq_zero hprime (CharP.cast_eq_zero K p)
  rw [hrc]
  obtain ⟨n, _, hcard⟩ := FiniteField.card K p
  exact ⟨hprime, n, hcard⟩

/-- In any finite field `K`, any `s ∈ K` with `s ^ 2 = 1` satisfies `s ^ (|K| + 1) = 1`. -/
lemma sq_eq_one_pow_card_add_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (s : K) (hs : s ^ 2 = 1) : s ^ (Fintype.card K + 1) = 1 := by
  have h1 : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h1 with h | h
  · have : s = 1 := sub_eq_zero.mp h
    rw [this, one_pow]
  · have hs_neg : s = -1 := eq_neg_of_add_eq_zero_left h
    rw [hs_neg]
    by_cases h2 : (2 : K) = 0
    · have hneg1 : (-1 : K) = 1 := by
        have : (1 : K) + 1 = 0 := by linear_combination h2
        exact eq_of_sub_eq_zero (by linear_combination -this)
      rw [hneg1, one_pow]
    · obtain ⟨hprime, n, hcard⟩ := finite_field_char_prime_and_card K
      have hp_ne2 : ringChar K ≠ 2 := by
        intro hrc2
        apply h2
        have h0 : ((2 : ℕ) : K) = 0 := (ringChar.spec K 2).mpr (by rw [hrc2])
        simpa using h0
      have hcard_odd : Odd (Fintype.card K) := by
        rw [hcard]
        exact (hprime.odd_of_ne_two hp_ne2).pow
      exact hcard_odd.add_one.neg_one_pow

/-- In any finite field `K`, `(-1 : K) ^ (Fintype.card K) = -1`. -/
lemma neg_one_pow_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (-1 : K) ^ (Fintype.card K) = -1 := by
  have h := sq_eq_one_pow_card_add_one (-1 : K) (by ring)
  rw [pow_succ] at h
  linear_combination -h

/-- **MDS Puncturing**: Restricting an `[n, k]` MDS code `C ≤ (ι → K)` to any subset `S ⊆ ι`
    with `k ≤ |S|` produces an `[|S|, k]` MDS code `C.map (restrictLM Subtype.val)`. -/
theorem isMDS_puncture {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hmds : IsMDS C) (S : Finset ι)
    (hS : Module.finrank K C ≤ S.card) :
    let CS : Submodule K (S → K) := C.map (restrictLM (Subtype.val : S → ι))
    Module.finrank K CS = Module.finrank K C ∧ IsMDS CS := by
  intro CS
  have hinj : Function.Injective ((restrictLM (Subtype.val : S → ι)).domRestrict C) :=
    isMDS_restrict_inj hmds hS
  have hdim : Module.finrank K CS = Module.finrank K C := by
    have hrange : LinearMap.range ((restrictLM (Subtype.val : S → ι)).domRestrict C) = CS := by
      ext y; simp [CS, Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  refine ⟨hdim, ?_⟩
  intro w hw hwne
  rw [hdim]
  obtain ⟨v, hvC, rfl⟩ := Submodule.mem_map.mp hw
  have hvne : v ≠ 0 := by intro hv0; apply hwne; simp [hv0]
  have hsub : (Finset.univ.filter (fun s : S => (restrictLM (Subtype.val : S → ι) v) s = 0)).image
      Subtype.val ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
  have hcard_img := Finset.card_image_of_injective
    (Finset.univ.filter (fun s : S => (restrictLM (Subtype.val : S → ι) v) s = 0))
    Subtype.val_injective
  calc (Finset.univ.filter (fun s : S => (restrictLM (Subtype.val : S → ι) v) s = 0)).card
      = ((Finset.univ.filter (fun s : S => (restrictLM (Subtype.val : S → ι) v) s = 0)).image
          Subtype.val).card := hcard_img.symm
    _ ≤ (Finset.univ.filter (fun a : ι => v a = 0)).card := Finset.card_le_card hsub
    _ ≤ Module.finrank K C - 1 := hmds v hvC hvne

/-- **Dimension `k = 2` MDS Conjecture (Every Finite Field)**:
    Over any finite field `K`, every `[n, 2]_q` MDS code satisfies `n ≤ q + 1`. -/
theorem no_mds_gt_q_plus_1_dim_2 {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (hC_dim : Module.finrank K C = 2) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  have hcard_ge2 : 2 ≤ Fintype.card ι := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  have ⟨x, y, hxy⟩ : ∃ x y : ι, x ≠ y := Fintype.exists_pair_of_one_lt_card (by omega)
  obtain ⟨e_x, he_xC, he_x_y, he_x_x, he_x_nz⟩ := exists_mds_minWeight_normalized C 2 (by omega)
    hC_dim hmds {y} (by simp) x (by simp [hxy])
  obtain ⟨e_y, he_yC, he_y_x, he_y_y, he_y_nz⟩ := exists_mds_minWeight_normalized C 2 (by omega)
    hC_dim hmds {x} (by simp) y (by simp [hxy.symm])
  let R : Finset ι := (Finset.univ.erase x).erase y
  have hR_card : Fintype.card K ≤ R.card := by
    have hx_mem : x ∈ (Finset.univ : Finset ι) := Finset.mem_univ x
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem, Finset.card_univ]
    omega
  let ρ : ι → K := fun r => e_y r / e_x r
  have hρ_mem : ∀ r ∈ R, ρ r ∈ Finset.univ.erase (0 : K) := by
    intro r hr
    have hry : r ≠ y := (Finset.mem_erase.mp hr).1
    have hrx : r ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    exact Finset.mem_erase.mpr ⟨div_ne_zero (he_y_nz r (by simp [hrx])) (he_x_nz r (by simp [hry])),
      Finset.mem_univ _⟩
  have hρ_inj : Set.InjOn ρ (R : Set ι) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have hr₁y : r₁ ≠ y := (Finset.mem_erase.mp hr₁).1
    have hr₂y : r₂ ≠ y := (Finset.mem_erase.mp hr₂).1
    let c : K := ρ r₁
    let v : ι → K := e_y - c • e_x
    have hvC : v ∈ C := C.sub_mem he_yC (C.smul_mem c he_xC)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congr_fun hv0 y
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        he_y_y, he_x_y y (Finset.mem_singleton_self y), mul_zero, sub_zero] at this
      exact one_ne_zero this
    have hv_r1 : v r₁ = 0 := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, ρ]
      rw [div_mul_cancel₀ _ (he_x_nz r₁ (by simp [hr₁y])), sub_self]
    have hv_r2 : v r₂ = 0 := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, heq, ρ]
      rw [div_mul_cancel₀ _ (he_x_nz r₂ (by simp [hr₂y])), sub_self]
    have hsub : ({r₁, r₂} : Finset ι) ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_r1⟩
      · rw [Finset.mem_singleton.mp ha']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_r2⟩
    have hle1 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hle1
    have hle2 := hmds v hvC hv_ne
    rw [hC_dim] at hle2
    omega
  have hle := Finset.card_le_card_of_injOn ρ hρ_mem hρ_inj
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ] at hle
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  omega

/-! ### Part 2: Generator Matrix, `detH`, `detE`, Plücker Factorization & Tangent Product -/

section GeneratorDeterminants

variable {K ι : Type*} [Field K] [LinearOrder ι]

/-- Column-selection `k × k` determinant from a generator matrix `G : Matrix (Fin k) ι K`. -/
def detCols {k : ℕ} (G : Matrix (Fin k) ι K) (f : Fin k → ι) : K :=
  (Matrix.of fun i j => G i (f j)).det

/-- Extract a generator matrix `G : Matrix (Fin k) ι K` of an `[n, k]` MDS code such that
    every `k × k` minor on `k` distinct columns is nonzero. -/
lemma exists_mds_generator_matrix [DecidableEq K] [Fintype ι] (C : Submodule K (ι → K)) (k : ℕ)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    ∃ G : Matrix (Fin k) ι K, ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0 := by
  let b : Module.Basis (Fin k) K C := Module.finBasisOfFinrankEq K C hC_dim
  let G : Matrix (Fin k) ι K := Matrix.of fun i a => (b i).1 a
  refine ⟨G, fun f hf hdet0 => ?_⟩
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => G i (f j)
  have hdetM : M.det = 0 := hdet0
  have hdetMt : Mᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdetM
  obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetMt
  let v : ι → K := ∑ i : Fin k, c i • (b i).1
  have hvC : v ∈ C := C.sum_mem fun i _ => C.smul_mem (c i) (b i).2
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcomb : (∑ i : Fin k, c i • b i : C) = 0 := by
      apply Subtype.ext
      simpa [v] using hv0
    have hc0 : ∀ i, c i = 0 := fun i =>
      Fintype.linearIndependent_iff.mp b.linearIndependent c hcomb i
    exact hc_ne (funext hc0)
  have hv_zero : ∀ j : Fin k, v (f j) = 0 := by
    intro j
    have hrow := congr_fun hMc j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, G,
      Pi.zero_apply] at hrow
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hrow]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun a : ι => v a = 0) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_zero j⟩
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hle1
  have hle2 := hmds v hvC hv_ne
  rw [hC_dim] at hle2
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact hc_ne (funext fun i => i.elim0)
  · omega

/-- Column tuple for `detH`: the sorted `(k - 1)` elements of `H` followed by `w`. -/
def colsH {k : ℕ} (H : Finset ι) (hH : H.card = k - 1) (w : ι) : Fin k → ι :=
  fun j =>
    if hj : j.1 < k - 1 then (H.orderEmbOfFin hH) ⟨j.1, hj⟩ else w

/-- `detH G H hH w`: determinant of `G` on the sorted `(k - 1)`-subset `H` followed by `w`. -/
def detH {k : ℕ} (G : Matrix (Fin k) ι K) (H : Finset ι) (hH : H.card = k - 1) (w : ι) : K :=
  detCols G (colsH H hH w)

/-- Column tuple for `detE`: the sorted `(k - 2)` elements of `E` followed by `x` and `y`. -/
def colsE {k : ℕ} (E : Finset ι) (hE : E.card = k - 2) (x y : ι) : Fin k → ι :=
  fun j =>
    if hj : j.1 < k - 2 then (E.orderEmbOfFin hE) ⟨j.1, hj⟩
    else if j.1 = k - 2 then x
    else y

/-- `detE G E hE x y`: determinant of `G` on the sorted `(k - 2)`-subset `E` followed by `x, y`. -/
def detE {k : ℕ} (G : Matrix (Fin k) ι K) (E : Finset ι) (hE : E.card = k - 2) (x y : ι) : K :=
  detCols G (colsE E hE x y)

lemma colsH_injective {k : ℕ} (H : Finset ι) (hH : H.card = k - 1)
    (w : ι) (hw : w ∉ H) : Function.Injective (colsH H hH w) := by
  intro j₁ j₂ heq
  simp only [colsH] at heq
  by_cases h₁ : j₁.1 < k - 1 <;> by_cases h₂ : j₂.1 < k - 1
  · simp only [h₁, h₂, ↓reduceDIte] at heq
    have hfin := (H.orderEmbOfFin hH).injective heq
    exact Fin.ext (Fin.mk.inj hfin)
  · simp only [h₁, h₂, ↓reduceDIte] at heq
    exact absurd (heq ▸ Finset.orderEmbOfFin_mem H hH ⟨j₁.1, h₁⟩) hw
  · simp only [h₁, h₂, ↓reduceDIte] at heq
    exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem H hH ⟨j₂.1, h₂⟩) hw
  · exact Fin.ext (by omega)

lemma colsE_injective {k : ℕ} (hk : 3 ≤ k) (E : Finset ι) (hE : E.card = k - 2)
    (x y : ι) (hx : x ∉ E) (hy : y ∉ E) (hxy : x ≠ y) :
    Function.Injective (colsE E hE x y) := by
  intro j₁ j₂ heq
  simp only [colsE] at heq
  by_cases h₁ : j₁.1 < k - 2
  · simp only [h₁, ↓reduceDIte] at heq
    by_cases h₂ : j₂.1 < k - 2
    · simp only [h₂, ↓reduceDIte] at heq
      have hfin := (E.orderEmbOfFin hE).injective heq
      exact Fin.ext (Fin.mk.inj hfin)
    · simp only [h₂, ↓reduceDIte] at heq
      by_cases h₂' : j₂.1 = k - 2
      · simp only [h₂', ↓reduceIte] at heq
        exact absurd (heq ▸ Finset.orderEmbOfFin_mem E hE ⟨j₁.1, h₁⟩) hx
      · simp only [h₂', ↓reduceIte] at heq
        exact absurd (heq ▸ Finset.orderEmbOfFin_mem E hE ⟨j₁.1, h₁⟩) hy
  · simp only [h₁, ↓reduceDIte] at heq
    by_cases h₂ : j₂.1 < k - 2
    · simp only [h₂, ↓reduceDIte] at heq
      by_cases h₁' : j₁.1 = k - 2
      · simp only [h₁', ↓reduceIte] at heq
        exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem E hE ⟨j₂.1, h₂⟩) hx
      · simp only [h₁', ↓reduceIte] at heq
        exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem E hE ⟨j₂.1, h₂⟩) hy
    · simp only [h₂, ↓reduceDIte] at heq
      by_cases h₁' : j₁.1 = k - 2 <;> by_cases h₂' : j₂.1 = k - 2
      · exact Fin.ext (by omega)
      · simp only [h₁', h₂', ↓reduceIte] at heq; exact absurd heq hxy
      · simp only [h₁', h₂', ↓reduceIte] at heq; exact absurd heq.symm hxy
      · exact Fin.ext (by omega)

/-- **Sign-Independence Lemma**: For any `(k - 2)`-subset `E` and `z ∉ E`, letting `H = insert z E`,
    there exists a sign `ε ∈ K` with `ε ^ 2 = 1` (depending ONLY on `E` and `z`, NOT on `w`)
    such that `detE G E hE z w = ε * detH G H hH w` for every `w : ι`. -/
lemma detE_eq_sign_mul_detH {k : ℕ} (G : Matrix (Fin k) ι K) (hk : 3 ≤ k)
    (E : Finset ι) (hE : E.card = k - 2) (z : ι) (hz : z ∉ E)
    (hH : (insert z E).card = k - 1) :
    ∃ ε : K, ε ^ 2 = 1 ∧ ∀ w : ι, detE G E hE z w = ε * detH G (insert z E) hH w := by
  let H : Finset ι := insert z E
  let g₁ : Fin (k - 1) → H := fun j =>
    if hj : j.1 < k - 2 then ⟨(E.orderEmbOfFin hE) ⟨j.1, hj⟩,
      Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem E hE ⟨j.1, hj⟩)⟩
    else ⟨z, Finset.mem_insert_self z E⟩
  let g₂ : Fin (k - 1) → H := fun j =>
    ⟨(H.orderEmbOfFin hH) j, Finset.orderEmbOfFin_mem H hH j⟩
  have hg₁_inj : Function.Injective g₁ := by
    intro a b hab
    have hv := congr_arg Subtype.val hab
    simp only [g₁] at hv
    by_cases ha : a.1 < k - 2 <;> by_cases hb : b.1 < k - 2
    · simp only [ha, hb, ↓reduceDIte] at hv
      have hfin := (E.orderEmbOfFin hE).injective hv
      exact Fin.ext (Fin.mk.inj hfin)
    · simp only [ha, hb, ↓reduceDIte] at hv
      exact absurd (hv ▸ Finset.orderEmbOfFin_mem E hE ⟨a.1, ha⟩) hz
    · simp only [ha, hb, ↓reduceDIte] at hv
      exact absurd (hv.symm ▸ Finset.orderEmbOfFin_mem E hE ⟨b.1, hb⟩) hz
    · exact Fin.ext (by omega)
  have hg₂_inj : Function.Injective g₂ := fun a b hab =>
    (H.orderEmbOfFin hH).injective (congr_arg Subtype.val hab)
  have hcard_H : Fintype.card H = Fintype.card (Fin (k - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hH
  let e₁ : Fin (k - 1) ≃ H := Equiv.ofBijective g₁ ((Fintype.bijective_iff_injective_and_card g₁).mpr
    ⟨hg₁_inj, hcard_H.symm⟩)
  let e₂ : Fin (k - 1) ≃ H := Equiv.ofBijective g₂ ((Fintype.bijective_iff_injective_and_card g₂).mpr
    ⟨hg₂_inj, hcard_H.symm⟩)
  let τ : Equiv.Perm (Fin (k - 1)) := e₁.trans e₂.symm
  let σfun : Fin k → Fin k := fun j =>
    if hj : j.1 < k - 1 then ⟨(τ ⟨j.1, hj⟩).1, by omega⟩ else j
  have hσ_inj : Function.Injective σfun := by
    intro a b hab
    simp only [σfun] at hab
    by_cases ha : a.1 < k - 1 <;> by_cases hb : b.1 < k - 1
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hval : (τ ⟨a.1, ha⟩).1 = (τ ⟨b.1, hb⟩).1 := Fin.mk.inj hab
      have hτ := τ.injective (Fin.ext hval)
      exact Fin.ext (Fin.mk.inj hτ)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hlt : (τ ⟨a.1, ha⟩).1 < k - 1 := (τ ⟨a.1, ha⟩).2
      have hv : (τ ⟨a.1, ha⟩).1 = b.1 := congr_arg Fin.val hab
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hlt : (τ ⟨b.1, hb⟩).1 < k - 1 := (τ ⟨b.1, hb⟩).2
      have hv : a.1 = (τ ⟨b.1, hb⟩).1 := congr_arg Fin.val hab
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab; exact hab
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun
    ((Fintype.bijective_iff_injective_and_card σfun).mpr ⟨hσ_inj, rfl⟩)
  refine ⟨((Equiv.Perm.sign σ : ℤ) : K), by
    have hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
    rcases hs with h | h <;> simp [h], ?_⟩
  intro w
  have hcols : ∀ j : Fin k, colsE E hE z w j = colsH H hH w (σ j) := by
    intro j
    by_cases hj : j.1 < k - 1
    · have hσj : σ j = ⟨(τ ⟨j.1, hj⟩).1, by omega⟩ := by simp [σ, σfun, hj]
      have hlt : (σ j).1 < k - 1 := by rw [hσj]; exact (τ ⟨j.1, hj⟩).2
      have hval : (g₂ (τ ⟨j.1, hj⟩)).1 = (g₁ ⟨j.1, hj⟩).1 := by
        have : e₂ (τ ⟨j.1, hj⟩) = e₁ ⟨j.1, hj⟩ := by simp [τ]
        exact congr_arg Subtype.val this
      simp only [colsH, hlt, ↓reduceDIte]
      have hfin_eq : (⟨(σ j).1, hlt⟩ : Fin (k - 1)) = τ ⟨j.1, hj⟩ := by
        ext; simp [hσj]
      rw [hfin_eq]
      change colsE E hE z w j = (g₂ (τ ⟨j.1, hj⟩)).1
      rw [hval]
      simp only [colsE, g₁]
      by_cases hj2 : j.1 < k - 2
      · simp [hj2]
      · have hjeq : j.1 = k - 2 := by omega
        simp [hjeq]
    · have hσj : σ j = j := by simp [σ, σfun, hj]
      have hj2 : ¬ j.1 < k - 2 := by omega
      have hjne : j.1 ≠ k - 2 := by omega
      simp [colsE, colsH, hσj, hj, hj2, hjne]
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => G i (colsH H hH w j)
  have hM_sub : (Matrix.of fun i j => G i (colsE E hE z w j)) = M.submatrix id σ := by
    ext i j
    simp [M, hcols j]
  change (Matrix.of fun i j => G i (colsE E hE z w j)).det = _
  rw [hM_sub]
  have hdet_perm : (M.submatrix id σ).det = ((Equiv.Perm.sign σ : ℤ) : K) * M.det := by
    rw [← Matrix.det_transpose]
    have htr : (M.submatrix id σ)ᵀ = Mᵀ.submatrix σ id := by ext i j; rfl
    rw [htr, Matrix.det_permute, Matrix.det_transpose]
  exact hdet_perm

/-- **Direct `det` Formula for `I_k` with Last Two Columns Replaced**:
    If `N : Matrix (Fin k) (Fin k) K` (`k ≥ 3`) agrees with `1` on columns `0, ..., k - 3` and has
    columns `k - 2, k - 1` equal to `c₁, c₂`, then
      `N.det = c₁ ⟨k - 2, _⟩ * c₂ ⟨k - 1, _⟩ - c₁ ⟨k - 1, _⟩ * c₂ ⟨k - 2, _⟩`. -/
lemma det_last_two_cols_replace {k : ℕ} (hk : 3 ≤ k) (c₁ c₂ : Fin k → K) :
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    let N : Matrix (Fin k) (Fin k) K := Matrix.of fun i j =>
      if j.1 < k - 2 then (if i = j then 1 else 0)
      else if j.1 = k - 2 then c₁ i
      else c₂ i
    N.det = c₁ i₁ * c₂ i₂ - c₁ i₂ * c₂ i₁ := by
  intro i₁ i₂ N
  have hi₁₂ : i₁ ≠ i₂ := fun h => by have := congr_arg Fin.val h; simp [i₁, i₂] at this; omega
  rw [Matrix.det_apply]
  let S : Finset (Equiv.Perm (Fin k)) := {1, Equiv.swap i₁ i₂}
  have hsum : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, N (σ i) i =
      ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : Fin k, N (σ i) i := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun σ _ hσS => ?_).symm
    have hex : ∃ j : Fin k, j.1 < k - 2 ∧ σ j ≠ j := by
      by_contra hall
      push Not at hall
      have hmem1 : σ i₁ = i₁ ∨ σ i₁ = i₂ := by
        by_contra hnot
        push Not at hnot
        have hlt : (σ i₁).1 < k - 2 := by
          have := (σ i₁).2
          have h1 : (σ i₁).1 ≠ k - 2 := fun h => hnot.1 (Fin.ext h)
          have h2 : (σ i₁).1 ≠ k - 1 := fun h => hnot.2 (Fin.ext h)
          omega
        exact hnot.1 (σ.injective (hall (σ i₁) hlt))
      have hmem2 : σ i₂ = i₁ ∨ σ i₂ = i₂ := by
        by_contra hnot
        push Not at hnot
        have hlt : (σ i₂).1 < k - 2 := by
          have := (σ i₂).2
          have h1 : (σ i₂).1 ≠ k - 2 := fun h => hnot.1 (Fin.ext h)
          have h2 : (σ i₂).1 ≠ k - 1 := fun h => hnot.2 (Fin.ext h)
          omega
        exact hnot.2 (σ.injective (hall (σ i₂) hlt))
      apply hσS
      rcases hmem1 with h1 | h1
      · have h2 : σ i₂ = i₂ := by
          rcases hmem2 with h2' | h2'
          · exact absurd (σ.injective (h1.trans h2'.symm)) hi₁₂
          · exact h2'
        have hσ1 : σ = 1 := by
          ext j
          by_cases hj : j.1 < k - 2
          · exact congr_arg Fin.val (hall j hj)
          · by_cases hj1 : j = i₁
            · rw [hj1, h1]; rfl
            · have hj2 : j = i₂ := Fin.ext (by
                have hjlt := j.2
                have hne : j.1 ≠ k - 2 := fun h => hj1 (Fin.ext h)
                change j.1 = k - 1; omega)
              rw [hj2, h2]; rfl
        exact hσ1 ▸ Finset.mem_insert_self _ _
      · have h2 : σ i₂ = i₁ := by
          rcases hmem2 with h2' | h2'
          · exact h2'
          · exact absurd (σ.injective (h1.trans h2'.symm)) hi₁₂
        have hσsw : σ = Equiv.swap i₁ i₂ := by
          ext j
          by_cases hj : j.1 < k - 2
          · have hj1 : j ≠ i₁ := fun h => by subst h; simp [i₁] at hj
            have hj2 : j ≠ i₂ := fun h => by subst h; simp [i₂] at hj; omega
            rw [hall j hj, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
          · by_cases hj1 : j = i₁
            · rw [hj1, h1, Equiv.swap_apply_left]
            · have hj2 : j = i₂ := Fin.ext (by
                have hjlt := j.2
                have hne : j.1 ≠ k - 2 := fun h => hj1 (Fin.ext h)
                change j.1 = k - 1; omega)
              rw [hj2, h2, Equiv.swap_apply_right]
        exact hσsw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨j, hjlt, hσj⟩ := hex
    have hN0 : N (σ j) j = 0 := by simp [N, hjlt, hσj]
    have hprod0 : (∏ i : Fin k, N (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hN0
    rw [hprod0, smul_zero]
  rw [hsum]
  have h1_ne_sw : (1 : Equiv.Perm (Fin k)) ≠ Equiv.swap i₁ i₂ := by
    intro h
    have := Equiv.congr_fun h i₁
    simp [hi₁₂] at this
  rw [Finset.sum_pair h1_ne_sw]
  have hprod1 : (∏ i : Fin k, N ((1 : Equiv.Perm (Fin k)) i) i) = c₁ i₁ * c₂ i₂ := by
    have hsub2 : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub2]
    · rw [Finset.prod_pair hi₁₂]
      simp [N, i₁, i₂, show ¬ k - 1 < k - 2 by omega, show k - 1 ≠ k - 2 by omega]
    · intro j _ hj
      have hj1 : j ≠ i₁ := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hj2 : j ≠ i₂ := fun h => hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have hjlt : j.1 < k - 2 := by
        have := j.2
        have : j.1 ≠ k - 2 := fun h => hj1 (Fin.ext h)
        have : j.1 ≠ k - 1 := fun h => hj2 (Fin.ext h)
        omega
      simp [N, hjlt]
  have hprod2 : (∏ i : Fin k, N ((Equiv.swap i₁ i₂) i) i) = c₁ i₂ * c₂ i₁ := by
    have hsub2 : ({i₁, i₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub2]
    · rw [Finset.prod_pair hi₁₂]
      simp [N, i₁, i₂, show ¬ k - 1 < k - 2 by omega, show k - 1 ≠ k - 2 by omega]
    · intro j _ hj
      have hj1 : j ≠ i₁ := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
      have hj2 : j ≠ i₂ := fun h => hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      have hjlt : j.1 < k - 2 := by
        have := j.2
        have : j.1 ≠ k - 2 := fun h => hj1 (Fin.ext h)
        have : j.1 ≠ k - 1 := fun h => hj2 (Fin.ext h)
        omega
      simp [N, hjlt, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  rw [hprod1, hprod2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hi₁₂]
  simp [sub_eq_add_neg]

/-- **Plücker Determinant Factorization**:
    Given a generator matrix `G` with all `k × k` distinct-column minors nonzero, a `(k - 2)`-subset
    `E`, and two distinct coordinates `x, y ∉ E`, there exist `d ∈ K^\times` and `u, v : ι → K`
    such that for ALL `r₁, r₂ : ι`:
      `detE G E hE r₁ r₂ = d * (u r₁ * v r₂ - v r₁ * u r₂)`. -/
lemma exists_detE_plucker_coords {k : ℕ} (G : Matrix (Fin k) ι K) (hk : 3 ≤ k)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (E : Finset ι) (hE : E.card = k - 2) (x y : ι) (hx : x ∉ E) (hy : y ∉ E) (hxy : x ≠ y) :
    ∃ (d : K) (u v : ι → K), d ≠ 0 ∧
      ∀ r₁ r₂ : ι, detE G E hE r₁ r₂ = d * (u r₁ * v r₂ - v r₁ * u r₂) := by
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => G i (colsE E hE x y j)
  have hd_ne : M.det ≠ 0 := hG (colsE E hE x y) (colsE_injective hk E hE x y hx hy hxy)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hd_ne
  let i₁ : Fin k := ⟨k - 2, by omega⟩
  let i₂ : Fin k := ⟨k - 1, by omega⟩
  let u : ι → K := fun r => (M⁻¹ *ᵥ (fun i => G i r)) i₁
  let v : ι → K := fun r => (M⁻¹ *ᵥ (fun i => G i r)) i₂
  refine ⟨M.det, u, v, hd_ne, fun r₁ r₂ => ?_⟩
  let c₁ : Fin k → K := M⁻¹ *ᵥ (fun i => G i r₁)
  let c₂ : Fin k → K := M⁻¹ *ᵥ (fun i => G i r₂)
  let N : Matrix (Fin k) (Fin k) K := Matrix.of fun i j =>
    if j.1 < k - 2 then (if i = j then 1 else 0)
    else if j.1 = k - 2 then c₁ i
    else c₂ i
  have hMN : M * N = Matrix.of fun i j => G i (colsE E hE r₁ r₂ j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, N, colsE]
    by_cases hj : j.1 < k - 2
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single j]
      · simp [M, colsE, hj]
      · intro l _ hlj; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · by_cases hj1 : j.1 = k - 2
      · simp only [hj1, ↓reduceIte]
        have hmul : (M *ᵥ c₁) i = G i r₁ := by
          simp only [c₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using hmul
      · simp only [hj, ↓reduceDIte, hj1, ↓reduceIte]
        have hmul : (M *ᵥ c₂) i = G i r₂ := by
          simp only [c₂, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
        simpa [Matrix.mulVec, dotProduct] using hmul
  change (Matrix.of fun i j => G i (colsE E hE r₁ r₂ j)).det = _
  rw [← hMN, Matrix.det_mul, det_last_two_cols_replace hk c₁ c₂]

/-- Product of `t` linear forms `∏ p ∈ T, (u * p.2 - v * p.1)` expands as a `t`-homogeneous
    polynomial `∑ j ∈ range (t + 1), c j * u^(t - j) * v^j`. -/
lemma prod_linear_forms_eq_homogeneous {α : Type*} [DecidableEq α]
    (T : Finset α) (a b : α → K) :
    ∃ c : ℕ → K, ∀ u v : K,
      (∏ p ∈ T, (u * b p - v * a p)) =
      ∑ j ∈ Finset.range (T.card + 1), c j * u ^ (T.card - j) * v ^ j := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun j => if j = 0 then 1 else 0, fun u v => by simp⟩
  | @insert p₀ T hp₀ ih =>
    obtain ⟨c, hc⟩ := ih
    let t := T.card
    let c' : ℕ → K := fun j =>
      (if j ≤ t then c j * b p₀ else 0) - (if 1 ≤ j ∧ j ≤ t + 1 then c (j - 1) * a p₀ else 0)
    refine ⟨c', fun u v => ?_⟩
    rw [Finset.prod_insert hp₀, hc u v, Finset.card_insert_of_notMem hp₀]
    change (u * b p₀ - v * a p₀) * (∑ j ∈ Finset.range (t + 1), c j * u ^ (t - j) * v ^ j) =
      ∑ j ∈ Finset.range (t + 2), c' j * u ^ (t + 1 - j) * v ^ j
    have hsplit : (u * b p₀ - v * a p₀) * (∑ j ∈ Finset.range (t + 1), c j * u ^ (t - j) * v ^ j) =
        (∑ j ∈ Finset.range (t + 1), (c j * b p₀) * u ^ (t + 1 - j) * v ^ j) -
        (∑ j ∈ Finset.range (t + 1), (c j * a p₀) * u ^ (t - j) * v ^ (j + 1)) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : t + 1 - j = (t - j) + 1 := by omega
        rw [hexp, pow_succ]; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
    rw [hsplit]
    have hsum1 : ∑ j ∈ Finset.range (t + 2), (if j ≤ t then c j * b p₀ else 0) * u ^ (t + 1 - j) * v ^ j =
        ∑ j ∈ Finset.range (t + 1), (c j * b p₀) * u ^ (t + 1 - j) * v ^ j := by
      rw [Finset.sum_range_succ]
      simp only [show ¬ t + 1 ≤ t by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hj_le]
    have hsum2 : ∑ j ∈ Finset.range (t + 2),
        (if 1 ≤ j ∧ j ≤ t + 1 then c (j - 1) * a p₀ else 0) * u ^ (t + 1 - j) * v ^ j =
        ∑ j ∈ Finset.range (t + 1), (c j * a p₀) * u ^ (t - j) * v ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0 ∧ 0 ≤ t + 1) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ t + 1 := by omega
      simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, show t + 1 - (j + 1) = t - j by omega]
    rw [← hsum1, ← hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [c']; ring

/-- **Homogeneous `ℙ¹(K)` Lagrange Zero-Sum Without `u ≠ 0` Assumption (when `|B| < |K|`)**:
    Removes the `∀ x ∈ B, u x ≠ 0` hypothesis from `homogeneous_lagrange_zero_sum` by applying a
    linear shear `(u', v') = (u + λ * v, v)` with `λ ∈ K` avoiding at most `|B|` forbidden slopes. -/
theorem homogeneous_lagrange_zero_sum_of_card_lt [Fintype K] [DecidableEq K]
    (B : Finset ι) (t : ℕ) (hB : B.card = t + 2) (hB_lt : B.card < Fintype.card K)
    (u v : ι → K)
    (hdet : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → u x * v y - v x * u y ≠ 0)
    (c : ℕ → K) :
    (∑ x ∈ B, (∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j) /
        (∏ y ∈ B.erase x, (u x * v y - v x * u y))) = 0 := by
  have hnz : ∀ x ∈ B, u x ≠ 0 ∨ v x ≠ 0 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ B, y ≠ x := by
      have hcard_pos : 0 < (B.erase x).card := by rw [Finset.card_erase_of_mem hx, hB]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
    by_contra hboth
    push Not at hboth
    exact hdet x hx y hy hyx.symm (by simp [hboth.1, hboth.2])
  let bad : Finset K := B.image (fun x => -u x / v x)
  have hbad_lt : bad.card < (Finset.univ : Finset K).card := by
    calc bad.card ≤ B.card := Finset.card_image_le
      _ < Fintype.card K := hB_lt
      _ = (Finset.univ : Finset K).card := (Finset.card_univ).symm
  obtain ⟨lam, _, hlam_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  let u' : ι → K := fun x => u x + lam * v x
  have hu' : ∀ x ∈ B, u' x ≠ 0 := by
    intro x hx h0
    by_cases hvx : v x = 0
    · rcases hnz x hx with hux | hvx'
      · exact hux (by simpa [u', hvx] using h0)
      · exact hvx' hvx
    · apply hlam_not
      refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
      field_simp [hvx]
      linear_combination -h0
  have hdet' : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → u' x * v y - v x * u' y = u x * v y - v x * u y := by
    intro x _ y _ _; simp only [u']; ring
  let c' : ℕ → K := fun m =>
    ∑ j ∈ Finset.range (t + 1),
      if j ≤ m then c j * ((t - j).choose (m - j) : K) * (-lam) ^ (m - j) else 0
  have hpoly : ∀ x ∈ B,
      (∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j) =
      (∑ m ∈ Finset.range (t + 1), c' m * (u' x) ^ (t - m) * (v x) ^ m) := by
    intro x _
    have hux_eq : u x = u' x + (-lam) * v x := by simp [u']
    calc ∑ j ∈ Finset.range (t + 1), c j * (u x) ^ (t - j) * (v x) ^ j
        = ∑ j ∈ Finset.range (t + 1),
            ∑ r ∈ Finset.range (t - j + 1),
              c j * ((t - j).choose r : K) * (-lam) ^ r * (u' x) ^ (t - j - r) * (v x) ^ (j + r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hux_eq, add_comm (u' x), add_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_pow, pow_add]; ring
      _ = ∑ j ∈ Finset.range (t + 1),
            ∑ m ∈ Finset.range (t + 1),
              (if j ≤ m then c j * ((t - j).choose (m - j) : K) * (-lam) ^ (m - j) else 0) *
                (u' x) ^ (t - m) * (v x) ^ m := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hite : ∀ m ∈ Finset.range (t + 1),
              (if j ≤ m then c j * ((t - j).choose (m - j) : K) * (-lam) ^ (m - j) else 0) *
                (u' x) ^ (t - m) * (v x) ^ m =
              if j ≤ m then
                c j * ((t - j).choose (m - j) : K) * (-lam) ^ (m - j) *
                  (u' x) ^ (t - m) * (v x) ^ m
              else 0 := fun m _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
          refine Finset.sum_bij (fun r _ => j + r)
            (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hr; omega), Nat.le_add_right j r⟩)
            (fun r₁ _ r₂ _ h => by omega)
            (fun m hm => ⟨m - j, Finset.mem_range.mpr (by
              have hm1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
              have hm2 := (Finset.mem_filter.mp hm).2; omega),
              Nat.add_sub_of_le (Finset.mem_filter.mp hm).2⟩)
            (fun r _ => by
              have h1 : j + r - j = r := Nat.add_sub_cancel_left j r
              have h2 : t - (j + r) = t - j - r := (Nat.sub_sub t j r).symm
              simp [h1, h2])
      _ = ∑ m ∈ Finset.range (t + 1), c' m * (u' x) ^ (t - m) * (v x) ^ m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [c', Finset.sum_mul]
  have hzero := homogeneous_lagrange_zero_sum B t hB u' v hu'
    (fun x hx y hy hxy => by rw [hdet' x hx y hy hxy]; exact hdet x hx y hy hxy) c'
  rw [← hzero]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hpoly x hx]
  congr 1
  refine Finset.prod_congr rfl fun y hy => ?_
  exact (hdet' x hx y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm).symm

/-- **Finite-Field `ℙ¹(K)` Tangent Product Identity (Ball 2012, Key Lemma)**:
    Let `R ⊆ ι`, `u, v : ι → K` be such that `u r₁ * v r₂ - v r₁ * u r₂ ≠ 0` for all distinct
    `r₁, r₂ ∈ R`, with `|R| ≥ 2` and `|R| ≤ |K| + 1`. Letting `t = |K| + 1 - |R|`, there exist
    a nonzero constant `C₀ ∈ K^\times` and `c : ℕ → K` such that for EVERY `z ∈ R`:
      `(∏ w ∈ R.erase z, (u z * v w - v z * u w))⁻¹ =
          C₀ * ∑ j ∈ Finset.range (t + 1), c j * (u z) ^ (t - j) * (v z) ^ j`. -/
lemma p1_tangent_product_is_homogeneous [Fintype K] [DecidableEq K]
    (R : Finset ι) (hR2 : 2 ≤ R.card)
    (u v : ι → K)
    (hdet : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → u r₁ * v r₂ - v r₁ * u r₂ ≠ 0) :
    let t := Fintype.card K + 1 - R.card
    ∃ (C₀ : K) (c : ℕ → K), C₀ ≠ 0 ∧ ∀ z ∈ R,
      (∏ w ∈ R.erase z, (u z * v w - v z * u w))⁻¹ =
        C₀ * (∑ j ∈ Finset.range (t + 1), c j * (u z) ^ (t - j) * (v z) ^ j) := by
  intro t
  have hnz : ∀ r ∈ R, u r ≠ 0 ∨ v r ≠ 0 := by
    intro r hr
    obtain ⟨w, hw, hwr⟩ : ∃ w ∈ R, w ≠ r := by
      have hpos : 0 < (R.erase r).card := by rw [Finset.card_erase_of_mem hr]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
    by_contra hboth
    push Not at hboth
    exact hdet r hr w hw hwr.symm (by simp [hboth.1, hboth.2])
  let P : Finset (K × K) := insert (0, 1) (Finset.univ.image (fun α : K => (1, α)))
  have h01_not : ((0 : K), (1 : K)) ∉ Finset.univ.image (fun α : K => ((1 : K), α)) := by
    intro h
    obtain ⟨α, _, hα⟩ := Finset.mem_image.mp h
    exact one_ne_zero (congr_arg Prod.fst hα)
  have hP_card : P.card = Fintype.card K + 1 := by
    rw [Finset.card_insert_of_notMem h01_not,
      Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.snd h), Finset.card_univ]
  let π : ι → K × K := fun r => if u r = 0 then (0, 1) else (1, v r / u r)
  let lam : ι → K := fun r => if u r = 0 then v r else u r
  have hlam_ne : ∀ r ∈ R, lam r ≠ 0 := by
    intro r hr
    simp only [lam]
    split_ifs with h0
    · exact (hnz r hr).resolve_left (not_not.mpr h0)
    · exact h0
  have hπ_mem : ∀ r ∈ R, π r ∈ P := by
    intro r _
    simp only [π, P]
    split_ifs
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hscale_u : ∀ r ∈ R, u r = lam r * (π r).1 := by
    intro r _; simp only [lam, π]; split_ifs with h0 <;> simp [h0]
  have hscale_v : ∀ r ∈ R, v r = lam r * (π r).2 := by
    intro r _; simp only [lam, π]; split_ifs with h0
    · simp
    · rw [mul_div_cancel₀ _ h0]
  have hπ_inj : Set.InjOn π (R : Set ι) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have h0 : u r₁ * v r₂ - v r₁ * u r₂ = 0 := by
      rw [hscale_u r₁ hr₁, hscale_v r₂ hr₂, hscale_v r₁ hr₁, hscale_u r₂ hr₂, heq]; ring
    exact hdet r₁ hr₁ r₂ hr₂ hne h0
  have hP_prod : ∀ z ∈ R, (∏ p ∈ P.erase (π z), (u z * p.2 - v z * p.1)) = -lam z := by
    intro z hz
    by_cases huz : u z = 0
    · have hπz : π z = (0, 1) := by simp [π, huz]
      have hlamz : lam z = v z := by simp [lam, huz]
      rw [hπz, hlamz, Finset.erase_insert h01_not,
        Finset.prod_image (fun a _ b _ h => congr_arg Prod.snd h)]
      simp only [huz, zero_mul, mul_one, zero_sub, Finset.prod_const, Finset.card_univ]
      rw [neg_pow, neg_one_pow_card, FiniteField.pow_card]
      ring
    · let α₀ : K := v z / u z
      have hπz : π z = (1, α₀) := by simp [π, huz, α₀]
      have hlamz : lam z = u z := by simp [lam, huz]
      rw [hπz, hlamz]
      have h01_ne : ((0 : K), (1 : K)) ≠ (1, α₀) := fun h => zero_ne_one (congr_arg Prod.fst h)
      have h01_mem : ((0 : K), (1 : K)) ∈ P.erase (1, α₀) :=
        Finset.mem_erase.mpr ⟨h01_ne, Finset.mem_insert_self _ _⟩
      rw [← Finset.mul_prod_erase _ _ h01_mem]
      simp only [mul_one, mul_zero, sub_zero]
      have hrem : (P.erase (1, α₀)).erase (0, 1) =
          (Finset.univ.erase α₀).image (fun α : K => ((1 : K), α)) := by
        ext p
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, and_true, P]
        constructor
        · rintro ⟨hp01, hpα₀, rfl | ⟨α, rfl⟩⟩
          · exact absurd rfl hp01
          · exact ⟨α, fun h => hpα₀ (by rw [h]), rfl⟩
        · rintro ⟨α, hα, rfl⟩
          exact ⟨fun h => one_ne_zero (congr_arg Prod.fst h),
            fun h => hα (congr_arg Prod.snd h), Or.inr ⟨α, rfl⟩⟩
      rw [hrem, Finset.prod_image (fun a _ b _ h => congr_arg Prod.snd h)]
      have hfac : ∀ α ∈ Finset.univ.erase α₀, u z * α - v z * 1 = u z * (α - α₀) := by
        intro α _
        simp only [α₀]
        field_simp [huz]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ α₀), Finset.card_univ]
      have hshift : (∏ α ∈ Finset.univ.erase α₀, (α - α₀)) = ∏ β ∈ Finset.univ.erase (0 : K), β := by
        refine Finset.prod_bij (fun α _ => α - α₀)
          (fun α hα => Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hα).1, Finset.mem_univ _⟩)
          (fun a _ b _ h => by linear_combination h)
          (fun β hβ => ⟨β + α₀, Finset.mem_erase.mpr ⟨by
            intro h; exact (Finset.mem_erase.mp hβ).1 (by linear_combination h), Finset.mem_univ _⟩,
            by ring⟩)
          (fun _ _ => rfl)
      rw [hshift, prod_nonzero_eq_neg_one K]
      have hpow : u z * (u z) ^ (Fintype.card K - 1) = (u z) ^ (Fintype.card K) := by
        have hpos : 0 < Fintype.card K := Fintype.card_pos
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      calc u z * ((u z) ^ (Fintype.card K - 1) * -1)
          = -(u z * (u z) ^ (Fintype.card K - 1)) := by ring
        _ = -(u z) ^ (Fintype.card K) := by rw [hpow]
        _ = -u z := by rw [FiniteField.pow_card]
  let T : Finset (K × K) := P \ (R.image π)
  have hR_img_sub : R.image π ⊆ P := fun p hp => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp; exact hπ_mem r hr
  have hT_card : T.card = t := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hR_img_sub, hP_card,
      Finset.card_image_of_injOn hπ_inj]
  obtain ⟨c, hc⟩ := prod_linear_forms_eq_homogeneous T (fun p : K × K => p.1) (fun p : K × K => p.2)
  let L : K := ∏ w ∈ R, lam w
  have hL_ne : L ≠ 0 := Finset.prod_ne_zero_iff.mpr hlam_ne
  refine ⟨-L⁻¹, c, neg_ne_zero.mpr (inv_ne_zero hL_ne), fun z hz => ?_⟩
  have hsplit_set : P.erase (π z) = T ∪ (R.erase z).image π := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, T]
    constructor
    · rintro ⟨hpne, hpP⟩
      by_cases hpimg : ∃ r ∈ R, π r = p
      · right
        obtain ⟨r, hr, rfl⟩ := hpimg
        exact ⟨r, ⟨fun h => hpne (by rw [h]), hr⟩, rfl⟩
      · exact Or.inl ⟨hpP, hpimg⟩
    · rintro (⟨hpP, hpnot⟩ | ⟨r, ⟨hrz, hrR⟩, rfl⟩)
      · exact ⟨fun h => hpnot ⟨z, hz, h.symm⟩, hpP⟩
      · exact ⟨fun h => hrz (hπ_inj hrR hz h), hπ_mem r hrR⟩
  have hdisj : Disjoint T ((R.erase z).image π) := by
    rw [Finset.disjoint_left]
    intro p hpT hpimg
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hpimg
    exact (Finset.mem_sdiff.mp hpT).2 (Finset.mem_image_of_mem π (Finset.mem_erase.mp hr).2)
  have hprod_eq := hP_prod z hz
  rw [hsplit_set, Finset.prod_union hdisj,
    Finset.prod_image (fun a ha b hb h => hπ_inj (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 h)] at hprod_eq
  have hdet_prod : (∏ w ∈ R.erase z, (u z * v w - v z * u w)) =
      (∏ w ∈ R.erase z, lam w) * (∏ w ∈ R.erase z, (u z * (π w).2 - v z * (π w).1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwR := (Finset.mem_erase.mp hw).2
    rw [hscale_u w hwR, hscale_v w hwR]; ring
  have hdet_ne : (∏ w ∈ R.erase z, (u z * v w - v z * u w)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w hw =>
      hdet z hz w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm
  have hL_split : lam z * (∏ w ∈ R.erase z, lam w) = L := Finset.mul_prod_erase R lam hz
  have hprod_rel : (∏ p ∈ T, (u z * p.2 - v z * p.1)) *
      (∏ w ∈ R.erase z, (u z * v w - v z * u w)) = -L := by
    calc (∏ p ∈ T, (u z * p.2 - v z * p.1)) * (∏ w ∈ R.erase z, (u z * v w - v z * u w))
        = (∏ w ∈ R.erase z, lam w) *
            ((∏ p ∈ T, (u z * p.2 - v z * p.1)) *
              (∏ w ∈ R.erase z, (u z * (π w).2 - v z * (π w).1))) := by
          rw [hdet_prod]; ring
      _ = (∏ w ∈ R.erase z, lam w) * (-lam z) := by rw [hprod_eq]
      _ = -(lam z * ∏ w ∈ R.erase z, lam w) := by ring
      _ = -L := by rw [hL_split]
  rw [← hT_card, ← hc (u z) (v z)]
  have hinv : (∏ w ∈ R.erase z, (u z * v w - v z * u w))⁻¹ =
      -L⁻¹ * (∏ p ∈ T, (u z * p.2 - v z * p.1)) := by
    field_simp [hdet_ne, hL_ne]
    linear_combination hprod_rel
  exact hinv

/-! ### Part 3: All-`+1`-Sign Simplex Identity & Ball's Double-Counting Contradiction -/

/-- Ball's canonical nonzero weight `Φ_A(H)` on `(k - 1)`-subsets `H ⊆ A`:
      `Φ_A(H) = ((∏ w ∈ univ \ H, detH H w) * (∏ w ∈ A \ H, detH H w))⁻¹`. -/
def ballWeight [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι K) (A H : Finset ι) : K :=
  if hH : H.card = k - 1 then
    ((∏ w ∈ Finset.univ \ H, detH G H hH w) * (∏ w ∈ A \ H, detH G H hH w))⁻¹
  else 0

lemma ballWeight_ne_zero [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι K)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (A H : Finset ι) (hH : H.card = k - 1) :
    ballWeight G A H ≠ 0 := by
  simp only [ballWeight, hH, ↓reduceDIte]
  refine inv_ne_zero (mul_ne_zero ?_ ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun w hw =>
      hG _ (colsH_injective H hH w (Finset.mem_sdiff.mp hw).2)
  · exact Finset.prod_ne_zero_iff.mpr fun w hw =>
      hG _ (colsH_injective H hH w (Finset.mem_sdiff.mp hw).2)

/-- **Ball's All-`+1`-Sign Simplex Identity (Arbitrary Characteristic)**:
    For any generator matrix `G` of an `[n, k]_q` MDS code (`k ≥ 3`), with `t = q + k - 1 - n`,
    `t + 2 < q`, and any `(k + t)`-subset `A ⊆ ι` and `(k - 2)`-subset `E ⊆ A`:
      `∑ z ∈ A \ E, ballWeight G A (insert z E) = 0`. -/
theorem ball_simplex_zero_sum [Fintype K] [DecidableEq K] [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι K) (hk : 3 ≤ k)
    (hG : ∀ f : Fin k → ι, Function.Injective f → detCols G f ≠ 0)
    (hn_le : Fintype.card ι ≤ Fintype.card K + k - 1)
    (t : ℕ) (ht : t = Fintype.card K + k - 1 - Fintype.card ι)
    (ht_lt : t + 2 < Fintype.card K)
    (A E : Finset ι) (hA : A.card = k + t) (hEA : E ⊆ A) (hE : E.card = k - 2) :
    (∑ z ∈ A \ E, ballWeight G A (insert z E)) = 0 := by
  let B : Finset ι := A \ E
  have hB_card : B.card = t + 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEA, hA, hE]; omega
  obtain ⟨x, hxB⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
  have hBer_pos : 0 < (B.erase x).card := by rw [Finset.card_erase_of_mem hxB, hB_card]; omega
  obtain ⟨y, hyBer⟩ := Finset.card_pos.mp hBer_pos
  have hyx : y ≠ x := (Finset.mem_erase.mp hyBer).1
  have hyB : y ∈ B := (Finset.mem_erase.mp hyBer).2
  have hxE : x ∉ E := (Finset.mem_sdiff.mp hxB).2
  have hyE : y ∉ E := (Finset.mem_sdiff.mp hyB).2
  obtain ⟨d, u, v, hd_ne, hplucker⟩ := exists_detE_plucker_coords G hk hG E hE x y hxE hyE hyx.symm
  let R : Finset ι := Finset.univ \ E
  have hR_card : R.card = Fintype.card ι - (k - 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ E), Finset.card_univ, hE]
  have hBR : B ⊆ R := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
  have hR_ge2 : 2 ≤ R.card := by
    have := Finset.card_le_card hBR; omega
  have ht_eq : Fintype.card K + 1 - R.card = t := by
    have hk_le_n : k ≤ Fintype.card ι := by
      have h1 : A.card ≤ Fintype.card ι := Finset.card_le_univ A
      omega
    omega
  have hdet_R : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → u r₁ * v r₂ - v r₁ * u r₂ ≠ 0 := by
    intro r₁ hr₁ r₂ hr₂ hne h0
    have hdet0 : detE G E hE r₁ r₂ = 0 := by rw [hplucker r₁ r₂, h0, mul_zero]
    exact hG _ (colsE_injective hk E hE r₁ r₂ (Finset.mem_sdiff.mp hr₁).2
      (Finset.mem_sdiff.mp hr₂).2 hne) hdet0
  obtain ⟨C₀, c, _, htan⟩ := p1_tangent_product_is_homogeneous R hR_ge2 u v hdet_R
  rw [ht_eq] at htan
  have hterm : ∀ z ∈ B,
      ballWeight G A (insert z E) =
      (C₀ * (d ^ (Fintype.card K + 1))⁻¹) *
        ((∑ j ∈ Finset.range (t + 1), c j * (u z) ^ (t - j) * (v z) ^ j) /
          (∏ w ∈ B.erase z, (u z * v w - v z * u w))) := by
    intro z hzB
    have hzE : z ∉ E := (Finset.mem_sdiff.mp hzB).2
    have hzR : z ∈ R := hBR hzB
    have hH_card : (insert z E).card = k - 1 := by
      rw [Finset.card_insert_of_notMem hzE, hE]; omega
    obtain ⟨ε, hε_sq, hε_eq⟩ := detE_eq_sign_mul_detH G hk E hE z hzE hH_card
    have hset1 : Finset.univ \ insert z E = R.erase z := by
      ext w; simp [R, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
    have hset2 : A \ insert z E = B.erase z := by
      ext w; simp [B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    have hcard_sum : (R.erase z).card + (B.erase z).card = Fintype.card K + 1 := by
      rw [Finset.card_erase_of_mem hzR, Finset.card_erase_of_mem hzB, hB_card]; omega
    have hprod_E_H :
        (∏ w ∈ R.erase z, detE G E hE z w) * (∏ w ∈ B.erase z, detE G E hE z w) =
        (∏ w ∈ Finset.univ \ insert z E, detH G (insert z E) hH_card w) *
        (∏ w ∈ A \ insert z E, detH G (insert z E) hH_card w) := by
      rw [hset1, hset2]
      have hp1 : (∏ w ∈ R.erase z, detE G E hE z w) =
          ε ^ (R.erase z).card * (∏ w ∈ R.erase z, detH G (insert z E) hH_card w) := by
        rw [Finset.prod_congr rfl (fun w _ => hε_eq w), Finset.prod_mul_distrib, Finset.prod_const]
      have hp2 : (∏ w ∈ B.erase z, detE G E hE z w) =
          ε ^ (B.erase z).card * (∏ w ∈ B.erase z, detH G (insert z E) hH_card w) := by
        rw [Finset.prod_congr rfl (fun w _ => hε_eq w), Finset.prod_mul_distrib, Finset.prod_const]
      rw [hp1, hp2]
      have hε_pow : ε ^ (R.erase z).card * ε ^ (B.erase z).card = 1 := by
        rw [← pow_add, hcard_sum, sq_eq_one_pow_card_add_one ε hε_sq]
      calc (ε ^ (R.erase z).card * ∏ w ∈ R.erase z, detH G (insert z E) hH_card w) *
            (ε ^ (B.erase z).card * ∏ w ∈ B.erase z, detH G (insert z E) hH_card w)
          = (ε ^ (R.erase z).card * ε ^ (B.erase z).card) *
              ((∏ w ∈ R.erase z, detH G (insert z E) hH_card w) *
                (∏ w ∈ B.erase z, detH G (insert z E) hH_card w)) := by ring
        _ = _ := by rw [hε_pow, one_mul]
    have hpR : (∏ w ∈ R.erase z, detE G E hE z w) =
        d ^ (R.erase z).card * (∏ w ∈ R.erase z, (u z * v w - v z * u w)) := by
      rw [Finset.prod_congr rfl (fun w _ => hplucker z w), Finset.prod_mul_distrib, Finset.prod_const]
    have hpB : (∏ w ∈ B.erase z, detE G E hE z w) =
        d ^ (B.erase z).card * (∏ w ∈ B.erase z, (u z * v w - v z * u w)) := by
      rw [Finset.prod_congr rfl (fun w _ => hplucker z w), Finset.prod_mul_distrib, Finset.prod_const]
    simp only [ballWeight, hH_card, ↓reduceDIte]
    rw [← hprod_E_H, hpR, hpB]
    have hd_pow : d ^ (R.erase z).card * d ^ (B.erase z).card = d ^ (Fintype.card K + 1) := by
      rw [← pow_add, hcard_sum]
    have hrearr : (d ^ (R.erase z).card * ∏ w ∈ R.erase z, (u z * v w - v z * u w)) *
        (d ^ (B.erase z).card * ∏ w ∈ B.erase z, (u z * v w - v z * u w)) =
        d ^ (Fintype.card K + 1) *
          ((∏ w ∈ R.erase z, (u z * v w - v z * u w)) *
            (∏ w ∈ B.erase z, (u z * v w - v z * u w))) := by
      rw [← hd_pow]; ring
    rw [hrearr, mul_inv, mul_inv, htan z hzR]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hlag := homogeneous_lagrange_zero_sum_of_card_lt B t hB_card (by omega) u v
    (fun r₁ hr₁ r₂ hr₂ hne => hdet_R r₁ (hBR hr₁) r₂ (hBR hr₂) hne) c
  rw [hlag, mul_zero]

/-- **Double-Counting Recurrence**:
    For any subset `A ⊆ ι`, any `(k - 1)`-subset `C₀ ⊆ A`, and any weight function
    `Φ : Finset ι → K` satisfying `∑ z ∈ A \ E, Φ (insert z E) = 0` for all `(k - 2)`-subsets `E ⊆ A`,
    letting `S m = ∑ H ∈ A.powersetCard (k - 1) with |H ∩ C₀| = m, Φ H`:
      `((j + 1 : ℕ) : K) * S (j + 1) + ((k - 1 - j : ℕ) : K) * S j = 0` for all `j ≤ k - 2`. -/
lemma simplex_double_counting_recurrence {k : ℕ} (hk : 3 ≤ k)
    (A C₀ : Finset ι)
    (Φ : Finset ι → K)
    (hzero : ∀ E ∈ A.powersetCard (k - 2), (∑ z ∈ A \ E, Φ (insert z E)) = 0)
    (j : ℕ) :
    ((j + 1 : ℕ) : K) *
      (∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = j + 1), Φ H) +
    ((k - 1 - j : ℕ) : K) *
      (∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = j), Φ H) = 0 := by
  let Ej : Finset (Finset ι) := (A.powersetCard (k - 2)).filter (fun E => (E ∩ C₀).card = j)
  let Hj : Finset (Finset ι) := (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = j)
  let Hj1 : Finset (Finset ι) := (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = j + 1)
  have hsum0 : (∑ E ∈ Ej, ∑ z ∈ A \ E, Φ (insert z E)) = 0 :=
    Finset.sum_eq_zero fun E hE => hzero E (Finset.mem_filter.mp hE).1
  have hsplit : ∀ E ∈ Ej,
      (∑ z ∈ A \ E, Φ (insert z E)) =
      (∑ z ∈ (A \ E).filter (fun z => z ∈ C₀), Φ (insert z E)) +
      (∑ z ∈ (A \ E).filter (fun z => z ∉ C₀), Φ (insert z E)) := fun E _ =>
    (Finset.sum_filter_add_sum_filter_not (A \ E) (fun z => z ∈ C₀) _).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hsum0
  have hpart1 : (∑ E ∈ Ej, ∑ z ∈ (A \ E).filter (fun z => z ∈ C₀), Φ (insert z E)) =
      ((j + 1 : ℕ) : K) * ∑ H ∈ Hj1, Φ H := by
    have hpair1 : (∑ E ∈ Ej, ∑ z ∈ (A \ E).filter (fun z => z ∈ C₀), Φ (insert z E)) =
        ∑ H ∈ Hj1, ∑ z ∈ H ∩ C₀, Φ H := by
      rw [Finset.sum_sigma' Ej (fun E => (A \ E).filter (fun z => z ∈ C₀)) (fun E z => Φ (insert z E)),
        Finset.sum_sigma' Hj1 (fun H => H ∩ C₀) (fun H _ => Φ H)]
      refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨E, z⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_sdiff, Ej, Hj1] at hp ⊢
        rcases hp with ⟨⟨⟨hEA, hEcard⟩, hEC⟩, ⟨⟨hzA, hzE⟩, hzC⟩⟩
        have hHA : insert z E ⊆ A := Finset.insert_subset_iff.mpr ⟨hzA, hEA⟩
        have hHcard : (insert z E).card = k - 1 := by
          rw [Finset.card_insert_of_notMem hzE, hEcard]; omega
        have hHC : ((insert z E) ∩ C₀).card = j + 1 := by
          have : (insert z E) ∩ C₀ = insert z (E ∩ C₀) := by
            ext a; by_cases ha : a = z <;> simp [ha, hzC]
          rw [this, Finset.card_insert_of_notMem (fun h => hzE (Finset.mem_inter.mp h).1), hEC]
        exact ⟨⟨⟨hHA, hHcard⟩, hHC⟩, Finset.mem_inter.mpr ⟨Finset.mem_insert_self z E, hzC⟩⟩
      · rintro ⟨E₁, z₁⟩ hp₁ ⟨E₂, z₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hins, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff, Ej] at hp₁ hp₂
        have hEeq : E₁ = E₂ := by
          rw [← Finset.erase_insert hp₁.2.1.2, hins, Finset.erase_insert hp₂.2.1.2]
        subst hEeq; rfl
      · rintro ⟨H, z⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_inter, Hj1] at hq
        rcases hq with ⟨⟨⟨hHA, hHcard⟩, hHC⟩, ⟨hzH, hzC⟩⟩
        refine ⟨⟨H.erase z, z⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_sdiff, Ej]
          have hEA : H.erase z ⊆ A := (Finset.erase_subset z H).trans hHA
          have hEcard : (H.erase z).card = k - 2 := by
            rw [Finset.card_erase_of_mem hzH, hHcard]; omega
          have hEC : ((H.erase z) ∩ C₀).card = j := by
            have : (H.erase z) ∩ C₀ = (H ∩ C₀).erase z := by
              ext a; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
            rw [this, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hzH, hzC⟩), hHC]; omega
          exact ⟨⟨⟨hEA, hEcard⟩, hEC⟩, ⟨⟨hHA hzH, Finset.notMem_erase z H⟩, hzC⟩⟩
        · simp [Finset.insert_erase hzH]
    rw [hpair1]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    rw [(Finset.mem_filter.mp hH).2]
  have hpart2 : (∑ E ∈ Ej, ∑ z ∈ (A \ E).filter (fun z => z ∉ C₀), Φ (insert z E)) =
      ((k - 1 - j : ℕ) : K) * ∑ H ∈ Hj, Φ H := by
    have hpair2 : (∑ E ∈ Ej, ∑ z ∈ (A \ E).filter (fun z => z ∉ C₀), Φ (insert z E)) =
        ∑ H ∈ Hj, ∑ z ∈ H \ C₀, Φ H := by
      rw [Finset.sum_sigma' Ej (fun E => (A \ E).filter (fun z => z ∉ C₀)) (fun E z => Φ (insert z E)),
        Finset.sum_sigma' Hj (fun H => H \ C₀) (fun H _ => Φ H)]
      refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨E, z⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_sdiff, Ej, Hj] at hp ⊢
        rcases hp with ⟨⟨⟨hEA, hEcard⟩, hEC⟩, ⟨⟨hzA, hzE⟩, hzC⟩⟩
        have hHA : insert z E ⊆ A := Finset.insert_subset_iff.mpr ⟨hzA, hEA⟩
        have hHcard : (insert z E).card = k - 1 := by
          rw [Finset.card_insert_of_notMem hzE, hEcard]; omega
        have hHC : ((insert z E) ∩ C₀).card = j := by
          have : (insert z E) ∩ C₀ = E ∩ C₀ := by
            ext a; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | haE, haC⟩
              · exact absurd haC hzC
              · exact ⟨haE, haC⟩
            · rintro ⟨haE, haC⟩; exact ⟨Or.inr haE, haC⟩
          rw [this, hEC]
        exact ⟨⟨⟨hHA, hHcard⟩, hHC⟩, ⟨Finset.mem_insert_self z E, hzC⟩⟩
      · rintro ⟨E₁, z₁⟩ hp₁ ⟨E₂, z₂⟩ hp₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hins, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff, Ej] at hp₁ hp₂
        have hEeq : E₁ = E₂ := by
          rw [← Finset.erase_insert hp₁.2.1.2, hins, Finset.erase_insert hp₂.2.1.2]
        subst hEeq; rfl
      · rintro ⟨H, z⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_sdiff, Hj] at hq
        rcases hq with ⟨⟨⟨hHA, hHcard⟩, hHC⟩, ⟨hzH, hzC⟩⟩
        refine ⟨⟨H.erase z, z⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.mem_sdiff, Ej]
          have hEA : H.erase z ⊆ A := (Finset.erase_subset z H).trans hHA
          have hEcard : (H.erase z).card = k - 2 := by
            rw [Finset.card_erase_of_mem hzH, hHcard]; omega
          have hEC : ((H.erase z) ∩ C₀).card = j := by
            have : (H.erase z) ∩ C₀ = H ∩ C₀ := by
              ext a; simp only [Finset.mem_inter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, haH⟩, haC⟩; exact ⟨haH, haC⟩
              · rintro ⟨haH, haC⟩; exact ⟨⟨fun h => hzC (h ▸ haC), haH⟩, haC⟩
            rw [this, hHC]
          exact ⟨⟨⟨hEA, hEcard⟩, hEC⟩, ⟨⟨hHA hzH, Finset.notMem_erase z H⟩, hzC⟩⟩
        · simp [Finset.insert_erase hzH]
    rw [hpair2]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2
    have hHC : (H ∩ C₀).card = j := (Finset.mem_filter.mp hH).2
    have hdiff : (H \ C₀).card = k - 1 - j := by
      rw [Finset.card_sdiff, Finset.inter_comm, hHC, hHcard]
    rw [hdiff]
  rw [hpart1, hpart2] at hsum0
  exact hsum0

end GeneratorDeterminants

/-! ### Part 4: Main Theorems — Ball (2012) `k ≤ p` MDS Conjecture & Complete Prime-Field MDS Conjecture -/

/-- **Core Non-Existence of `[q + 2, k]_q` MDS Codes for `3 ≤ k ≤ p` (Ball 2012, Theorem 1.1)**:
    Over any finite field `K` of characteristic `p = ringChar K` and cardinality `q = |K|`,
    if `3 ≤ k ≤ p`, `k ≤ q - 1`, and `2k - 3 ≤ q + 2`, then NO `[q + 2, k]_q` MDS code exists! -/
theorem no_mds_q_plus_2_of_k_le_char {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk3 : 3 ≤ k) (hkp : k ≤ ringChar K) (hkq : k ≤ Fintype.card K - 1)
    (h2k : 2 * k - 3 ≤ Fintype.card K + 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C)
    (hN : Fintype.card ι = Fintype.card K + 2) : False := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨G, hG⟩ := exists_mds_generator_matrix C k hC_dim hmds
  let t : ℕ := k - 3
  have ht : t = Fintype.card K + k - 1 - Fintype.card ι := by omega
  have ht_lt : t + 2 < Fintype.card K := by omega
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show k + t ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ, hN]; omega)
  obtain ⟨C₀, hC₀A, hC₀_card⟩ := Finset.exists_subset_card_eq (s := A)
    (show k - 1 ≤ A.card by rw [hA_card]; omega)
  let Φ : Finset ι → K := ballWeight G A
  let S : ℕ → K := fun m =>
    ∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = m), Φ H
  have hS0 : S 0 = 0 := by
    have hempty : (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro H hH h0
      have hHA : H ⊆ A := (Finset.mem_powersetCard.mp hH).1
      have hHcard : H.card = k - 1 := (Finset.mem_powersetCard.mp hH).2
      have hdisj : H ⊆ A \ C₀ := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨hHA ha, fun haC => ?_⟩
        have hpos : 0 < (H ∩ C₀).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, haC⟩⟩
        omega
      have hle := Finset.card_le_card hdisj
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC₀A, hA_card, hC₀_card, hHcard] at hle
      omega
    change ∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = 0), Φ H = 0
    rw [hempty, Finset.sum_empty]
  have hrec : ∀ j ≤ k - 2, ((j + 1 : ℕ) : K) * S (j + 1) + ((k - 1 - j : ℕ) : K) * S j = 0 := by
    intro j _
    convert simplex_double_counting_recurrence hk3 A C₀ Φ
      (fun E hE => ball_simplex_zero_sum G hk3 hG (by omega) t ht ht_lt A E hA_card
        (Finset.mem_powersetCard.mp hE).1 (Finset.mem_powersetCard.mp hE).2)
      j
  have hS_zero : ∀ j ≤ k - 1, S j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hS0
    | succ j ih =>
      intro hj
      have hj_le : j ≤ k - 2 := by omega
      have hSj : S j = 0 := ih (by omega)
      have hr := hrec j hj_le
      rw [hSj, mul_zero, add_zero] at hr
      have hcoeff_ne : ((j + 1 : ℕ) : K) ≠ 0 := by
        intro h0
        have hdvd : ringChar K ∣ j + 1 := (ringChar.spec K (j + 1)).mp h0
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      exact (mul_eq_zero.mp hr).resolve_left hcoeff_ne
  have hSk : S (k - 1) = Φ C₀ := by
    have hsing : (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = k - 1) = {C₀} := by
      ext H
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hHcard⟩, hHC⟩
        have hsub1 : H ∩ C₀ ⊆ H := Finset.inter_subset_left
        have hsub2 : H ∩ C₀ ⊆ C₀ := Finset.inter_subset_right
        have heq1 : H ∩ C₀ = H := Finset.eq_of_subset_of_card_le hsub1 (by omega)
        have heq2 : H ∩ C₀ = C₀ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
        exact heq1.symm.trans heq2
      · rintro rfl
        exact ⟨⟨hC₀A, hC₀_card⟩, by rw [Finset.inter_self, hC₀_card]⟩
    change ∑ H ∈ (A.powersetCard (k - 1)).filter (fun H => (H ∩ C₀).card = k - 1), Φ H = Φ C₀
    rw [hsing, Finset.sum_singleton]
  have hzero_k := hS_zero (k - 1) le_rfl
  rw [hSk] at hzero_k
  exact ballWeight_ne_zero G hG A C₀ hC₀_card hzero_k

/-- **Ball (2012) Theorem 1.1 (`k ≤ p` MDS Conjecture over Arbitrary Finite Fields `𝔽_{p^h}`)**:
    For **any** finite field `K` of characteristic `p = ringChar K` and order `q = |K|`,
    and any `k` with `3 ≤ k ≤ p`, `k ≤ q - 1`, and `2k - 3 ≤ q + 2`, every `[n, k]_q` MDS code
    satisfies `n ≤ q + 1`. -/
theorem ball_mds_conjecture_k_le_char {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk3 : 3 ≤ k) (hkp : k ≤ ringChar K) (hkq : k ≤ Fintype.card K - 1)
    (h2k : 2 * k - 3 ≤ Fintype.card K + 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
  rw [hC_dim] at hdim_S
  exact no_mds_q_plus_2_of_k_le_char (C.map (restrictLM (Subtype.val : S → ι))) k
    hk3 hkp hkq h2k hdim_S hmds_S (by simp [hS_card])

/-- **Dual High-Dimension Ball (2012) MDS Conjecture (`q + 2 - p ≤ k ≤ q - 1`)**:
    For **any** finite field `K` of characteristic `p = ringChar K` and order `q = |K|`,
    and any `k` with `q + 2 - p ≤ k ≤ q - 1` and `2(q + 2 - k) - 3 ≤ q + 2`, every `[n, k]_q`
    MDS code satisfies `n ≤ q + 1`. -/
theorem ball_mds_conjecture_dual_high_k {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : Fintype.card K + 2 - ringChar K ≤ k) (hk_hi : k ≤ Fintype.card K - 1)
    (h2k_dual : 2 * (Fintype.card K + 2 - k) - 3 ≤ Fintype.card K + 2)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, _, hS_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (show Fintype.card K + 2 ≤ (Finset.univ : Finset ι).card by rw [Finset.card_univ]; omega)
  have ⟨hdim_S, hmds_S⟩ := isMDS_puncture C hmds S (by rw [hC_dim, hS_card]; omega)
  rw [hC_dim] at hdim_S
  let CS := C.map (restrictLM (Subtype.val : S → ι))
  let k' : ℕ := Fintype.card K + 2 - k
  have hdual_dim : Module.finrank K (dualCode CS) = k' := by
    rw [dualCode_finrank_of_isMDS CS hmds_S, hdim_S]; simp [hS_card, k']
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hk'3 : 3 ≤ k' := by omega
  have hrc_le : ringChar K ≤ Fintype.card K := by
    obtain ⟨_, n, hcard⟩ := finite_field_char_prime_and_card K
    rw [hcard]
    exact Nat.le_self_pow n.ne_zero (ringChar K)
  have hk'p : k' ≤ ringChar K := by omega
  have hk'q : k' ≤ Fintype.card K - 1 := by
    by_cases hk2 : k = 2
    · exfalso
      have hle := no_mds_gt_q_plus_1_dim_2 CS (by rw [hdim_S, hk2]) hmds_S
      simp [hS_card] at hle
    · by_cases hk1 : k ≤ 1
      · -- `k ≤ 1` cannot satisfy `q + 2 - p ≤ k` when `p ≤ q`
        omega
      · omega
  exact no_mds_q_plus_2_of_k_le_char (dualCode CS) k' hk'3 hk'p hk'q h2k_dual
    hdual_dim (dualCode_isMDS CS hmds_S) (by simp [hS_card])

/-- **Complete Prime-Field MDS Conjecture (Ball 2012, Corollary 1.2)**:
    Over **every** prime field `𝔽_p` (`|K| = ringChar K`), for **every** dimension `2 ≤ k ≤ p - 1`,
    every `[n, k]_p` MDS code satisfies `n ≤ p + 1`! -/
theorem prime_field_mds_conjecture {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (hprime : Fintype.card K = ringChar K)
    (C : Submodule K (ι → K)) (k : ℕ)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ Fintype.card K - 1)
    (hC_dim : Module.finrank K C = k) (hmds : IsMDS C) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_cases hk2 : k = 2
  · exact no_mds_gt_q_plus_1_dim_2 C (by rw [hC_dim, hk2]) hmds
  · by_cases hsmall : 2 * k - 3 ≤ Fintype.card K + 2
    · exact ball_mds_conjecture_k_le_char C k (by omega) (by omega) hk_hi hsmall hC_dim hmds
    · exact ball_mds_conjecture_dual_high_k C k (by omega) hk_hi (by omega) hC_dim hmds

end FiniteFieldFermat.BallMDSConjecture
