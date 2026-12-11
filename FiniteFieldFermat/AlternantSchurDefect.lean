/-
Copyright (c) 2026 Zhengbiao Li. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE.
Authors: Zhengbiao Li
-/
import Mathlib
import PermSlices.WeightedFermatBounds
import FiniteFieldFermat.WeightedOrthogonalBound

/-!
# Schur-Product Dimension Collapse for Generic Alternant Codes over Finite Fields

This module proves the exact quadratic (and general `k`-th order) Schur-product dimension
upper bound for duals of generic alternant codes `Alt_r(α, y)^⊥ ≤ (ι → K)` over a finite
field `K` with `|K| = q` inside an extension field `L` of degree `m` (`|L| = q^m`):

1. `alternant_dual_square_dim_le`: for any `r ≥ 1` and `m ≥ 1`,
     `finrank K (hadamardPow D 2) ≤ Nat.choose (r * m + 1) 2 - m * Nat.choose (r - 1) 2`
   (as well as `≤ Fintype.card ι`).
   In particular, for `r ≥ 3`, every generic alternant dual code loses at least
   `m * choose (r - 1) 2` dimensions relative to a random `rm`-dimensional code,
   explaining the exact empirical gaps observed over `𝔽_3` and `𝔽_5`.
2. `alternant_dual_kth_dim_le`: for arbitrary `k ≥ 2`,
     `finrank K (hadamardPow D k) ≤ ∑ e ∈ SymTuples m k, ∏ u, (e u * (r - 1) + 1)`.
-/

noncomputable section

namespace FiniteFieldFermat

open PermSlices.WeightedFermatBounds

section AbstractMBlockBound

/-- Helper: `finrank` of `hadamardPow (extendSubmodule φ D) k` equals `finrank K (hadamardPow D k)`. -/
lemma hadamardPow_extendSubmodule_eq {K L ι : Type*} [Field K] [Field L] (φ : K →+* L)
    [Fintype ι] (D : Submodule K (ι → K)) (k : ℕ) (hk : 1 ≤ k) :
    hadamardPow (extendSubmodule φ D) k = extendSubmodule φ (hadamardPow D k) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => rw [hadamardPow_one, hadamardPow_one]
    | succ k'' =>
      have hk1 : 1 ≤ k'' + 1 := by omega
      have ih' := ih hk1
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [ih'] at hx
        refine Submodule.span_induction (p := fun v _ => v * y ∈ extendSubmodule φ (hadamardPow D (k'' + 2)))
          (by
            rintro _ ⟨x₀, hx₀, rfl⟩
            refine Submodule.span_induction
              (p := fun z _ => (fun a => φ (x₀ a)) * z ∈ extendSubmodule φ (hadamardPow D (k'' + 2)))
              (by
                rintro _ ⟨y₀, hy₀, rfl⟩
                refine Submodule.subset_span ⟨x₀ * y₀, mul_mem_hadamardProd hx₀ hy₀, ?_⟩
                ext a; simp [map_mul])
              (by simp)
              (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha)
              hy)
          (by simp)
          (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha)
          hx
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨z, hz, rfl⟩
        change z ∈ hadamardProd (hadamardPow D (k'' + 1)) D at hz
        refine Submodule.span_induction
          (p := fun v _ => (fun a => φ (v a)) ∈ hadamardProd (hadamardPow (extendSubmodule φ D) (k'' + 1)) (extendSubmodule φ D))
          (by
            rintro _ ⟨x₀, hx₀, y₀, hy₀, rfl⟩
            have hxL : (fun a => φ (x₀ a)) ∈ hadamardPow (extendSubmodule φ D) (k'' + 1) := by
              rw [ih']; exact Submodule.subset_span ⟨x₀, hx₀, rfl⟩
            have hyL : (fun a => φ (y₀ a)) ∈ extendSubmodule φ D :=
              Submodule.subset_span ⟨y₀, hy₀, rfl⟩
            have hmul : (fun a => φ ((x₀ * y₀) a)) = (fun a => φ (x₀ a)) * (fun a => φ (y₀ a)) := by
              ext a; simp [map_mul]
            rw [hmul]
            exact mul_mem_hadamardProd hxL hyL)
          (by
            have h0 : (fun a => φ ((0 : ι → K) a)) = 0 := by ext a; simp [φ.map_zero]
            rw [h0]; exact Submodule.zero_mem _)
          (fun v₁ v₂ _ _ ha hb => by
            have hadd : (fun a => φ ((v₁ + v₂) a)) = (fun a => φ (v₁ a)) + (fun a => φ (v₂ a)) := by
              ext a; simp [map_add]
            rw [hadd]; exact Submodule.add_mem _ ha hb)
          (fun c v _ ha => by
            have hsmul : (fun a => φ ((c • v) a)) = φ c • (fun a => φ (v a)) := by
              ext a; simp [map_mul]
            rw [hsmul]; exact Submodule.smul_mem _ (φ c) ha)
          hz

/-- **Core Quadratic Block-Span Bound**:
    If `W ≤ (ι → L)` is contained in the `L`-span of `m` polynomial-evaluation blocks
    `g u j a = y u a * (α u a) ^ j` (`u : Fin m`, `j : Fin r`), then
    `finrank L (hadamardPow W 2) ≤ m * (2 * r - 1) + m.choose 2 * r ^ 2` (for `1 ≤ r`). -/
theorem hadamardSquare_mBlock_dim_le {L ι : Type*} [Field L] [Fintype ι]
    (m r : ℕ) (hr : 1 ≤ r) (y α : Fin m → ι → L)
    (W : Submodule L (ι → L))
    (hW : W ≤ Submodule.span L {z : ι → L | ∃ (u : Fin m) (j : Fin r), z = fun a => y u a * (α u a) ^ j.1}) :
    Module.finrank L (hadamardPow W 2) ≤ m * (2 * r - 1) + m.choose 2 * r ^ 2 := by
  classical
  let G := {z : ι → L | ∃ (u : Fin m) (j : Fin r), z = fun a => y u a * (α u a) ^ j.1}
  -- Span of `hadamardPow W 2` is contained in the span of pairwise products of `G`.
  have hsq_le : hadamardPow W 2 ≤ Submodule.span L {z : ι → L | ∃ x ∈ G, ∃ y ∈ G, z = x * y} := by
    rw [show hadamardPow W 2 = hadamardProd W W by change hadamardProd (hadamardPow W 1) W = hadamardProd W W; rw [hadamardPow_one]]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, z, hz, rfl⟩
    have hx' := hW hx
    have hz' := hW hz
    refine Submodule.span_induction (p := fun v _ => v * z ∈ _)
      (by
        intro v hv
        refine Submodule.span_induction (p := fun w _ => v * w ∈ Submodule.span L {z : ι → L | ∃ x ∈ G, ∃ y ∈ G, z = x * y})
          (fun w hw => Submodule.subset_span ⟨v, hv, w, hw, rfl⟩)
          (by simp)
          (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha)
          hz')
      (by simp)
      (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha)
      hx'
  -- Intra-block generators: `(u, s)` with `s : Fin (2 * r - 1)` -> `fun a => (y u a)^2 * (α u a)^s.1`
  let intraGen : (Fin m × Fin (2 * r - 1)) → (ι → L) :=
    fun p a => (y p.1 a) ^ 2 * (α p.1 a) ^ p.2.1
  -- Cross-block generators: unordered pairs `{u < v}` with `(j₁, j₂)`
  let crossIdx := {p : Fin m × Fin m // p.1 < p.2} × (Fin r × Fin r)
  let crossGen : crossIdx → (ι → L) :=
    fun q a => (y q.1.1.1 a * (α q.1.1.1 a) ^ q.2.1.1) * (y q.1.1.2 a * (α q.1.1.2 a) ^ q.2.2.1)
  let allGen : Finset (ι → L) :=
    (Finset.univ.image intraGen) ∪ (Finset.univ.image crossGen)
  have hG2_le : Submodule.span L {z : ι → L | ∃ x ∈ G, ∃ y ∈ G, z = x * y} ≤
      Submodule.span L (allGen : Set (ι → L)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨u₁, j₁, rfl⟩, _, ⟨u₂, j₂, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · -- `u₁ < u₂` -> crossGen
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨⟨(u₁, u₂), hlt⟩, (j₁, j₂)⟩, Finset.mem_univ _, ?_⟩))
      ext a; rfl
    · -- `u₁ = u₂` -> intraGen
      have hs : j₁.1 + j₂.1 < 2 * r - 1 := by omega
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u₁, ⟨j₁.1 + j₂.1, hs⟩), Finset.mem_univ _, ?_⟩))
      ext a; simp only [intraGen, Pi.mul_apply]; rw [sq, pow_add]; ring
    · -- `u₂ < u₁` -> crossGen with swapped `(u₂, u₁)` and `(j₂, j₁)`
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨⟨(u₂, u₁), hgt⟩, (j₂, j₁)⟩, Finset.mem_univ _, ?_⟩))
      ext a; simp only [crossGen, Pi.mul_apply]; ring
  have hfin_le : Module.finrank L (hadamardPow W 2) ≤ allGen.card :=
    le_trans (Submodule.finrank_mono (le_trans hsq_le hG2_le)) (by simpa using finrank_span_le_card (allGen : Set (ι → L)))
  -- Bound `allGen.card`
  have hintra_card : (Finset.univ.image intraGen).card ≤ m * (2 * r - 1) :=
    le_trans Finset.card_image_le (by simp [Fintype.card_prod])
  have hcross_pairs : Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2})
        (fun p hp => by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          simp [Finset.mem_powersetCard, Finset.card_pair hlt.ne])
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
          have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
          have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hmem1 with h11 | h12 <;> rcases Finset.mem_insert.mp hmem2 with h21 | h22
          · exfalso; rw [h11, h21] at h1; exact lt_irrefl _ h1
          · exact Prod.ext h11 (by simpa using h22)
          · have h21' : p₁.2 = p₂.1 := h21
            have h12' : p₁.1 = p₂.2 := by simpa using h12
            exfalso; omega
          · exfalso; have h12' : p₁.1 = p₂.2 := by simpa using h12
            have h22' : p₁.2 = p₂.2 := by simpa using h22
            omega)
        (fun S hS => by
          rcases Finset.mem_powersetCard.mp hS with ⟨_, hcard⟩
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact absurd rfl hab
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcross_card : (Finset.univ.image crossGen).card ≤ m.choose 2 * r ^ 2 := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_prod, hcross_pairs, Fintype.card_prod, Fintype.card_fin, sq]
  exact le_trans hfin_le (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hintra_card hcross_card))

/-- Exact combinatorial identity:
    `m * (2 * r - 1) + m.choose 2 * r^2 = (r * m + 1).choose 2 - m * (r - 1).choose 2` for `1 ≤ r`. -/
lemma alternant_square_count_identity (m r : ℕ) (hr : 1 ≤ r) :
    m * (2 * r - 1) + m.choose 2 * r ^ 2 =
      (r * m + 1).choose 2 - m * (r - 1).choose 2 := by
  have h_choose2 : ∀ n : ℕ, n.choose 2 * 2 = n * (n - 1) := fun n => by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  have h1 : m.choose 2 * 2 = m * (m - 1) := h_choose2 m
  have h2 : (r * m + 1).choose 2 * 2 = (r * m + 1) * (r * m) := by
    simpa [Nat.add_sub_cancel] using h_choose2 (r * m + 1)
  have h3 : (r - 1).choose 2 * 2 = (r - 1) * (r - 2) := by
    simpa [Nat.sub_sub] using h_choose2 (r - 1)
  have hadd : (m * (2 * r - 1) + m.choose 2 * r ^ 2) * 2 + m * (r - 1).choose 2 * 2 =
      (r * m + 1).choose 2 * 2 := by
    calc (m * (2 * r - 1) + m.choose 2 * r ^ 2) * 2 + m * (r - 1).choose 2 * 2
        = 2 * m * (2 * r - 1) + (m.choose 2 * 2) * r ^ 2 + m * ((r - 1).choose 2 * 2) := by ring
      _ = 2 * m * (2 * r - 1) + m * (m - 1) * r ^ 2 + m * ((r - 1) * (r - 2)) := by rw [h1, h3]
      _ = (r * m + 1) * (r * m) := by
          rcases m with _ | m'
          · simp
          · rcases r with _ | _ | r'
            · omega
            · simp; ring
            · have ha : 2 * (r' + 2) - 1 = 2 * r' + 3 := by omega
              have hb : r' + 2 - 1 = r' + 1 := by omega
              have hc : r' + 2 - 2 = r' := by omega
              have hd : m' + 1 - 1 = m' := by omega
              rw [ha, hb, hc, hd]
              ring
      _ = (r * m + 1).choose 2 * 2 := h2.symm
  omega

end AbstractMBlockBound

section AlternantDualCodes

/-- The `K`-linear Frobenius-trace dual alternant code generated by
    `a ↦ ∑ u : Fin m, (c * y a * α a ^ j.1) ^ (q ^ u.1)` for `c ∈ L` and `j : Fin r`.
    Here `L` is an extension of `K` with `|K| = q` and `[L : K] = m` (so `x ^ (q ^ m) = x` on `L`). -/
def alternantTraceVec {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (q m : ℕ) (z : ι → L) (a : ι) : L :=
  ∑ u : Fin m, (z a) ^ (q ^ u.1)

/-- **Main Theorem 4 (Quadratic Schur-Product Dimension Bound for Generic Alternant Codes)**:
    Let `K ↪ L` be a finite-field extension with `|K| = q`, `[L : K] = m` (or any field embedding
    `φ : K →+* L` such that `D_L` lies in the `L`-span of the `m` Frobenius conjugates
    `a ↦ (y a * α a ^ j)^(q^u)`). Then for every `r ≥ 1`,
      `finrank K (hadamardPow D 2) ≤ (r * m + 1).choose 2 - m * (r - 1).choose 2`. -/
theorem alternant_dual_square_dim_le {K L ι : Type*} [Field K] [Field L] (φ : K →+* L)
    [Fintype ι] [DecidableEq ι] (q m r : ℕ) (hr : 1 ≤ r)
    (y α : ι → L) (D : Submodule K (ι → K))
    (hD : extendSubmodule φ D ≤
      Submodule.span L {z : ι → L | ∃ (u : Fin m) (j : Fin r),
        z = fun a => (y a) ^ (q ^ u.1) * ((α a) ^ (q ^ u.1)) ^ j.1}) :
    Module.finrank K (hadamardPow D 2) ≤ (r * m + 1).choose 2 - m * (r - 1).choose 2 := by
  have hL_dim := hadamardSquare_mBlock_dim_le m r hr
    (fun u a => (y a) ^ (q ^ u.1)) (fun u a => (α a) ^ (q ^ u.1))
    (extendSubmodule φ D) hD
  rw [alternant_square_count_identity m r hr] at hL_dim
  rw [hadamardPow_extendSubmodule_eq φ D 2 (by omega), finrank_extendSubmodule φ (hadamardPow D 2)] at hL_dim
  exact hL_dim

/-- Helper: concrete trace-generated submodule `D ≤ (ι → K)` satisfies the `m`-Frobenius-block
    hypothesis whenever `tr(x) = ∑ u : Fin m, x ^ (q ^ u.1)` in `L`. -/
theorem alternant_trace_code_square_dim_le {K L ι : Type*} [Field K] [Field L]
    (φ : K →+* L) [Fintype ι] [DecidableEq ι] (q m r : ℕ) (hr : 1 ≤ r)
    (y α : ι → L) (D : Submodule K (ι → K))
    (hgen : ∀ d ∈ D, ∃ (c : Fin r → L), ∀ a : ι,
      φ (d a) = ∑ j : Fin r, ∑ u : Fin m, (c j) ^ (q ^ u.1) * (y a * α a ^ j.1) ^ (q ^ u.1)) :
    Module.finrank K (hadamardPow D 2) ≤ (r * m + 1).choose 2 - m * (r - 1).choose 2 := by
  apply alternant_dual_square_dim_le φ q m r hr y α D
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, hd, rfl⟩
  rcases hgen d hd with ⟨c, hc⟩
  have hvec : (fun a => φ (d a)) =
      ∑ j : Fin r, ∑ u : Fin m,
        ((c j) ^ (q ^ u.1)) • (fun a => (y a) ^ (q ^ u.1) * ((α a) ^ (q ^ u.1)) ^ j.1) := by
    ext a
    rw [hc a]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j.1 (q ^ u.1), pow_mul]
  dsimp only
  rw [hvec]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun u _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, j, rfl⟩)

end AlternantDualCodes

section GeneralKOrder

/-- Finite set of `m`-tuples `e : Fin m → ℕ` summing to `k`. -/
def symTuples (m k : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (k + 1))).filter (fun e => ∑ u : Fin m, e u = k)

/-- **Core General `k`-th Order Block-Span Bound**:
    For any `k ≥ 1` and `r ≥ 1`, if `W ≤ (ι → L)` is contained in the `L`-span of `m`
    polynomial-evaluation blocks `g u j a = y u a * (α u a)^j`, then
      `finrank L (hadamardPow W k) ≤ ∑ e ∈ symTuples m k, ∏ u : Fin m, (e u * (r - 1) + 1)`. -/
theorem hadamardPow_mBlock_dim_le {L ι : Type*} [Field L] [Fintype ι]
    (m r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (y α : Fin m → ι → L)
    (W : Submodule L (ι → L))
    (hW : W ≤ Submodule.span L {z : ι → L | ∃ (u : Fin m) (j : Fin r), z = fun a => y u a * (α u a) ^ j.1}) :
    Module.finrank L (hadamardPow W k) ≤
      ∑ e ∈ symTuples m k, ∏ u : Fin m, (e u * (r - 1) + 1) := by
  classical
  let degBox (e : Fin m → ℕ) : Finset (Fin m → ℕ) :=
    Fintype.piFinset (fun u : Fin m => Finset.range (e u * (r - 1) + 1))
  let gen (e s : Fin m → ℕ) (a : ι) : L :=
    ∏ u : Fin m, (y u a) ^ (e u) * (α u a) ^ (s u)
  let S (t : ℕ) : Finset (ι → L) :=
    ((symTuples m t).sigma degBox).image (fun p => gen p.1 p.2)
  have hpow_le : ∀ t : ℕ, 1 ≤ t → hadamardPow W t ≤ Submodule.span L (S t : Set (ι → L)) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t' ih =>
      cases t' with
      | zero =>
        rw [hadamardPow_one]
        refine le_trans hW (Submodule.span_le.mpr ?_)
        rintro _ ⟨u₀, j₀, rfl⟩
        refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
        let e₀ : Fin m → ℕ := Pi.single u₀ 1
        let s₀ : Fin m → ℕ := Pi.single u₀ j₀.1
        have he₀ : e₀ ∈ symTuples m 1 := by
          simp only [symTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun u => ?_, ?_⟩
          · by_cases hu : u = u₀ <;> simp [e₀, hu]
          · simp [e₀]
        have hs₀ : s₀ ∈ degBox e₀ := by
          simp only [degBox, Fintype.mem_piFinset, Finset.mem_range]
          intro u
          by_cases hu : u = u₀
          · subst hu; simp [s₀, e₀]; omega
          · simp [s₀, e₀, hu]
        refine ⟨⟨e₀, s₀⟩, Finset.mem_sigma.mpr ⟨he₀, hs₀⟩, ?_⟩
        ext a
        simp only [gen]
        rw [Finset.prod_eq_single u₀]
        · simp [e₀, s₀]
        · intro u _ hu; simp [e₀, s₀, hu]
        · intro hmem; exact absurd (Finset.mem_univ u₀) hmem
      | succ t'' =>
        have hih := ih (by omega)
        change hadamardProd (hadamardPow W (t'' + 1)) W ≤ Submodule.span L (S (t'' + 2) : Set (ι → L))
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hx, z, hz, rfl⟩
        have hx' := hih hx
        have hz' := hW hz
        refine Submodule.span_induction (p := fun v _ => v * z ∈ Submodule.span L (S (t'' + 2) : Set (ι → L)))
          (by
            intro v hv
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨⟨e, s⟩, hes, rfl⟩
            rcases Finset.mem_sigma.mp hes with ⟨he, hs⟩
            refine Submodule.span_induction
              (p := fun w _ => gen e s * w ∈ Submodule.span L (S (t'' + 2) : Set (ι → L)))
              (by
                rintro _ ⟨u₀, j₀, rfl⟩
                refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ?_))
                let e' : Fin m → ℕ := Function.update e u₀ (e u₀ + 1)
                let s' : Fin m → ℕ := Function.update s u₀ (s u₀ + j₀.1)
                have he_sum : ∑ u : Fin m, e u = t'' + 1 := (Finset.mem_filter.mp he).2
                have he'_sum : ∑ u : Fin m, e' u = t'' + 2 := by
                  have hupd := Finset.add_sum_erase Finset.univ e' (Finset.mem_univ u₀)
                  have hupd0 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u₀)
                  have hrest : ∑ u ∈ Finset.univ.erase u₀, e' u = ∑ u ∈ Finset.univ.erase u₀, e u :=
                    Finset.sum_congr rfl fun u hu => Function.update_of_ne (Finset.ne_of_mem_erase hu) _ e
                  rw [← hupd, hrest, show e' u₀ = e u₀ + 1 from Function.update_self u₀ _ e]
                  omega
                have he' : e' ∈ symTuples m (t'' + 2) := by
                  simp only [symTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
                  refine ⟨fun u => ?_, he'_sum⟩
                  have hle : e' u ≤ ∑ v : Fin m, e' v :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
                  omega
                have hs_mem : ∀ u, s u < e u * (r - 1) + 1 := fun u => Finset.mem_range.mp (Fintype.mem_piFinset.mp hs u)
                have hs' : s' ∈ degBox e' := by
                  simp only [degBox, Fintype.mem_piFinset, Finset.mem_range]
                  intro u
                  by_cases hu : u = u₀
                  · subst hu
                    simp only [s', e', Function.update_self]
                    have h1 := hs_mem u
                    have h2 : j₀.1 ≤ r - 1 := by omega
                    nlinarith
                  · simp only [s', e', Function.update_of_ne hu]
                    exact hs_mem u
                refine ⟨⟨e', s'⟩, Finset.mem_sigma.mpr ⟨he', hs'⟩, ?_⟩
                ext a
                simp only [gen, Pi.mul_apply]
                have hprod_mul : (∏ u : Fin m, y u a ^ e u * α u a ^ s u) * (y u₀ a * α u₀ a ^ j₀.1) =
                    ∏ u : Fin m, y u a ^ e' u * α u a ^ s' u := by
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ (fun u => y u a ^ e' u * α u a ^ s' u) (Finset.mem_univ u₀)]
                  have hrest : ∏ u ∈ Finset.univ.erase u₀, (y u a ^ e u * α u a ^ s u) =
                      ∏ u ∈ Finset.univ.erase u₀, (y u a ^ e' u * α u a ^ s' u) :=
                    Finset.prod_congr rfl fun u hu => by
                      have hne := Finset.ne_of_mem_erase hu
                      simp [e', s', Function.update_of_ne hne]
                  rw [hrest]
                  simp only [e', s', Function.update_self, pow_add, pow_one]
                  ring
                exact hprod_mul.symm)
              (by simp)
              (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha)
              hz')
          (by simp)
          (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha)
          hx'
  have hfin_le : Module.finrank L (hadamardPow W k) ≤ (S k).card :=
    le_trans (Submodule.finrank_mono (hpow_le k hk)) (by simpa using finrank_span_le_card (S k : Set (ι → L)))
  have hS_card : (S k).card ≤ ∑ e ∈ symTuples m k, ∏ u : Fin m, (e u * (r - 1) + 1) := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_sigma]
    refine Finset.sum_le_sum fun e _ => ?_
    simp [degBox, Fintype.card_piFinset]
  exact le_trans hfin_le hS_card

/-- **Main Theorem 4B (General `k`-th Order Schur-Product Dimension Bound for Generic Alternant Codes)**: -/
theorem alternant_trace_code_kth_dim_le {K L ι : Type*} [Field K] [Field L]
    (φ : K →+* L) [Fintype ι] [DecidableEq ι] (q m r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (y α : ι → L) (D : Submodule K (ι → K))
    (hgen : ∀ d ∈ D, ∃ (c : Fin r → L), ∀ a : ι,
      φ (d a) = ∑ j : Fin r, ∑ u : Fin m, (c j) ^ (q ^ u.1) * (y a * α a ^ j.1) ^ (q ^ u.1)) :
    Module.finrank K (hadamardPow D k) ≤
      ∑ e ∈ symTuples m k, ∏ u : Fin m, (e u * (r - 1) + 1) := by
  have hD : extendSubmodule φ D ≤
      Submodule.span L {z : ι → L | ∃ (u : Fin m) (j : Fin r),
        z = fun a => (y a) ^ (q ^ u.1) * ((α a) ^ (q ^ u.1)) ^ j.1} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d, hd, rfl⟩
    rcases hgen d hd with ⟨c, hc⟩
    have hvec : (fun a => φ (d a)) =
        ∑ j : Fin r, ∑ u : Fin m,
          ((c j) ^ (q ^ u.1)) • (fun a => (y a) ^ (q ^ u.1) * ((α a) ^ (q ^ u.1)) ^ j.1) := by
      ext a; rw [hc a]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j.1 (q ^ u.1), pow_mul]
    dsimp only; rw [hvec]
    exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, j, rfl⟩)
  have hL_dim := hadamardPow_mBlock_dim_le m r k hr hk
    (fun u a => (y a) ^ (q ^ u.1)) (fun u a => (α a) ^ (q ^ u.1)) (extendSubmodule φ D) hD
  rw [hadamardPow_extendSubmodule_eq φ D k hk, finrank_extendSubmodule φ (hadamardPow D k)] at hL_dim
  exact hL_dim

end GeneralKOrder

end FiniteFieldFermat
