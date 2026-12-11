import FiniteFieldFermat.Stage4StarTensorReduction

/-!
# Stage 4 Link 3: Castelnuovo `(r + 3)`-Point RNC Uniqueness & Nonzero-Only Global Gluing

Pure-kernel Lean 4 formalization of Link 3 of the Stage 4 MDS program
(all `r ≥ 2`, any field `F`, zero `sorry`, zero `native_decide`, standard axioms only):

1. **Rational Normal Curves (`OnRNCOn`) & Finite-Field Size Bound**:
   - `veroneseVec r (s, t)`: Homogeneous degree-`r` Veronese embedding `P¹(F) → P^r(F)`.
   - `symPowMat r a b c d`: Explicit `(r + 1) × (r + 1)` matrix realizing the `GL₂(F)` action
     on `veroneseVec r`.
   - `OnRNCOn S v`: Coordinate-free statement that `v` on `S` lies on a projective image
     `M · veroneseVec r` of `P¹(F)` (`IsUnit M.det`).
   - `card_arc_on_RNC_le`: Over any finite field `F`, any arc `v` on `S` (`1 ≤ r`, `r + 1 ≤ |S|`)
     lying on an `RNC_r` satisfies `|S| ≤ |F| + 1`.

2. **Castelnuovo `(r + 3)`-Point RNC Uniqueness (`CastelnuovoUniqueness`)**:
   - `lagrangeMat a`: Lagrange polynomial coefficient matrix with `lagrangeMat_mulVec_veroneseVec`
     and invertibility `isUnit_det_lagrangeMat_and_veroneseCols`.
   - `castelnuovo_rnc_unique_on_r_plus_3`: Over ANY field `F` and for ANY `r ≥ 1`,
     if two `RNC_r` curves share at least `r + 3` points of an MDS arc, then every point of
     the second curve also lies on the first curve.

3. **Nonzero-Only Global Gluing & Finite-Field Arc Bound (`GlobalGluing`)**:
   - `global_rnc_gluing_from_nonzero_local_rigidity`: For any `r ≥ 2` and any MDS arc `v` on `X₀`
     (`|X₀| ≥ 3 * r`), if there exists an `r`-subset `C₀ ⊆ X₀` such that every `(3 * r)`-subset
     `S ⊆ X₀` containing `C₀` lies on an `RNC_r`, then ALL of `X₀` lies on a single `RNC_r`.
   - `arc_card_le_q_plus_one_from_link2_nonzero`: End-to-end finite-field bound `|X₀| ≤ |F| + 1`
     from nonzero-only Link 2 rigidity + Castelnuovo global gluing.
-/

open Finset BigOperators FiniteFieldFermat.InclusionBallot
  FiniteFieldFermat.ExteriorMatchingDescent FiniteFieldFermat.ExteriorLiftingComplex
  FiniteFieldFermat.LocalMatchingTheorem FiniteFieldFermat.BallMDSConjecture
  FiniteFieldFermat.BallDeBeuleMDS FiniteFieldFermat.MDSDualAndBallLemma
  FiniteFieldFermat.Stage4FanBoundary FiniteFieldFermat.Stage4PeelingAndDuality
  FiniteFieldFermat.Stage4StarTensorReduction

namespace FiniteFieldFermat.Stage4CastelnuovoGluing

/-! ### Section 1: Veronese Map, `GL₂(F)` Action, `OnRNCOn`, and Finite-Field Bound -/

section RNCBasics

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Homogeneous degree-`r` Veronese vector `(s^r, s^(r-1) t, ..., t^r) ∈ F^(r+1)`. -/
def veroneseVec (r : ℕ) (p : F × F) : Fin (r + 1) → F :=
  fun k => p.1 ^ (r - k.1) * p.2 ^ k.1

lemma veroneseVec_smul (r : ℕ) (c : F) (p : F × F) :
    veroneseVec r (c * p.1, c * p.2) = (c ^ r) • veroneseVec r p := by
  ext k
  simp only [veroneseVec, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hk : r - k.1 + k.1 = r := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
  calc
    c ^ (r - k.1) * p.1 ^ (r - k.1) * (c ^ k.1 * p.2 ^ k.1)
        = (c ^ (r - k.1) * c ^ k.1) * (p.1 ^ (r - k.1) * p.2 ^ k.1) := by ring
    _ = c ^ (r - k.1 + k.1) * (p.1 ^ (r - k.1) * p.2 ^ k.1) := by rw [← pow_add]
    _ = c ^ r * (p.1 ^ (r - k.1) * p.2 ^ k.1) := by rw [hk]

/-- An explicit `(r + 1) × (r + 1)` matrix realizing `(s, t) ↦ (a s + b t, c s + d t)`
    on `veroneseVec r`. -/
def symPowMat (r : ℕ) (a b c d : F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun k j =>
    ∑ i ∈ (Finset.range (r - k.1 + 1)).filter (fun i => i ≤ j.1 ∧ j.1 - i ≤ k.1),
      ((Nat.choose (r - k.1) i : F) * a ^ (r - k.1 - i) * b ^ i) *
      ((Nat.choose k.1 (j.1 - i) : F) * c ^ (k.1 - (j.1 - i)) * d ^ (j.1 - i))

/-- `symPowMat r a b c d` acts on `veroneseVec r (s, t)` as `veroneseVec r (a s + b t, c s + d t)`. -/
lemma symPowMat_mulVec_veroneseVec (r : ℕ) (a b c d s t : F) :
    (symPowMat r a b c d).mulVec (veroneseVec r (s, t)) =
      veroneseVec r (a * s + b * t, c * s + d * t) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, symPowMat, Matrix.of_apply, veroneseVec]
  rw [add_comm (a * s) (b * t), add_pow, add_comm (c * s) (d * t), add_pow,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ i₁ i₂ : ℕ, i₁ ≤ r - k.1 → i₂ ≤ k.1 →
      ((b * t) ^ i₁ * (a * s) ^ (r - k.1 - i₁) * (Nat.choose (r - k.1) i₁ : F)) *
      ((d * t) ^ i₂ * (c * s) ^ (k.1 - i₂) * (Nat.choose k.1 i₂ : F)) =
      (((Nat.choose (r - k.1) i₁ : F) * a ^ (r - k.1 - i₁) * b ^ i₁) *
       ((Nat.choose k.1 i₂ : F) * c ^ (k.1 - i₂) * d ^ i₂)) *
      (s ^ (r - (i₁ + i₂)) * t ^ (i₁ + i₂)) := by
    intro i₁ i₂ h1 h2
    have hpow_s : r - k.1 - i₁ + (k.1 - i₂) = r - (i₁ + i₂) := by omega
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc
      b ^ i₁ * t ^ i₁ * (a ^ (r - k.1 - i₁) * s ^ (r - k.1 - i₁)) * ↑((r - k.1).choose i₁) *
          (d ^ i₂ * t ^ i₂ * (c ^ (k.1 - i₂) * s ^ (k.1 - i₂)) * ↑(k.1.choose i₂))
          = (↑((r - k.1).choose i₁) * a ^ (r - k.1 - i₁) * b ^ i₁ *
              (↑(k.1.choose i₂) * c ^ (k.1 - i₂) * d ^ i₂)) *
            ((s ^ (r - k.1 - i₁) * s ^ (k.1 - i₂)) * (t ^ i₁ * t ^ i₂)) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hpow_s]
  have hpush : ∑ j : Fin (r + 1),
      (∑ i ∈ (Finset.range (r - k.1 + 1)).filter (fun i => i ≤ j.1 ∧ j.1 - i ≤ k.1),
        (↑((r - k.1).choose i) * a ^ (r - k.1 - i) * b ^ i) *
        (↑(k.1.choose (j.1 - i)) * c ^ (k.1 - (j.1 - i)) * d ^ (j.1 - i))) *
      (s ^ (r - j.1) * t ^ j.1) =
      ∑ j : Fin (r + 1),
        ∑ i ∈ (Finset.range (r - k.1 + 1)).filter (fun i => i ≤ j.1 ∧ j.1 - i ≤ k.1),
          ((↑((r - k.1).choose i) * a ^ (r - k.1 - i) * b ^ i) *
           (↑(k.1.choose (j.1 - i)) * c ^ (k.1 - (j.1 - i)) * d ^ (j.1 - i))) *
          (s ^ (r - j.1) * t ^ j.1) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
  rw [hpush, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun q => (q.2, q.1.1 - q.2))
    (fun p => ⟨⟨min (p.1 + p.2) r, by omega⟩, p.1⟩)
    ?hi ?hj ?hl ?hr ?hval
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hi⟩
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hij, hjk⟩
    exact Finset.mem_product.mpr ⟨hi_r, Finset.mem_range.mpr (by omega)⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1' : p.1 ≤ r - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    have h2' : p.2 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    have hle : p.1 + p.2 ≤ r := by omega
    refine Finset.mem_sigma.mpr ⟨mem_univ _, Finset.mem_filter.mpr ⟨h1, ?_, ?_⟩⟩
    · simp only [Nat.min_eq_left hle]; omega
    · simp only [Nat.min_eq_left hle]; omega
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hi⟩
    rcases Finset.mem_filter.mp hi with ⟨_, hij, _⟩
    have hle : q.2 + (q.1.1 - q.2) ≤ r := by omega
    refine Sigma.ext (Fin.ext (by dsimp only; rw [Nat.min_eq_left hle]; omega)) (heq_of_eq rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have h1' : p.1 ≤ r - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    have h2' : p.2 ≤ k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
    have hle : p.1 + p.2 ≤ r := by omega
    exact Prod.ext rfl (by dsimp only; rw [Nat.min_eq_left hle]; omega)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hi⟩
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hij, hjk⟩
    have h1 : q.2 ≤ r - k.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
    have hsum : q.2 + (q.1.1 - q.2) = q.1.1 := by omega
    rw [hterm q.2 (q.1.1 - q.2) h1 hjk, hsum]

/-- A point `u ∈ F^(r+1)` lies on the `RNC_r` defined by `M : GL_{r+1}(F)` if
    `u = c • M.mulVec (veroneseVec r p)` for some `p ≠ (0, 0)` and `c ≠ 0`. -/
def PointOnRNC {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (u : Fin (r + 1) → F) : Prop :=
  ∃ (p : F × F) (c : F), p ≠ (0, 0) ∧ c ≠ 0 ∧ u = c • M.mulVec (veroneseVec r p)

/-- The arc `v` on `S ⊆ X` lies on an `RNC_r` if there exists an invertible matrix `M`
    such that every `v x` (`x ∈ S`) lies on `PointOnRNC M`. -/
def OnRNCOn {r : ℕ} (S : Finset X) (v : X → (Fin (r + 1) → F)) : Prop :=
  ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) F, IsUnit M.det ∧ ∀ x ∈ S, PointOnRNC M (v x)

/-- Distinct points of an MDS arc (`1 ≤ r`, `r + 1 ≤ |S|`) are pairwise linearly independent. -/
lemma arc_pairwise_not_smul {r : ℕ} (hr1 : 1 ≤ r) {S : Finset X} {v : X → (Fin (r + 1) → F)}
    (hv : IsArcOn S v) (hS : r + 1 ≤ S.card) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (c : F) : v x ≠ c • v y := by
  intro heq
  obtain ⟨T₀, hT₀sub, hT₀card⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨hxy, hx⟩), card_erase_of_mem hy]; omega :
      r - 1 ≤ ((S.erase y).erase x).card)
  let T : Finset X := insert x (insert y T₀)
  have hxT₀ : x ∉ T₀ := fun h => (mem_erase.mp (hT₀sub h)).1 rfl
  have hyT₀ : y ∉ T₀ := fun h => (mem_erase.mp (erase_subset x _ (hT₀sub h))).1 rfl
  have hxyT₀ : x ∉ insert y T₀ := fun h => by
    rcases mem_insert.mp h with rfl | hx'
    · exact hxy rfl
    · exact hxT₀ hx'
  have hTsub : T ⊆ S := insert_subset hx (insert_subset hy (hT₀sub.trans ((erase_subset x _).trans (erase_subset y S))))
  have hTcard : T.card = r + 1 := by
    rw [card_insert_of_notMem hxyT₀, card_insert_of_notMem hyT₀, hT₀card]; omega
  have hunit := hv T hTcard hTsub
  have hxT : x ∈ T := mem_insert_self x _
  have hyT : y ∈ T := mem_insert_of_mem (mem_insert_self y T₀)
  have hx_r : x ∈ Set.range (T.orderEmbOfFin hTcard) := by rw [T.range_orderEmbOfFin hTcard]; exact hxT
  have hy_r : y ∈ Set.range (T.orderEmbOfFin hTcard) := by rw [T.range_orderEmbOfFin hTcard]; exact hyT
  obtain ⟨cx, hcx⟩ := hx_r
  obtain ⟨cy, hcy⟩ := hy_r
  have hcxy : cx ≠ cy := fun h => hxy (hcx ▸ hcy ▸ congrArg (T.orderEmbOfFin hTcard) h)
  let w : Fin (r + 1) → F := fun j => if j = cx then 1 else if j = cy then -c else 0
  have hw_ne : w ≠ 0 := fun h => by
    have := congrFun h cx
    simp [w] at this
  have hmul0 : (arcCols v T hTcard).mulVec w = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, arcCols, Matrix.of_apply, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (mem_univ cx),
        ← Finset.add_sum_erase _ _ (mem_erase.mpr ⟨hcxy.symm, mem_univ cy⟩)]
    have hrest : ∑ j ∈ (univ.erase cx).erase cy, v (T.orderEmbOfFin hTcard j) k * w j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjy : j ≠ cy := (mem_erase.mp hj).1
      have hjx : j ≠ cx := (mem_erase.mp (erase_subset cy _ hj)).1
      simp [w, hjx, hjy]
    rw [hrest, add_zero]
    simp only [w, ↓reduceIte, hcxy.symm, hcx, hcy, heq, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 : (arcCols v T hTcard)⁻¹.mulVec ((arcCols v T hTcard).mulVec w) = 0 := by
    rw [hmul0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h1
  exact hw_ne h1

/-- Two parameters `p, q : F × F` with `M · veroneseVec r p` and `M · veroneseVec r q` linearly
    independent have `p.1 * q.2 - p.2 * q.1 ≠ 0`. -/
lemma param_det_ne_zero_of_not_smul {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    {p q : F × F} (hq : q ≠ (0, 0)) {cp cq : F} (hcq : cq ≠ 0)
    (hnot : ∀ lam : F, cp • M.mulVec (veroneseVec r p) ≠ lam • (cq • M.mulVec (veroneseVec r q))) :
    p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro hdet
  have hprop : ∃ lam : F, p = (lam * q.1, lam * q.2) := by
    by_cases hq2 : q.2 = 0
    · have hq1 : q.1 ≠ 0 := fun h => hq (Prod.ext h hq2)
      have hp2 : p.2 = 0 := by
        have h : p.2 * q.1 = 0 := by linear_combination -hdet + p.1 * hq2
        exact (mul_eq_zero.mp h).resolve_right hq1
      exact ⟨p.1 / q.1, Prod.ext (div_mul_cancel₀ p.1 hq1).symm (by rw [hp2, hq2, mul_zero])⟩
    · refine ⟨p.2 / q.2, Prod.ext ?_ (div_mul_cancel₀ p.2 hq2).symm⟩
      have h : p.1 * q.2 = p.2 * q.1 := sub_eq_zero.mp hdet
      field_simp [hq2]; linear_combination h
  obtain ⟨lam, hlam⟩ := hprop
  apply hnot (cp * lam ^ r / cq)
  rw [hlam, veroneseVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
  congr 1; field_simp [hcq]

/-- **Finite-Field RNC Cardinality Bound**:
    Over any finite field `F`, any MDS arc `v` on `S` (`1 ≤ r`, `r + 1 ≤ |S|`) lying on an
    `RNC_r` has at most `|F| + 1` points. -/
theorem card_arc_on_RNC_le [Fintype F] {r : ℕ} (hr1 : 1 ≤ r) {S : Finset X}
    {v : X → (Fin (r + 1) → F)} (hv : IsArcOn S v) (hS : r + 1 ≤ S.card)
    (hrnc : OnRNCOn S v) : S.card ≤ Fintype.card F + 1 := by
  classical
  rcases hrnc with ⟨M, _, hM⟩
  let projP1 : F × F → Option F := fun p => if p.2 = 0 then none else some (p.1 / p.2)
  let f : S → Option F := fun x => projP1 (Classical.choose (hM x.1 x.2))
  have hinj : Function.Injective f := by
    intro x y hxy
    set px := Classical.choose (hM x.1 x.2)
    set py := Classical.choose (hM y.1 y.2)
    have hpx := Classical.choose_spec (hM x.1 x.2)
    have hpy := Classical.choose_spec (hM y.1 y.2)
    obtain ⟨cx, hpx_ne, _, hvx⟩ := hpx
    obtain ⟨cy, hpy_ne, hcy_ne, hvy⟩ := hpy
    have hxy' : projP1 px = projP1 py := hxy
    have hprop : ∃ lam : F, px = (lam * py.1, lam * py.2) := by
      dsimp only [projP1] at hxy'
      by_cases hx2 : px.2 = 0 <;> by_cases hy2 : py.2 = 0
      · have hy1 : py.1 ≠ 0 := fun h => hpy_ne (Prod.ext h hy2)
        refine ⟨px.1 / py.1, Prod.ext (div_mul_cancel₀ px.1 hy1).symm (by rw [hx2, hy2, mul_zero])⟩
      · simp [hx2, hy2] at hxy'
      · simp [hx2, hy2] at hxy'
      · simp only [hx2, hy2, ↓reduceIte, Option.some.injEq] at hxy'
        refine ⟨px.2 / py.2, Prod.ext ?_ (div_mul_cancel₀ px.2 hy2).symm⟩
        have h1 : px.1 = (px.1 / px.2) * px.2 := (div_mul_cancel₀ px.1 hx2).symm
        rw [h1, hxy']; field_simp [hy2]
    obtain ⟨lam, hlam⟩ := hprop
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hvx' : v x.1 = cx • M.mulVec (veroneseVec r px) := hvx
    have hvy' : v y.1 = cy • M.mulVec (veroneseVec r py) := hvy
    have hveq : v x.1 = (cx * lam ^ r / cy) • v y.1 := by
      rw [hvx', hvy', hlam, veroneseVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
      congr 1; field_simp [hcy_ne]
    exact arc_pairwise_not_smul hr1 hv hS x.2 y.2 hne' (cx * lam ^ r / cy) hveq
  have hcard_le : Fintype.card S ≤ Fintype.card (Option F) := Fintype.card_le_of_injective f hinj
  simpa [Fintype.card_coe, Fintype.card_option] using hcard_le

end RNCBasics

/-! ### Section 2: Lagrange Basis Matrix & Castelnuovo `(r + 3)`-Point RNC Uniqueness -/

section CastelnuovoUniqueness

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The `i`-th Lagrange basis polynomial `∏_{j ≠ i} (X - a_j)` of degree `r`. -/
noncomputable def lagrangePoly {r : ℕ} (a : Fin (r + 1) → F) (i : Fin (r + 1)) : Polynomial F :=
  ∏ j ∈ univ.erase i, (Polynomial.X - Polynomial.C (a j))

lemma lagrangePoly_monic {r : ℕ} (a : Fin (r + 1) → F) (i : Fin (r + 1)) :
    (lagrangePoly a i).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (a j)

lemma lagrangePoly_natDegree {r : ℕ} (a : Fin (r + 1) → F) (i : Fin (r + 1)) :
    (lagrangePoly a i).natDegree = r := by
  dsimp only [lagrangePoly]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (a j))]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.add_sub_cancel]

lemma lagrangePoly_coeff_r {r : ℕ} (a : Fin (r + 1) → F) (i : Fin (r + 1)) :
    (lagrangePoly a i).coeff r = 1 := by
  have h : (lagrangePoly a i).leadingCoeff = 1 := (lagrangePoly_monic a i).leadingCoeff
  rw [Polynomial.leadingCoeff, lagrangePoly_natDegree] at h
  exact h

/-- The `(r + 1) × (r + 1)` matrix whose `i`-th row is the coefficient vector of `lagrangePoly a i`. -/
noncomputable def lagrangeMat {r : ℕ} (a : Fin (r + 1) → F) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun i k => (lagrangePoly a i).coeff (r - k.1)

/-- Evaluating `lagrangeMat a` on `veroneseVec r (s, t)` gives `∏_{j ≠ i} (s - a_j t)` in every coordinate `i`. -/
lemma lagrangeMat_mulVec_veroneseVec {r : ℕ} (a : Fin (r + 1) → F) (s t : F) :
    (lagrangeMat a).mulVec (veroneseVec r (s, t)) =
      fun i => ∏ j ∈ univ.erase i, (s - a j * t) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, lagrangeMat, Matrix.of_apply, veroneseVec]
  by_cases ht : t = 0
  · subst ht
    rw [Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, lagrangePoly_coeff_r, one_mul,
        mul_zero, sub_zero, Finset.prod_const, Finset.card_erase_of_mem (mem_univ i),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    · intro k _ hk0
      have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      rw [zero_pow (Nat.ne_of_gt hkpos), mul_zero, mul_zero]
    · intro h; exact absurd (mem_univ 0) h
  · have hsum_eval : ∑ k : Fin (r + 1), (lagrangePoly a i).coeff (r - k.1) * (s ^ (r - k.1) * t ^ k.1) =
        t ^ r * (lagrangePoly a i).eval (s / t) := by
      rw [Polynomial.eval_eq_sum_range' (by rw [lagrangePoly_natDegree]; omega : (lagrangePoly a i).natDegree < r + 1),
          Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun k : Fin (r + 1) => r - k.1)
        (fun m => ⟨r - m, by omega⟩)
        (fun k _ => Finset.mem_range.mpr (by omega))
        (fun _ _ => mem_univ _)
        (fun k _ => Fin.ext (by dsimp only; omega))
        (fun m hm => by have := Finset.mem_range.mp hm; dsimp only; omega)
        (fun k _ => ?_)
      have hk : r - k.1 + k.1 = r := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
      rw [div_pow]
      have htr : t ^ r = t ^ (r - k.1) * t ^ k.1 := by rw [← pow_add, hk]
      rw [htr]
      field_simp [ht]
    rw [hsum_eval]
    dsimp only [lagrangePoly]
    rw [Polynomial.eval_prod]
    have hcard_er : (univ.erase i).card = r := by
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have htr : t ^ r = ∏ _j ∈ univ.erase i, t := by rw [Finset.prod_const, hcard_er]
    rw [htr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    field_simp [ht]

/-- The Vandermonde-style matrix whose `k`-th column is `veroneseVec r (a k, 1)`. -/
def veroneseCols {r : ℕ} (a : Fin (r + 1) → F) : Matrix (Fin (r + 1)) (Fin (r + 1)) F :=
  Matrix.of fun j k => veroneseVec r (a k, 1) j

lemma lagrangeMat_mul_veroneseCols {r : ℕ} (a : Fin (r + 1) → F) :
    (lagrangeMat a) * (veroneseCols a) =
      Matrix.diagonal (fun k : Fin (r + 1) => ∏ j ∈ univ.erase k, (a k - a j)) := by
  ext i k
  have hcol : ((lagrangeMat a) * (veroneseCols a)) i k =
      ((lagrangeMat a).mulVec (veroneseVec r (a k, 1))) i := rfl
  rw [hcol, lagrangeMat_mulVec_veroneseVec]
  simp only [mul_one, Matrix.diagonal_apply]
  by_cases hik : i = k
  · subst hik; simp
  · simp only [hik, ↓reduceIte]
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hik, mem_univ k⟩) (sub_self (a k))

/-- Both `lagrangeMat a` and `veroneseCols a` are invertible whenever `a` is injective. -/
lemma isUnit_det_lagrangeMat_and_veroneseCols {r : ℕ} {a : Fin (r + 1) → F}
    (ha : Function.Injective a) :
    IsUnit (lagrangeMat a).det ∧ IsUnit (veroneseCols a).det := by
  have hprod_det : (lagrangeMat a).det * (veroneseCols a).det =
      ∏ k : Fin (r + 1), ∏ j ∈ univ.erase k, (a k - a j) := by
    rw [← Matrix.det_mul, lagrangeMat_mul_veroneseCols, Matrix.det_diagonal]
  have hne0 : ∏ k : Fin (r + 1), ∏ j ∈ univ.erase k, (a k - a j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (ha h).symm)
  have hmul_ne : (lagrangeMat a).det * (veroneseCols a).det ≠ 0 := hprod_det.symm ▸ hne0
  exact ⟨isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hmul_ne),
    isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hmul_ne)⟩

/-- Given two non-proportional vectors `p, q ∈ F²`, there exists an invertible `2 × 2` change of
    coordinates `(a, b; c, d)` (`a d - b c ≠ 0`) mapping `p ↦ (1, 0)` and `q ↦ (0, 1)`. -/
lemma exists_gl2_normalize_pair {p q : F × F} (hdet : p.1 * q.2 - p.2 * q.1 ≠ 0) :
    ∃ (a b c d : F), a * d - b * c ≠ 0 ∧
      (a * p.1 + b * p.2, c * p.1 + d * p.2) = (1, 0) ∧
      (a * q.1 + b * q.2, c * q.1 + d * q.2) = (0, 1) := by
  let Δ := p.1 * q.2 - p.2 * q.1
  have hΔ : Δ ≠ 0 := hdet
  refine ⟨q.2 / Δ, -q.1 / Δ, -p.2 / Δ, p.1 / Δ, ?_, ?_, ?_⟩
  · have h : q.2 / Δ * (p.1 / Δ) - -q.1 / Δ * (-p.2 / Δ) = Δ⁻¹ := by
      field_simp [hΔ]; dsimp only [Δ]; ring
    rw [h]; exact inv_ne_zero hΔ
  · refine Prod.ext ?_ ?_
    · field_simp [hΔ]; dsimp only [Δ]; ring
    · field_simp [hΔ]; ring
  · refine Prod.ext ?_ ?_
    · field_simp [hΔ]; ring
    · field_simp [hΔ]; dsimp only [Δ]; ring

/-- `symPowMat r a b c d` is invertible whenever `a d - b c ≠ 0` and `F` has `r + 1` distinct points. -/
lemma isUnit_det_symPowMat_of_inj {r : ℕ} {a b c d : F} (hdet : a * d - b * c ≠ 0)
    {pts : Fin (r + 1) → F} (hpts : Function.Injective pts) :
    IsUnit (symPowMat r a b c d).det := by
  let Δ := a * d - b * c
  have hΔ : Δ ≠ 0 := hdet
  let L := symPowMat r a b c d
  let L' := symPowMat r (d / Δ) (-b / Δ) (-c / Δ) (a / Δ)
  have hmulV : (L * L') * (veroneseCols pts) = veroneseCols pts := by
    ext i k
    have hcol : ((L * L') * (veroneseCols pts)) i k =
        (L.mulVec (L'.mulVec (veroneseVec r (pts k, 1)))) i := by
      have h1 : ((L * L') * (veroneseCols pts)) i k = ((L * L').mulVec (veroneseVec r (pts k, 1))) i := rfl
      rw [h1, Matrix.mulVec_mulVec]
    rw [hcol, symPowMat_mulVec_veroneseVec, symPowMat_mulVec_veroneseVec]
    have hpair : (a * (d / Δ * pts k + -b / Δ * 1) + b * (-c / Δ * pts k + a / Δ * 1),
        c * (d / Δ * pts k + -b / Δ * 1) + d * (-c / Δ * pts k + a / Δ * 1)) = (pts k, 1) := by
      refine Prod.ext ?_ ?_
      · field_simp [hΔ]; dsimp only [Δ]; ring
      · field_simp [hΔ]; dsimp only [Δ]; ring
    rw [hpair]; rfl
  have hVunit := (isUnit_det_lagrangeMat_and_veroneseCols hpts).2
  have hdet_eq : (L.det * L'.det) * (veroneseCols pts).det = (veroneseCols pts).det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hmulV]
  have h1 : L.det * L'.det = 1 :=
    mul_right_cancel₀ hVunit.ne_zero (by rw [hdet_eq, one_mul])
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))

/-- **Normalized Matrix Scaling Lemma**:
    If `A` sends `veroneseVec r (β k, 1) ↦ λ_k • veroneseVec r (α k, 1)` for `r + 1` pairwise
    distinct nonzero `α, β`, sends `(1, 0) ↦ μ_inf • (1, 0)`, and sends `(0, 1) ↦ μ_zero • (0, 1)`,
    then there exists `γ ≠ 0` such that `A · ν(s, t) = (μ_inf * γ^r) • ν(γ⁻¹ s, t)` globally. -/
lemma matrix_eq_scale_veronese_of_normalized {r : ℕ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    {α β : Fin (r + 1) → F} (hα_inj : Function.Injective α) (hβ_inj : Function.Injective β)
    (hα_ne0 : ∀ k, α k ≠ 0) (hβ_ne0 : ∀ k, β k ≠ 0)
    (hA_pts : ∀ k, ∃ lam : F, A.mulVec (veroneseVec r (β k, 1)) = lam • veroneseVec r (α k, 1))
    {μ_inf μ_zero : F} (hμ_inf_ne : μ_inf ≠ 0) (hμ_zero_ne : μ_zero ≠ 0)
    (hA_inf : A.mulVec (veroneseVec r (1, 0)) = μ_inf • veroneseVec r (1, 0))
    (hA_zero : A.mulVec (veroneseVec r (0, 1)) = μ_zero • veroneseVec r (0, 1)) :
    ∃ γ : F, γ ≠ 0 ∧ ∀ (s t : F),
      A.mulVec (veroneseVec r (s, t)) = (μ_inf * γ ^ r) • veroneseVec r (γ⁻¹ * s, t) := by
  have hLα : IsUnit (lagrangeMat α).det := (isUnit_det_lagrangeMat_and_veroneseCols hα_inj).1
  have hLβ : IsUnit (lagrangeMat β).det := (isUnit_det_lagrangeMat_and_veroneseCols hβ_inj).1
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) F := (lagrangeMat α) * A * (lagrangeMat β)⁻¹
  have hD_basis : ∀ k : Fin (r + 1), ∃ lam : F, D.mulVec (Pi.single k 1) = lam • Pi.single k 1 := by
    intro k
    obtain ⟨lam_k, hA_k⟩ := hA_pts k
    have hLαk : (lagrangeMat α).mulVec (veroneseVec r (α k, 1)) =
        (∏ j ∈ univ.erase k, (α k - α j)) • Pi.single k 1 := by
      ext i; rw [lagrangeMat_mulVec_veroneseVec]
      simp only [mul_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp only [hik, ↓reduceIte, mul_zero]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hik, mem_univ k⟩) (sub_self (α k))
    have hLβk : (lagrangeMat β).mulVec (veroneseVec r (β k, 1)) =
        (∏ j ∈ univ.erase k, (β k - β j)) • Pi.single k 1 := by
      ext i; rw [lagrangeMat_mulVec_veroneseVec]
      simp only [mul_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; simp
      · simp only [hik, ↓reduceIte, mul_zero]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨Ne.symm hik, mem_univ k⟩) (sub_self (β k))
    have hdβ : ∏ j ∈ univ.erase k, (β k - β j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hβ_inj h).symm)
    have hinv_e : (lagrangeMat β)⁻¹.mulVec (Pi.single k 1) =
        (∏ j ∈ univ.erase k, (β k - β j))⁻¹ • veroneseVec r (β k, 1) := by
      have h1 : (lagrangeMat β)⁻¹.mulVec ((lagrangeMat β).mulVec (veroneseVec r (β k, 1))) =
          veroneseVec r (β k, 1) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLβ, Matrix.one_mulVec]
      rw [hLβk, Matrix.mulVec_smul] at h1
      calc
        (lagrangeMat β)⁻¹.mulVec (Pi.single k 1)
            = (∏ j ∈ univ.erase k, (β k - β j))⁻¹ •
                ((∏ j ∈ univ.erase k, (β k - β j)) • (lagrangeMat β)⁻¹.mulVec (Pi.single k 1)) := by
              rw [smul_smul, inv_mul_cancel₀ hdβ, one_smul]
        _ = _ := by rw [h1]
    refine ⟨(∏ j ∈ univ.erase k, (β k - β j))⁻¹ * lam_k * (∏ j ∈ univ.erase k, (α k - α j)), ?_⟩
    dsimp only [D]
    rw [← Matrix.mulVec_mulVec, hinv_e, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hA_k,
        Matrix.mulVec_smul, hLαk, smul_smul, smul_smul]
  have hD_diag : ∀ i j : Fin (r + 1), i ≠ j → D i j = 0 := by
    intro i j hij
    obtain ⟨lam, hlam⟩ := hD_basis j
    have h := congrFun hlam i
    simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      hij, ↓reduceIte, mul_zero, op_smul_eq_smul, one_mul, Matrix.col_apply] at h
    exact h
  have hD_ones : D.mulVec (fun _ => 1) = μ_inf • (fun _ => 1) := by
    have hLα_inf : (lagrangeMat α).mulVec (veroneseVec r (1, 0)) = fun _ => 1 := by
      ext i; rw [lagrangeMat_mulVec_veroneseVec]; simp
    have hLβ_inf : (lagrangeMat β).mulVec (veroneseVec r (1, 0)) = fun _ => 1 := by
      ext i; rw [lagrangeMat_mulVec_veroneseVec]; simp
    have hinv_inf : (lagrangeMat β)⁻¹.mulVec (fun _ => 1) = veroneseVec r (1, 0) := by
      rw [← hLβ_inf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLβ, Matrix.one_mulVec]
    dsimp only [D]
    rw [← Matrix.mulVec_mulVec, hinv_inf, ← Matrix.mulVec_mulVec, hA_inf, Matrix.mulVec_smul, hLα_inf]
  have hD_eq : D = μ_inf • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hi := congrFun hD_ones i
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] at hi
      rw [Finset.sum_eq_single i (fun k _ hki => hD_diag i k (Ne.symm hki))
          (fun h => absurd (mem_univ i) h)] at hi
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hi]
    · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hD_diag i j hij]
  have hLA_eq : (lagrangeMat α) * A = μ_inf • lagrangeMat β := by
    have h1 : D * lagrangeMat β = (lagrangeMat α) * A := by
      dsimp only [D]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLβ, Matrix.mul_one]
    rw [← h1, hD_eq, Matrix.smul_mul, Matrix.one_mul]
  have hzero_vec : μ_zero • (lagrangeMat α).mulVec (veroneseVec r (0, 1)) =
      μ_inf • (lagrangeMat β).mulVec (veroneseVec r (0, 1)) := by
    calc
      μ_zero • (lagrangeMat α).mulVec (veroneseVec r (0, 1))
          = (lagrangeMat α).mulVec (A.mulVec (veroneseVec r (0, 1))) := by
            rw [hA_zero, Matrix.mulVec_smul]
      _ = ((lagrangeMat α) * A).mulVec (veroneseVec r (0, 1)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (μ_inf • lagrangeMat β).mulVec (veroneseVec r (0, 1)) := by rw [hLA_eq]
      _ = μ_inf • (lagrangeMat β).mulVec (veroneseVec r (0, 1)) := Matrix.smul_mulVec _ _ _
  have hprod_eval0 : ∀ (a : Fin (r + 1) → F) (i : Fin (r + 1)),
      (lagrangeMat a).mulVec (veroneseVec r (0, 1)) i * (-a i) = ∏ j : Fin (r + 1), (-a j) := by
    intro a i
    rw [lagrangeMat_mulVec_veroneseVec]
    simp only [zero_sub, mul_one]
    rw [mul_comm, Finset.mul_prod_erase univ (fun j => -a j) (mem_univ i)]
  let Pα : F := ∏ j : Fin (r + 1), (-α j)
  let Pβ : F := ∏ j : Fin (r + 1), (-β j)
  have hPα_ne : Pα ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hα_ne0 j)
  have hPβ_ne : Pβ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hβ_ne0 j)
  let γ : F := (μ_inf * Pβ) / (μ_zero * Pα)
  have hγ_ne : γ ≠ 0 := div_ne_zero (mul_ne_zero hμ_inf_ne hPβ_ne) (mul_ne_zero hμ_zero_ne hPα_ne)
  have hβ_eq : ∀ i : Fin (r + 1), β i = γ * α i := by
    intro i
    have hi := congrFun hzero_vec i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have h1 : μ_zero * ((lagrangeMat α).mulVec (veroneseVec r (0, 1)) i * (-α i)) * (-β i) =
        μ_inf * ((lagrangeMat β).mulVec (veroneseVec r (0, 1)) i * (-β i)) * (-α i) := by
      linear_combination (-α i) * (-β i) * hi
    rw [hprod_eval0 α i, hprod_eval0 β i] at h1
    have h2 : β i * (μ_zero * Pα) = (μ_inf * Pβ) * α i := by dsimp only [Pα, Pβ]; linear_combination -h1
    have hdenom : μ_zero * Pα ≠ 0 := mul_ne_zero hμ_zero_ne hPα_ne
    dsimp only [γ]; field_simp [hdenom]; linear_combination h2
  refine ⟨γ, hγ_ne, fun s t => ?_⟩
  have hLβ_scale : (lagrangeMat β).mulVec (veroneseVec r (s, t)) =
      (γ ^ r) • (lagrangeMat α).mulVec (veroneseVec r (γ⁻¹ * s, t)) := by
    ext i
    rw [lagrangeMat_mulVec_veroneseVec, Pi.smul_apply, smul_eq_mul, lagrangeMat_mulVec_veroneseVec]
    have hcard_er : (univ.erase i).card = r := by
      rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
    have hγr : γ ^ r = ∏ _j ∈ univ.erase i, γ := by rw [Finset.prod_const, hcard_er]
    rw [hγr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hβ_eq j]; field_simp [hγ_ne]
  have hstep : (lagrangeMat α).mulVec (A.mulVec (veroneseVec r (s, t))) =
      (lagrangeMat α).mulVec ((μ_inf * γ ^ r) • veroneseVec r (γ⁻¹ * s, t)) := by
    rw [Matrix.mulVec_mulVec, hLA_eq, Matrix.smul_mulVec, hLβ_scale, smul_smul, Matrix.mulVec_smul]
  calc
    A.mulVec (veroneseVec r (s, t))
        = (lagrangeMat α)⁻¹.mulVec ((lagrangeMat α).mulVec (A.mulVec (veroneseVec r (s, t)))) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLα, Matrix.one_mulVec]
    _ = (lagrangeMat α)⁻¹.mulVec ((lagrangeMat α).mulVec ((μ_inf * γ ^ r) • veroneseVec r (γ⁻¹ * s, t))) := by
          rw [hstep]
    _ = (μ_inf * γ ^ r) • veroneseVec r (γ⁻¹ * s, t) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLα, Matrix.one_mulVec]

/-- **Castelnuovo `(r + 3)`-Point RNC Uniqueness (All Fields `F`, All `r ≥ 1`)**:
    If `M₁, M₂ ∈ GL_{r+1}(F)` define two `RNC_r` curves that both contain an `(r + 3)`-point
    subset `T` of an MDS arc `v`, then EVERY point on `M₂` also lies on `M₁`. -/
theorem castelnuovo_rnc_unique_on_r_plus_3 {r : ℕ} (hr1 : 1 ≤ r)
    {T : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn T v) (hTcard : r + 3 ≤ T.card)
    {M₁ M₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) F} (hM₁ : IsUnit M₁.det) (_hM₂ : IsUnit M₂.det)
    (h1 : ∀ x ∈ T, PointOnRNC M₁ (v x)) (h2 : ∀ x ∈ T, PointOnRNC M₂ (v x)) :
    ∀ u : Fin (r + 1) → F, PointOnRNC M₂ u → PointOnRNC M₁ u := by
  classical
  obtain ⟨x_inf, hx_inf⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨x_zero, hx_zero_er⟩ := card_pos.mp (by rw [card_erase_of_mem hx_inf]; omega : 0 < (T.erase x_inf).card)
  have hx_zero : x_zero ∈ T := erase_subset x_inf T hx_zero_er
  have hne_iz : x_zero ≠ x_inf := (mem_erase.mp hx_zero_er).1
  obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq
    (by rw [card_erase_of_mem hx_zero_er, card_erase_of_mem hx_inf]; omega :
      r + 1 ≤ ((T.erase x_inf).erase x_zero).card)
  let xs : Fin (r + 1) → X := fun k => R.orderEmbOfFin hRcard k
  have hxs_R : ∀ k, xs k ∈ R := fun k => Finset.orderEmbOfFin_mem R hRcard k
  have hxs_T : ∀ k, xs k ∈ T := fun k =>
    erase_subset x_inf T (erase_subset x_zero (T.erase x_inf) (hRsub (hxs_R k)))
  have hxs_ne_inf : ∀ k, xs k ≠ x_inf := fun k =>
    (mem_erase.mp (erase_subset x_zero (T.erase x_inf) (hRsub (hxs_R k)))).1
  have hxs_ne_zero : ∀ k, xs k ≠ x_zero := fun k => (mem_erase.mp (hRsub (hxs_R k))).1
  have hxs_inj : Function.Injective xs := (R.orderEmbOfFin hRcard).injective
  let p₁ : X → F × F := fun x => if hx : x ∈ T then Classical.choose (h1 x hx) else (1, 0)
  let c₁ : X → F := fun x => if hx : x ∈ T then Classical.choose (Classical.choose_spec (h1 x hx)) else 1
  have hp₁ : ∀ x ∈ T, p₁ x ≠ (0, 0) ∧ c₁ x ≠ 0 ∧ v x = c₁ x • M₁.mulVec (veroneseVec r (p₁ x)) := by
    intro x hx; simp only [p₁, c₁, hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (h1 x hx))
  let p₂ : X → F × F := fun x => if hx : x ∈ T then Classical.choose (h2 x hx) else (1, 0)
  let c₂ : X → F := fun x => if hx : x ∈ T then Classical.choose (Classical.choose_spec (h2 x hx)) else 1
  have hp₂ : ∀ x ∈ T, p₂ x ≠ (0, 0) ∧ c₂ x ≠ 0 ∧ v x = c₂ x • M₂.mulVec (veroneseVec r (p₂ x)) := by
    intro x hx; simp only [p₂, c₂, hx, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (h2 x hx))
  have hdet₁ : (p₁ x_inf).1 * (p₁ x_zero).2 - (p₁ x_inf).2 * (p₁ x_zero).1 ≠ 0 := by
    obtain ⟨_, _, hvi⟩ := hp₁ x_inf hx_inf
    obtain ⟨hp₁z, hc₁z, hvz⟩ := hp₁ x_zero hx_zero
    exact param_det_ne_zero_of_not_smul hp₁z hc₁z (fun lam h =>
      arc_pairwise_not_smul hr1 hv (by omega) hx_inf hx_zero hne_iz.symm lam (by rw [hvi, hvz]; exact h))
  have hdet₂ : (p₂ x_inf).1 * (p₂ x_zero).2 - (p₂ x_inf).2 * (p₂ x_zero).1 ≠ 0 := by
    obtain ⟨_, _, hvi⟩ := hp₂ x_inf hx_inf
    obtain ⟨hp₂z, hc₂z, hvz⟩ := hp₂ x_zero hx_zero
    exact param_det_ne_zero_of_not_smul hp₂z hc₂z (fun lam h =>
      arc_pairwise_not_smul hr1 hv (by omega) hx_inf hx_zero hne_iz.symm lam (by rw [hvi, hvz]; exact h))
  obtain ⟨a₁, b₁, d₁, e₁, hgl₁, h₁inf, h₁zero⟩ := exists_gl2_normalize_pair hdet₁
  obtain ⟨a₂, b₂, d₂, e₂, hgl₂, h₂inf, h₂zero⟩ := exists_gl2_normalize_pair hdet₂
  let q₁ : X → F × F := fun x => (a₁ * (p₁ x).1 + b₁ * (p₁ x).2, d₁ * (p₁ x).1 + e₁ * (p₁ x).2)
  let q₂ : X → F × F := fun x => (a₂ * (p₂ x).1 + b₂ * (p₂ x).2, d₂ * (p₂ x).1 + e₂ * (p₂ x).2)
  have hq₁_det : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (q₁ x).1 * (q₁ y).2 - (q₁ x).2 * (q₁ y).1 ≠ 0 := by
    intro x hx y hy hxy
    have hcalc : (q₁ x).1 * (q₁ y).2 - (q₁ x).2 * (q₁ y).1 =
        (a₁ * e₁ - b₁ * d₁) * ((p₁ x).1 * (p₁ y).2 - (p₁ x).2 * (p₁ y).1) := by dsimp only [q₁]; ring
    rw [hcalc]
    obtain ⟨_, _, hvx⟩ := hp₁ x hx
    obtain ⟨hpy, hcy, hvy⟩ := hp₁ y hy
    exact mul_ne_zero hgl₁ (param_det_ne_zero_of_not_smul hpy hcy (fun lam h =>
      arc_pairwise_not_smul hr1 hv (by omega) hx hy hxy lam (by rw [hvx, hvy]; exact h)))
  have hq₂_det : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (q₂ x).1 * (q₂ y).2 - (q₂ x).2 * (q₂ y).1 ≠ 0 := by
    intro x hx y hy hxy
    have hcalc : (q₂ x).1 * (q₂ y).2 - (q₂ x).2 * (q₂ y).1 =
        (a₂ * e₂ - b₂ * d₂) * ((p₂ x).1 * (p₂ y).2 - (p₂ x).2 * (p₂ y).1) := by dsimp only [q₂]; ring
    rw [hcalc]
    obtain ⟨_, _, hvx⟩ := hp₂ x hx
    obtain ⟨hpy, hcy, hvy⟩ := hp₂ y hy
    exact mul_ne_zero hgl₂ (param_det_ne_zero_of_not_smul hpy hcy (fun lam h =>
      arc_pairwise_not_smul hr1 hv (by omega) hx hy hxy lam (by rw [hvx, hvy]; exact h)))
  have hq₁_snd_ne : ∀ k, (q₁ (xs k)).2 ≠ 0 := fun k => by
    have h := hq₁_det x_inf hx_inf (xs k) (hxs_T k) (hxs_ne_inf k).symm
    have hqinf : q₁ x_inf = (1, 0) := h₁inf
    rw [hqinf] at h; simpa using h
  have hq₁_fst_ne : ∀ k, (q₁ (xs k)).1 ≠ 0 := fun k => by
    have h := hq₁_det (xs k) (hxs_T k) x_zero hx_zero (hxs_ne_zero k)
    have hqzero : q₁ x_zero = (0, 1) := h₁zero
    rw [hqzero] at h; simpa using h
  have hq₂_snd_ne : ∀ k, (q₂ (xs k)).2 ≠ 0 := fun k => by
    have h := hq₂_det x_inf hx_inf (xs k) (hxs_T k) (hxs_ne_inf k).symm
    have hqinf : q₂ x_inf = (1, 0) := h₂inf
    rw [hqinf] at h; simpa using h
  have hq₂_fst_ne : ∀ k, (q₂ (xs k)).1 ≠ 0 := fun k => by
    have h := hq₂_det (xs k) (hxs_T k) x_zero hx_zero (hxs_ne_zero k)
    have hqzero : q₂ x_zero = (0, 1) := h₂zero
    rw [hqzero] at h; simpa using h
  let α : Fin (r + 1) → F := fun k => (q₁ (xs k)).1 / (q₁ (xs k)).2
  let β : Fin (r + 1) → F := fun k => (q₂ (xs k)).1 / (q₂ (xs k)).2
  have hα_ne0 : ∀ k, α k ≠ 0 := fun k => div_ne_zero (hq₁_fst_ne k) (hq₁_snd_ne k)
  have hβ_ne0 : ∀ k, β k ≠ 0 := fun k => div_ne_zero (hq₂_fst_ne k) (hq₂_snd_ne k)
  have hα_inj : Function.Injective α := fun i j hij => by
    by_contra hne
    have hd := hq₁_det (xs i) (hxs_T i) (xs j) (hxs_T j) (fun h => hne (hxs_inj h))
    apply hd
    have h1i : (q₁ (xs i)).1 = α i * (q₁ (xs i)).2 := (div_mul_cancel₀ _ (hq₁_snd_ne i)).symm
    have h1j : (q₁ (xs j)).1 = α j * (q₁ (xs j)).2 := (div_mul_cancel₀ _ (hq₁_snd_ne j)).symm
    rw [h1i, h1j, hij]; ring
  have hβ_inj : Function.Injective β := fun i j hij => by
    by_contra hne
    have hd := hq₂_det (xs i) (hxs_T i) (xs j) (hxs_T j) (fun h => hne (hxs_inj h))
    apply hd
    have h2i : (q₂ (xs i)).1 = β i * (q₂ (xs i)).2 := (div_mul_cancel₀ _ (hq₂_snd_ne i)).symm
    have h2j : (q₂ (xs j)).1 = β j * (q₂ (xs j)).2 := (div_mul_cancel₀ _ (hq₂_snd_ne j)).symm
    rw [h2i, h2j, hij]; ring
  let G₁ := symPowMat r a₁ b₁ d₁ e₁
  let G₂ := symPowMat r a₂ b₂ d₂ e₂
  have hG₁ : IsUnit G₁.det := isUnit_det_symPowMat_of_inj hgl₁ hα_inj
  have hG₂ : IsUnit G₂.det := isUnit_det_symPowMat_of_inj hgl₂ hβ_inj
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) F := G₁ * M₁⁻¹ * M₂ * G₂⁻¹
  have hA_on : ∀ x ∈ T, A.mulVec (veroneseVec r (q₂ x)) = (c₁ x / c₂ x) • veroneseVec r (q₁ x) := by
    intro x hx
    obtain ⟨_, _, hv₁⟩ := hp₁ x hx
    obtain ⟨_, hc₂x, hv₂⟩ := hp₂ x hx
    have hq₁_eq : G₁.mulVec (veroneseVec r (p₁ x)) = veroneseVec r (q₁ x) :=
      symPowMat_mulVec_veroneseVec r a₁ b₁ d₁ e₁ (p₁ x).1 (p₁ x).2
    have hq₂_eq : G₂.mulVec (veroneseVec r (p₂ x)) = veroneseVec r (q₂ x) :=
      symPowMat_mulVec_veroneseVec r a₂ b₂ d₂ e₂ (p₂ x).1 (p₂ x).2
    have hp₂_inv : G₂⁻¹.mulVec (veroneseVec r (q₂ x)) = veroneseVec r (p₂ x) := by
      rw [← hq₂_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG₂, Matrix.one_mulVec]
    have hv_eq : M₂.mulVec (veroneseVec r (p₂ x)) = (c₁ x / c₂ x) • M₁.mulVec (veroneseVec r (p₁ x)) := by
      have h : c₂ x • M₂.mulVec (veroneseVec r (p₂ x)) = c₁ x • M₁.mulVec (veroneseVec r (p₁ x)) := by
        rw [← hv₂, ← hv₁]
      calc
        M₂.mulVec (veroneseVec r (p₂ x))
            = (c₂ x)⁻¹ • (c₂ x • M₂.mulVec (veroneseVec r (p₂ x))) := by
              rw [smul_smul, inv_mul_cancel₀ hc₂x, one_smul]
        _ = (c₂ x)⁻¹ • (c₁ x • M₁.mulVec (veroneseVec r (p₁ x))) := by rw [h]
        _ = (c₁ x / c₂ x) • M₁.mulVec (veroneseVec r (p₁ x)) := by
              rw [smul_smul, div_eq_inv_mul]
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec, hp₂_inv, ← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM₁,
        Matrix.mul_one, hq₁_eq]
  have hA_pts : ∀ k, ∃ lam : F, A.mulVec (veroneseVec r (β k, 1)) = lam • veroneseVec r (α k, 1) := by
    intro k
    have hq₁k : q₁ (xs k) = ((q₁ (xs k)).2 * α k, (q₁ (xs k)).2 * 1) := by
      refine Prod.ext ?_ (mul_one _).symm
      dsimp only [α]; field_simp [hq₁_snd_ne k]
    have hq₂k : q₂ (xs k) = ((q₂ (xs k)).2 * β k, (q₂ (xs k)).2 * 1) := by
      refine Prod.ext ?_ (mul_one _).symm
      dsimp only [β]; field_simp [hq₂_snd_ne k]
    have h0 := hA_on (xs k) (hxs_T k)
    rw [hq₁k, hq₂k, veroneseVec_smul r (q₂ (xs k)).2 (β k, 1),
        veroneseVec_smul r (q₁ (xs k)).2 (α k, 1), Matrix.mulVec_smul] at h0
    have hne2 : (q₂ (xs k)).2 ^ r ≠ 0 := pow_ne_zero r (hq₂_snd_ne k)
    refine ⟨((q₂ (xs k)).2 ^ r)⁻¹ * (c₁ (xs k) / c₂ (xs k)) * (q₁ (xs k)).2 ^ r, ?_⟩
    calc
      A.mulVec (veroneseVec r (β k, 1))
          = ((q₂ (xs k)).2 ^ r)⁻¹ • ((q₂ (xs k)).2 ^ r • A.mulVec (veroneseVec r (β k, 1))) := by
            rw [smul_smul, inv_mul_cancel₀ hne2, one_smul]
      _ = ((q₂ (xs k)).2 ^ r)⁻¹ • ((c₁ (xs k) / c₂ (xs k)) • ((q₁ (xs k)).2 ^ r • veroneseVec r (α k, 1))) := by
            rw [h0]
      _ = _ := by rw [smul_smul, smul_smul]
  have hA_inf : A.mulVec (veroneseVec r (1, 0)) = (c₁ x_inf / c₂ x_inf) • veroneseVec r (1, 0) := by
    have h0 := hA_on x_inf hx_inf
    have h1' : q₁ x_inf = (1, 0) := h₁inf
    have h2' : q₂ x_inf = (1, 0) := h₂inf
    rwa [h1', h2'] at h0
  have hA_zero : A.mulVec (veroneseVec r (0, 1)) = (c₁ x_zero / c₂ x_zero) • veroneseVec r (0, 1) := by
    have h0 := hA_on x_zero hx_zero
    have h1' : q₁ x_zero = (0, 1) := h₁zero
    have h2' : q₂ x_zero = (0, 1) := h₂zero
    rwa [h1', h2'] at h0
  have hμ_inf_ne : c₁ x_inf / c₂ x_inf ≠ 0 := div_ne_zero (hp₁ x_inf hx_inf).2.1 (hp₂ x_inf hx_inf).2.1
  have hμ_zero_ne : c₁ x_zero / c₂ x_zero ≠ 0 := div_ne_zero (hp₁ x_zero hx_zero).2.1 (hp₂ x_zero hx_zero).2.1
  obtain ⟨γ, hγ_ne, hA_global⟩ :=
    matrix_eq_scale_veronese_of_normalized hα_inj hβ_inj hα_ne0 hβ_ne0 hA_pts
      hμ_inf_ne hμ_zero_ne hA_inf hA_zero
  intro u ⟨p, c, hp_ne, hc_ne, hu⟩
  let q : F × F := (a₂ * p.1 + b₂ * p.2, d₂ * p.1 + e₂ * p.2)
  let q' : F × F := (γ⁻¹ * q.1, q.2)
  let Δ₁ : F := a₁ * e₁ - b₁ * d₁
  let p' : F × F := ((e₁ * q'.1 - b₁ * q'.2) / Δ₁, (-d₁ * q'.1 + a₁ * q'.2) / Δ₁)
  have hq_ne : q ≠ (0, 0) := by
    intro hq0
    have h1' : a₂ * p.1 + b₂ * p.2 = 0 := congrArg Prod.fst hq0
    have h2' : d₂ * p.1 + e₂ * p.2 = 0 := congrArg Prod.snd hq0
    have hp1' : (a₂ * e₂ - b₂ * d₂) * p.1 = 0 := by linear_combination e₂ * h1' - b₂ * h2'
    have hp2' : (a₂ * e₂ - b₂ * d₂) * p.2 = 0 := by linear_combination -d₂ * h1' + a₂ * h2'
    exact hp_ne (Prod.ext ((mul_eq_zero.mp hp1').resolve_left hgl₂)
      ((mul_eq_zero.mp hp2').resolve_left hgl₂))
  have hq'_ne : q' ≠ (0, 0) := by
    intro hq'0
    have h1' : γ⁻¹ * q.1 = 0 := congrArg Prod.fst hq'0
    have h2' : q.2 = 0 := congrArg Prod.snd hq'0
    exact hq_ne (Prod.ext ((mul_eq_zero.mp h1').resolve_left (inv_ne_zero hγ_ne)) h2')
  have hp'_ne : p' ≠ (0, 0) := by
    intro hp'0
    have h1' : (e₁ * q'.1 - b₁ * q'.2) / Δ₁ = 0 := congrArg Prod.fst hp'0
    have h2' : (-d₁ * q'.1 + a₁ * q'.2) / Δ₁ = 0 := congrArg Prod.snd hp'0
    have h1'' : e₁ * q'.1 - b₁ * q'.2 = 0 := (div_eq_zero_iff.mp h1').resolve_right hgl₁
    have h2'' : -d₁ * q'.1 + a₁ * q'.2 = 0 := (div_eq_zero_iff.mp h2').resolve_right hgl₁
    have hq1' : Δ₁ * q'.1 = 0 := by dsimp only [Δ₁]; linear_combination a₁ * h1'' + b₁ * h2''
    have hq2' : Δ₁ * q'.2 = 0 := by dsimp only [Δ₁]; linear_combination d₁ * h1'' + e₁ * h2''
    exact hq'_ne (Prod.ext ((mul_eq_zero.mp hq1').resolve_left hgl₁)
      ((mul_eq_zero.mp hq2').resolve_left hgl₁))
  have hG₁p' : G₁.mulVec (veroneseVec r p') = veroneseVec r q' := by
    rw [symPowMat_mulVec_veroneseVec]
    congr 1
    refine Prod.ext ?_ ?_
    · dsimp only [p']; field_simp [show Δ₁ ≠ 0 from hgl₁]; dsimp only [Δ₁]; ring
    · dsimp only [p']; field_simp [show Δ₁ ≠ 0 from hgl₁]; dsimp only [Δ₁]; ring
  refine ⟨p', c * ((c₁ x_inf / c₂ x_inf) * γ ^ r), hp'_ne,
    mul_ne_zero hc_ne (mul_ne_zero hμ_inf_ne (pow_ne_zero r hγ_ne)), ?_⟩
  have hM₂_eq : M₂.mulVec (veroneseVec r p) = M₁.mulVec (G₁⁻¹.mulVec (A.mulVec (veroneseVec r q))) := by
    have hq_vec : G₂.mulVec (veroneseVec r p) = veroneseVec r q :=
      symPowMat_mulVec_veroneseVec r a₂ b₂ d₂ e₂ p.1 p.2
    have hinv₂ : G₂⁻¹.mulVec (veroneseVec r q) = veroneseVec r p := by
      rw [← hq_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG₂, Matrix.one_mulVec]
    have hmat : M₁ * G₁⁻¹ * (G₁ * M₁⁻¹ * M₂) = M₂ := by
      calc
        M₁ * G₁⁻¹ * (G₁ * M₁⁻¹ * M₂)
            = M₁ * (G₁⁻¹ * G₁) * M₁⁻¹ * M₂ := by simp only [Matrix.mul_assoc]
        _ = M₁ * M₁⁻¹ * M₂ := by rw [Matrix.nonsing_inv_mul _ hG₁, Matrix.mul_one]
        _ = M₂ := by rw [Matrix.mul_nonsing_inv _ hM₁, Matrix.one_mul]
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec, hinv₂, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]
  rw [hu, hM₂_eq, hA_global q.1 q.2, ← hG₁p', Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hG₁, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul]

end CastelnuovoUniqueness

/-! ### Section 3: Nonzero-Only Global Gluing & Finite-Field Arc Bound -/

section GlobalGluing

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Nonzero-Only Global RNC Gluing Theorem (All Fields `F`, All `r ≥ 2`)**:
    Let `v` be an MDS arc on `X₀` (`|X₀| ≥ 3 * r`, `r ≥ 2`). Suppose there exists an `r`-subset
    `C₀ ⊆ X₀` such that every `(3 * r)`-subset `S ⊆ X₀` containing `C₀` lies on an `RNC_r`.
    Then ALL of `X₀` lies on a single `RNC_r`. -/
theorem global_rnc_gluing_from_nonzero_local_rigidity {r : ℕ} (hr2 : 2 ≤ r)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 3 * r ≤ X₀.card)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = r)
    (hlocal : ∀ S, S ⊆ X₀ → S.card = 3 * r → C₀ ⊆ S → OnRNCOn S v) :
    OnRNCOn X₀ v := by
  obtain ⟨R₀, hR₀sub, hR₀card⟩ := exists_subset_card_eq
    (by rw [card_sdiff_of_subset hC₀sub, hC₀card]; omega : 2 * r ≤ (X₀ \ C₀).card)
  let S₀ : Finset X := C₀ ∪ R₀
  have hdisj₀ : Disjoint C₀ R₀ := disjoint_sdiff.mono_right hR₀sub
  have hS₀sub : S₀ ⊆ X₀ := union_subset hC₀sub (hR₀sub.trans sdiff_subset)
  have hS₀card : S₀.card = 3 * r := by
    rw [card_union_of_disjoint hdisj₀, hC₀card, hR₀card]; omega
  obtain ⟨M₀, hM₀unit, hM₀⟩ := hlocal S₀ hS₀sub hS₀card subset_union_left
  refine ⟨M₀, hM₀unit, fun q hq => ?_⟩
  by_cases hqS₀ : q ∈ S₀
  · exact hM₀ q hqS₀
  · obtain ⟨b, hbR₀⟩ := card_pos.mp (by omega : 0 < R₀.card)
    have hbC₀ : b ∉ C₀ := (mem_sdiff.mp (hR₀sub hbR₀)).2
    have hbS₀ : b ∈ S₀ := mem_union_right C₀ hbR₀
    let S₁ : Finset X := insert q (S₀.erase b)
    have hq_not_er : q ∉ S₀.erase b := fun h => hqS₀ (erase_subset b S₀ h)
    have hS₁sub : S₁ ⊆ X₀ := insert_subset hq ((erase_subset b S₀).trans hS₀sub)
    have hS₁card : S₁.card = 3 * r := by
      rw [card_insert_of_notMem hq_not_er, card_erase_of_mem hbS₀, hS₀card]; omega
    have hC₀S₁ : C₀ ⊆ S₁ := fun y hy =>
      mem_insert_of_mem (mem_erase.mpr ⟨fun h => hbC₀ (h ▸ hy), mem_union_left R₀ hy⟩)
    obtain ⟨M₁, hM₁unit, hM₁⟩ := hlocal S₁ hS₁sub hS₁card hC₀S₁
    let T : Finset X := S₀.erase b
    have hTsub : T ⊆ X₀ := (erase_subset b S₀).trans hS₀sub
    have hTcard : r + 3 ≤ T.card := by rw [card_erase_of_mem hbS₀, hS₀card]; omega
    have hvT : IsArcOn T v := fun A hA hAT => hv A hA (hAT.trans hTsub)
    exact castelnuovo_rnc_unique_on_r_plus_3 (by omega) hvT hTcard hM₀unit hM₁unit
      (fun x hx => hM₀ x (erase_subset b S₀ hx))
      (fun x hx => hM₁ x (mem_insert_of_mem hx))
      (v q) (hM₁ q (mem_insert_self q _))

/-- **Finite-Field Arc Bound from Nonzero-Only Link 2 (All `r ≥ 2`, Any Finite Field `F`)**:
    If an MDS arc `v` on `X₀ ⊆ X` (`|X₀| ≥ 3 * r`, `r ≥ 2`) carries a global witness `x` that is
    nonzero on at least ONE `r`-subset `C₀ ⊆ X₀` and satisfies `D_r^{(r - 1)}(S) x = 0` on every
    `(3 * r)`-subset `S ⊆ X₀` containing `C₀`, and Link 2 holds (every `(3 * r)`-subset with a
    nonzero kernel witness lies on an `RNC_r`), then `X₀` lies on a single `RNC_r` and hence
    `|X₀| ≤ |F| + 1`. -/
theorem arc_card_le_q_plus_one_from_link2_nonzero [Fintype F] {r : ℕ} (hr2 : 2 ≤ r)
    {X₀ : Finset X} {v : X → (Fin (r + 1) → F)} (hv : IsArcOn X₀ v)
    (hX₀ : 3 * r ≤ X₀.card)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = r) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 3 * r → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = r - 1 →
        ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hLink2 : ∀ S, S ⊆ X₀ → S.card = 3 * r →
      (∃ C', C' ⊆ S ∧ C'.card = r ∧ x C' ≠ 0) →
      (∀ U, U ⊆ S → U.card = r - 1 →
        ∀ P : Fin r → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0) →
      OnRNCOn S v) :
    OnRNCOn X₀ v ∧ X₀.card ≤ Fintype.card F + 1 := by
  have hrnc : OnRNCOn X₀ v :=
    global_rnc_gluing_from_nonzero_local_rigidity hr2 hv hX₀ hC₀sub hC₀card
      (fun S hSsub hScard hC₀S =>
        hLink2 S hSsub hScard ⟨C₀, hC₀S, hC₀card, hC₀nz⟩ (hker S hSsub hScard hC₀S))
  exact ⟨hrnc, card_arc_on_RNC_le (by omega) hv (by omega) hrnc⟩

end GlobalGluing

end FiniteFieldFermat.Stage4CastelnuovoGluing
