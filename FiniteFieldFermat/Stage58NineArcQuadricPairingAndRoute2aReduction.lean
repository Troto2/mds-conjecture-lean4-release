import FiniteFieldFermat.Stage57Char3NineArcCollapseAndRoute2Bridge

/-!
# Stage 58: 9-Arc Quadric-Pairing Rigidity, Injective Projection & Route 2a Reduction (`IsParallelS2`)

This module establishes the complete **Step 2** of Route 2a (`ROUTE2_9ARC_S2_SPAN`) over any field
`F` with `2 ≠ 0`, together with the Stage 55 injective-projection bound and the exact 7-arc `ℙ^2`
left-kernel identity, reducing Route 2a (`rk = 9 ⇒ S_2 = 0` and `rk = 8 ⇒ S_2 = span{x_c}`) to
the single coordinate-free parallel condition `IsParallelS2` (Step 1):

1. **Symmetric-Matrix / Quadric-Pairing Bridge (`Section 1`)**:
   - Defines `IsParallelS2 X₀ v x`: for every pair `{a, b} ⊆ X₀` and every linear functional
     `ℓ ∈ Ann(v a, v b)`, `∑_{w ∈ X₀ \ {a, b}} x({a, b, w}) · ℓ(v w) · v w = 0`.
   - Proves `parallelS2_implies_B_in_sym2_pair`: `IsParallelS2` implies that the pair-sum
     symmetric matrix `B_{a,b} = ∑_{w ∉ {a,b}} x({a,b,w}) v_w v_w^T` lies in
     `Sym^2(span(v_a, v_b))`.
   - Proves `parallelS2_quadric_pairing_ver2Dep`: pairing `B_{a,b}` with any vanishing quadric
     `M ∈ I_2(X₀)` non-isotropic on `(a, b)` kills the cross term `β` and yields a Veronese-2
     linear dependence on `X₀` extending `w ↦ x({a, b, w})`.
2. **Theorem 58.1 (Step 2 Rigidity — Zero Edge Cases, `char ≠ 2`)**:
   - `nonzero_quadric_not_all_isotropic_on_triple`: on a `9`-arc `X₀ ⊂ ℙ^3`, no nonzero vanishing
     quadric can be isotropic on all three edges of a triple `{a, b, c} ⊆ X₀` (else it splits into
     two planes, containing at most `3 + 3 = 6 < 9` points of `X₀`).
   - `char_ne_two_9arc_rk9_parallelS2_eq_zero` (**Theorem 58.1a**): if `rk(Ver_2(X₀)) = 9`,
     every `x` satisfying `IsParallelS2 X₀ v x` vanishes identically on all 3-subsets of `X₀`.
   - `rk8_exists_nonpolar_quadric_at`: if `rk(Ver_2(X₀)) = 8`, every `a ∈ X₀` is non-singular on
     some quadric in the 2-dim pencil `I_2(X₀)` (using `Stage55::ver2P2_five_arc_linearIndependent`),
     so the non-isotropic graph on `X₀` has minimum degree `≥ 6`.
   - `char_ne_two_9arc_rk8_parallelS2_eq_span_ver2` (**Theorem 58.1b**): if `rk(Ver_2(X₀)) = 8`,
     every `x` satisfying `IsParallelS2 X₀ v x` has the exact product form
     `x(C) = s * ∏_{y ∈ C} c(y)` for a nonzero Veronese-2 dependence `c` on `X₀`.
3. **Theorem 58.2 (Injective Projection, 7-Arc `ℙ^2` Left-Kernel Identity & Master `Stage57` Bridge)**:
   - `char_ne_two_9arc_S2_injective_of_delete_rk8`: if `rk(Ver_2(X₀ \ {p})) = 8` and `x ∈ S_2(X₀)`
     vanishes on all triples containing `p`, then `x = 0` on all 3-subsets of `X₀`.
   - `char_ne_two_7arc_P2_left_kernel_identity`: for any skew-symmetric family of quadratic cones
     `(Q_a)_{a ∈ Z}` on a `7`-arc `Z ⊂ ℙ^2` and any Veronese-2 dependence `c` on `Z`,
     `∑_{a ∈ Z} c(a) Q_a(u) = 0` identically for all `u ∈ F^3`.
   - `char3_dim3_9arc_onRNC_from_parallelS2_and_R2b` & `char3_dim3_T2_from_parallelS2_and_R2b`:
     plugs Theorems 58.1a–58.1b directly into `Stage57::char3_dim3_T2_from_Route2`, reducing
     Route 2a strictly to `IsParallelS2`.
-/

namespace FiniteFieldFermat.Stage58NineArcQuadricPairingAndRoute2aReduction

open Finset BigOperators Matrix
open FiniteFieldFermat.BallMDSConjecture
open FiniteFieldFermat.ExteriorLiftingComplex
open FiniteFieldFermat.Stage4StarTensorReduction
open FiniteFieldFermat.Stage52Char3Dim3T2VeroneseBridge
open FiniteFieldFermat.Stage55Char3Dim3MatchingCollapseAndS2Rigidity
open FiniteFieldFermat.Stage56CrossTrackFusionTheorems
open FiniteFieldFermat.Stage57Char3NineArcCollapseAndRoute2Bridge
open FiniteFieldFermat.LocalMatchingTheorem
open FiniteFieldFermat.Stage4CastelnuovoGluing
open FiniteFieldFermat.Stage10
open FiniteFieldFermat.Stage12
open FiniteFieldFermat.Stage15
open FiniteFieldFermat.ExteriorMatchingDescent
open FiniteFieldFermat.Stage11
open FiniteFieldFermat.InclusionBallot

/-! ### Section 0: Elementary Arc-Basis and Hyperplane-Cap Helpers -/

section ArcHelpers

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Extract `LinearIndependent F (fun t : T => v t.1)` from `IsArcOn X₀ v`. -/
lemma isArcOn_linearIndependent {D : ℕ} {X₀ : Finset X} {v : X → (Fin D → F)}
    (hv : IsArcOn X₀ v) {T : Finset X} (hTcard : T.card = D) (hTsub : T ⊆ X₀) :
    LinearIndependent F (fun t : T => v t.1) := by
  have hu : IsUnit (arcCols v T hTcard).det := hv T hTcard hTsub
  have huM : IsUnit (arcCols v T hTcard) := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hli_cols : LinearIndependent F (fun c : Fin D => v (T.orderEmbOfFin hTcard c)) := by
    have hli := Matrix.linearIndependent_col_iff_isUnit.mpr huM
    simpa [arcCols] using hli
  let e : T ≃ Fin D := (T.orderIsoOfFin hTcard).symm.toEquiv
  have hcomp : (fun t : T => v t.1) = (fun c : Fin D => v (T.orderEmbOfFin hTcard c)) ∘ e := by
    funext t
    simp only [Function.comp_apply, e, RelIso.coe_fn_toEquiv, Finset.orderEmbOfFin_apply]
    change v t.1 = v (T.orderIsoOfFin hTcard ((T.orderIsoOfFin hTcard).symm t)).1
    simp
  rw [hcomp]
  exact hli_cols.comp e e.injective

/-- Build `IsArcOn X₀ v` from linear independence of every `D`-subset. -/
lemma linearIndependent_to_isArcOn {D : ℕ} {X₀ : Finset X} {v : X → (Fin D → F)}
    (h : ∀ T : Finset X, T.card = D → T ⊆ X₀ → LinearIndependent F (fun t : T => v t.1)) :
    IsArcOn X₀ v := by
  intro T hTcard hTsub
  have hliT := h T hTcard hTsub
  let e : Fin D → T := fun c => ⟨T.orderEmbOfFin hTcard c, T.orderEmbOfFin_mem hTcard c⟩
  have he_inj : Function.Injective e := fun c₁ c₂ hc =>
    (T.orderEmbOfFin hTcard).injective (congrArg Subtype.val hc)
  have hli_cols : LinearIndependent F (fun c : Fin D => fun r : Fin D => arcCols v T hTcard r c) := by
    change LinearIndependent F ((fun t : T => v t.1) ∘ e)
    exact hliT.comp e he_inj
  have huM : IsUnit (arcCols v T hTcard) := Matrix.linearIndependent_col_iff_isUnit.mp hli_cols
  exact (Matrix.isUnit_iff_isUnit_det _).mp huM

/-- On a `ℙ^3` arc `IsArcOn X₀ v`, any nonzero linear functional `L : (Fin 4 → F) →ₗ[F] F`
    vanishes on at most `3` points of `X₀`. -/
lemma arc_P3_hyperplane_card_le_three [DecidableEq F]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (L : (Fin 4 → F) →ₗ[F] F) (hL : L ≠ 0) :
    (X₀.filter fun w => L (v w) = 0).card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ (X₀.filter fun w => L (v w) = 0).card)
  have hTX₀ : T ⊆ X₀ := hTsub.trans (Finset.filter_subset _ _)
  have hli : LinearIndependent F (fun t : T => v t.1) := isArcOn_linearIndependent hv hTcard hTX₀
  have htop : Submodule.span F (Set.range (fun t : T => v t.1)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
  apply hL
  apply LinearMap.ext
  intro u
  have hu : u ∈ Submodule.span F (Set.range (fun t : T => v t.1)) := by
    rw [htop]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨t, rfl⟩
    exact (Finset.mem_filter.mp (hTsub t.2)).2
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro c x _ hx
    simp [map_smul, hx]

/-- From four distinct points `pts : Fin 4 → X` in an arc `IsArcOn X₀ v`, the `4 × 4` matrix
    `P r j = v (pts r) j` is invertible (`IsUnit P.det`). -/
lemma arc_P3_four_pts_matrix_isUnit
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (pts : Fin 4 → X) (hmem : ∀ k, pts k ∈ X₀) (hinj : Function.Injective pts) :
    IsUnit (Matrix.of (fun r j : Fin 4 => v (pts r) j)).det := by
  let T : Finset X := Finset.univ.image pts
  have hTcard : T.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hTsub : T ⊆ X₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hmem k
  have hliT : LinearIndependent F (fun t : T => v t.1) := isArcOn_linearIndependent hv hTcard hTsub
  let e : Fin 4 ≃ T :=
    { toFun := fun k => ⟨pts k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
      invFun := fun t => (Finset.mem_image.mp t.2).choose
      left_inv := fun k => hinj (Finset.mem_image.mp (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)).choose_spec.2
      right_inv := fun t => Subtype.ext (Finset.mem_image.mp t.2).choose_spec.2 }
  have hli : LinearIndependent F (fun k : Fin 4 => v (pts k)) := hliT.comp e e.injective
  have huM : IsUnit (Matrix.of (fun r j : Fin 4 => v (pts r) j)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hli
  exact (Matrix.isUnit_iff_isUnit_det _).mp huM

/-! #### Engineering Micro-Lemmas: Finset Triples, Vec4 Injectivity & Quadratic Change-of-Basis -/

private lemma finset_triple_comm_12 (a b c : X) :
    ({a, b, c} : Finset X) = {b, a, c} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_comm_23 (a b c : X) :
    ({a, b, c} : Finset X) = {a, c, b} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_cycle (a b c : X) :
    ({a, b, c} : Finset X) = {b, c, a} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

omit [LinearOrder X] in
private lemma injective_vec4_of_pairwise_ne {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → X) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first | exact absurd hij hab | exact absurd hij hab.symm | exact absurd hij hac | exact absurd hij hac.symm | exact absurd hij had | exact absurd hij had.symm | exact absurd hij hbc | exact absurd hij hbc.symm | exact absurd hij hbd | exact absurd hij hbd.symm | exact absurd hij hcd | exact absurd hij hcd.symm

private lemma vec_recon_of_inv_mul {P : Matrix (Fin 4) (Fin 4) F} (hPinvP : P⁻¹ * P = 1)
    (u : Fin 4 → F) (i : Fin 4) :
    u i = ∑ r : Fin 4, (∑ j : Fin 4, u j * P⁻¹ j r) * P r i := by
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  trans ∑ j : Fin 4, u j * (P⁻¹ * P) j i
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · rw [hPinvP]; simp [Matrix.one_apply]

private lemma conj_symm (P M : Matrix (Fin 4) (Fin 4) F)
    (hMsym : ∀ i j, M i j = M j i) (r s : Fin 4) :
    (P * M * Pᵀ) r s = (P * M * Pᵀ) s r := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hMsym i j]; ring

private lemma conj_entry (P M : Matrix (Fin 4) (Fin 4) F) (r s : Fin 4) :
    (P * M * Pᵀ) r s = ∑ i : Fin 4, ∑ j : Fin 4, M i j * (P r i * P s j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quad_eval_conj {P : Matrix (Fin 4) (Fin 4) F} (hPinvP : P⁻¹ * P = 1)
    (M : Matrix (Fin 4) (Fin 4) F) (u : Fin 4 → F) :
    ∑ i : Fin 4, ∑ j : Fin 4, M i j * (u i * u j) =
      ∑ r : Fin 4, ∑ s : Fin 4, (P * M * Pᵀ) r s *
        ((∑ j : Fin 4, u j * P⁻¹ j r) * (∑ j : Fin 4, u j * P⁻¹ j s)) := by
  let y : Fin 4 → F := fun r => ∑ j : Fin 4, u j * P⁻¹ j r
  change ∑ i : Fin 4, ∑ j : Fin 4, M i j * (u i * u j) =
    ∑ r : Fin 4, ∑ s : Fin 4, (P * M * Pᵀ) r s * (y r * y s)
  calc ∑ i : Fin 4, ∑ j : Fin 4, M i j * (u i * u j)
      = ∑ i : Fin 4, ∑ j : Fin 4, M i j *
          ((∑ r : Fin 4, y r * P r i) * (∑ s : Fin 4, y s * P s j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← vec_recon_of_inv_mul hPinvP u i, ← vec_recon_of_inv_mul hPinvP u j]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
          M i j * (y r * P r i * (y s * P s j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i : Fin 4, ∑ r : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4,
          M i j * (y r * P r i * (y s * P s j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ s : Fin 4,
          M i j * (y r * P r i * (y s * P s j)) := Finset.sum_comm
    _ = ∑ r : Fin 4, ∑ i : Fin 4, ∑ s : Fin 4, ∑ j : Fin 4,
          M i j * (y r * P r i * (y s * P s j)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin 4, ∑ s : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          M i j * (y r * P r i * (y s * P s j)) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : Fin 4, ∑ s : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4, M i j * (P r i * P s j)) * (y r * y s) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ r : Fin 4, ∑ s : Fin 4, (P * M * Pᵀ) r s * (y r * y s) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [conj_entry]

/-- Given a symmetric `4 × 4` matrix `M` obtained from `q : SymPair4 → F` (via dividing off-diagonal
    entries by `2`), its quadratic evaluation matches the Veronese-2 dot product with `q`. -/
def symMat4OfQuad (q : SymPair4 → F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j =>
    if h : i ≤ j then
      if i = j then q ⟨(i, j), h⟩ else q ⟨(i, j), h⟩ / 2
    else
      q ⟨(j, i), le_of_not_ge h⟩ / 2

lemma symMat4OfQuad_symm (q : SymPair4 → F) (i j : Fin 4) :
    symMat4OfQuad q i j = symMat4OfQuad q j i := by
  unfold symMat4OfQuad
  simp only [Matrix.of_apply]
  by_cases hij : i ≤ j
  · by_cases heq : i = j
    · subst heq; simp
    · have hji : ¬ j ≤ i := fun h => heq (le_antisymm hij h)
      simp [hij, heq, hji]
  · have hji : j ≤ i := le_of_not_ge hij
    have hne : j ≠ i := fun h => hij (by rw [h])
    simp [hij, hji, hne]

lemma symMat4OfQuad_eval_eq (h2 : (2 : F) ≠ 0) (q : SymPair4 → F) (u : Fin 4 → F) :
    ∑ i : Fin 4, ∑ j : Fin 4, symMat4OfQuad q i j * (u i * u j) =
      ∑ p : SymPair4, q p * ver2Vec u p := by
  -- Expand explicitly over `Fin 4` and `SymPair4` (10 upper-triangular pairs).
  have hsym : ∀ i j : Fin 4, symMat4OfQuad q i j =
      if h : i ≤ j then (if i = j then q ⟨(i, j), h⟩ else q ⟨(i, j), h⟩ / 2)
      else q ⟨(j, i), le_of_not_ge h⟩ / 2 := fun _ _ => rfl
  let e10 : Fin 10 ≃ SymPair4 :=
    { toFun := fun k => match k with
        | 0 => ⟨(0, 0), by decide⟩ | 1 => ⟨(0, 1), by decide⟩
        | 2 => ⟨(0, 2), by decide⟩ | 3 => ⟨(0, 3), by decide⟩
        | 4 => ⟨(1, 1), by decide⟩ | 5 => ⟨(1, 2), by decide⟩
        | 6 => ⟨(1, 3), by decide⟩ | 7 => ⟨(2, 2), by decide⟩
        | 8 => ⟨(2, 3), by decide⟩ | 9 => ⟨(3, 3), by decide⟩
      invFun := fun p => match p.1 with
        | (0, 0) => 0 | (0, 1) => 1 | (0, 2) => 2 | (0, 3) => 3
        | (1, 1) => 4 | (1, 2) => 5 | (1, 3) => 6
        | (2, 2) => 7 | (2, 3) => 8 | (3, 3) => 9
        | _ => 0
      left_inv := by intro k; fin_cases k <;> rfl
      right_inv := by rintro ⟨⟨a, b⟩, h⟩; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide) }
  rw [← Equiv.sum_comp e10]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    symMat4OfQuad, Matrix.of_apply, ver2Vec, e10, Equiv.coe_fn_mk]
  norm_num [Fin.le_iff_val_le_val]
  field_simp [h2]
  ring

lemma symMat4OfQuad_eq_zero_iff (h2 : (2 : F) ≠ 0) (q : SymPair4 → F) :
    symMat4OfQuad q = 0 ↔ q = 0 := by
  constructor
  · intro h
    ext ⟨⟨i, j⟩, hij⟩
    have h0 : symMat4OfQuad q i j = 0 := by
      have := congr_fun (congr_fun h i) j
      simpa using this
    unfold symMat4OfQuad at h0
    simp only [Matrix.of_apply, hij, dite_true] at h0
    by_cases heq : i = j
    · simpa [heq] using h0
    · simp only [heq, ↓reduceIte, div_eq_zero_iff] at h0
      exact h0.resolve_right h2
  · intro h
    subst h
    ext i j
    unfold symMat4OfQuad
    simp only [Matrix.of_apply, Pi.zero_apply, Matrix.zero_apply]
    split_ifs <;> simp

lemma symMat4OfQuad_add (q₁ q₂ : SymPair4 → F) :
    symMat4OfQuad (q₁ + q₂) = symMat4OfQuad q₁ + symMat4OfQuad q₂ := by
  ext i j
  unfold symMat4OfQuad
  simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

lemma symMat4OfQuad_smul (c : F) (q : SymPair4 → F) :
    symMat4OfQuad (c • q) = c • symMat4OfQuad q := by
  ext i j
  unfold symMat4OfQuad
  simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Evaluation of quadratic forms `q : SymPair4 → F` on all points of `X₀`. -/
def quadEvalMap (X₀ : Finset X) (v : X → (Fin 4 → F)) :
    (SymPair4 → F) →ₗ[F] (X₀ → F) where
  toFun q w := ∑ p : SymPair4, q p * ver2Vec (v w.1) p
  map_add' q₁ q₂ := by
    ext w; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c q := by
    ext w; simp [Finset.mul_sum, mul_assoc]

/-- The rank of `quadEvalMap X₀ v` equals `finrank F (ver2Span X₀ v)`. -/
lemma finrank_ker_quadEvalMap (X₀ : Finset X) (v : X → (Fin 4 → F)) :
    Module.finrank F (LinearMap.ker (quadEvalMap X₀ v)) +
      Module.finrank F (ver2Span X₀ v) = 10 := by
  -- Use rank-nullity on the transpose map `evalTranspose : (X₀ → F) →ₗ[F] (SymPair4 → F)`
  -- whose range is `ver2Span X₀ v` and whose matrix is the transpose of `quadEvalMap X₀ v`.
  let M : Matrix X₀ SymPair4 F := Matrix.of fun w p => ver2Vec (v w.1) p
  have hker_eq : LinearMap.ker (quadEvalMap X₀ v) = LinearMap.ker (Matrix.mulVecLin M) := by
    ext q
    simp only [LinearMap.mem_ker, quadEvalMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply, funext_iff,
      Pi.zero_apply]
    refine forall_congr' fun w => ?_
    simp [mul_comm]
  have hrange_eq : LinearMap.range (Matrix.mulVecLin Mᵀ) = ver2Span X₀ v := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : Matrix.mulVecLin Mᵀ c = ∑ w : X₀, c w • ver2Vec (v w.1) := by
        ext p
        simp [Matrix.mulVec, dotProduct, M, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem _ fun w _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.1, w.2, rfl⟩)
    · rw [ver2Span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨Pi.single (⟨x, hx⟩ : X₀) 1, ?_⟩
      ext p
      simp [Matrix.mulVec, dotProduct, M, Pi.single_apply]
  have hrk : Module.finrank F (LinearMap.range (Matrix.mulVecLin M)) =
      Module.finrank F (LinearMap.range (Matrix.mulVecLin Mᵀ)) := by
    simpa [Matrix.rank] using (Matrix.rank_transpose M).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  rw [Module.finrank_fintype_fun_eq_card, symPair4_card] at hrn
  rw [hker_eq, ← hrange_eq, ← hrk]
  omega

end ArcHelpers

/-! ### Section 1: The Parallel-`u` Condition (`IsParallelS2`) & Quadric-Pairing Bridge -/

section ParallelS2Bridge

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Step 1 / Parallel-`u` Condition (`IsParallelS2`)**:
    For every pair `{a, b} ⊆ X₀` (`a ≠ b`) and every linear functional `ℓ ∈ Ann(v a, v b)`,
    `∑_{w ∈ X₀ \ {a, b}} x({a, b, w}) · ℓ(v w) · v w = 0`.
    Equivalently, `B_{a,b} · ℓ = 0` for all `ℓ ∈ Ann(v a, v b)`, i.e., `u_{a,b}^{(a)}, u_{a,b}^{(b)}
    ∈ span(v_a, v_b)`. -/
def IsParallelS2 (X₀ : Finset X) (v : X → (Fin 4 → F)) (x : Finset X → F) : Prop :=
  ∀ a ∈ X₀, ∀ b ∈ X₀, a ≠ b →
    ∀ ℓ : (Fin 4 → F) →ₗ[F] F, ℓ (v a) = 0 → ℓ (v b) = 0 →
      ∀ i : Fin 4, ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * ℓ (v w) * v w i = 0

/-- **Lemma 58.1a (`IsParallelS2 ⇒ B_{a,b} ∈ Sym^2(span(v_a, v_b))`)**:
    On any `ℙ^3` arc `X₀` (`|X₀| ≥ 4`), `IsParallelS2 X₀ v x` implies that for every pair
    `a ≠ b` in `X₀`, there exist `α, β, γ : F` such that
    `∑_{w ∈ X₀ \ {a, b}} x({a, b, w}) v_w(i) v_w(j) = α v_a(i) v_a(j) + β (v_a(i) v_b(j) + v_b(i) v_a(j)) + γ v_b(i) v_b(j)`. -/
lemma parallelS2_implies_B_in_sym2_pair
    {X₀ : Finset X} (hX₀ : 4 ≤ X₀.card) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    {x : Finset X → F} (hpar : IsParallelS2 X₀ v x)
    {a b : X} (ha : a ∈ X₀) (hb : b ∈ X₀) (hab : a ≠ b) :
    ∃ α β γ : F, ∀ i j : Fin 4,
      ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * (v w i * v w j) =
        α * (v a i * v a j) + β * (v a i * v b j + v b i * v a j) + γ * (v b i * v b j) := by
  -- Pick two more distinct points `c, d ∈ (X₀.erase a).erase b`.
  have hcard_ab : 2 ≤ ((X₀.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((X₀.erase a).erase b).card)
  have hcard_abc : 1 ≤ (((X₀.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((X₀.erase a).erase b).erase c).card)
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hcX : c ∈ X₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
  have hdX : d ∈ X₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  let pts : Fin 4 → X := ![a, b, c, d]
  have hmem : ∀ k, pts k ∈ X₀ := by
    intro k; fin_cases k <;> assumption
  have hinj : Function.Injective pts :=
    injective_vec4_of_pairwise_ne hab hca.symm hda.symm hcb.symm hdb.symm hdc.symm
  let P : Matrix (Fin 4) (Fin 4) F := Matrix.of fun r j => v (pts r) j
  have hPu : IsUnit P.det := arc_P3_four_pts_matrix_isUnit hv pts hmem hinj
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  -- Define `B i j = ∑ w, x {a, b, w} * (v w i * v w j)`.
  let B : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of fun i j => ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * (v w i * v w j)
  have hBsym : Bᵀ = B := by
    ext i j; simp [B, mul_comm]
  -- For `m ∈ {2, 3}`, column `m` of `P⁻¹` defines `ℓ_m ∈ Ann(v a, v b)`, so `(B * P⁻¹) i m = 0`.
  have hBP_zero : ∀ m : Fin 4, m = 2 ∨ m = 3 → ∀ i : Fin 4, (B * P⁻¹) i m = 0 := by
    intro m hm i
    let ℓ : (Fin 4 → F) →ₗ[F] F :=
      { toFun := fun u => ∑ j : Fin 4, u j * P⁻¹ j m
        map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r u => by simp [Finset.mul_sum, mul_assoc] }
    have hℓ_a : ℓ (v a) = 0 := by
      have h0m : (P * P⁻¹) 0 m = 0 := by
        rw [hPP, Matrix.one_apply]; rcases hm with rfl | rfl <;> simp
      simpa [ℓ, P, pts, Matrix.mul_apply] using h0m
    have hℓ_b : ℓ (v b) = 0 := by
      have h1m : (P * P⁻¹) 1 m = 0 := by
        rw [hPP, Matrix.one_apply]; rcases hm with rfl | rfl <;> simp
      simpa [ℓ, P, pts, Matrix.mul_apply] using h1m
    have hpar_i := hpar a ha b hb hab ℓ hℓ_a hℓ_b i
    have heq : (B * P⁻¹) i m = ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * ℓ (v w) * v w i := by
      simp only [Matrix.mul_apply, B, Matrix.of_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, hpar_i]
  -- Let `C = P⁻¹ᵀ * B * P⁻¹`; then `C` is symmetric and vanishes outside `{0, 1} × {0, 1}`.
  let C : Matrix (Fin 4) (Fin 4) F := P⁻¹ᵀ * (B * P⁻¹)
  have hCsym : Cᵀ = C := by
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, hBsym, Matrix.mul_assoc]
  have hC_col : ∀ k m : Fin 4, (m = 2 ∨ m = 3) → C k m = 0 := by
    intro k m hm
    change (P⁻¹ᵀ * (B * P⁻¹)) k m = 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hBP_zero m hm i, mul_zero]
  have hC_row : ∀ k m : Fin 4, (k = 2 ∨ k = 3) → C k m = 0 := by
    intro k m hk
    have := hC_col m k hk
    have htr : Cᵀ k m = C m k := Matrix.transpose_apply C k m
    rw [← hCsym, htr]; exact this
  -- Recover `B = Pᵀ * C * P`.
  have hB_eq : B = Pᵀ * C * P := by
    have h1 : Pᵀ * P⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
    calc B = 1 * B * 1 := by simp
      _ = (Pᵀ * P⁻¹ᵀ) * B * (P⁻¹ * P) := by rw [h1, hPinvP]
      _ = Pᵀ * (P⁻¹ᵀ * (B * P⁻¹)) * P := by simp [Matrix.mul_assoc]
  have hC01 : C 1 0 = C 0 1 := by
    have := congr_fun (congr_fun hCsym 0) 1
    simpa [Matrix.transpose_apply] using this
  refine ⟨C 0 0, C 0 1, C 1 1, fun i j => ?_⟩
  have hBij : B i j = (Pᵀ * C * P) i j := congr_fun (congr_fun hB_eq i) j
  simp only [B, Matrix.of_apply] at hBij
  rw [hBij]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  have h02 := hC_col 0 2 (Or.inl rfl)
  have h03 := hC_col 0 3 (Or.inr rfl)
  have h12 := hC_col 1 2 (Or.inl rfl)
  have h13 := hC_col 1 3 (Or.inr rfl)
  have h20 := hC_row 2 0 (Or.inl rfl)
  have h21 := hC_row 2 1 (Or.inl rfl)
  have h22 := hC_row 2 2 (Or.inl rfl)
  have h23 := hC_row 2 3 (Or.inl rfl)
  have h30 := hC_row 3 0 (Or.inr rfl)
  have h31 := hC_row 3 1 (Or.inr rfl)
  have h32 := hC_row 3 2 (Or.inr rfl)
  have h33 := hC_row 3 3 (Or.inr rfl)
  simp only [h02, h03, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33, hC01,
    P, Matrix.of_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Lemma 58.1b (Quadric-Pairing Cross-Term Elimination)**:
    If `M` is a symmetric `4 × 4` matrix vanishing on `X₀` and non-isotropic on `(a, b)`,
    and `B_{a,b} ∈ Sym^2(span(v_a, v_b))` (`2 ≠ 0`), then `β = 0`, so `w ↦ x({a, b, w})`
    extends to a Veronese-2 linear dependence on `X₀`. -/
lemma parallelS2_quadric_pairing_ver2Dep (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀ : 4 ≤ X₀.card) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    {x : Finset X → F} (hpar : IsParallelS2 X₀ v x)
    {a b : X} (ha : a ∈ X₀) (hb : b ∈ X₀) (hab : a ≠ b)
    (M : Matrix (Fin 4) (Fin 4) F) (hMsym : ∀ i j, M i j = M j i)
    (hMvan : ∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) = 0)
    (hMnoniso : ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j) ≠ 0) :
    ∃ d : X → F,
      (∀ w ∈ (X₀.erase a).erase b, d w = x ({a, b, w} : Finset X)) ∧
      (∀ i j : Fin 4, ∑ w ∈ X₀, d w * (v w i * v w j) = 0) := by
  obtain ⟨α, β, γ, hB⟩ := parallelS2_implies_B_in_sym2_pair hX₀ hv hpar ha hb hab
  -- Pair `M` with `B_{a,b}`: LHS = 0 since `M` vanishes on `X₀`.
  have hLHS : ∑ i : Fin 4, ∑ j : Fin 4, M i j *
      (∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * (v w i * v w j)) = 0 := by
    trans ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) *
      (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j))
    · simp_rw [Finset.mul_sum]
      trans ∑ i : Fin 4, ∑ w ∈ (X₀.erase a).erase b, ∑ j : Fin 4,
          M i j * (x ({a, b, w} : Finset X) * (v w i * v w j))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_eq_zero fun w hw => ?_
      have hwX : w ∈ X₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
      rw [hMvan w hwX, mul_zero]
  have hRHS : ∑ i : Fin 4, ∑ j : Fin 4, M i j *
      (α * (v a i * v a j) + β * (v a i * v b j + v b i * v a j) + γ * (v b i * v b j)) =
      2 * β * (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j)) := by
    have hsym_pair : ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v b i * v a j) =
        ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hMsym j i]; ring
    have hsplit : ∀ i j : Fin 4,
        M i j * (α * (v a i * v a j) + β * (v a i * v b j + v b i * v a j) + γ * (v b i * v b j)) =
          α * (M i j * (v a i * v a j)) + β * (M i j * (v a i * v b j)) +
          β * (M i j * (v b i * v a j)) + γ * (M i j * (v b i * v b j)) := fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hMvan a ha, hMvan b hb, hsym_pair]
    ring
  have hβ_eq : 2 * β * (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j)) = 0 := by
    rw [← hRHS]
    simpa [hB] using hLHS
  have hβ0 : β = 0 := by
    have h2β : 2 * β = 0 := (mul_eq_zero.mp hβ_eq).resolve_right hMnoniso
    exact (mul_eq_zero.mp h2β).resolve_left h2
  -- Construct the Veronese-2 dependence `d` on `X₀`.
  let d : X → F := fun w => if w = a then -α else if w = b then -γ else x ({a, b, w} : Finset X)
  refine ⟨d, ?_, ?_⟩
  · intro w hw
    have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
    have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    simp [d, hwa, hwb]
  · intro i j
    have hb_in : b ∈ X₀.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb_in]
    have hda : d a = -α := by simp [d]
    have hdb : d b = -γ := by simp [d, hab.symm]
    have hrest : ∑ w ∈ (X₀.erase a).erase b, d w * (v w i * v w j) =
        ∑ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) * (v w i * v w j) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwb : w ≠ b := (Finset.mem_erase.mp hw).1
      have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [d, hwa, hwb]
    rw [hda, hdb, hrest, hB i j, hβ0]
    ring

end ParallelS2Bridge

/-! ### Section 2: Theorem 58.1 — Quadric-Pairing Rigidity for `rk = 9` and `rk = 8` (`char ≠ 2`) -/

section Theorem58_1

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Lemma 58.2a (No All-Isotropic Triple on a `9`-Arc)**:
    Over any field with `2 ≠ 0`, a nonzero symmetric `4 × 4` matrix `M` vanishing on a `9`-arc
    `X₀ ⊂ ℙ^3` cannot have all three cross-pairings vanishing on any triple `{a, b, c} ⊆ X₀`. -/
lemma nonzero_quadric_not_all_isotropic_on_triple (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (M : Matrix (Fin 4) (Fin 4) F) (hMsym : ∀ i j, M i j = M j i) (hMne : M ≠ 0)
    (hMvan : ∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) = 0)
    {a b c : X} (ha : a ∈ X₀) (hb : b ∈ X₀) (hc : c ∈ X₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j) ≠ 0) ∨
    (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v c j) ≠ 0) ∨
    (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v b i * v c j) ≠ 0) := by
  classical
  by_contra hall
  push Not at hall
  rcases hall with ⟨hMab, hMac, hMbc⟩
  -- Pick a 4th point `d ∈ X₀ \ {a, b, c}`.
  have hcard_abc : 1 ≤ (((X₀.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((X₀.erase a).erase b).erase c).card)
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
  have hdX : d ∈ X₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  let pts : Fin 4 → X := ![a, b, c, d]
  have hmem : ∀ k, pts k ∈ X₀ := by intro k; fin_cases k <;> assumption
  have hinj : Function.Injective pts :=
    injective_vec4_of_pairwise_ne hab hac hda.symm hbc hdb.symm hdc.symm
  let P : Matrix (Fin 4) (Fin 4) F := Matrix.of fun r j => v (pts r) j
  have hPu : IsUnit P.det := arc_P3_four_pts_matrix_isUnit hv pts hmem hinj
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  -- Transform `M' = P * M * Pᵀ`.
  let M' : Matrix (Fin 4) (Fin 4) F := P * M * Pᵀ
  have hM'entry : ∀ r s : Fin 4, M' r s = ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v (pts r) i * v (pts s) j) := by
    intro r s
    simp only [M', Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hM'sym : ∀ r s : Fin 4, M' r s = M' s r := by
    intro r s
    rw [hM'entry r s, hM'entry s r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hMsym j i]; ring
  have hM'00 : M' 0 0 = 0 := by rw [hM'entry]; exact hMvan a ha
  have hM'11 : M' 1 1 = 0 := by rw [hM'entry]; exact hMvan b hb
  have hM'22 : M' 2 2 = 0 := by rw [hM'entry]; exact hMvan c hc
  have hM'33 : M' 3 3 = 0 := by rw [hM'entry]; exact hMvan d hdX
  have hM'01 : M' 0 1 = 0 := by rw [hM'entry]; exact hMab
  have hM'02 : M' 0 2 = 0 := by rw [hM'entry]; exact hMac
  have hM'12 : M' 1 2 = 0 := by rw [hM'entry]; exact hMbc
  have hM'10 : M' 1 0 = 0 := by rw [hM'sym]; exact hM'01
  have hM'20 : M' 2 0 = 0 := by rw [hM'sym]; exact hM'02
  have hM'21 : M' 2 1 = 0 := by rw [hM'sym]; exact hM'12
  -- Since `M ≠ 0` and `P` is invertible, `M' ≠ 0`, so at least one of `M' 0 3, M' 1 3, M' 2 3` is nonzero.
  have hM'ne : M' ≠ 0 := by
    intro h0
    apply hMne
    have hPinvT : Pᵀ * P⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
    calc M = 1 * M * 1 := by simp
      _ = (P⁻¹ * P) * M * (Pᵀ * P⁻¹ᵀ) := by rw [hPinvP, hPinvT]
      _ = P⁻¹ * M' * P⁻¹ᵀ := by simp [M', Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  have hcoeff_ne : M' 0 3 ≠ 0 ∨ M' 1 3 ≠ 0 ∨ M' 2 3 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h03, h13, h23⟩
    apply hM'ne
    ext r s
    have h30 : M' 3 0 = 0 := by rw [hM'sym]; exact h03
    have h31 : M' 3 1 = 0 := by rw [hM'sym]; exact h13
    have h32 : M' 3 2 = 0 := by rw [hM'sym]; exact h23
    fin_cases r <;> fin_cases s
    · exact hM'00
    · exact hM'01
    · exact hM'02
    · exact h03
    · exact hM'10
    · exact hM'11
    · exact hM'12
    · exact h13
    · exact hM'20
    · exact hM'21
    · exact hM'22
    · exact h23
    · exact h30
    · exact h31
    · exact h32
    · exact hM'33
  -- Define two nonzero linear functionals `L₁(u) = (u * P⁻¹) 3` and `L₂(u) = ∑_{r=0..2} M' r 3 * (u * P⁻¹) r`.
  let coord : Fin 4 → (Fin 4 → F) →ₗ[F] F := fun r =>
    { toFun := fun u => ∑ j : Fin 4, u j * P⁻¹ j r
      map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun k u => by simp [Finset.mul_sum, mul_assoc] }
  let L₁ : (Fin 4 → F) →ₗ[F] F := coord 3
  let L₂ : (Fin 4 → F) →ₗ[F] F :=
    M' 0 3 • coord 0 + M' 1 3 • coord 1 + M' 2 3 • coord 2
  have hcoord_pts : ∀ k r : Fin 4, coord r (v (pts k)) = if k = r then 1 else 0 := by
    intro k r
    have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
    have := congr_fun (congr_fun hPP k) r
    simpa [coord, P, Matrix.mul_apply, Matrix.one_apply] using this
  have hL₁_ne : L₁ ≠ 0 := by
    intro h0
    have := congr_fun (congrArg DFunLike.coe h0) (v (pts 3))
    simp [L₁, hcoord_pts] at this
  have hL₂_ne : L₂ ≠ 0 := by
    intro h0
    rcases hcoeff_ne with h03 | h13 | h23
    · have := congr_fun (congrArg DFunLike.coe h0) (v (pts 0))
      simp [L₂, hcoord_pts] at this; exact h03 this
    · have := congr_fun (congrArg DFunLike.coe h0) (v (pts 1))
      simp [L₂, hcoord_pts] at this; exact h13 this
    · have := congr_fun (congrArg DFunLike.coe h0) (v (pts 2))
      simp [L₂, hcoord_pts] at this; exact h23 this
  -- Every `w ∈ X₀` satisfies `L₁ (v w) = 0 ∨ L₂ (v w) = 0`.
  have hcover : ∀ w ∈ X₀, L₁ (v w) = 0 ∨ L₂ (v w) = 0 := by
    intro w hw
    have hquad : ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) =
        ∑ r : Fin 4, ∑ s : Fin 4, M' r s * (coord r (v w) * coord s (v w)) :=
      quad_eval_conj hPinvP M (v w)
    have h0 : ∑ r : Fin 4, ∑ s : Fin 4, M' r s * (coord r (v w) * coord s (v w)) = 0 := by
      rw [← hquad]; exact hMvan w hw
    have hprod : 2 * L₁ (v w) * L₂ (v w) = 0 := by
      have h30 : M' 3 0 = M' 0 3 := hM'sym 3 0
      have h31 : M' 3 1 = M' 1 3 := hM'sym 3 1
      have h32 : M' 3 2 = M' 2 3 := hM'sym 3 2
      simp only [Fin.sum_univ_four, hM'00, hM'01, hM'02, hM'10, hM'11, hM'12,
        hM'20, hM'21, hM'22, hM'33, h30, h31, h32, zero_mul, add_zero, zero_add] at h0
      simp only [L₁, L₂, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination h0
    have h12 : L₁ (v w) * L₂ (v w) = 0 := by
      have : 2 * (L₁ (v w) * L₂ (v w)) = 0 := by linear_combination hprod
      exact (mul_eq_zero.mp this).resolve_left h2
    exact mul_eq_zero.mp h12
  have hsub : X₀ ⊆ (X₀.filter fun w => L₁ (v w) = 0) ∪ (X₀.filter fun w => L₂ (v w) = 0) := by
    intro w hw
    rcases hcover w hw with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
  have hle1 := arc_P3_hyperplane_card_le_three hv L₁ hL₁_ne
  have hle2 := arc_P3_hyperplane_card_le_three hv L₂ hL₂_ne
  have hcard_le : X₀.card ≤ 6 :=
    calc X₀.card
        ≤ ((X₀.filter fun w => L₁ (v w) = 0) ∪ (X₀.filter fun w => L₂ (v w) = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ (X₀.filter fun w => L₁ (v w) = 0).card + (X₀.filter fun w => L₂ (v w) = 0).card :=
          Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add hle1 hle2
      _ = 6 := rfl
  omega

/-- **Theorem 58.1a (Step 2 Rigidity for `rk(Ver_2) = 9`, `char ≠ 2`)**:
    Over any field `F` with `2 ≠ 0`, on any `9`-arc `X₀ ⊂ ℙ^3` with `finrank F (ver2Span X₀ v) = 9`,
    every `x` satisfying `IsParallelS2 X₀ v x` vanishes identically on all 3-subsets of `X₀`. -/
theorem char_ne_two_9arc_rk9_parallelS2_eq_zero (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (hrk9 : Module.finrank F (ver2Span X₀ v) = 9)
    {x : Finset X → F} (hpar : IsParallelS2 X₀ v x) :
    ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0 := by
  -- Step 1: Produce a nonzero vanishing symmetric matrix `M` on `X₀`.
  have hker_dim : Module.finrank F (LinearMap.ker (quadEvalMap X₀ v)) = 1 := by
    have := finrank_ker_quadEvalMap X₀ v; omega
  have hker_ne : LinearMap.ker (quadEvalMap X₀ v) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_dim; omega
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let M : Matrix (Fin 4) (Fin 4) F := symMat4OfQuad q
  have hMsym : ∀ i j, M i j = M j i := symMat4OfQuad_symm q
  have hMne : M ≠ 0 := fun h => hq_ne ((symMat4OfQuad_eq_zero_iff h2 q).mp h)
  have hMvan : ∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) = 0 := by
    intro w hw
    rw [symMat4OfQuad_eval_eq h2 q (v w)]
    have := congr_fun (LinearMap.mem_ker.mp hq_ker) ⟨w, hw⟩
    simpa [quadEvalMap] using this
  -- Step 2: Because `finrank (ver2Span X₀ v) = 9 = X₀.card`, there is NO nonzero Veronese-2 dep.
  have hno_dep : ¬ HasVer2Dep X₀ v := by
    have hcard_coe : Fintype.card {y // y ∈ X₀} = 9 := by rw [Fintype.card_coe, hX₀card]
    let e : Fin 9 ≃ {y // y ∈ X₀} := (Fintype.equivFinOfCardEq hcard_coe).symm
    rw [hasVer2Dep_iff_veronese2Dep_ne_bot e]
    intro hne
    have hsum := finrank_ver2Span_add_finrank_veronese2Dep e v
    have hdim0 : Module.finrank F (veronese2Dep (fun j => v (e j).1)) = 0 := by omega
    exact hne (Submodule.finrank_eq_zero.mp hdim0)
  -- Step 3: For any triple `C = {a, b, c} ⊆ X₀`, at least one edge is non-isotropic for `M`.
  intro C hCsub hCcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hCcard
  have ha : a ∈ X₀ := hCsub (by simp)
  have hb : b ∈ X₀ := hCsub (by simp)
  have hc : c ∈ X₀ := hCsub (by simp)
  have hkill : ∀ p q r : X, p ∈ X₀ → q ∈ X₀ → r ∈ X₀ → p ≠ q → p ≠ r → q ≠ r →
      (∑ i : Fin 4, ∑ j : Fin 4, M i j * (v p i * v q j) ≠ 0) →
      x ({p, q, r} : Finset X) = 0 := by
    intro p q r hp hq hr hpq hpr hqr hnoniso
    obtain ⟨d, hd_eq, hd_ver2⟩ := parallelS2_quadric_pairing_ver2Dep h2 (by omega) hv hpar hp hq hpq
      M hMsym hMvan hnoniso
    have hr_mem : r ∈ (X₀.erase p).erase q :=
      Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
    by_contra hnz
    apply hno_dep
    refine ⟨d, ⟨r, hr, ?_⟩, hd_ver2⟩
    rw [hd_eq r hr_mem]; exact hnz
  rcases nonzero_quadric_not_all_isotropic_on_triple h2 hX₀card hv M hMsym hMne hMvan
      ha hb hc hab hac hbc with h1 | h2' | h3
  · exact hkill a b c ha hb hc hab hac hbc h1
  · have hset : ({a, b, c} : Finset X) = {a, c, b} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    exact hkill a c b ha hc hb hac hab hbc.symm h2'
  · have hset : ({a, b, c} : Finset X) = {b, c, a} := by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    exact hkill b c a hb hc ha hbc hab.symm hac.symm h3

/-- **Helper 58.1a (Central Projection Preserves `IsArcOn`)**:
    Given a `ℙ^3` arc `X₀` and an invertible basis matrix `P` whose row `0` is `v a`,
    the central projection `w ↦ ((v w) * P⁻¹)_{1..3}` is a `ℙ^2` arc on `X₀.erase a`. -/
private lemma proj_P3_to_P2_isArcOn
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    {a : X} (ha : a ∈ X₀) {P : Matrix (Fin 4) (Fin 4) F}
    (hPinvP : P⁻¹ * P = 1) (hP0 : ∀ i : Fin 4, P 0 i = v a i) :
    IsArcOn (X₀.erase a) (fun w k => ∑ j : Fin 4, v w j * P⁻¹ j k.succ) := by
  let proj : X → (Fin 3 → F) := fun w k => ∑ j : Fin 4, v w j * P⁻¹ j k.succ
  apply linearIndependent_to_isArcOn
  intro S hScard hSsub
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let α0 : F := ∑ s : S, c s * (∑ j : Fin 4, v s.1 j * P⁻¹ j 0)
  have ha_not_S : a ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
  have h4card : (insert a S).card = 4 := by
    rw [Finset.card_insert_of_notMem ha_not_S, hScard]
  have h4sub : insert a S ⊆ X₀ := Finset.insert_subset ha (hSsub.trans (Finset.erase_subset a X₀))
  have hli4 := isArcOn_linearIndependent hv h4card h4sub
  have hvec0 : ∀ i : Fin 4, (∑ s : S, c s * v s.1 i) - α0 * v a i = 0 := by
    intro i
    have hsum_k : ∀ k : Fin 3, ∑ s : S, c s * (∑ j : Fin 4, v s.1 j * P⁻¹ j k.succ) = 0 := by
      intro k
      have := congr_fun hc k
      simpa [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have h0 : ∑ s : S, c s * v s.1 i =
        ∑ r : Fin 4, (∑ s : S, c s * (∑ j : Fin 4, v s.1 j * P⁻¹ j r)) * P r i := by
      trans ∑ s : S, ∑ r : Fin 4, c s * ((∑ j : Fin 4, v s.1 j * P⁻¹ j r) * P r i)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum, ← vec_recon_of_inv_mul hPinvP (v s.1) i]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    rw [h0, Fin.sum_univ_succ]
    have htail : ∑ k : Fin 3, (∑ s : S, c s * (∑ j : Fin 4, v s.1 j * P⁻¹ j k.succ)) * P k.succ i = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hsum_k k, zero_mul]
    rw [htail, add_zero, hP0 i]
    simp only [α0]; ring
  rw [Fintype.linearIndependent_iff] at hli4
  let T4 : Finset X := insert a S
  let g : T4 → F := fun t => if h : t.1 ∈ S then c ⟨t.1, h⟩ else -α0
  have hg0 : ∑ t : T4, g t • v t.1 = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g]
    have hsplit : (∑ t : T4, (if h : t.1 ∈ S then c ⟨t.1, h⟩ else -α0) * v t.1 i) =
        (-α0) * v a i + ∑ s : S, c s * v s.1 i := by
      rw [Finset.sum_coe_sort (insert a S) (fun x => (if h : x ∈ S then c ⟨x, h⟩ else -α0) * v x i),
        Finset.sum_insert ha_not_S]
      simp only [ha_not_S, ↓reduceDIte]
      congr 1
      rw [← Finset.sum_coe_sort S (fun x => (if h : x ∈ S then c ⟨x, h⟩ else -α0) * v x i)]
      refine Finset.sum_congr rfl fun s _ => by simp [s.2]
    rw [hsplit]
    linear_combination hvec0 i
  intro s
  have hts := hli4 g hg0 ⟨s.1, Finset.mem_insert_of_mem s.2⟩
  simpa [g, s.2] using hts

/-- **Helper 58.1b (5 Linearly Independent Vectors in `F^6` Have `≤ 1`-Dim Annihilator)**. -/
private lemma finrank_ker_eval5_le_one {S5 : Finset X} (hS5card : S5.card = 5)
    {w : S5 → (Fin 6 → F)} (hli : LinearIndependent F w) :
    Module.finrank F (LinearMap.ker (LinearMap.mk
      (AddHom.mk (fun (f : Fin 6 → F) (s : S5) => ∑ p : Fin 6, f p * w s p)
        (fun f₁ f₂ => by ext s; simp [add_mul, Finset.sum_add_distrib]))
      (fun c f => by ext s; simp [Finset.mul_sum, mul_assoc]) : (Fin 6 → F) →ₗ[F] (S5 → F))) ≤ 1 := by
  let M5 : Matrix S5 (Fin 6) F := Matrix.of fun s p => w s p
  have hker_eq : LinearMap.ker (LinearMap.mk
      (AddHom.mk (fun (f : Fin 6 → F) (s : S5) => ∑ p : Fin 6, f p * w s p)
        (fun f₁ f₂ => by ext s; simp [add_mul, Finset.sum_add_distrib]))
      (fun c f => by ext s; simp [Finset.mul_sum, mul_assoc]) : (Fin 6 → F) →ₗ[F] (S5 → F)) =
      LinearMap.ker (Matrix.mulVecLin M5) := by
    ext f
    simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M5, Matrix.of_apply, funext_iff,
      Pi.zero_apply]
    refine forall_congr' fun s => ?_; simp [mul_comm]
  have hrk5 : Module.finrank F (LinearMap.range (Matrix.mulVecLin M5ᵀ)) = 5 := by
    have hrange : LinearMap.range (Matrix.mulVecLin M5ᵀ) = Submodule.span F (Set.range w) := by
      apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hs : Matrix.mulVecLin M5ᵀ c = ∑ s : S5, c s • w s := by
          ext p; simp [Matrix.mulVec, dotProduct, M5, mul_comm]
        rw [hs]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨s, rfl⟩
        refine ⟨Pi.single s 1, ?_⟩
        ext p; simp [Matrix.mulVec, dotProduct, M5, Pi.single_apply]
    rw [hrange, finrank_span_eq_card hli, Fintype.card_coe, hS5card]
  have hrk_eq : Module.finrank F (LinearMap.range (Matrix.mulVecLin M5)) = 5 := by
    have hrt : Module.finrank F (LinearMap.range M5.mulVecLin) =
        Module.finrank F (LinearMap.range M5ᵀ.mulVecLin) := by
      simpa [Matrix.rank] using (Matrix.rank_transpose M5).symm
    rw [hrt, hrk5]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M5)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hrk_eq] at hrn
  rw [hker_eq]; omega

/-- **Lemma 58.2b (Every Vertex on a `rk = 8` `9`-Arc Is Non-Singular on Some Quadric in `I_2(X₀)`)**:
    Over any field `F` with `2 ≠ 0`, if `X₀ ⊂ ℙ^3` is a `9`-arc with `finrank F (ver2Span X₀ v) = 8`,
    then for every `a ∈ X₀`, there exists a symmetric `4 × 4` matrix `M` vanishing on `X₀` whose
    polar linear form `u ↦ ∑ i j, M i j * v a i * u j` is nonzero. -/
lemma rk8_exists_nonpolar_quadric_at (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (hrk8 : Module.finrank F (ver2Span X₀ v) = 8) {a : X} (ha : a ∈ X₀) :
    ∃ M : Matrix (Fin 4) (Fin 4) F,
      (∀ i j, M i j = M j i) ∧
      (∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) = 0) ∧
      (∃ j : Fin 4, ∑ i : Fin 4, M i j * v a i ≠ 0) := by
  have hker_dim : Module.finrank F (LinearMap.ker (quadEvalMap X₀ v)) = 2 := by
    have := finrank_ker_quadEvalMap X₀ v; omega
  let K := LinearMap.ker (quadEvalMap X₀ v)
  let bK : Module.Basis (Fin 2) F K := Module.finBasisOfFinrankEq F K hker_dim
  let q₁ : SymPair4 → F := (bK 0).1
  let q₂ : SymPair4 → F := (bK 1).1
  have hq_li : LinearIndependent F ![q₁, q₂] := by
    have hli : LinearIndependent F (fun i : Fin 2 => (bK i).1) :=
      ((Submodule.subtype K).linearIndependent_iff (Submodule.ker_subtype K)).mpr bK.linearIndependent
    convert hli using 1
    ext i; fin_cases i <;> rfl
  let M₁ := symMat4OfQuad q₁
  let M₂ := symMat4OfQuad q₂
  have hM₁_van : ∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M₁ i j * (v w i * v w j) = 0 := by
    intro w hw; rw [symMat4OfQuad_eval_eq h2 q₁ (v w)]
    have := congr_fun (LinearMap.mem_ker.mp (bK 0).2) ⟨w, hw⟩; simpa [quadEvalMap] using this
  have hM₂_van : ∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M₂ i j * (v w i * v w j) = 0 := by
    intro w hw; rw [symMat4OfQuad_eval_eq h2 q₂ (v w)]
    have := congr_fun (LinearMap.mem_ker.mp (bK 1).2) ⟨w, hw⟩; simpa [quadEvalMap] using this
  by_contra hnone
  push Not at hnone
  have h1 : ∀ j : Fin 4, ∑ i : Fin 4, M₁ i j * v a i = 0 := hnone M₁ (symMat4OfQuad_symm q₁) hM₁_van
  have h2_sing : ∀ j : Fin 4, ∑ i : Fin 4, M₂ i j * v a i = 0 := hnone M₂ (symMat4OfQuad_symm q₂) hM₂_van
  have hcard_a : 3 ≤ (X₀.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hcard_a
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hT3card
  have hb_er : b ∈ X₀.erase a := hT3sub (by simp)
  have hc_er : c ∈ X₀.erase a := hT3sub (by simp)
  have hd_er : d ∈ X₀.erase a := hT3sub (by simp)
  have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
  have hca : c ≠ a := (Finset.mem_erase.mp hc_er).1
  have hda : d ≠ a := (Finset.mem_erase.mp hd_er).1
  let pts : Fin 4 → X := ![a, b, c, d]
  have hmem : ∀ k, pts k ∈ X₀ := by
    intro k; fin_cases k
    · exact ha
    · exact (Finset.mem_erase.mp hb_er).2
    · exact (Finset.mem_erase.mp hc_er).2
    · exact (Finset.mem_erase.mp hd_er).2
  have hinj : Function.Injective pts :=
    injective_vec4_of_pairwise_ne hba.symm hca.symm hda.symm hbc hbd hcd
  let P : Matrix (Fin 4) (Fin 4) F := Matrix.of fun r j => v (pts r) j
  have hPu : IsUnit P.det := arc_P3_four_pts_matrix_isUnit hv pts hmem hinj
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  have hPinvT : Pᵀ * P⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hPinvP, Matrix.transpose_one]
  let proj : X → (Fin 3 → F) := fun w k => ∑ j : Fin 4, v w j * P⁻¹ j k.succ
  have hproj_arc : IsArcOn (X₀.erase a) proj :=
    proj_P3_to_P2_isArcOn hv ha hPinvP (fun _ => rfl)
  have hcard_a5 : 5 ≤ (X₀.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨S5, hS5sub, hS5card⟩ := Finset.exists_subset_card_eq hcard_a5
  have hS5arc : IsArcOn S5 proj := fun T hTc hTs => hproj_arc T hTc (hTs.trans hS5sub)
  have h5li : LinearIndependent F (fun s : S5 => ver2VecP2 (proj s.1)) :=
    ver2P2_five_arc_linearIndependent hS5card hS5arc
  let Nmat : Matrix (Fin 4) (Fin 4) F → Matrix (Fin 4) (Fin 4) F := fun M => P * M * Pᵀ
  have hN_row0 : ∀ M : Matrix (Fin 4) (Fin 4) F, (∀ j, ∑ i, M i j * v a i = 0) →
      ∀ s : Fin 4, Nmat M 0 s = 0 := by
    intro M hsing s
    simp only [Nmat, Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, pts,
      Matrix.cons_val_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ∑ i : Fin 4, v a i * M i j = 0 := by simpa [mul_comm] using hsing j
    rw [hj, zero_mul]
  have hN_col0 : ∀ M : Matrix (Fin 4) (Fin 4) F, (∀ i j, M i j = M j i) →
      (∀ j, ∑ i, M i j * v a i = 0) → ∀ r : Fin 4, Nmat M r 0 = 0 := by
    intro M hsym hsing r
    change (P * M * Pᵀ) r 0 = 0
    rw [conj_symm P M hsym r 0]; exact hN_row0 M hsing r
  let toP2 : Matrix (Fin 4) (Fin 4) F → (Fin 6 → F) := fun M p =>
    match p with
    | 0 => Nmat M 1 1
    | 1 => Nmat M 2 2
    | 2 => Nmat M 3 3
    | 3 => 2 * Nmat M 1 2
    | 4 => 2 * Nmat M 1 3
    | 5 => 2 * Nmat M 2 3
  have htoP2_eval : ∀ M : Matrix (Fin 4) (Fin 4) F, (∀ i j, M i j = M j i) →
      (∀ j, ∑ i, M i j * v a i = 0) →
      ∀ w ∈ X₀, ∑ p : Fin 6, toP2 M p * ver2VecP2 (proj w) p =
        ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) := by
    intro M hsym hsing w _hw
    let y : Fin 4 → F := fun r => ∑ j : Fin 4, v w j * P⁻¹ j r
    rw [quad_eval_conj hPinvP M (v w)]
    have hr0 := hN_row0 M hsing
    have hc0 := hN_col0 M hsym hsing
    have h21 := conj_symm P M hsym 2 1
    have h31 := conj_symm P M hsym 3 1
    have h32 := conj_symm P M hsym 3 2
    have h21' : Nmat M 2 1 = Nmat M 1 2 := h21
    have h31' : Nmat M 3 1 = Nmat M 1 3 := h31
    have h32' : Nmat M 3 2 = Nmat M 2 3 := h32
    have hproj_y : ∀ k : Fin 3, proj w k = y k.succ := fun _ => rfl
    change ∑ p : Fin 6, toP2 M p * ver2VecP2 (proj w) p =
      ∑ r : Fin 4, ∑ s : Fin 4, Nmat M r s * (y r * y s)
    rw [Fin.sum_univ_six, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hr0, hc0, zero_mul, zero_add]
    change Nmat M 1 1 * (proj w 0 * proj w 0) + Nmat M 2 2 * (proj w 1 * proj w 1) +
        Nmat M 3 3 * (proj w 2 * proj w 2) + (2 * Nmat M 1 2) * (proj w 0 * proj w 1) +
        (2 * Nmat M 1 3) * (proj w 0 * proj w 2) + (2 * Nmat M 2 3) * (proj w 1 * proj w 2) = _
    simp only [hproj_y, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have hsucc2 : (2 : Fin 3).succ = 3 := rfl
    rw [hsucc2, h21', h31', h32']
    ring
  let ev5 : (Fin 6 → F) →ₗ[F] (S5 → F) :=
    { toFun := fun f s => ∑ p : Fin 6, f p * ver2VecP2 (proj s.1) p
      map_add' := fun f₁ f₂ => by ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by ext s; simp [Finset.mul_sum, mul_assoc] }
  have hker5_dim : Module.finrank F (LinearMap.ker ev5) ≤ 1 :=
    finrank_ker_eval5_le_one hS5card h5li
  have hmem1 : toP2 M₁ ∈ LinearMap.ker ev5 := by
    rw [LinearMap.mem_ker]; ext s
    have hsX : s.1 ∈ X₀ := (Finset.mem_erase.mp (hS5sub s.2)).2
    simp only [ev5, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [htoP2_eval M₁ (symMat4OfQuad_symm q₁) h1 s.1 hsX, hM₁_van s.1 hsX]
  have hmem2 : toP2 M₂ ∈ LinearMap.ker ev5 := by
    rw [LinearMap.mem_ker]; ext s
    have hsX : s.1 ∈ X₀ := (Finset.mem_erase.mp (hS5sub s.2)).2
    simp only [ev5, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    rw [htoP2_eval M₂ (symMat4OfQuad_symm q₂) h2_sing s.1 hsX, hM₂_van s.1 hsX]
  have hdep : ¬ LinearIndependent F ![toP2 M₁, toP2 M₂] := by
    intro hli
    have hle : 2 ≤ Module.finrank F (LinearMap.ker ev5) := by
      have hliK : LinearIndependent F (fun i : Fin 2 =>
          (⟨![toP2 M₁, toP2 M₂] i, by fin_cases i <;> assumption⟩ : LinearMap.ker ev5)) :=
        ((Submodule.subtype (LinearMap.ker ev5)).linearIndependent_iff
          (Submodule.ker_subtype (LinearMap.ker ev5))).mp hli
      have := hliK.fintype_card_le_finrank
      simpa using this
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc_sum, idx, hc_nz⟩ := hdep
  let q : SymPair4 → F := c 0 • q₁ + c 1 • q₂
  have hq_nz : q ≠ 0 := by
    intro hq0
    rw [Fintype.linearIndependent_iff] at hq_li
    exact hc_nz (hq_li c (by simpa [Fin.sum_univ_two, q] using hq0) idx)
  let M : Matrix (Fin 4) (Fin 4) F := symMat4OfQuad q
  have hM_eq : M = c 0 • M₁ + c 1 • M₂ := by
    simp only [M, M₁, M₂, q, symMat4OfQuad_add, symMat4OfQuad_smul]
  have hM_sing : ∀ j : Fin 4, ∑ i : Fin 4, M i j * v a i = 0 := by
    intro j
    simp only [hM_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h1 j, h2_sing j]; ring
  have hN_zero : Nmat M = 0 := by
    have hN_lin : Nmat M = c 0 • Nmat M₁ + c 1 • Nmat M₂ := by
      simp only [Nmat, hM_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have htoP2_zero : toP2 M = 0 := by
      have hlin : toP2 M = c 0 • toP2 M₁ + c 1 • toP2 M₂ := by
        ext p
        match p with
        | 0 | 1 | 2 => simp [toP2, hN_lin]
        | 3 | 4 | 5 => simp [toP2, hN_lin]; ring
      rw [hlin]
      simpa [Fin.sum_univ_two] using hc_sum
    have h11 : Nmat M 1 1 = 0 := by simpa [toP2] using congr_fun htoP2_zero 0
    have h22 : Nmat M 2 2 = 0 := by simpa [toP2] using congr_fun htoP2_zero 1
    have h33 : Nmat M 3 3 = 0 := by simpa [toP2] using congr_fun htoP2_zero 2
    have h12 : Nmat M 1 2 = 0 := (mul_eq_zero.mp (by simpa [toP2] using congr_fun htoP2_zero 3)).resolve_left h2
    have h13 : Nmat M 1 3 = 0 := (mul_eq_zero.mp (by simpa [toP2] using congr_fun htoP2_zero 4)).resolve_left h2
    have h23 : Nmat M 2 3 = 0 := (mul_eq_zero.mp (by simpa [toP2] using congr_fun htoP2_zero 5)).resolve_left h2
    have h21 : Nmat M 2 1 = 0 := by change (P * M * Pᵀ) 2 1 = 0; rw [conj_symm P M (symMat4OfQuad_symm q)]; exact h12
    have h31 : Nmat M 3 1 = 0 := by change (P * M * Pᵀ) 3 1 = 0; rw [conj_symm P M (symMat4OfQuad_symm q)]; exact h13
    have h32 : Nmat M 3 2 = 0 := by change (P * M * Pᵀ) 3 2 = 0; rw [conj_symm P M (symMat4OfQuad_symm q)]; exact h23
    have hr0 := hN_row0 M hM_sing
    have hc0 := hN_col0 M (symMat4OfQuad_symm q) hM_sing
    ext r s
    simp only [Matrix.zero_apply]
    fin_cases r <;> fin_cases s
    · exact hr0 0
    · exact hr0 1
    · exact hr0 2
    · exact hr0 3
    · exact hc0 1
    · exact h11
    · exact h12
    · exact h13
    · exact hc0 2
    · exact h21
    · exact h22
    · exact h23
    · exact hc0 3
    · exact h31
    · exact h32
    · exact h33
  have hM0 : M = 0 := by
    calc M = 1 * M * 1 := by simp
      _ = (P⁻¹ * P) * M * (Pᵀ * P⁻¹ᵀ) := by rw [hPinvP, hPinvT]
      _ = P⁻¹ * Nmat M * P⁻¹ᵀ := by simp [Nmat, Matrix.mul_assoc]
      _ = 0 := by rw [hN_zero]; simp
  exact hq_nz ((symMat4OfQuad_eq_zero_iff h2 q).mp hM0)

open Classical in
/-- **Helper 58.1c (Pure Combinatorial Graph-to-Triple Product Rigidity on a 9-Set)**:
    Decoupled from matrices/arcs for fast elaboration: if `|X₀| = 9`, `c : X → F` has support
    `S = {y ∈ X₀ | c y ≠ 0}` of size `≥ 8`, `NonIso` is a symmetric relation with minimum degree
    `≥ 6` on `X₀` such that every 3-subset of `X₀` contains at least one `NonIso` edge, and on
    every `NonIso` edge `(a, b)` we have `x({a, b, w}) = μ_{a,b} * c w`, then there exists a
    global scalar `s : F` with `x C = s * ∏ y ∈ C, c y` for all 3-subsets `C ⊆ X₀`. -/
private lemma graph_edge_factorization_to_triple_product
    {X₀ : Finset X} (hX₀card : X₀.card = 9)
    {c : X → F} {NonIso : X → X → Prop} {x : Finset X → F}
    (hScard : 8 ≤ (X₀.filter fun y => c y ≠ 0).card)
    (hNonIso_symm : ∀ a b, NonIso a b → NonIso b a)
    (hNonIso_deg : ∀ a ∈ X₀, 6 ≤ ((X₀.erase a).filter fun b => NonIso a b).card)
    (htriple_edge : ∀ a b w : X, a ∈ X₀ → b ∈ X₀ → w ∈ X₀ → a ≠ b → a ≠ w → b ≠ w →
      NonIso a b ∨ NonIso a w ∨ NonIso b w)
    (hedge_prop : ∀ a ∈ X₀, ∀ b ∈ X₀, a ≠ b → NonIso a b →
      ∃ μ : F, ∀ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) = μ * c w) :
    ∃ s : F, ∀ C, C ⊆ X₀ → C.card = 3 → x C = s * ∏ y ∈ C, c y := by
  classical
  let S : Finset X := X₀.filter fun y => c y ≠ 0
  have hScard' : 8 ≤ S.card := hScard
  have hS_deg : ∀ a ∈ S, 5 ≤ ((S.erase a).filter fun b => NonIso a b).card := by
    intro a haS
    have haX : a ∈ X₀ := (Finset.mem_filter.mp haS).1
    have h6 := hNonIso_deg a haX
    have hdiff : ((X₀.erase a).filter (fun b => NonIso a b)) \ ((S.erase a).filter (fun b => NonIso a b)) ⊆ X₀ \ S := by
      intro b hb
      rcases Finset.mem_sdiff.mp hb with ⟨hb1, hb2⟩
      rcases Finset.mem_filter.mp hb1 with ⟨hb_er, hni⟩
      rcases Finset.mem_erase.mp hb_er with ⟨hba, hbX⟩
      refine Finset.mem_sdiff.mpr ⟨hbX, fun hbS => hb2 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hba, hbS⟩, hni⟩
    have hXdiffS : (X₀ \ S).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hX₀card]; omega
    have hle := Finset.card_le_card hdiff
    have hsub : (S.erase a).filter (fun b => NonIso a b) ⊆
        (X₀.erase a).filter (fun b => NonIso a b) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hb1, hni⟩
      rcases Finset.mem_erase.mp hb1 with ⟨hba, hbS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hba, (Finset.mem_filter.mp hbS).1⟩, hni⟩
    rw [Finset.card_sdiff_of_subset hsub] at hle
    omega
  have hcommon_S : ∀ a ∈ S, ∀ b ∈ S,
      ∃ u ∈ S, u ≠ a ∧ u ≠ b ∧ NonIso a u ∧ NonIso b u := by
    intro a haS b hbS
    let Na := (S.erase a).filter fun u => NonIso a u
    let Nb := (S.erase b).filter fun u => NonIso b u
    have hNa : 5 ≤ Na.card := hS_deg a haS
    have hNb : 5 ≤ Nb.card := hS_deg b hbS
    have hun : (Na ∪ Nb).card ≤ 9 := by
      have hsub : Na ∪ Nb ⊆ X₀ := by
        intro u hu
        rcases Finset.mem_union.mp hu with h | h
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).1
        · exact (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2).1
      exact (Finset.card_le_card hsub).trans (by omega)
    have hinter : 1 ≤ (Na ∩ Nb).card := by
      have := Finset.card_union_add_card_inter Na Nb; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Na ∩ Nb).card)
    rcases Finset.mem_inter.mp hu with ⟨huA, huB⟩
    rcases Finset.mem_filter.mp huA with ⟨huA1, hniA⟩
    rcases Finset.mem_filter.mp huB with ⟨huB1, hniB⟩
    exact ⟨u, (Finset.mem_erase.mp huA1).2, (Finset.mem_erase.mp huA1).1,
      (Finset.mem_erase.mp huB1).1, hniA, hniB⟩
  have hμ_unique_S : ∀ a b : X, a ∈ S → b ∈ S → a ≠ b → ∀ μ₁ μ₂ : F,
      (∀ z ∈ (X₀.erase a).erase b, x ({a, b, z} : Finset X) = μ₁ * c z) →
      (∀ z ∈ (X₀.erase a).erase b, x ({a, b, z} : Finset X) = μ₂ * c z) → μ₁ = μ₂ := by
    intro a b haS hbS hab μ₁ μ₂ h1 h2'
    have hcard : 6 ≤ ((S.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩),
        Finset.card_erase_of_mem haS]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
    rcases Finset.mem_erase.mp hz with ⟨hzb, hz1⟩
    rcases Finset.mem_erase.mp hz1 with ⟨hza, hzS⟩
    have hz_er : z ∈ (X₀.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, (Finset.mem_filter.mp hzS).1⟩⟩
    exact mul_right_cancel₀ (Finset.mem_filter.mp hzS).2 ((h1 z hz_er).symm.trans (h2' z hz_er))
  obtain ⟨a₀, ha₀S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by have := hS_deg a₀ ha₀S; omega : 0 < ((S.erase a₀).filter fun b => NonIso a₀ b).card)
  rcases Finset.mem_filter.mp hb₀ with ⟨hb₀_er, hni₀⟩
  rcases Finset.mem_erase.mp hb₀_er with ⟨hb₀a₀, hb₀S⟩
  have ha₀X : a₀ ∈ X₀ := (Finset.mem_filter.mp ha₀S).1
  have hb₀X : b₀ ∈ X₀ := (Finset.mem_filter.mp hb₀S).1
  have hca₀ : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀S).2
  have hcb₀ : c b₀ ≠ 0 := (Finset.mem_filter.mp hb₀S).2
  obtain ⟨μ₀, hμ₀⟩ := hedge_prop a₀ ha₀X b₀ hb₀X hb₀a₀.symm hni₀
  let s : F := μ₀ / (c a₀ * c b₀)
  have hratio_adj : ∀ a b w : X, a ∈ S → b ∈ S → w ∈ S →
      a ≠ b → a ≠ w → b ≠ w → NonIso a b → NonIso a w →
      ∀ μ₁ μ₂ : F,
        (∀ z ∈ (X₀.erase a).erase b, x ({a, b, z} : Finset X) = μ₁ * c z) →
        (∀ z ∈ (X₀.erase a).erase w, x ({a, w, z} : Finset X) = μ₂ * c z) →
        μ₁ / (c a * c b) = μ₂ / (c a * c w) := by
    intro a b w haS hbS hwS hab haw hbw _ _ μ₁ μ₂ h1 h2'
    have hca : c a ≠ 0 := (Finset.mem_filter.mp haS).2
    have hcb : c b ≠ 0 := (Finset.mem_filter.mp hbS).2
    have hcw : c w ≠ 0 := (Finset.mem_filter.mp hwS).2
    have hw_mem : w ∈ (X₀.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbw.symm, Finset.mem_erase.mpr ⟨haw.symm, (Finset.mem_filter.mp hwS).1⟩⟩
    have hb_mem : b ∈ (X₀.erase a).erase w :=
      Finset.mem_erase.mpr ⟨hbw, Finset.mem_erase.mpr ⟨hab.symm, (Finset.mem_filter.mp hbS).1⟩⟩
    have heq1 := h1 w hw_mem
    have heq2 := h2' b hb_mem
    rw [finset_triple_comm_23 a b w] at heq1
    have hmul : μ₁ * c w = μ₂ * c b := heq1.symm.trans heq2
    field_simp [hca, hcb, hcw]
    linear_combination hmul
  have hS_edge : ∀ a b : X, a ∈ S → b ∈ S → a ≠ b → NonIso a b →
      ∀ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) = s * c a * c b * c w := by
    intro a b haS hbS hab hniab
    have haX : a ∈ X₀ := (Finset.mem_filter.mp haS).1
    have hbX : b ∈ X₀ := (Finset.mem_filter.mp hbS).1
    have hca : c a ≠ 0 := (Finset.mem_filter.mp haS).2
    have hcb : c b ≠ 0 := (Finset.mem_filter.mp hbS).2
    obtain ⟨μ, hμ⟩ := hedge_prop a haX b hbX hab hniab
    obtain ⟨u, huS, hua, hua₀, hniau, hnia₀u⟩ := hcommon_S a haS a₀ ha₀S
    have huX : u ∈ X₀ := (Finset.mem_filter.mp huS).1
    obtain ⟨μ_au, hμ_au⟩ := hedge_prop a haX u huX hua.symm hniau
    obtain ⟨μ_a₀u, hμ_a₀u⟩ := hedge_prop a₀ ha₀X u huX hua₀.symm hnia₀u
    have hA : μ / (c a * c b) = μ_au / (c a * c u) := by
      by_cases hbu : b = u
      · subst hbu; rw [hμ_unique_S a b haS hbS hab μ μ_au hμ hμ_au]
      · exact hratio_adj a b u haS hbS huS hab hua.symm hbu hniab hniau μ μ_au hμ hμ_au
    have hB : μ_au / (c a * c u) = μ_a₀u / (c a₀ * c u) := by
      have hμ_ua : ∀ z ∈ (X₀.erase u).erase a, x ({u, a, z} : Finset X) = μ_au * c z := by
        intro z hz
        rw [finset_triple_comm_12 u a z]
        rcases Finset.mem_erase.mp hz with ⟨hza, hz1⟩
        rcases Finset.mem_erase.mp hz1 with ⟨hzu, hzX⟩
        exact hμ_au z (Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hza, hzX⟩⟩)
      have hμ_ua₀ : ∀ z ∈ (X₀.erase u).erase a₀, x ({u, a₀, z} : Finset X) = μ_a₀u * c z := by
        intro z hz
        rw [finset_triple_comm_12 u a₀ z]
        rcases Finset.mem_erase.mp hz with ⟨hza, hz1⟩
        rcases Finset.mem_erase.mp hz1 with ⟨hzu, hzX⟩
        exact hμ_a₀u z (Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hza, hzX⟩⟩)
      by_cases haa₀ : a = a₀
      · subst haa₀; rw [hμ_unique_S a u haS huS hua.symm μ_au μ_a₀u hμ_au hμ_a₀u]
      · have h := hratio_adj u a a₀ huS haS ha₀S hua hua₀ haa₀
          (hNonIso_symm a u hniau) (hNonIso_symm a₀ u hnia₀u) μ_au μ_a₀u hμ_ua hμ_ua₀
        simpa [mul_comm] using h
    have hC : μ_a₀u / (c a₀ * c u) = s := by
      by_cases hub₀ : u = b₀
      · subst hub₀; simp [s, hμ_unique_S a₀ u ha₀S hb₀S hb₀a₀.symm μ_a₀u μ₀ hμ_a₀u hμ₀]
      · exact hratio_adj a₀ u b₀ ha₀S huS hb₀S hua₀.symm hb₀a₀.symm hub₀ hnia₀u hni₀ μ_a₀u μ₀ hμ_a₀u hμ₀
    have hμ_eq : μ = s * (c a * c b) := by
      have hs_eq : μ / (c a * c b) = s := hA.trans (hB.trans hC)
      rw [← hs_eq, div_mul_cancel₀ _ (mul_ne_zero hca hcb)]
    intro w hw
    rw [hμ w hw, hμ_eq]; ring
  have hzero_edge : ∀ a b : X, a ∈ X₀ → b ∈ S → a ≠ b → c a = 0 → NonIso a b →
      ∀ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) = 0 := by
    intro a b haX hbS hab hca0 hniab
    have hbX : b ∈ X₀ := (Finset.mem_filter.mp hbS).1
    obtain ⟨μ, hμ⟩ := hedge_prop a haX b hbX hab hniab
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := hS_deg b hbS; omega : 0 < ((S.erase b).filter fun u => NonIso b u).card)
    rcases Finset.mem_filter.mp hu with ⟨hu_er, hnibu⟩
    rcases Finset.mem_erase.mp hu_er with ⟨hub, huS⟩
    have hcu : c u ≠ 0 := (Finset.mem_filter.mp huS).2
    have hua : u ≠ a := fun h => hcu (by rw [h, hca0])
    have hu_mem : u ∈ (X₀.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, (Finset.mem_filter.mp huS).1⟩⟩
    have ha_mem : a ∈ (X₀.erase b).erase u :=
      Finset.mem_erase.mpr ⟨hua.symm, Finset.mem_erase.mpr ⟨hab, haX⟩⟩
    have h1 := hμ u hu_mem
    have h2' := hS_edge b u hbS huS hub.symm hnibu a ha_mem
    rw [finset_triple_cycle a b u] at h1
    have hμ0 : μ = 0 := by
      have : μ * c u = 0 := by rw [← h1, h2', hca0, mul_zero]
      exact (mul_eq_zero.mp this).resolve_right hcu
    intro w hw
    rw [hμ w hw, hμ0, zero_mul]
  refine ⟨s, fun C hCsub hCcard => ?_⟩
  obtain ⟨a, b, w, hab, haw, hbw, rfl⟩ := Finset.card_eq_three.mp hCcard
  have ha : a ∈ X₀ := hCsub (by simp)
  have hb : b ∈ X₀ := hCsub (by simp)
  have hw : w ∈ X₀ := hCsub (by simp)
  have hprod : ∏ y ∈ ({a, b, w} : Finset X), c y = c a * c b * c w := by
    rw [Finset.prod_insert (by simp [hab, haw]), Finset.prod_insert (by simp [hbw]),
      Finset.prod_singleton]; ring
  rw [hprod]
  have hhandle : ∀ p q r : X, p ∈ X₀ → q ∈ X₀ → r ∈ X₀ → p ≠ q → p ≠ r → q ≠ r →
      NonIso p q → x ({p, q, r} : Finset X) = s * (c p * c q * c r) := by
    intro p q r hp hq hr hpq hpr hqr hnipq
    have hr_mem : r ∈ (X₀.erase p).erase q :=
      Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr⟩⟩
    by_cases hcp : c p = 0
    · have hcq : c q ≠ 0 := by
        by_contra hcq0
        have hsub : S ⊆ (X₀.erase p).erase q := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzX, hcz⟩
          exact Finset.mem_erase.mpr ⟨fun h => hcz (by rw [h, hcq0]),
            Finset.mem_erase.mpr ⟨fun h => hcz (by rw [h, hcp]), hzX⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
          Finset.card_erase_of_mem hp, hX₀card] at hle
        omega
      rw [hzero_edge p q hp (Finset.mem_filter.mpr ⟨hq, hcq⟩) hpq hcp hnipq r hr_mem, hcp]; ring
    · by_cases hcq : c q = 0
      · rw [finset_triple_comm_12 p q r]
        have hr_mem' : r ∈ (X₀.erase q).erase p :=
          Finset.mem_erase.mpr ⟨hpr.symm, Finset.mem_erase.mpr ⟨hqr.symm, hr⟩⟩
        rw [hzero_edge q p hq (Finset.mem_filter.mpr ⟨hp, hcp⟩) hpq.symm hcq
          (hNonIso_symm p q hnipq) r hr_mem', hcq]; ring
      · rw [hS_edge p q (Finset.mem_filter.mpr ⟨hp, hcp⟩) (Finset.mem_filter.mpr ⟨hq, hcq⟩)
          hpq hnipq r hr_mem]; ring
  rcases htriple_edge a b w ha hb hw hab haw hbw with h1 | h2' | h3
  · exact hhandle a b w ha hb hw hab haw hbw h1
  · rw [finset_triple_comm_23 a b w, hhandle a w b ha hw hb haw hab hbw.symm h2']; ring
  · rw [finset_triple_cycle a b w, hhandle b w a hb hw ha hbw hab.symm haw.symm h3]; ring

/-- **Theorem 58.1b (Step 2 Rigidity for `rk(Ver_2) = 8`, `char ≠ 2`)**:
    Over any field `F` with `2 ≠ 0`, on any `9`-arc `X₀ ⊂ ℙ^3` with `finrank F (ver2Span X₀ v) = 8`,
    every `x` satisfying `IsParallelS2 X₀ v x` has the exact product form
    `x(C) = s * ∏_{y ∈ C} c(y)` for a nonzero Veronese-2 dependence `c` on `X₀`. -/
theorem char_ne_two_9arc_rk8_parallelS2_eq_span_ver2 (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (hrk8 : Module.finrank F (ver2Span X₀ v) = 8)
    {x : Finset X → F} (hpar : IsParallelS2 X₀ v x) :
    ∃ (c : X → F) (s : F),
      (∃ y ∈ X₀, c y ≠ 0) ∧
      (∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0) ∧
      (∀ C, C ⊆ X₀ → C.card = 3 → x C = s * ∏ y ∈ C, c y) := by
  classical
  have hcard_coe : Fintype.card {y // y ∈ X₀} = 9 := by rw [Fintype.card_coe, hX₀card]
  let e : Fin 9 ≃ {y // y ∈ X₀} := (Fintype.equivFinOfCardEq hcard_coe).symm
  let p : Fin 9 → Fin 4 → F := fun j => v (e j).1
  have hdep_dim : Module.finrank F (veronese2Dep p) = 1 := by
    have := finrank_ver2Span_add_finrank_veronese2Dep e v; dsimp only [p]; omega
  have hdep_ne : veronese2Dep p ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdep_dim; omega
  obtain ⟨lam, hlam_mem, hlam_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdep_ne
  let c : X → F := fun y => if hy : y ∈ X₀ then lam (e.symm ⟨y, hy⟩) else 0
  have hc_ver2 : ∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0 := by
    intro i j
    have hlam_eq : ∀ a b : Fin 4, ∑ k : Fin 9, lam k * (p k a * p k b) = 0 := by
      have hmem' : lam ∈ twistedVeroneseDep (RingEquiv.refl F) p := by
        rwa [twistedVeroneseDep_refl_eq_veronese2Dep]
      exact (mem_twistedVeroneseDep_iff _).mp hmem'
    rw [← Finset.sum_coe_sort X₀, ← Equiv.sum_comp e]
    refine Eq.trans ?_ (hlam_eq i j)
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [c, p, (e k).2]
  have hc_nz : ∃ y ∈ X₀, c y ≠ 0 := by
    have : ∃ k : Fin 9, lam k ≠ 0 := by
      by_contra hall; push Not at hall; exact hlam_nz (funext hall)
    rcases this with ⟨k, hk⟩
    exact ⟨(e k).1, (e k).2, by simpa [c, (e k).2] using hk⟩
  have hc_unique : ∀ d : X → F, (∀ i j : Fin 4, ∑ y ∈ X₀, d y * (v y i * v y j) = 0) →
      ∃ μ : F, ∀ y ∈ X₀, d y = μ * c y := by
    intro d hd
    let d' : Fin 9 → F := fun k => d (e k).1
    have hd'_mem : d' ∈ veronese2Dep p := by
      rw [← twistedVeroneseDep_refl_eq_veronese2Dep, mem_twistedVeroneseDep_iff]
      intro a b
      have := hd a b
      rw [← Finset.sum_coe_sort X₀, ← Equiv.sum_comp e] at this
      exact this
    have hspan : Submodule.span F ({lam} : Set (Fin 9 → F)) = veronese2Dep p := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hlam_mem
      · rw [finrank_span_singleton hlam_nz, hdep_dim]
    have hd'_span : d' ∈ Submodule.span F ({lam} : Set (Fin 9 → F)) := by rw [hspan]; exact hd'_mem
    rcases Submodule.mem_span_singleton.mp hd'_span with ⟨μ, hμ⟩
    refine ⟨μ, fun y hy => ?_⟩
    have := congr_fun hμ (e.symm ⟨y, hy⟩)
    simpa [d', c, hy] using this.symm
  have hScard : 8 ≤ (X₀.filter fun y => c y ≠ 0).card := by
    have hfin_arc := isArcOn_to_fin_arc e hv (by omega)
    have hsupp := veronese2Dep_support_card_ge_two_mul_add_two (r := 3) hfin_arc hlam_mem hlam_nz
    have hbij : (Finset.univ.filter fun k : Fin 9 => lam k ≠ 0).card =
        (X₀.filter fun y => c y ≠ 0).card := by
      refine Finset.card_bij (fun k _ => (e k).1) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(e k).2, by simpa [c, (e k).2] using (Finset.mem_filter.mp hk).2⟩
      · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyX, hcy⟩
        refine ⟨e.symm ⟨y, hyX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c, hyX] using hcy⟩, by simp⟩
    omega
  let NonIso : X → X → Prop := fun a b =>
    ∃ M : Matrix (Fin 4) (Fin 4) F,
      (∀ i j, M i j = M j i) ∧
      (∀ w ∈ X₀, ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v w i * v w j) = 0) ∧
      ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j) ≠ 0
  have hNonIso_symm : ∀ a b, NonIso a b → NonIso b a := by
    rintro a b ⟨M, hMsym, hMvan, hne⟩
    refine ⟨M, hMsym, hMvan, ?_⟩
    have hswap : ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v b i * v a j) =
        ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * v b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hMsym j i]; ring
    rw [hswap]; exact hne
  have hNonIso_deg : ∀ a ∈ X₀, 6 ≤ ((X₀.erase a).filter fun b => NonIso a b).card := by
    intro a ha
    obtain ⟨M, hMsym, hMvan, j₀, hj₀⟩ := rk8_exists_nonpolar_quadric_at h2 hX₀card hv hrk8 ha
    let La : (Fin 4 → F) →ₗ[F] F :=
      { toFun := fun u => ∑ i : Fin 4, ∑ j : Fin 4, M i j * (v a i * u j)
        map_add' := fun u₁ u₂ => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by simp [Finset.mul_sum, mul_left_comm] }
    have hLa_ne : La ≠ 0 := by
      intro h0
      apply hj₀
      have := congrArg (fun f => f (Pi.single j₀ 1)) h0
      simp only [La, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      exact this
    have hcap := arc_P3_hyperplane_card_le_three hv La hLa_ne
    have hbad_le : ((X₀.erase a).filter fun b => ¬ NonIso a b).card ≤ 2 := by
      have hsub : insert a ((X₀.erase a).filter fun b => ¬ NonIso a b) ⊆
          X₀.filter fun w => La (v w) = 0 := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwa | hw'
        · rw [hwa]; exact Finset.mem_filter.mpr ⟨ha, hMvan a ha⟩
        · rcases Finset.mem_filter.mp hw' with ⟨hw_er, hnot⟩
          refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hw_er).2, ?_⟩
          by_contra hne
          exact hnot ⟨M, hMsym, hMvan, hne⟩
      have ha_not : a ∉ (X₀.erase a).filter fun b => ¬ NonIso a b :=
        fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem ha_not] at hle
      omega
    have hsum_card := Finset.card_filter_add_card_filter_not (s := X₀.erase a) (p := fun b => NonIso a b)
    have hcard_er : (X₀.erase a).card = 8 := by rw [Finset.card_erase_of_mem ha, hX₀card]
    omega
  have htriple_edge : ∀ a b w : X, a ∈ X₀ → b ∈ X₀ → w ∈ X₀ → a ≠ b → a ≠ w → b ≠ w →
      NonIso a b ∨ NonIso a w ∨ NonIso b w := by
    intro a b w ha hb hw hab haw hbw
    obtain ⟨M, hMsym, hMvan, j₀, hj₀⟩ := rk8_exists_nonpolar_quadric_at h2 hX₀card hv hrk8 ha
    have hMne : M ≠ 0 := by intro h0; apply hj₀; simp [h0]
    rcases nonzero_quadric_not_all_isotropic_on_triple h2 hX₀card hv M hMsym hMne hMvan
        ha hb hw hab haw hbw with h1 | h2' | h3
    · exact Or.inl ⟨M, hMsym, hMvan, h1⟩
    · exact Or.inr (Or.inl ⟨M, hMsym, hMvan, h2'⟩)
    · exact Or.inr (Or.inr ⟨M, hMsym, hMvan, h3⟩)
  have hedge_prop : ∀ a ∈ X₀, ∀ b ∈ X₀, a ≠ b → NonIso a b →
      ∃ μ : F, ∀ w ∈ (X₀.erase a).erase b, x ({a, b, w} : Finset X) = μ * c w := by
    rintro a ha b hb hab ⟨M, hMsym, hMvan, hne⟩
    obtain ⟨d, hd_eq, hd_ver2⟩ :=
      parallelS2_quadric_pairing_ver2Dep h2 (by omega) hv hpar ha hb hab M hMsym hMvan hne
    obtain ⟨μ, hμ⟩ := hc_unique d hd_ver2
    refine ⟨μ, fun w hw => ?_⟩
    rw [← hd_eq w hw, hμ w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2]
  obtain ⟨s, hs⟩ := graph_edge_factorization_to_triple_product
    hX₀card hScard hNonIso_symm hNonIso_deg htriple_edge hedge_prop
  exact ⟨c, s, hc_nz, hc_ver2, hs⟩

end Theorem58_1

/-! ### Section 3: Theorem 58.2 — Injective Projection, 7-Arc Left-Kernel Identity & Stage 57 Bridge -/

section Theorem58_2

variable {F : Type*} [Field F] {X : Type*}

/-- **Theorem 58.2a (Injective Projection into `ℙ^2` 8-Arc `S_2`)**:
    Over any field `F` with `2 ≠ 0`, on any `9`-arc `X₀ ⊂ ℙ^3`, if `p ∈ X₀` satisfies
    `finrank F (ver2Span (X₀.erase p) v) = 8` and `x ∈ S_2(X₀)` vanishes on all triples
    containing `p`, then `x` vanishes on all 3-subsets of `X₀`. -/
theorem char_ne_two_9arc_S2_injective_of_delete_rk8 [LinearOrder X] (h2 : (2 : F) ≠ 0)
    {X₀ : Finset X} (hX₀card : X₀.card = 9) {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_nz : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ y ∈ X₀, y ∉ C → α C (v y) ≠ 0)
    {p : X} (hp : p ∈ X₀) (hrk8 : Module.finrank F (ver2Span (X₀.erase p) v) = 8)
    {x : Finset X → F} (hS2 : StarTensorSystem 2 X₀ α x)
    (hvan_p : ∀ C, C ⊆ X₀ → C.card = 3 → p ∈ C → x C = 0) :
    ∀ C, C ⊆ X₀ → C.card = 3 → x C = 0 := by
  let Y : Finset X := X₀.erase p
  have hYsub : Y ⊆ X₀ := Finset.erase_subset p X₀
  have hYcard : Y.card = 8 := by rw [Finset.card_erase_of_mem hp, hX₀card]
  have hvY : IsArcOn Y v := fun T hTc hTs => hv T hTc (hTs.trans hYsub)
  -- Restrict `hS2` to `Y = X₀.erase p`: the `w = p` term vanishes by `hvan_p`.
  have hS2Y : StarTensorSystem 2 Y α x := by
    intro A hAY hAcard ξ
    have hAX₀ : A ⊆ X₀ := hAY.trans hYsub
    have hsum := hS2 A hAX₀ hAcard ξ
    have hpA : p ∉ A := fun h => (Finset.mem_erase.mp (hAY h)).1 rfl
    have hp_in : p ∈ X₀ \ A := Finset.mem_sdiff.mpr ⟨hp, hpA⟩
    have hsdiff : (X₀ \ A).erase p = Y \ A := by
      ext z; simp only [Y, Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [← Finset.add_sum_erase _ _ hp_in, hsdiff] at hsum
    have hterm_p : x (insert p A) = 0 := by
      refine hvan_p (insert p A) (Finset.insert_subset hp hAX₀) ?_ (Finset.mem_insert_self p A)
      rw [Finset.card_insert_of_notMem hpA]; omega
    rw [hterm_p, zero_mul, zero_add] at hsum
    exact hsum
  -- `Y` has `finrank (ver2Span Y v) = 8`, hence `¬ HasVer2Dep Y v`.
  have hno_dep : ¬ HasVer2Dep Y v := by
    have hcard_coe : Fintype.card {y // y ∈ Y} = 8 := by rw [Fintype.card_coe, hYcard]
    let e : Fin 8 ≃ {y // y ∈ Y} := (Fintype.equivFinOfCardEq hcard_coe).symm
    rw [hasVer2Dep_iff_veronese2Dep_ne_bot e]
    intro hne
    have hsum := finrank_ver2Span_add_finrank_veronese2Dep e v
    have hdim0 : Module.finrank F (veronese2Dep (fun j => v (e j).1)) = 0 := by
      dsimp only [Y] at hsum; omega
    exact hne (Submodule.finrank_eq_zero.mp hdim0)
  intro C hCsub hCcard
  by_cases hpC : p ∈ C
  · exact hvan_p C hCsub hCcard hpC
  · have hCY : C ⊆ Y := fun z hz => Finset.mem_erase.mpr ⟨fun h => hpC (h ▸ hz), hCsub hz⟩
    by_contra hnz
    exact hno_dep (char_ne_two_S2_P3_eight_implies_ver2_dep h2 hYcard hvY α
      (fun C' hC' => hα_van C' (hC'.trans hYsub))
      (fun C' hC' hC'c y hy hyC' => hα_nz C' (hC'.trans hYsub) hC'c y (hYsub hy) hyC')
      x hS2Y ⟨C, hCY, hCcard, hnz⟩)

/-- **Theorem 58.2b (Non-Conic `ℙ^2` Left-Kernel Quadratic-Cone Identity)**:
    On any non-conic finite set `Z ⊂ ℙ^2(F)` (`span(ver2VecP2(Z)) = ⊤`), if `(M_a)_{a ∈ Z}` is a
    family of symmetric `3 × 3` matrices satisfying `M_a(v_a) = 0` and the skew-symmetry
    `M_a(v_b) + M_b(v_a) = 0` for all `a ≠ b ∈ Z`, and `c : X → F` is a Veronese-2 linear
    dependence on `Z`, then `∑_{a ∈ Z} c(a) · M_a(u) = 0` identically for ALL `u ∈ Fin 3 → F`. -/
theorem nonconic_P2_left_kernel_identity [DecidableEq X]
    {Z : Finset X} {v : X → (Fin 3 → F)}
    (hspan : Submodule.span F ((Z : Set X).image (fun a => ver2VecP2 (v a))) = ⊤)
    (M : X → Matrix (Fin 3) (Fin 3) F) (hMsym : ∀ a ∈ Z, ∀ i j, M a i j = M a j i)
    (hMdiag : ∀ a ∈ Z, ∑ i : Fin 3, ∑ j : Fin 3, M a i j * (v a i * v a j) = 0)
    (hMskew : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
      (∑ i : Fin 3, ∑ j : Fin 3, M a i j * (v b i * v b j)) +
      (∑ i : Fin 3, ∑ j : Fin 3, M b i j * (v a i * v a j)) = 0)
    (c : X → F) (hc_ver2 : ∀ i j : Fin 3, ∑ a ∈ Z, c a * (v a i * v a j) = 0) :
    ∀ u : Fin 3 → F, ∑ a ∈ Z, c a * (∑ i : Fin 3, ∑ j : Fin 3, M a i j * (u i * u j)) = 0 := by
  let S : Matrix (Fin 3) (Fin 3) F := ∑ a ∈ Z, c a • M a
  have hSsym : ∀ i j, S i j = S j i := by
    intro i j
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a ha => by rw [hMsym a ha i j]
  have hS_expand : ∀ u : Fin 3 → F, ∑ i : Fin 3, ∑ j : Fin 3, S i j * (u i * u j) =
      ∑ a ∈ Z, c a * (∑ i : Fin 3, ∑ j : Fin 3, M a i j * (u i * u j)) := by
    intro u
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    trans ∑ i : Fin 3, ∑ a ∈ Z, ∑ j : Fin 3, c a * M a i j * (u i * u j)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hSvan : ∀ b ∈ Z, ∑ i : Fin 3, ∑ j : Fin 3, S i j * (v b i * v b j) = 0 := by
    intro b hb
    rw [hS_expand (v b), ← Finset.add_sum_erase _ _ hb, hMdiag b hb, mul_zero, zero_add]
    have hneg : ∑ a ∈ Z.erase b, c a * (∑ i : Fin 3, ∑ j : Fin 3, M a i j * (v b i * v b j)) =
        -(∑ a ∈ Z.erase b, c a * (∑ i : Fin 3, ∑ j : Fin 3, M b i j * (v a i * v a j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rcases Finset.mem_erase.mp ha with ⟨hab, haZ⟩
      have hsk := hMskew a haZ b hb hab
      have hsub : ∑ i : Fin 3, ∑ j : Fin 3, M a i j * (v b i * v b j) =
          -(∑ i : Fin 3, ∑ j : Fin 3, M b i j * (v a i * v a j)) := by linear_combination hsk
      rw [hsub]; ring
    rw [hneg, neg_eq_zero]
    have hfull : ∑ a ∈ Z, c a * (∑ i : Fin 3, ∑ j : Fin 3, M b i j * (v a i * v a j)) = 0 := by
      trans ∑ i : Fin 3, ∑ j : Fin 3, M b i j * (∑ a ∈ Z, c a * (v a i * v a j))
      · trans ∑ a ∈ Z, ∑ i : Fin 3, ∑ j : Fin 3, c a * (M b i j * (v a i * v a j))
        · refine Finset.sum_congr rfl fun a _ => by simp_rw [Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
      · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hc_ver2 i j, mul_zero]
    rw [← Finset.add_sum_erase _ _ hb, hMdiag b hb, mul_zero, zero_add] at hfull
    exact hfull
  -- Define the linear functional `φ : (Fin 6 → F) →ₗ[F] F` corresponding to `S`.
  let coeff : Fin 6 → F := ![S 0 0, S 1 1, S 2 2, 2 * S 0 1, 2 * S 0 2, 2 * S 1 2]
  let φ : (Fin 6 → F) →ₗ[F] F :=
    { toFun := fun w => ∑ k : Fin 6, coeff k * w k
      map_add' := fun w₁ w₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ_eq : ∀ u : Fin 3 → F, φ (ver2VecP2 u) = ∑ i : Fin 3, ∑ j : Fin 3, S i j * (u i * u j) := by
    intro u
    change ∑ k : Fin 6, coeff k * ver2VecP2 u k = ∑ i : Fin 3, ∑ j : Fin 3, S i j * (u i * u j)
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    change S 0 0 * (u 0 * u 0) + S 1 1 * (u 1 * u 1) + S 2 2 * (u 2 * u 2) +
        (2 * S 0 1) * (u 0 * u 1) + (2 * S 0 2) * (u 0 * u 2) + (2 * S 1 2) * (u 1 * u 2) = _
    rw [hSsym 1 0, hSsym 2 0, hSsym 2 1]
    ring
  have hφ_zero : ∀ w : Fin 6 → F, φ w = 0 := by
    intro w
    have hw : w ∈ Submodule.span F ((Z : Set X).image (fun a => ver2VecP2 (v a))) := by
      rw [hspan]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, hb, rfl⟩
      rw [hφ_eq (v b)]; exact hSvan b hb
    · simp
    · intro x y _ _ hx hy; simp [map_add, hx, hy]
    · intro r x _ hx; simp [map_smul, hx]
  intro u
  rw [← hS_expand u, ← hφ_eq u, hφ_zero]

/-- **Theorem 58.2c (Master Route 2 Reduction to `IsParallelS2` + `supp = 9` Route 2b, `9`-Arc)**:
    Fuses Theorems 58.1a and 58.1b directly into `Stage57::char3_dim3_9arc_onRNC_from_Route2`,
    replacing BOTH `hR2a_rk9` and `hR2a_rk8` by the single Step 1 hypothesis `IsParallelS2 X₀ v x`. -/
theorem char3_dim3_9arc_onRNC_from_parallelS2_and_R2b [LinearOrder X] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀card : X₀.card = 9)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F)
    {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ U, U ⊆ X₀ → U.card = 2 →
      ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ X₀ \ U →
        matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hStep1 : 8 ≤ Module.finrank F (ver2Span X₀ v) →
      StarTensorSystem 2 X₀ α x → IsParallelS2 X₀ v x)
    (hR2b_supp9 : Module.finrank F (ver2Span X₀ v) = 8 →
      ∀ c : X → F, (∀ y ∈ X₀, c y ≠ 0) →
        (∀ i j : Fin 4, ∑ y ∈ X₀, c y * (v y i * v y j) = 0) →
        ∃ U, U ⊆ X₀ ∧ U.card = 2 ∧
          ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ X₀ \ U ∧
            matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0) :
    OnRNCOn X₀ v := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have h1 : (1 : F) = 0 := by
      have : (3 : F) = (2 : F) + 1 := by norm_num
      rw [this, h, zero_add] at h3; exact h3
    exact one_ne_zero h1
  exact char3_dim3_9arc_onRNC_from_Route2 hv hX₀card α hα_van hα_ne x
    hC₀sub hC₀card hC₀nz hker
    (fun hrk9 hS2 => char_ne_two_9arc_rk9_parallelS2_eq_zero h2 hX₀card hv hrk9
      (hStep1 (by omega) hS2))
    (fun hrk8 hS2 => char_ne_two_9arc_rk8_parallelS2_eq_span_ver2 h2 hX₀card hv hrk8
      (hStep1 (by omega) hS2))
    hR2b_supp9

/-- **Theorem 58.2d (Global Finite-Field `r = 3` MDS Closure from `IsParallelS2` + `supp = 9` Route 2b)**:
    Fuses Theorems 58.1a–58.1b directly into `Stage57::char3_dim3_T2_from_Route2`. -/
theorem char3_dim3_T2_from_parallelS2_and_R2b [LinearOrder X] [Fintype F] [CharP F 3]
    {X₀ : Finset X} {v : X → (Fin 4 → F)} (hv : IsArcOn X₀ v) (hX₀ : 9 ≤ X₀.card)
    (α : Finset X → (Fin 4 → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = 3 → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) {C₀ : Finset X} (hC₀sub : C₀ ⊆ X₀) (hC₀card : C₀.card = 3) (hC₀nz : x C₀ ≠ 0)
    (hker : ∀ S, S ⊆ X₀ → S.card = 9 → C₀ ⊆ S →
      ∀ U, U ⊆ S → U.card = 2 →
        ∀ P : Fin 3 → X × X, IsPresentedMatching P → matchingSupport P ⊆ S \ U →
          matchingDiff P (fun C => x C * ∏ u ∈ U, α C (v u)) = 0)
    (hStep1 : ∀ S, S ⊆ X₀ → S.card = 9 → 8 ≤ Module.finrank F (ver2Span S v) →
      StarTensorSystem 2 S α x → IsParallelS2 S v x)
    (hR2b_supp9 : ∀ S, S ⊆ X₀ → S.card = 9 →
      Module.finrank F (ver2Span S v) = 8 →
      ∀ c : X → F, (∀ y ∈ S, c y ≠ 0) →
        (∀ i j : Fin 4, ∑ y ∈ S, c y * (v y i * v y j) = 0) →
        ∃ U, U ⊆ S ∧ U.card = 2 ∧
          ∃ P : Fin 3 → X × X, IsPresentedMatching P ∧ matchingSupport P ⊆ S \ U ∧
            matchingDiff P (fun C => (∏ y ∈ C, c y) * ∏ u ∈ U, α C (v u)) ≠ 0) :
    OnRNCOn X₀ v ∧ X₀.card ≤ Fintype.card F + 1 := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
    have h1 : (1 : F) = 0 := by
      have : (3 : F) = (2 : F) + 1 := by norm_num
      rw [this, h, zero_add] at h3; exact h3
    exact one_ne_zero h1
  exact char3_dim3_T2_from_Route2 hv hX₀ α hα_van hα_ne x hC₀sub hC₀card hC₀nz hker
    (fun S hSsub hScard hrk9 hS2 =>
      char_ne_two_9arc_rk9_parallelS2_eq_zero h2 hScard
        (fun T hTc hTs => hv T hTc (hTs.trans hSsub)) hrk9 (hStep1 S hSsub hScard (by omega) hS2))
    (fun S hSsub hScard hrk8 hS2 =>
      char_ne_two_9arc_rk8_parallelS2_eq_span_ver2 h2 hScard
        (fun T hTc hTs => hv T hTc (hTs.trans hSsub)) hrk8 (hStep1 S hSsub hScard (by omega) hS2))
    hR2b_supp9

end Theorem58_2

end FiniteFieldFermat.Stage58NineArcQuadricPairingAndRoute2aReduction
