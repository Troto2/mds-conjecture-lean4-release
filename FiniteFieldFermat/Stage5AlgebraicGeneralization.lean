import FiniteFieldFermat.Stage4StarTensorReduction

/-!
# Stage 5 Algebraic Generalizations: Parity Complement, Mirror Vanishing, Gale Self-Association,
# Wild Schur Polynomials, and Characteristic-2 Complete Classification

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Section 1 (`TameParityComplementAndMirrorVanishing`)**:
   - `star_tensor_d1_grade_recurrence`: For ANY `X₀`, ANY `E ⊆ X₀`, and ANY solution `x` of
     `StarTensorSystem 1 X₀ α x`, the graded sums `W_m = ∑_{|C ∩ (X₀ \ E)| = m} x C * α C w`
     satisfy `((r - k : ℕ) : F) * W_k + ((k + 1 : ℕ) : F) * W_{k+1} = 0` (`0 ≤ k < r`).
   - `star_tensor_d1_factorial_parity_complement`: `(r! : F) * (W_r - (-1)^r * W_0) = 0`.
   - `tame_parity_complement_2r1`: Conjecture 1 — for any `(2r+1)`-arc in tame characteristic
     (`(r! : F) ≠ 0`), `x Q * α Q (v u) = (-1)^r * x (E.erase u) * α (E.erase u) (v u)`.
   - `tame_mirror_vanishing_2r2` & `tame_grade_filtration_terminates`: Theorem 2'-A1 — for any
     `(2r+2)`-arc `X₀ = E ∪ F_set` in tame characteristic (`(r! : F) ≠ 0`), if `x ∈ F_t`
     (vanishing on all `C` with `|C ∩ F_set| < t`), then `x` vanishes on all `C` with
     `|C ∩ F_set| > r - t`; in particular `F_{⌊r/2⌋ + 1} = 0`.

2. **Section 2 (`GaleSelfAssociationAndHalfExterior`)**:
   - `degree2_star_forces_gale_self_association`: In `char ≠ 2`, any skew-symmetric `M`
     satisfying `V * Mᵀ = V * diag μ` forces `V * diag μ * Vᵀ = 0` (Gale self-association).
   - `gale_self_assoc_skew_matrix_spec`: For `V = [I_{r+1} | A]` with `D₁ + A * D₂ * Aᵀ = 0`,
     the explicit skew-symmetric matrix `M = [[0, A * D₂], [-D₂ * Aᵀ, 0]]` satisfies
     `Mᵀ = -M` and `V * Mᵀ = -V * D`.
   - `sum_choose_same_parity_eq_two_pow`: `∑_{s=0}^{⌊r/2⌋} C(r+1, r - 2s) = 2^r`.

3. **Section 3 (`WildSchurPolynomialTheorem`)**:
   - `wild_schur_sum_eq_zero`: Theorem 3 — over any field `F` of prime characteristic `p`,
     for any `d : ℕ` and injective `t : Fin ((d + 1) * (p - 1) + 1) → F`, the wild Schur weights
     `wildSchur p (t ∘ j.succAbove)` satisfy `∑ j, (t j)^m * wildSchur p (t ∘ j.succAbove) = 0`
     for all `m ≤ d`.

4. **Section 4 (`UniversalUpperBoundAndChar2Classification`)**:
   - `lagrange_star_finrank_le`: Theorem 3'-C1 — for any field `F`, any `1 ≤ r`, `d + 1 ≤ N`,
     and injective `t : Fin N → F`, `Module.finrank F (LagrangeStarSubspace d r t) ≤ C(N - (d + 1), r)`.
   - `char2_lagrange_star_finrank_eq`: Theorem 3'-C2 — over any field `F` of characteristic `2`,
     `Module.finrank F (LagrangeStarSubspace d r t) = C(N - (d + 1), r)` (exact classification).
-/

open Finset BigOperators Matrix FiniteFieldFermat.Stage4StarTensorReduction

namespace FiniteFieldFermat.Stage5

/-! ### Section 1: Tame Parity Complement & Mirror Vanishing (`StarTensorSystem 1`) -/

section TameParityComplementAndMirrorVanishing

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Grade-`m` weighted sum `W_m(E, w) = ∑_{C ⊆ X₀, |C| = r, |C ∩ (X₀ \ E)| = m} x C * α C w`. -/
def gradeSum {r : ℕ} (X₀ E : Finset X)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) (x : Finset X → F)
    (w : Fin (r + 1) → F) (m : ℕ) : F :=
  ∑ C ∈ (X₀.powersetCard r).filter (fun C => (C ∩ (X₀ \ E)).card = m), x C * α C w

/-- **Core Combinatorial Double-Counting Recurrence (All Fields, All `r ≥ 1`, All `X₀`, All `E ⊆ X₀`)**:
    For any solution `x` of `StarTensorSystem 1 X₀ α x`,
    `((r - k : ℕ) : F) * W_k + ((k + 1 : ℕ) : F) * W_{k+1} = 0` for every `k < r`. -/
theorem star_tensor_d1_grade_recurrence {r : ℕ} (hr1 : 1 ≤ r)
    {X₀ E : Finset X} (hE : E ⊆ X₀)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (w : Fin (r + 1) → F) {k : ℕ} (hk : k < r) :
    ((r - k : ℕ) : F) * gradeSum X₀ E α x w k +
    ((k + 1 : ℕ) : F) * gradeSum X₀ E α x w (k + 1) = 0 := by
  classical
  let Fset : Finset X := X₀ \ E
  have hdisjEF : Disjoint E Fset := disjoint_sdiff
  have hunionEF : E ∪ Fset = X₀ := union_sdiff_of_subset hE
  let famA : Finset (Finset X) :=
    (X₀.powersetCard (r - 1)).filter (fun A => (A ∩ Fset).card = k)
  have hzero : ∑ A ∈ famA, ∑ u ∈ X₀ \ A, x (insert u A) * α (insert u A) w = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    have hAp := (mem_filter.mp hA).1
    have hAsub : A ⊆ X₀ := (mem_powersetCard.mp hAp).1
    have hAcard : A.card = r - 1 := (mem_powersetCard.mp hAp).2
    have h1 := hS A hAsub hAcard (fun _ => w)
    simpa [Fin.prod_univ_one] using h1
  have hsplit : ∀ A ∈ famA,
      ∑ u ∈ X₀ \ A, x (insert u A) * α (insert u A) w =
      (∑ u ∈ E \ A, x (insert u A) * α (insert u A) w) +
      (∑ u ∈ Fset \ A, x (insert u A) * α (insert u A) w) := by
    intro A _
    have hU : X₀ \ A = (E \ A) ∪ (Fset \ A) := by
      rw [← hunionEF, union_sdiff_distrib]
    have hD : Disjoint (E \ A) (Fset \ A) :=
      hdisjEF.mono sdiff_subset sdiff_subset
    rw [hU, sum_union hD]
  rw [Finset.sum_congr rfl hsplit, sum_add_distrib] at hzero
  -- First double sum = (r - k) * W_k
  have hsum1 :
      ∑ A ∈ famA, ∑ u ∈ E \ A, x (insert u A) * α (insert u A) w =
      ((r - k : ℕ) : F) * gradeSum X₀ E α x w k := by
    let famCk : Finset (Finset X) :=
      (X₀.powersetCard r).filter (fun C => (C ∩ Fset).card = k)
    have hbij :
        ∑ A ∈ famA, ∑ u ∈ E \ A, x (insert u A) * α (insert u A) w =
        ∑ C ∈ famCk, ∑ _u ∈ C ∩ E, x C * α C w := by
      rw [← Finset.sum_sigma famA (fun A => E \ A) (fun p => x (insert p.2 p.1) * α (insert p.2 p.1) w),
          ← Finset.sum_sigma famCk (fun C => C ∩ E) (fun q => x q.1 * α q.1 w)]
      refine Finset.sum_nbij'
        (fun p : Σ _ : Finset X, X => ⟨insert p.2 p.1, p.2⟩)
        (fun q : Σ _ : Finset X, X => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hA, hu⟩
        rcases mem_filter.mp hA with ⟨hAp, hAk⟩
        rcases mem_powersetCard.mp hAp with ⟨hAsub, hAcard⟩
        rcases mem_sdiff.mp hu with ⟨huE, huA⟩
        have huF : p.2 ∉ Fset := Finset.disjoint_left.mp hdisjEF huE
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact insert_subset (hE huE) hAsub
        · rw [card_insert_of_notMem huA, hAcard]; omega
        · have hinter : insert p.2 p.1 ∩ Fset = p.1 ∩ Fset := by
            ext z; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hz, hF⟩
              · exact absurd hF huF
              · exact ⟨hz, hF⟩
            · rintro ⟨hz, hF⟩; exact ⟨Or.inr hz, hF⟩
          rw [hinter, hAk]
        · exact mem_inter.mpr ⟨mem_insert_self _ _, huE⟩
      · intro q hq
        rcases mem_sigma.mp hq with ⟨hC, hu⟩
        rcases mem_filter.mp hC with ⟨hCp, hCk⟩
        rcases mem_powersetCard.mp hCp with ⟨hCsub, hCcard⟩
        rcases mem_inter.mp hu with ⟨huC, huE⟩
        have huF : q.2 ∉ Fset := Finset.disjoint_left.mp hdisjEF huE
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact (erase_subset _ _).trans hCsub
        · rw [card_erase_of_mem huC, hCcard]
        · have hinter : q.1.erase q.2 ∩ Fset = q.1 ∩ Fset := by
            ext z; simp only [mem_inter, mem_erase]
            constructor
            · rintro ⟨⟨_, hz⟩, hF⟩; exact ⟨hz, hF⟩
            · rintro ⟨hz, hF⟩
              refine ⟨⟨?_, hz⟩, hF⟩
              rintro rfl; exact huF hF
          rw [hinter, hCk]
        · exact mem_sdiff.mpr ⟨huE, notMem_erase _ _⟩
      · intro p hp
        rcases mem_sigma.mp hp with ⟨_, hu⟩
        have huA : p.2 ∉ p.1 := (mem_sdiff.mp hu).2
        exact Sigma.ext (erase_insert huA) (heq_of_eq rfl)
      · intro q hq
        rcases mem_sigma.mp hq with ⟨_, hu⟩
        have huC : q.2 ∈ q.1 := (mem_inter.mp hu).1
        exact Sigma.ext (insert_erase huC) (heq_of_eq rfl)
      · intro p _; rfl
    rw [hbij]
    dsimp only [gradeSum, Fset]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases mem_filter.mp hC with ⟨hCp, hCk⟩
    rcases mem_powersetCard.mp hCp with ⟨hCsub, hCcard⟩
    have hsplitC : (C ∩ E).card + (C ∩ (X₀ \ E)).card = C.card := by
      have hU : (C ∩ E) ∪ (C ∩ (X₀ \ E)) = C := by
        rw [← inter_union_distrib_left, union_sdiff_of_subset hE, inter_eq_left.mpr hCsub]
      have hD : Disjoint (C ∩ E) (C ∩ (X₀ \ E)) :=
        hdisjEF.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hD, hU]
    have hcardE : (C ∩ E).card = r - k := by omega
    rw [Finset.sum_const, nsmul_eq_mul, hcardE]
  -- Second double sum = (k + 1) * W_{k+1}
  have hsum2 :
      ∑ A ∈ famA, ∑ u ∈ Fset \ A, x (insert u A) * α (insert u A) w =
      ((k + 1 : ℕ) : F) * gradeSum X₀ E α x w (k + 1) := by
    let famCk1 : Finset (Finset X) :=
      (X₀.powersetCard r).filter (fun C => (C ∩ Fset).card = k + 1)
    have hbij :
        ∑ A ∈ famA, ∑ u ∈ Fset \ A, x (insert u A) * α (insert u A) w =
        ∑ C ∈ famCk1, ∑ _u ∈ C ∩ Fset, x C * α C w := by
      rw [← Finset.sum_sigma famA (fun A => Fset \ A) (fun p => x (insert p.2 p.1) * α (insert p.2 p.1) w),
          ← Finset.sum_sigma famCk1 (fun C => C ∩ Fset) (fun q => x q.1 * α q.1 w)]
      refine Finset.sum_nbij'
        (fun p : Σ _ : Finset X, X => ⟨insert p.2 p.1, p.2⟩)
        (fun q : Σ _ : Finset X, X => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hA, hu⟩
        rcases mem_filter.mp hA with ⟨hAp, hAk⟩
        rcases mem_powersetCard.mp hAp with ⟨hAsub, hAcard⟩
        rcases mem_sdiff.mp hu with ⟨huF, huA⟩
        have huX₀ : p.2 ∈ X₀ := (mem_sdiff.mp huF).1
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact insert_subset huX₀ hAsub
        · rw [card_insert_of_notMem huA, hAcard]; omega
        · have hinter : insert p.2 p.1 ∩ Fset = insert p.2 (p.1 ∩ Fset) := by
            ext z; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hz, hF⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz, hF⟩
            · rintro (rfl | ⟨hz, hF⟩)
              · exact ⟨Or.inl rfl, huF⟩
              · exact ⟨Or.inr hz, hF⟩
          rw [hinter, card_insert_of_notMem (fun h => huA (mem_inter.mp h).1), hAk]
        · exact mem_inter.mpr ⟨mem_insert_self _ _, huF⟩
      · intro q hq
        rcases mem_sigma.mp hq with ⟨hC, hu⟩
        rcases mem_filter.mp hC with ⟨hCp, hCk1⟩
        rcases mem_powersetCard.mp hCp with ⟨hCsub, hCcard⟩
        rcases mem_inter.mp hu with ⟨huC, huF⟩
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · exact (erase_subset _ _).trans hCsub
        · rw [card_erase_of_mem huC, hCcard]
        · have hinter : q.1.erase q.2 ∩ Fset = (q.1 ∩ Fset).erase q.2 := by
            ext z; simp only [mem_inter, mem_erase]; tauto
          rw [hinter, card_erase_of_mem (mem_inter.mpr ⟨huC, huF⟩), hCk1]; omega
        · exact mem_sdiff.mpr ⟨huF, notMem_erase _ _⟩
      · intro p hp
        rcases mem_sigma.mp hp with ⟨_, hu⟩
        exact Sigma.ext (erase_insert (mem_sdiff.mp hu).2) (heq_of_eq rfl)
      · intro q hq
        rcases mem_sigma.mp hq with ⟨_, hu⟩
        exact Sigma.ext (insert_erase (mem_inter.mp hu).1) (heq_of_eq rfl)
      · intro p _; rfl
    rw [hbij]
    dsimp only [gradeSum, Fset]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCk1 : (C ∩ (X₀ \ E)).card = k + 1 := (mem_filter.mp hC).2
    rw [Finset.sum_const, nsmul_eq_mul, hCk1]
  rw [hsum1, hsum2] at hzero
  exact hzero

/-- **Factorial Parity-Complement Identity (All Fields, All `r ≥ 1`, All `X₀`, All `E ⊆ X₀`)**:
    `(r! : F) * W_r = (-1)^r * (r! : F) * W_0`, proved by telescoping the grade recurrence. -/
theorem star_tensor_d1_factorial_parity_complement {r : ℕ} (hr1 : 1 ≤ r)
    {X₀ E : Finset X} (hE : E ⊆ X₀)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (w : Fin (r + 1) → F) :
    ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w r =
    (-1 : F) ^ r * ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w 0 := by
  -- Prove by induction on m ≤ r: (m! : F) * W_m = (-1)^m * (r! / (r - m)! : F) * W_0
  have hind : ∀ m ≤ r,
      ((Nat.factorial m : ℕ) : F) * ((Nat.factorial (r - m) : ℕ) : F) *
        gradeSum X₀ E α x w m =
      (-1 : F) ^ m * ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w 0 := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk : k < r := by omega
      have hrec := star_tensor_d1_grade_recurrence hr1 hE α x hS w hk
      have hstep : ((k + 1 : ℕ) : F) * gradeSum X₀ E α x w (k + 1) =
          -((r - k : ℕ) : F) * gradeSum X₀ E α x w k := by
        linear_combination hrec
      have hfac_sub : Nat.factorial (r - k) = (r - k) * Nat.factorial (r - (k + 1)) := by
        have h1 : r - k = (r - (k + 1)) + 1 := by omega
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [← h1]
      have hfac_succ : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
      calc ((Nat.factorial (k + 1) : ℕ) : F) * ((Nat.factorial (r - (k + 1)) : ℕ) : F) *
              gradeSum X₀ E α x w (k + 1)
          = ((Nat.factorial k : ℕ) : F) * ((Nat.factorial (r - (k + 1)) : ℕ) : F) *
              (((k + 1 : ℕ) : F) * gradeSum X₀ E α x w (k + 1)) := by
            rw [hfac_succ]; push_cast; ring
        _ = ((Nat.factorial k : ℕ) : F) * ((Nat.factorial (r - (k + 1)) : ℕ) : F) *
              (-((r - k : ℕ) : F) * gradeSum X₀ E α x w k) := by rw [hstep]
        _ = -(((Nat.factorial k : ℕ) : F) * ((Nat.factorial (r - k) : ℕ) : F) *
              gradeSum X₀ E α x w k) := by
            rw [hfac_sub]; push_cast; ring
        _ = -((-1 : F) ^ k * ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w 0) := by
            rw [ih (by omega)]
        _ = (-1 : F) ^ (k + 1) * ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w 0 := by
            rw [pow_succ]; ring
  have hfinal := hind r le_rfl
  simpa using hfinal

/-- **Tame Parity-Complement Identity**: Whenever `(r! : F) ≠ 0` (i.e. `char F = 0` or `p > r`),
    `W_r(E, w) = (-1)^r * W_0(E, w)`. -/
theorem tame_grade_parity_complement {r : ℕ} (hr1 : 1 ≤ r)
    (hfac : ((Nat.factorial r : ℕ) : F) ≠ 0)
    {X₀ E : Finset X} (hE : E ⊆ X₀)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (w : Fin (r + 1) → F) :
    gradeSum X₀ E α x w r = (-1 : F) ^ r * gradeSum X₀ E α x w 0 := by
  have h := star_tensor_d1_factorial_parity_complement hr1 hE α x hS w
  have h' : ((Nat.factorial r : ℕ) : F) * gradeSum X₀ E α x w r =
      ((Nat.factorial r : ℕ) : F) * ((-1 : F) ^ r * gradeSum X₀ E α x w 0) := by
    linear_combination h
  exact mul_left_cancel₀ hfac h'

/-- **Conjecture 1 (Proved in Tame Regime, All `r ≥ 1`)**:
    For any `(2r + 1)`-set `X₀`, any `(r + 1)`-subset `E ⊆ X₀` with complement `Q = X₀ \ E`,
    any `u ∈ E`, and any `x` satisfying `StarTensorSystem 1 X₀ α x` with `α C (v c) = 0` for `c ∈ C`:
    whenever `(r! : F) ≠ 0`, `x Q * α Q (v u) = (-1)^r * x (E.erase u) * α (E.erase u) (v u)`. -/
theorem tame_parity_complement_2r1 {r : ℕ} (hr1 : 1 ≤ r)
    (hfac : ((Nat.factorial r : ℕ) : F) ≠ 0)
    {X₀ E : Finset X} (hE : E ⊆ X₀) (hX₀ : X₀.card = 2 * r + 1) (hEcard : E.card = r + 1)
    {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    {u : X} (hu : u ∈ E) :
    x (X₀ \ E) * α (X₀ \ E) (v u) =
    (-1 : F) ^ r * (x (E.erase u) * α (E.erase u) (v u)) := by
  classical
  have hQcard : (X₀ \ E).card = r := by
    rw [card_sdiff_of_subset hE, hX₀, hEcard]; omega
  have hWr : gradeSum X₀ E α x (v u) r = x (X₀ \ E) * α (X₀ \ E) (v u) := by
    dsimp only [gradeSum]
    have hfilt : (X₀.powersetCard r).filter (fun C => (C ∩ (X₀ \ E)).card = r) = {X₀ \ E} := by
      ext C
      simp only [mem_filter, mem_powersetCard, mem_singleton]
      constructor
      · rintro ⟨⟨_, hCcard⟩, hCr⟩
        have hsub : C ∩ (X₀ \ E) ⊆ X₀ \ E := inter_subset_right
        have heq1 : C ∩ (X₀ \ E) = X₀ \ E := eq_of_subset_of_card_le hsub (by omega)
        have hsub2 : C ∩ (X₀ \ E) ⊆ C := inter_subset_left
        have heq2 : C ∩ (X₀ \ E) = C := eq_of_subset_of_card_le hsub2 (by omega)
        exact heq2.symm.trans heq1
      · rintro rfl
        refine ⟨⟨sdiff_subset, hQcard⟩, ?_⟩
        rw [inter_self, hQcard]
    rw [hfilt, sum_singleton]
  have hW0 : gradeSum X₀ E α x (v u) 0 = x (E.erase u) * α (E.erase u) (v u) := by
    dsimp only [gradeSum]
    have hmem : E.erase u ∈ (X₀.powersetCard r).filter (fun C => (C ∩ (X₀ \ E)).card = 0) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hE, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hu, hEcard]; omega
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz
        rcases mem_inter.mp hz with ⟨hz1, hz2⟩
        exact (mem_sdiff.mp hz2).2 (erase_subset _ _ hz1)
    rw [Finset.sum_eq_single (E.erase u)]
    · intro C hC hCne
      rcases mem_filter.mp hC with ⟨hCp, hC0⟩
      rcases mem_powersetCard.mp hCp with ⟨hCsub, hCcard⟩
      have hCE : C ⊆ E := by
        intro z hz
        by_contra hzE
        have : z ∈ C ∩ (X₀ \ E) := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hCsub hz, hzE⟩⟩
        rw [card_eq_zero] at hC0
        rw [hC0] at this
        exact notMem_empty z this
      have huC : u ∈ C := by
        by_contra huC
        have hsub : C ⊆ E.erase u := fun z hz => mem_erase.mpr ⟨fun h => huC (h ▸ hz), hCE hz⟩
        have hcard_er : (E.erase u).card = r := by rw [card_erase_of_mem hu, hEcard]; omega
        exact hCne (eq_of_subset_of_card_le hsub (by omega))
      rw [hα_van C hCsub hCcard u huC, mul_zero]
    · intro h; exact absurd hmem h
  have hmain := tame_grade_parity_complement hr1 hfac hE α x hS (v u)
  rw [hWr, hW0] at hmain
  exact hmain

/-- **Auxiliary Lemma (`(2r+2)`-Arc Complement Vanishing)**:
    For any `(2r + 2)`-set `X₀ = E' ∪ F'` (`|E'| = |F'| = r + 1`) and any `x` in
    `StarTensorSystem 1 X₀ α x` in tame characteristic (`(r! : F) ≠ 0`), if `x` vanishes on all
    `r`-subsets of `E'` and `α` satisfies the arc vanishing/nonvanishing properties on `F'`,
    then `x` vanishes on all `r`-subsets of `F'`. -/
theorem tame_2r2_zero_on_half_implies_zero_on_complement {r : ℕ} (hr1 : 1 ≤ r)
    (hfac : ((Nat.factorial r : ℕ) : F) ≠ 0)
    {X₀ E' : Finset X} (hE' : E' ⊆ X₀) (hX₀ : X₀.card = 2 * r + 2) (hE'card : E'.card = r + 1)
    {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (hzeroE' : ∀ D, D ⊆ E' → D.card = r → x D = 0) :
    ∀ C, C ⊆ X₀ \ E' → C.card = r → x C = 0 := by
  classical
  let F' : Finset X := X₀ \ E'
  have hF'card : F'.card = r + 1 := by
    rw [card_sdiff_of_subset hE', hX₀, hE'card]; omega
  intro C hCF' hCcard
  -- Since C ⊆ F' with |C| = r and |F'| = r + 1, F' \ C = {u} for a unique u ∈ F'
  have hsdiff_card : (F' \ C).card = 1 := by
    rw [card_sdiff_of_subset hCF', hF'card, hCcard]; omega
  rcases card_eq_one.mp hsdiff_card with ⟨u, hu_eq⟩
  have huF' : u ∈ F' := (mem_sdiff.mp (hu_eq ▸ mem_singleton_self u)).1
  have huC : u ∉ C := (mem_sdiff.mp (hu_eq ▸ mem_singleton_self u)).2
  have hC_eq : C = F'.erase u := by
    have hsub : C ⊆ F'.erase u := fun z hz => mem_erase.mpr ⟨fun h => huC (h ▸ hz), hCF' hz⟩
    have hcard_er : (F'.erase u).card = r := by rw [card_erase_of_mem huF', hF'card]; omega
    exact eq_of_subset_of_card_le hsub (by omega)
  -- Evaluate tame_grade_parity_complement at w = v u!
  have hpar := tame_grade_parity_complement hr1 hfac hE' α x hS (v u)
  -- W_0(E', v u) = 0 because every D with |D ∩ F'| = 0 satisfies D ⊆ E', so x D = 0
  have hW0 : gradeSum X₀ E' α x (v u) 0 = 0 := by
    dsimp only [gradeSum]
    refine Finset.sum_eq_zero fun D hD => ?_
    rcases mem_filter.mp hD with ⟨hDp, hD0⟩
    rcases mem_powersetCard.mp hDp with ⟨hDsub, hDcard⟩
    have hDE' : D ⊆ E' := by
      intro z hz
      by_contra hzE'
      have hmem : z ∈ D ∩ (X₀ \ E') := mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hDsub hz, hzE'⟩⟩
      rw [card_eq_zero] at hD0
      rw [hD0] at hmem
      exact notMem_empty z hmem
    rw [hzeroE' D hDE' hDcard, zero_mul]
  -- W_r(E', v u) = x C * α C (v u) because every other r-subset of F' contains u!
  have hWr : gradeSum X₀ E' α x (v u) r = x C * α C (v u) := by
    dsimp only [gradeSum]
    have hCmem : C ∈ (X₀.powersetCard r).filter (fun D => (D ∩ (X₀ \ E')).card = r) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hCF'.trans sdiff_subset, hCcard⟩, ?_⟩
      rw [inter_eq_left.mpr hCF', hCcard]
    rw [Finset.sum_eq_single C]
    · intro D hD hDne
      rcases mem_filter.mp hD with ⟨hDp, hDr⟩
      rcases mem_powersetCard.mp hDp with ⟨hDsub, hDcard⟩
      have hDF' : D ⊆ F' := by
        change (D ∩ F').card = r at hDr
        have heq : D ∩ F' = D := eq_of_subset_of_card_le inter_subset_left (by omega)
        rw [← heq]; exact inter_subset_right
      have huD : u ∈ D := by
        by_contra huD
        have hsub : D ⊆ F'.erase u := fun z hz => mem_erase.mpr ⟨fun h => huD (h ▸ hz), hDF' hz⟩
        have hcard_er : (F'.erase u).card = r := by rw [card_erase_of_mem huF', hF'card]; omega
        exact hDne ((eq_of_subset_of_card_le hsub (by omega)).trans hC_eq.symm)
      rw [hα_van D hDsub hDcard u huD, mul_zero]
    · intro h; exact absurd hCmem h
  rw [hWr, hW0, mul_zero] at hpar
  have hne : α C (v u) ≠ 0 :=
    hα_ne C (hCF'.trans sdiff_subset) hCcard u (mem_sdiff.mpr ⟨(mem_sdiff.mp huF').1, huC⟩)
  exact (mul_eq_zero.mp hpar).resolve_right hne

/-- **Theorem 2'-A1 (Mirror Vanishing Theorem for `(2r + 2)`-Arcs, All `r ≥ 1`, Tame Regime)**:
    Let `X₀ = E ∪ F_set` (`|E| = |F_set| = r + 1`) be a `(2r + 2)`-arc in tame characteristic
    (`(r! : F) ≠ 0`). If `x ∈ F_t` (vanishes on all `C` with `|C ∩ F_set| < t`), then `x`
    also vanishes on all `C` with `|C ∩ F_set| > r - t`. -/
theorem tame_mirror_vanishing_2r2 {r t : ℕ} (hr1 : 1 ≤ r)
    (hfac : ((Nat.factorial r : ℕ) : F) ≠ 0)
    {X₀ E : Finset X} (hE : E ⊆ X₀) (hX₀ : X₀.card = 2 * r + 2) (hEcard : E.card = r + 1)
    {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (hFt : ∀ C, C ⊆ X₀ → C.card = r → (C ∩ (X₀ \ E)).card < t → x C = 0) :
    ∀ C, C ⊆ X₀ → C.card = r → r - t < (C ∩ (X₀ \ E)).card → x C = 0 := by
  classical
  let Fset : Finset X := X₀ \ E
  have hFcard : Fset.card = r + 1 := by
    rw [card_sdiff_of_subset hE, hX₀, hEcard]; omega
  intro C hCsub hCcard hCgt
  -- Since |C ∩ Fset| ≤ r < r + 1 = |Fset|, pick w ∈ Fset \ C and set F' = insert w C
  have hCF_le : (C ∩ Fset).card ≤ r := (card_le_card inter_subset_left).trans (by omega)
  have hF_sdiff_pos : 0 < (Fset \ C).card := by
    have h1 : (Fset ∩ C).card + (Fset \ C).card = Fset.card := card_inter_add_card_sdiff Fset C
    rw [inter_comm] at h1; omega
  rcases card_pos.mp hF_sdiff_pos with ⟨w, hw⟩
  rcases mem_sdiff.mp hw with ⟨hwF, hwC⟩
  let F' : Finset X := insert w C
  let E' : Finset X := X₀ \ F'
  have hF'sub : F' ⊆ X₀ := insert_subset (sdiff_subset hwF) hCsub
  have hF'card : F'.card = r + 1 := by rw [card_insert_of_notMem hwC, hCcard]
  have hE'sub : E' ⊆ X₀ := sdiff_subset
  have hE'card : E'.card = r + 1 := by rw [card_sdiff_of_subset hF'sub, hX₀, hF'card]; omega
  -- Compute |E' ∩ Fset|: since F' ∩ Fset = insert w (C ∩ Fset), |F' ∩ Fset| = |C ∩ Fset| + 1,
  -- hence |E' ∩ Fset| = (r + 1) - (|C ∩ Fset| + 1) = r - |C ∩ Fset| < t!
  have hF'inter : (F' ∩ Fset).card = (C ∩ Fset).card + 1 := by
    have heq : F' ∩ Fset = insert w (C ∩ Fset) := by
      ext z; simp only [F', mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hz, hF⟩; exact Or.inl rfl; exact Or.inr ⟨hz, hF⟩
      · rintro (rfl | ⟨hz, hF⟩); exact ⟨Or.inl rfl, hwF⟩; exact ⟨Or.inr hz, hF⟩
    rw [heq, card_insert_of_notMem (fun h => hwC (mem_inter.mp h).1)]
  have hE'inter_lt : (E' ∩ Fset).card < t := by
    have hsplit : (F' ∩ Fset).card + (E' ∩ Fset).card = Fset.card := by
      have hU : (F' ∩ Fset) ∪ (E' ∩ Fset) = Fset := by
        rw [← union_inter_distrib_right, union_sdiff_of_subset hF'sub,
            inter_eq_right.mpr sdiff_subset]
      have hD : Disjoint (F' ∩ Fset) (E' ∩ Fset) :=
        disjoint_sdiff.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hD, hU]
    change r - t < (C ∩ Fset).card at hCgt
    omega
  -- Every r-subset D ⊆ E' has |D ∩ Fset| ≤ |E' ∩ Fset| < t, so x D = 0!
  have hzeroE' : ∀ D, D ⊆ E' → D.card = r → x D = 0 := by
    intro D hDE' hDcard
    have hDlt : (D ∩ Fset).card < t :=
      lt_of_le_of_lt (card_le_card (inter_subset_inter_right hDE')) hE'inter_lt
    exact hFt D (hDE'.trans hE'sub) hDcard hDlt
  have hcompl : X₀ \ E' = F' := Finset.sdiff_sdiff_eq_self hF'sub
  have hC_in_compl : C ⊆ X₀ \ E' := by rw [hcompl]; exact subset_insert w C
  exact tame_2r2_zero_on_half_implies_zero_on_complement hr1 hfac hE'sub hX₀ hE'card
    α hα_van hα_ne x hS hzeroE' C hC_in_compl hCcard

/-- **Corollary (Grade Filtration Termination `F_{⌊r/2⌋ + 1} = 0`, All `r ≥ 1`, Tame Regime)**:
    For any `(2r + 2)`-arc `X₀ = E ∪ F_set` with `(r! : F) ≠ 0`, any solution `x` of
    `StarTensorSystem 1 X₀ α x` vanishing on all `C` with `|C ∩ F_set| ≤ r / 2` is identically `0`. -/
theorem tame_grade_filtration_terminates {r : ℕ} (hr1 : 1 ≤ r)
    (hfac : ((Nat.factorial r : ℕ) : F) ≠ 0)
    {X₀ E : Finset X} (hE : E ⊆ X₀) (hX₀ : X₀.card = 2 * r + 2) (hEcard : E.card = r + 1)
    {v : X → (Fin (r + 1) → F)}
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hα_van : ∀ C, C ⊆ X₀ → C.card = r → ∀ c ∈ C, α C (v c) = 0)
    (hα_ne : ∀ C, C ⊆ X₀ → C.card = r → ∀ u ∈ X₀ \ C, α C (v u) ≠ 0)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (hvan : ∀ C, C ⊆ X₀ → C.card = r → (C ∩ (X₀ \ E)).card ≤ r / 2 → x C = 0) :
    ∀ C, C ⊆ X₀ → C.card = r → x C = 0 := by
  intro C hCsub hCcard
  by_cases hle : (C ∩ (X₀ \ E)).card ≤ r / 2
  · exact hvan C hCsub hCcard hle
  · have hFt : ∀ D, D ⊆ X₀ → D.card = r → (D ∩ (X₀ \ E)).card < r / 2 + 1 → x D = 0 :=
      fun D hDsub hDcard hlt => hvan D hDsub hDcard (Nat.lt_succ_iff.mp hlt)
    have hgt : r - (r / 2 + 1) < (C ∩ (X₀ \ E)).card := by omega
    exact tame_mirror_vanishing_2r2 hr1 hfac hE hX₀ hEcard α hα_van hα_ne x hS hFt C hCsub hCcard hgt

end TameParityComplementAndMirrorVanishing

/-! ### Section 2: Gale Self-Association Degree-2 Equivalence & Half-Exterior `2^r` Structure -/

section GaleSelfAssociationAndHalfExterior

variable {F : Type*} [Field F]

/-- **Theorem 2'.1 (Degree-2 Star Condition Forces Gale Self-Association, `char ≠ 2`)**:
    If `M` is skew-symmetric (`Mᵀ = -M`) and satisfies the degree-2 star equation
    `V * Mᵀ = V * diagonal μ`, then `(2 : F) ≠ 0` forces `V * diagonal μ * Vᵀ = 0`
    (i.e. `∑ i, μ i • (v_i ⊗ v_i) = 0`, Gale self-association). -/
theorem degree2_star_forces_gale_self_association {r N : ℕ}
    (h2 : (2 : F) ≠ 0)
    (V : Matrix (Fin (r + 1)) (Fin N) F)
    (M : Matrix (Fin N) (Fin N) F) (hM : Mᵀ = -M)
    (μ : Fin N → F) (hstar : V * Mᵀ = V * Matrix.diagonal μ) :
    V * Matrix.diagonal μ * Vᵀ = 0 := by
  have h1 : V * Matrix.diagonal μ * Vᵀ = V * Mᵀ * Vᵀ := by rw [← hstar]
  have hsym : (V * Matrix.diagonal μ * Vᵀ)ᵀ = V * Matrix.diagonal μ * Vᵀ := by
    simp [Matrix.mul_assoc]
  have hskew : (V * Mᵀ * Vᵀ)ᵀ = -(V * Mᵀ * Vᵀ) := by
    calc (V * Mᵀ * Vᵀ)ᵀ = V * M * Vᵀ := by simp [Matrix.mul_assoc]
      _ = V * (-Mᵀ) * Vᵀ := by rw [hM, neg_neg]
      _ = -(V * Mᵀ * Vᵀ) := by simp [Matrix.mul_assoc]
  have hneg : V * Matrix.diagonal μ * Vᵀ = -(V * Matrix.diagonal μ * Vᵀ) := by
    calc V * Matrix.diagonal μ * Vᵀ = (V * Matrix.diagonal μ * Vᵀ)ᵀ := hsym.symm
      _ = (V * Mᵀ * Vᵀ)ᵀ := by rw [h1]
      _ = -(V * Mᵀ * Vᵀ) := hskew
      _ = -(V * Matrix.diagonal μ * Vᵀ) := by rw [← h1]
  ext i j
  have hij : (V * Matrix.diagonal μ * Vᵀ) i j = -((V * Matrix.diagonal μ * Vᵀ) i j) :=
    congrFun (congrFun hneg i) j
  have h2mul : (2 : F) * (V * Matrix.diagonal μ * Vᵀ) i j = 0 := by
    linear_combination hij
  exact (mul_eq_zero.mp h2mul).resolve_left h2

/-- **Theorem 2'.2 (Explicit Skew-Symmetric Star 2-Form `M` for Gale Self-Associated `(2r+2)`-Arcs)**:
    Given `V = [I_{r+1} | A]` and diagonal weights `D₁, D₂` satisfying the Gale self-association
    equation `D₁ + A * D₂ * Aᵀ = 0`, the block skew-symmetric matrix
    `M = [[0, A * D₂], [-D₂ * Aᵀ, 0]]` satisfies `Mᵀ = -M` and `V * Mᵀ = -V * D`. -/
theorem gale_self_assoc_skew_matrix_spec {r : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    (d₁ d₂ : Fin (r + 1) → F)
    (hself : Matrix.diagonal d₁ + A * Matrix.diagonal d₂ * Aᵀ = 0) :
    let V : Matrix (Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) F :=
      Matrix.fromCols (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) A
    let D : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) F :=
      Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂)
    let M : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) F :=
      Matrix.fromBlocks 0 (A * Matrix.diagonal d₂) (-(Matrix.diagonal d₂ * Aᵀ)) 0
    Mᵀ = -M ∧ V * Mᵀ = -(V * D) := by
  intro V D M
  have hAD2_neg : A * Matrix.diagonal d₂ * Aᵀ = -Matrix.diagonal d₁ := by
    exact eq_neg_of_add_eq_zero_right hself
  constructor
  · ext i j
    cases i <;> cases j <;> simp [M, mul_comm]
  · ext i j
    cases j with
    | inl j1 =>
      have hLHS : (V * Mᵀ) i (Sum.inl j1) = (A * Matrix.diagonal d₂ * Aᵀ) i j1 := by
        simp only [V, M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          zero_add, Matrix.diagonal_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [Finset.sum_ite_eq']; ring
      have hRHS : (-(V * D)) i (Sum.inl j1) = (-Matrix.diagonal d₁) i j1 := by
        simp only [V, D, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, Matrix.one_apply, Matrix.diagonal_apply]
        by_cases h : i = j1 <;> simp [h]
      rw [hLHS, hRHS, hAD2_neg]
    | inr j2 =>
      simp [V, M, D, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- **Combinatorial Half-Exterior Dimension Identity (`2^r`)**:
    `∑_{k ∈ [0..r+1], k ≡ r (mod 2)} C(r + 1, k) = 2^r` for all `r : ℕ`. -/
theorem sum_choose_same_parity_eq_two_pow (r : ℕ) :
    ∑ k ∈ (Finset.range (r + 2)).filter (fun k => k % 2 = r % 2), Nat.choose (r + 1) k = 2 ^ r := by
  have hsum : ∑ k ∈ Finset.range (r + 2), Nat.choose (r + 1) k = 2 ^ (r + 1) :=
    Nat.sum_range_choose (r + 1)
  have halt : ∑ k ∈ Finset.range (r + 2), ((-1 : ℤ) ^ k * (Nat.choose (r + 1) k : ℤ)) = 0 := by
    simpa [mul_comm] using Int.alternating_sum_range_choose (n := r + 1)
  let evens := (Finset.range (r + 2)).filter (fun k => k % 2 = 0)
  let odds := (Finset.range (r + 2)).filter (fun k => k % 2 = 1)
  have hpart : evens ∪ odds = Finset.range (r + 2) := by
    ext k; simp only [evens, odds, mem_union, mem_filter, mem_range]; omega
  have hdisj : Disjoint evens odds := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hS : (∑ k ∈ evens, Nat.choose (r + 1) k) + (∑ k ∈ odds, Nat.choose (r + 1) k) = 2 ^ (r + 1) := by
    rw [← sum_union hdisj, hpart, hsum]
  have hA : ((∑ k ∈ evens, Nat.choose (r + 1) k : ℕ) : ℤ) -
      ((∑ k ∈ odds, Nat.choose (r + 1) k : ℕ) : ℤ) = 0 := by
    rw [← hpart, sum_union hdisj] at halt
    have hev : ∑ k ∈ evens, (-1 : ℤ) ^ k * (Nat.choose (r + 1) k : ℤ) =
        ((∑ k ∈ evens, Nat.choose (r + 1) k : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      have h2 : Even k := Nat.even_iff.mpr (mem_filter.mp hk).2
      rw [h2.neg_one_pow, one_mul]
    have hod : ∑ k ∈ odds, (-1 : ℤ) ^ k * (Nat.choose (r + 1) k : ℤ) =
        -((∑ k ∈ odds, Nat.choose (r + 1) k : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h2 : Odd k := Nat.odd_iff.mpr (mem_filter.mp hk).2
      rw [h2.neg_one_pow]; ring
    rw [hev, hod] at halt
    linarith
  have heq : ∑ k ∈ evens, Nat.choose (r + 1) k = ∑ k ∈ odds, Nat.choose (r + 1) k := by
    omega
  have hr2 : r % 2 = 0 ∨ r % 2 = 1 := by omega
  rcases hr2 with h0 | h1
  · have hfilt : (Finset.range (r + 2)).filter (fun k => k % 2 = r % 2) = evens := by
      simp [evens, h0]
    rw [hfilt]; rw [pow_succ] at hS; omega
  · have hfilt : (Finset.range (r + 2)).filter (fun k => k % 2 = r % 2) = odds := by
      simp [odds, h1]
    rw [hfilt]; rw [pow_succ] at hS; omega

end GaleSelfAssociationAndHalfExterior


/-! ### Section 3: Wild Schur Polynomial Theorem (All Primes `p`, All `d ≥ 1`) -/

section WildSchurPolynomialTheorem

open Polynomial

variable {F : Type*} [Field F]

/-- The stretched-staircase exponent sequence `μ(p)(i) = (i / (p - 1)) * p + (i % (p - 1))`
    skipping every integer congruent to `p - 1 (mod p)`. -/
def stretchedExp (p i : ℕ) : ℕ :=
  (i / (p - 1)) * p + (i % (p - 1))

/-- Every `n < (d + 1) * p` with `¬ (p ∣ n + 1)` is hit by `stretchedExp p` on
    `Fin ((d + 1) * (p - 1))`. -/
lemma exists_stretchedExp_eq {p d n : ℕ} (hp : 2 ≤ p)
    (hn : n < (d + 1) * p) (hndiv : ¬ p ∣ (n + 1)) :
    ∃ b : Fin ((d + 1) * (p - 1)), stretchedExp p b.val = n := by
  have hp0 : 0 < p := by omega
  have hp1 : 0 < p - 1 := by omega
  have hmod_lt : n % p < p - 1 := by
    have hlt : n % p < p := Nat.mod_lt n hp0
    by_contra hge
    have heq : n % p = p - 1 := by omega
    apply hndiv
    have hdiv := Nat.div_add_mod n p
    refine ⟨n / p + 1, ?_⟩
    have h1 : p * (n / p + 1) = p * (n / p) + p := by ring
    omega
  have hdiv_lt : n / p < d + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hb_lt : (n / p) * (p - 1) + (n % p) < (d + 1) * (p - 1) := by
    have h1 : (n / p + 1) * (p - 1) ≤ (d + 1) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) (by omega)
    have h2 : (n / p) * (p - 1) + (p - 1) = (n / p + 1) * (p - 1) := by ring
    omega
  refine ⟨⟨(n / p) * (p - 1) + (n % p), hb_lt⟩, ?_⟩
  dsimp only [stretchedExp]
  have hq : ((n / p) * (p - 1) + n % p) / (p - 1) = n / p := by
    rw [mul_comm (n / p) (p - 1), Nat.mul_add_div hp1, Nat.div_eq_of_lt hmod_lt, add_zero]
  have hr : ((n / p) * (p - 1) + n % p) % (p - 1) = n % p := by
    rw [mul_comm (n / p) (p - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
  rw [hq, hr, mul_comm (n / p) p, Nat.div_add_mod]

/-- `stretchedExp p` is strictly increasing (hence injective) for `2 ≤ p`. -/
lemma stretchedExp_strictMono {p : ℕ} (hp : 2 ≤ p) : StrictMono (stretchedExp p) := by
  intro i j hij
  have hp1 : 0 < p - 1 := by omega
  dsimp only [stretchedExp]
  have hi_mod : i % (p - 1) < p - 1 := Nat.mod_lt i hp1
  have hj_mod : j % (p - 1) < p - 1 := Nat.mod_lt j hp1
  have hdiv_le : i / (p - 1) ≤ j / (p - 1) := Nat.div_le_div_right hij.le
  by_cases hdiv_eq : i / (p - 1) = j / (p - 1)
  · have hi := Nat.div_add_mod i (p - 1)
    have hj := Nat.div_add_mod j (p - 1)
    rw [hdiv_eq] at hi ⊢
    omega
  · have hdiv_lt : i / (p - 1) + 1 ≤ j / (p - 1) := by omega
    have hmul : (i / (p - 1) + 1) * p ≤ (j / (p - 1)) * p := Nat.mul_le_mul_right p hdiv_lt
    have : (i / (p - 1)) * p + p = (i / (p - 1) + 1) * p := by ring
    omega

/-- The generalized Vandermonde matrix with stretched-staircase exponents `stretchedExp p`. -/
def wildVandermonde {M : ℕ} (p : ℕ) (u : Fin M → F) : Matrix (Fin M) (Fin M) F :=
  Matrix.of fun a b => (u a) ^ (stretchedExp p b.val)

/-- The wild Schur polynomial `s_{λ(d,p)}(u) = det(wildVandermonde p u) / det(vandermonde u)`. -/
noncomputable def wildSchur {M : ℕ} (p : ℕ) (u : Fin M → F) : F :=
  (wildVandermonde p u).det / (Matrix.vandermonde u).det

/-- Derivative of `P(T) = ∏ a, (T - t a)` evaluated at `t j` equals `∏_{i ≠ j} (t j - t i)`. -/
lemma derivative_nodalPoly_eval {n : ℕ} (t : Fin n → F) (j : Fin n) :
    (Polynomial.derivative (∏ a : Fin n, (Polynomial.X - Polynomial.C (t a)))).eval (t j) =
    ∏ i ∈ Finset.univ.erase j, (t j - t i) := by
  classical
  have hsplit : (∏ a : Fin n, (Polynomial.X - Polynomial.C (t a))) =
      (Polynomial.X - Polynomial.C (t j)) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (t i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  rw [hsplit, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul]
  simp [Polynomial.eval_prod]

/-- Vandermonde–nodal-derivative identity:
    `(-1)^j * (∏_{i ≠ j} (t j - t i)) * det(vandermonde (t ∘ j.succAbove)) = (-1)^M * det(vandermonde t)`. -/
lemma neg_one_pow_mul_nodal_deriv_mul_vandermonde {M : ℕ} (t : Fin (M + 1) → F) (j : Fin (M + 1)) :
    (-1 : F) ^ (j : ℕ) * (∏ i ∈ Finset.univ.erase j, (t j - t i)) *
      (Matrix.vandermonde (t ∘ j.succAbove)).det =
    (-1 : F) ^ M * (Matrix.vandermonde t).det := by
  classical
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
  -- Decompose the product over all pairs (u, v) with u < v into:
  -- (1) pairs not containing j, (2) pairs (u, j) with u < j, (3) pairs (j, v) with j < v.
  let P_all : Finset (Fin (M + 1) × Fin (M + 1)) :=
    Finset.univ.filter (fun p => p.1 < p.2)
  have hdet_all : ∏ i : Fin (M + 1), ∏ k ∈ Finset.Ioi i, (t k - t i) =
      ∏ p ∈ P_all, (t p.2 - t p.1) := by
    rw [← Finset.prod_sigma Finset.univ (fun i : Fin (M + 1) => Finset.Ioi i) (fun s => t s.2 - t s.1)]
    refine Finset.prod_nbij'
      (fun s : Σ _ : Fin (M + 1), Fin (M + 1) => (s.1, s.2))
      (fun p : Fin (M + 1) × Fin (M + 1) => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_sigma.mp hs with ⟨_, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp h2⟩
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  let P_sub : Finset (Fin M × Fin M) := Finset.univ.filter (fun p => p.1 < p.2)
  have hdet_sub : ∏ i : Fin M, ∏ k ∈ Finset.Ioi i, ((t ∘ j.succAbove) k - (t ∘ j.succAbove) i) =
      ∏ p ∈ P_sub, (t (j.succAbove p.2) - t (j.succAbove p.1)) := by
    simp only [Function.comp_apply]
    rw [← Finset.prod_sigma Finset.univ (fun i : Fin M => Finset.Ioi i) (fun s => t (j.succAbove s.2) - t (j.succAbove s.1))]
    refine Finset.prod_nbij'
      (fun s : Σ _ : Fin M, Fin M => (s.1, s.2))
      (fun p : Fin M × Fin M => ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_sigma.mp hs with ⟨_, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp h2⟩
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  rw [hdet_all, hdet_sub]
  -- Partition P_all into P_noj, P_ltj, P_gtj
  let P_noj := P_all.filter (fun p => p.1 ≠ j ∧ p.2 ≠ j)
  let P_ltj := P_all.filter (fun p => p.2 = j)
  let P_gtj := P_all.filter (fun p => p.1 = j)
  have hpart : P_all = P_noj ∪ (P_ltj ∪ P_gtj) := by
    ext ⟨u, v⟩
    simp only [P_all, P_noj, P_ltj, P_gtj, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro huv
      by_cases hu : u = j
      · exact Or.inr (Or.inr ⟨huv, hu⟩)
      · by_cases hv : v = j
        · exact Or.inr (Or.inl ⟨huv, hv⟩)
        · exact Or.inl ⟨huv, hu, hv⟩
    · rintro (⟨huv, _⟩ | ⟨huv, _⟩ | ⟨huv, _⟩) <;> exact huv
  have hdisj1 : Disjoint P_noj (P_ltj ∪ P_gtj) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    rcases (mem_filter.mp h1).2 with ⟨hu, hv⟩
    rcases mem_union.mp h2 with h2a | h2b
    · exact hv (mem_filter.mp h2a).2
    · exact hu (mem_filter.mp h2b).2
  have hdisj2 : Disjoint P_ltj P_gtj := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have huv : u < v := (mem_filter.mp (mem_filter.mp h1).1).2
    have hv : v = j := (mem_filter.mp h1).2
    have hu : u = j := (mem_filter.mp h2).2
    omega
  rw [hpart, prod_union hdisj1, prod_union hdisj2]
  -- 1) P_noj matches P_sub via succAbove
  have hnoj : ∏ p ∈ P_noj, (t p.2 - t p.1) =
      ∏ p ∈ P_sub, (t (j.succAbove p.2) - t (j.succAbove p.1)) := by
    symm
    refine Finset.prod_nbij (fun p => (j.succAbove p.1, j.succAbove p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩,
        Fin.succAbove_ne j p.1, Fin.succAbove_ne j p.2⟩
    · intro p1 _ p2 _ heq
      have h1 : j.succAbove p1.1 = j.succAbove p2.1 := congrArg Prod.fst heq
      have h2 : j.succAbove p1.2 = j.succAbove p2.2 := congrArg Prod.snd heq
      exact Prod.ext (Fin.succAbove_right_injective h1) (Fin.succAbove_right_injective h2)
    · intro ⟨u, v⟩ huv
      rcases mem_filter.mp huv with ⟨huv', hu, hv⟩
      have hlt : u < v := (mem_filter.mp huv').2
      rcases Fin.exists_succAbove_eq hu with ⟨u', rfl⟩
      rcases Fin.exists_succAbove_eq hv with ⟨v', rfl⟩
      refine ⟨(u', v'), mem_filter.mpr ⟨mem_univ _, Fin.succAbove_lt_succAbove_iff.mp hlt⟩, rfl⟩
    · intro _ _; rfl
  -- 2) Split Finset.univ.erase j into Iio j and Ioi j
  have herase_split : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
    ext i; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have herase_disj : Disjoint (Finset.Iio j) (Finset.Ioi j) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := mem_Iio.mp h1; have := mem_Ioi.mp h2; exact lt_asymm ‹i < j› ‹j < i›
  rw [herase_split, prod_union herase_disj]
  -- 3) P_ltj matches Iio j
  have hltj : ∏ p ∈ P_ltj, (t p.2 - t p.1) = ∏ i ∈ Finset.Iio j, (t j - t i) := by
    refine Finset.prod_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      rcases mem_filter.mp h with ⟨h1, rfl⟩
      exact mem_Iio.mpr (mem_filter.mp h1).2
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      have hv1 : v1 = j := (mem_filter.mp h1).2
      have hv2 : v2 = j := (mem_filter.mp h2).2
      exact Prod.ext heq (hv1.trans hv2.symm)
    · intro i hi
      exact ⟨(i, j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_Iio.mp hi⟩, rfl⟩, rfl⟩
    · intro ⟨u, v⟩ h
      have hv : v = j := (mem_filter.mp h).2
      simp [hv]
  -- 4) P_gtj matches (-1)^(M - j) * ∏_{i ∈ Ioi j} (t j - t i)
  have hgtj : ∏ p ∈ P_gtj, (t p.2 - t p.1) =
      (-1 : F) ^ (M - (j : ℕ)) * ∏ i ∈ Finset.Ioi j, (t j - t i) := by
    have h1 : ∏ p ∈ P_gtj, (t p.2 - t p.1) = ∏ i ∈ Finset.Ioi j, (t i - t j) := by
      refine Finset.prod_nbij (fun p => p.2) ?_ ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        rcases mem_filter.mp h with ⟨h1, rfl⟩
        exact mem_Ioi.mpr (mem_filter.mp h1).2
      · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
        have hu1 : u1 = j := (mem_filter.mp h1).2
        have hu2 : u2 = j := (mem_filter.mp h2).2
        exact Prod.ext (hu1.trans hu2.symm) heq
      · intro i hi
        exact ⟨(j, i), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_Ioi.mp hi⟩, rfl⟩, rfl⟩
      · intro ⟨u, v⟩ h
        have hu : u = j := (mem_filter.mp h).2
        simp [hu]
    rw [h1]
    have hcard : (Finset.Ioi j).card = M - (j : ℕ) := by
      rw [Fin.card_Ioi]
      omega
    calc ∏ i ∈ Finset.Ioi j, (t i - t j)
        = ∏ i ∈ Finset.Ioi j, ((-1 : F) * (t j - t i)) := by
          refine Finset.prod_congr rfl fun i _ => by ring
      _ = (-1 : F) ^ (Finset.Ioi j).card * ∏ i ∈ Finset.Ioi j, (t j - t i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (-1 : F) ^ (M - (j : ℕ)) * ∏ i ∈ Finset.Ioi j, (t j - t i) := by rw [hcard]
  rw [hnoj, hltj, hgtj]
  have hpow : (-1 : F) ^ M * (-1 : F) ^ (M - (j : ℕ)) = (-1 : F) ^ (j : ℕ) := by
    rw [← pow_add]
    have hjle : (j : ℕ) ≤ M := Nat.lt_succ_iff.mp j.isLt
    have h2 : M + (M - (j : ℕ)) = (j : ℕ) + 2 * (M - (j : ℕ)) := by omega
    rw [h2, pow_add, pow_mul]
    simp
  calc (-1 : F) ^ (j : ℕ) * ((∏ i ∈ Finset.Iio j, (t j - t i)) * ∏ i ∈ Finset.Ioi j, (t j - t i)) *
          ∏ p ∈ P_sub, (t (j.succAbove p.2) - t (j.succAbove p.1))
      = ((-1 : F) ^ M * (-1 : F) ^ (M - (j : ℕ))) *
          ((∏ i ∈ Finset.Iio j, (t j - t i)) * ∏ i ∈ Finset.Ioi j, (t j - t i)) *
          ∏ p ∈ P_sub, (t (j.succAbove p.2) - t (j.succAbove p.1)) := by rw [hpow]
    _ = (-1 : F) ^ M *
          ((∏ p ∈ P_sub, (t (j.succAbove p.2) - t (j.succAbove p.1))) *
          ((∏ i ∈ Finset.Iio j, (t j - t i)) *
          ((-1 : F) ^ (M - (j : ℕ)) * ∏ i ∈ Finset.Ioi j, (t j - t i)))) := by ring

/-- **Theorem 3 (Wild Schur Polynomial Theorem, All Primes `p`, All `d ≥ 1`)**:
    Over any field `F` of prime characteristic `p`, for any `d : ℕ` and any injective
    evaluation vector `t : Fin ((d + 1) * (p - 1) + 1) → F`, the wild Schur weights
    `wildSchur p (t ∘ j.succAbove)` satisfy the degree-`d` Lagrange star-tensor equations:
    `∑ j, (t j)^m * wildSchur p (t ∘ j.succAbove) = 0` for every `m ≤ d`. -/
theorem wild_schur_sum_eq_zero {p : ℕ} (hp : p.Prime) [CharP F p] (d : ℕ)
    (t : Fin ((d + 1) * (p - 1) + 1) → F) (ht : Function.Injective t)
    {m : ℕ} (hm : m ≤ d) :
    ∑ j : Fin ((d + 1) * (p - 1) + 1),
      (t j) ^ m * wildSchur p (t ∘ j.succAbove) = 0 := by
  classical
  let M : ℕ := (d + 1) * (p - 1)
  have hp2 : 2 ≤ p := hp.two_le
  -- Define nodal polynomial P(T) = ∏ a, (T - t a) and R(T) = T^m * P(T)
  let P : F[X] := ∏ a : Fin (M + 1), (Polynomial.X - Polynomial.C (t a))
  let R : F[X] := Polynomial.X ^ m * P
  -- 1. Evaluate R'(t a) = (t a)^m * P'(t a)
  have hR'_eval : ∀ a : Fin (M + 1),
      (Polynomial.derivative R).eval (t a) = (t a) ^ m * (Polynomial.derivative P).eval (t a) := by
    intro a
    have hPa : P.eval (t a) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    simp [R, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hPa]
  -- 2. Degree bound: natDegree R ≤ M + 1 + d = (d + 1) * p
  have hP_deg : P.natDegree ≤ M + 1 := by
    calc P.natDegree
        ≤ ∑ a : Fin (M + 1), (Polynomial.X - Polynomial.C (t a)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _a : Fin (M + 1), 1 := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      _ = M + 1 := by simp
  have hR_deg : R.natDegree ≤ (d + 1) * p := by
    have h1 : R.natDegree ≤ m + P.natDegree :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    have hMp : M + 1 + d = (d + 1) * p := by
      dsimp only [M]
      have : (d + 1) * (p - 1) + (d + 1) = (d + 1) * p := by
        rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    omega
  -- 3. Expand R'(t a) as a linear combination of (t a)^(stretchedExp p b)
  let c : Fin M → F := fun b => (Polynomial.derivative R).coeff (stretchedExp p b.val)
  have hR'_lincomb : ∀ a : Fin (M + 1),
      (Polynomial.derivative R).eval (t a) =
      ∑ b : Fin M, c b * (t a) ^ (stretchedExp p b.val) := by
    intro a
    rw [Polynomial.eval_eq_sum_range' (n := (d + 1) * p)]
    · -- Every term n in range ((d+1)*p) with p ∣ n + 1 has coeff (derivative R) n = 0
      have hzero_div : ∀ n ∈ Finset.range ((d + 1) * p), p ∣ (n + 1) →
          (Polynomial.derivative R).coeff n * (t a) ^ n = 0 := by
        intro n _ hdiv
        rw [Polynomial.coeff_derivative]
        have hcast : ((n + 1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (n + 1)).mpr hdiv
        have hcast' : (n : F) + 1 = 0 := by exact_mod_cast hcast
        simp [hcast']
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((d + 1) * p)) (fun n => p ∣ n + 1)]
      have h1 : ∑ n ∈ (Finset.range ((d + 1) * p)).filter (fun n => p ∣ n + 1),
          (Polynomial.derivative R).coeff n * (t a) ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => hzero_div n (mem_filter.mp hn).1 (mem_filter.mp hn).2
      rw [h1, zero_add]
      symm
      refine Finset.sum_nbij (fun b : Fin M => stretchedExp p b.val) ?_ ?_ ?_ ?_
      · intro b _
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
        · have hb : b.val < (d + 1) * (p - 1) := b.isLt
          have hdiv : b.val / (p - 1) < d + 1 :=
            Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod : b.val % (p - 1) < p - 1 := Nat.mod_lt b.val (by omega)
          dsimp only [stretchedExp]
          have hmul : (b.val / (p - 1) + 1) * p ≤ (d + 1) * p :=
            Nat.mul_le_mul_right p (by omega)
          have : (b.val / (p - 1)) * p + p = (b.val / (p - 1) + 1) * p := by ring
          omega
        · intro hdiv
          have hmod : b.val % (p - 1) < p - 1 := Nat.mod_lt b.val (by omega)
          have hrem : (stretchedExp p b.val + 1) % p = b.val % (p - 1) + 1 := by
            dsimp only [stretchedExp]
            rw [add_assoc, mul_comm _ p, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have h0 : (stretchedExp p b.val + 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
          omega
      · intro b1 _ b2 _ heq
        exact Fin.ext ((stretchedExp_strictMono hp2).injective heq)
      · intro n hn
        rcases mem_filter.mp hn with ⟨hnr, hndiv⟩
        rcases exists_stretchedExp_eq hp2 (mem_range.mp hnr) hndiv with ⟨b, hb⟩
        exact ⟨b, Finset.mem_univ b, hb⟩
      · intro _ _; rfl
    · -- natDegree (derivative R) < (d + 1) * p
      by_cases hR0 : R.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hR0, Polynomial.derivative_C, Polynomial.natDegree_zero]
        have : 0 < (d + 1) * p := Nat.mul_pos (Nat.succ_pos d) (by omega)
        exact this
      · have hlt : (Polynomial.derivative R).natDegree < R.natDegree :=
          Polynomial.natDegree_derivative_lt hR0
        omega
  -- 4. Build the (M + 1) × (M + 1) matrix B whose col 0 is R'(t a) and cols 1..M are (t a)^(stretchedExp p b)
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) F :=
    Matrix.of fun a col =>
      Fin.cases ((t a) ^ m * (Polynomial.derivative P).eval (t a))
        (fun b => (t a) ^ (stretchedExp p b.val)) col
  -- det B = 0 because column 0 is a linear combination of columns 1..M!
  have hB_det : B.det = 0 := by
    let v : Fin (M + 1) → F := Fin.cases (-1 : F) c
    have hv0 : v 0 ≠ 0 := by simp [v]
    have hBv : B.mulVec v = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, v, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
      rw [← hR'_eval a, hR'_lincomb a]
      have hcomm : ∑ i : Fin M, (t a) ^ stretchedExp p i.val * c i =
          ∑ i : Fin M, c i * (t a) ^ stretchedExp p i.val :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]
      ring
    by_contra hdet
    have hinj : Function.Injective B.mulVec := by
      intro x y hxy
      have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
      have h1 : B⁻¹ *ᵥ (B *ᵥ x) = B⁻¹ *ᵥ (B *ᵥ y) := congrArg (B⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
    have hvzero : v = 0 := hinj (by rw [hBv, Matrix.mulVec_zero])
    exact hv0 (by rw [hvzero]; rfl)
  -- 5. Laplace expansion of B.det along column 0
  have hlaplace :
      ∑ j : Fin (M + 1), (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
        (wildVandermonde p (t ∘ j.succAbove)).det = 0 := by
    rw [Matrix.det_succ_column_zero] at hB_det
    refine Eq.trans ?_ hB_det
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : B.submatrix j.succAbove Fin.succ = wildVandermonde p (t ∘ j.succAbove) := by
      ext a b; rfl
    simp only [B, Matrix.of_apply, Fin.cases_zero, hsub, mul_assoc]
  -- 6. Factor out (-1)^M * det(vandermonde t) using the Vandermonde–nodal-derivative identity
  have hfactor :
      (-1 : F) ^ M * (Matrix.vandermonde t).det *
        ∑ j : Fin (M + 1), (t j) ^ m * wildSchur p (t ∘ j.succAbove) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hlaplace
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvan_sub_ne : (Matrix.vandermonde (t ∘ j.succAbove)).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      exact ht.comp (Fin.succAbove_right_injective)
    have hws : wildSchur p (t ∘ j.succAbove) * (Matrix.vandermonde (t ∘ j.succAbove)).det =
        (wildVandermonde p (t ∘ j.succAbove)).det := by
      dsimp only [wildSchur]
      exact div_mul_cancel₀ _ hvan_sub_ne
    have hnodal := neg_one_pow_mul_nodal_deriv_mul_vandermonde t j
    rw [← derivative_nodalPoly_eval t j] at hnodal
    calc (-1 : F) ^ M * (Matrix.vandermonde t).det * ((t j) ^ m * wildSchur p (t ∘ j.succAbove))
        = ((-1 : F) ^ M * (Matrix.vandermonde t).det) * ((t j) ^ m * wildSchur p (t ∘ j.succAbove)) := by ring
      _ = ((-1 : F) ^ (j : ℕ) * (Polynomial.derivative P).eval (t j) *
            (Matrix.vandermonde (t ∘ j.succAbove)).det) *
            ((t j) ^ m * wildSchur p (t ∘ j.succAbove)) := by rw [← hnodal]
      _ = (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
            (wildSchur p (t ∘ j.succAbove) * (Matrix.vandermonde (t ∘ j.succAbove)).det) := by ring
      _ = (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
            (wildVandermonde p (t ∘ j.succAbove)).det := by rw [hws]
  have hvan_ne : (Matrix.vandermonde t).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  have hcoeff_ne : (-1 : F) ^ M * (Matrix.vandermonde t).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero M (by norm_num)) hvan_ne
  exact (mul_eq_zero.mp hfactor).resolve_left hcoeff_ne

end WildSchurPolynomialTheorem


/-! ### Section 4: Universal Vandermonde Upper Bound & Complete Characteristic-2 Classification -/

section UniversalUpperBoundAndChar2Classification

variable {F : Type*} [Field F]

/-- The type of `r`-element subsets of `Fin N`. -/
abbrev RSubset (N r : ℕ) := {C : Finset (Fin N) // C.card = r}

/-- Evaluate a function on `RSubset N r` at an arbitrary `Finset (Fin N)`, returning `0` if
    its cardinality is not `r`. -/
def evalRSubset {N r : ℕ} (y : RSubset N r → F) (C : Finset (Fin N)) : F :=
  if h : C.card = r then y ⟨C, h⟩ else 0

lemma evalRSubset_add {N r : ℕ} (y₁ y₂ : RSubset N r → F) (C : Finset (Fin N)) :
    evalRSubset (y₁ + y₂) C = evalRSubset y₁ C + evalRSubset y₂ C := by
  dsimp only [evalRSubset]
  split_ifs <;> simp

lemma evalRSubset_smul {N r : ℕ} (c : F) (y : RSubset N r → F) (C : Finset (Fin N)) :
    evalRSubset (c • y) C = c * evalRSubset y C := by
  dsimp only [evalRSubset]
  split_ifs <;> simp

/-- The degree-`d` Lagrange star-tensor solution space `S_d^{Lag}(t)` on `r`-subsets of `Fin N`. -/
def LagrangeStarSubspace {N : ℕ} (d r : ℕ) (t : Fin N → F) :
    Submodule F (RSubset N r → F) where
  carrier := {y | ∀ A : Finset (Fin N), A.card = r - 1 → ∀ m ≤ d,
    ∑ j ∈ Finset.univ \ A, (t j) ^ m * evalRSubset y (insert j A) = 0}
  add_mem' {y₁ y₂} h₁ h₂ A hA m hm := by
    simp_rw [evalRSubset_add, mul_add, Finset.sum_add_distrib, h₁ A hA m hm, h₂ A hA m hm, add_zero]
  zero_mem' A _ m _ := by
    refine Finset.sum_eq_zero fun j _ => ?_
    dsimp only [evalRSubset]
    split_ifs <;> simp
  smul_mem' c {y} hy A hA m hm := by
    have : ∀ j ∈ Finset.univ \ A,
        (t j) ^ m * evalRSubset (c • y) (insert j A) =
        c * ((t j) ^ m * evalRSubset y (insert j A)) := fun j _ => by
      rw [evalRSubset_smul]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hy A hA m hm, mul_zero]

/-- **Vandermonde Uniqueness Lemma**: If `S ⊆ Fin N` has `|S| ≤ d + 1` and `t : Fin N → F` is
    injective, then `∑ j ∈ S, (t j)^m * f j = 0` for all `m ≤ d` forces `f j = 0` for all `j ∈ S`. -/
lemma vandermonde_sum_eq_zero_imp_zero {N d : ℕ} (t : Fin N → F) (ht : Function.Injective t)
    (S : Finset (Fin N)) (hScard : S.card ≤ d + 1) (f : Fin N → F)
    (hsum : ∀ m ≤ d, ∑ j ∈ S, (t j) ^ m * f j = 0) :
    ∀ j ∈ S, f j = 0 := by
  classical
  let k := S.card
  let e : Fin k ↪o Fin N := S.orderEmbOfFin rfl
  let V : Matrix (Fin k) (Fin k) F := (Matrix.vandermonde (fun i : Fin k => t (e i)))ᵀ
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact ht.comp e.injective
  have hVmul : V.mulVec (fun i : Fin k => f (e i)) = 0 := by
    ext m
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hm : m.val ≤ d := by omega
    have hreidx : ∑ i : Fin k, (t (e i)) ^ m.val * f (e i) = ∑ j ∈ S, (t j) ^ m.val * f j := by
      refine Finset.sum_nbij (fun i : Fin k => e i) ?_ ?_ ?_ ?_
      · intro i _; exact S.orderEmbOfFin_mem rfl i
      · intro i1 _ i2 _ heq; exact e.injective heq
      · intro j hj
        have hrange : Set.range e = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S rfl
        have hj' : j ∈ Set.range e := hrange.symm ▸ hj
        rcases hj' with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro _ _; rfl
    rw [hreidx]
    exact hsum m.val hm
  have hzero_vec : (fun i : Fin k => f (e i)) = 0 := by
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
    have h1 := congrArg (V⁻¹ *ᵥ ·) hVmul
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
  intro j hj
  have hrange : Set.range e = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S rfl
  rcases (hrange.symm ▸ hj : j ∈ Set.range e) with ⟨i, rfl⟩
  exact congrFun hzero_vec i

/-- The canonical prefix `T₀ = {0, ..., d} ⊆ Fin N` of size `d + 1` (for `d + 1 ≤ N`). -/
def prefixSet (N d : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => i.val < d + 1)

lemma card_prefixSet {N d : ℕ} (hdN : d + 1 ≤ N) : (prefixSet N d).card = d + 1 := by
  have hbij : (prefixSet N d).card = (Finset.univ : Finset (Fin (d + 1))).card := by
    symm
    refine Finset.card_nbij (fun i : Fin (d + 1) => Fin.castLE hdN i) ?_ ?_ ?_
    · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.isLt⟩
    · intro i1 _ i2 _ heq; exact Fin.castLE_injective hdN heq
    · intro j hj
      have hjlt : j.val < d + 1 := (mem_filter.mp hj).2
      exact ⟨⟨j.val, hjlt⟩, mem_univ _, Fin.ext rfl⟩
  simpa using hbij

/-- Restriction map from `LagrangeStarSubspace d r t` to `r`-subsets disjoint from `prefixSet N d`. -/
def lagrangeRestr {N d r : ℕ} (t : Fin N → F) :
    LagrangeStarSubspace d r t →ₗ[F] ({C : RSubset N r // Disjoint C.val (prefixSet N d)} → F) where
  toFun y C := y.val C.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Key Injectivity Theorem**: Over ANY field `F`, for ANY injective `t : Fin N → F` and
    `1 ≤ r`, `d + 1 ≤ N`, the restriction map `lagrangeRestr t` is injective! -/
theorem lagrangeRestr_injective {N d r : ℕ} (hr1 : 1 ≤ r) (hdN : d + 1 ≤ N)
    (t : Fin N → F) (ht : Function.Injective t) :
    Function.Injective (lagrangeRestr (d := d) (r := r) t) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  have hdisj0 : ∀ C : RSubset N r, Disjoint C.val (prefixSet N d) → y.val C = 0 := by
    intro C hC
    exact congrFun (LinearMap.mem_ker.mp hy) ⟨C, hC⟩
  have hind : ∀ s : ℕ, ∀ C : RSubset N r, (C.val ∩ prefixSet N d).card = s → y.val C = 0 := by
    intro s
    induction s with
    | zero =>
      intro C hC0
      apply hdisj0 C
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp hC0
    | succ k ih =>
      intro C hCk1
      have hpos : 0 < (C.val ∩ prefixSet N d).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rcases mem_inter.mp hu with ⟨huC, huT⟩
      let A : Finset (Fin N) := C.val.erase u
      have hAcard : A.card = r - 1 := by rw [card_erase_of_mem huC, C.property]
      have hATcard : (A ∩ prefixSet N d).card = k := by
        have heq : A ∩ prefixSet N d = (C.val ∩ prefixSet N d).erase u := by
          ext z; simp only [A, mem_inter, mem_erase]; tauto
        rw [heq, card_erase_of_mem hu, hCk1]; omega
      have hSsub : prefixSet N d \ A ⊆ Finset.univ \ A := sdiff_subset_sdiff (subset_univ _) subset_rfl
      have hsum_T : ∀ m ≤ d,
          ∑ j ∈ prefixSet N d \ A, (t j) ^ m * evalRSubset y.val (insert j A) = 0 := by
        intro m hm
        have hfull := y.property A hAcard m hm
        rw [← Finset.sum_sdiff hSsub] at hfull
        have hout : ∑ j ∈ (Finset.univ \ A) \ (prefixSet N d \ A),
            (t j) ^ m * evalRSubset y.val (insert j A) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rcases mem_sdiff.mp hj with ⟨hj1, hj2⟩
          have hjA : j ∉ A := (mem_sdiff.mp hj1).2
          have hjT : j ∉ prefixSet N d := fun h => hj2 (mem_sdiff.mpr ⟨h, hjA⟩)
          have hins_card : (insert j A).card = r := by rw [card_insert_of_notMem hjA, hAcard]; omega
          have hins_inter : ((insert j A) ∩ prefixSet N d).card = k := by
            have heq : insert j A ∩ prefixSet N d = A ∩ prefixSet N d := by
              ext z; simp only [mem_inter, mem_insert]
              constructor
              · rintro ⟨rfl | hz, hT⟩
                · exact absurd hT hjT
                · exact ⟨hz, hT⟩
              · rintro ⟨hz, hT⟩; exact ⟨Or.inr hz, hT⟩
            rw [heq, hATcard]
          have hy0 : y.val ⟨insert j A, hins_card⟩ = 0 := ih ⟨insert j A, hins_card⟩ hins_inter
          simp [evalRSubset, hins_card, hy0]
        rw [hout, zero_add] at hfull
        exact hfull
      have hTA_card : (prefixSet N d \ A).card ≤ d + 1 :=
        (card_le_card sdiff_subset).trans (by rw [card_prefixSet hdN])
      have hvan := vandermonde_sum_eq_zero_imp_zero t ht (prefixSet N d \ A) hTA_card
        (fun j => evalRSubset y.val (insert j A)) hsum_T
      have huTA : u ∈ prefixSet N d \ A := mem_sdiff.mpr ⟨huT, notMem_erase u C.val⟩
      have hzero_u := hvan u huTA
      have hins_u : insert u A = C.val := insert_erase huC
      rw [hins_u] at hzero_u
      dsimp only [evalRSubset] at hzero_u
      simp [C.property] at hzero_u
      exact hzero_u
  ext C
  exact hind (C.val ∩ prefixSet N d).card C rfl

/-- Cardinality of `r`-subsets of `Fin N` disjoint from `prefixSet N d` is `C(N - (d + 1), r)`. -/
lemma card_disjRSubset {N d r : ℕ} (hdN : d + 1 ≤ N) :
    Fintype.card {C : RSubset N r // Disjoint C.val (prefixSet N d)} =
    Nat.choose (N - (d + 1)) r := by
  classical
  let U : Finset (Fin N) := Finset.univ \ prefixSet N d
  have hUcard : U.card = N - (d + 1) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_prefixSet hdN]
  have heq : Fintype.card {C : RSubset N r // Disjoint C.val (prefixSet N d)} =
      (U.powersetCard r).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun C => ⟨C.val.val, mem_powersetCard.mpr ⟨?_, C.val.property⟩⟩
        invFun := fun C => ⟨⟨C.val, (mem_powersetCard.mp C.property).2⟩, ?_⟩
        left_inv := fun C => by rfl
        right_inv := fun C => by rfl }
    · intro x hx
      exact mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp C.property hx⟩
    · rw [Finset.disjoint_left]
      intro x hx
      exact (mem_sdiff.mp ((mem_powersetCard.mp C.property).1 hx)).2
  rw [heq, card_powersetCard, hUcard]

/-- **Theorem 3'-C1 (Universal Vandermonde Upper Bound, All Fields `F`, All `r, d, N`)**:
    For ANY field `F`, ANY `1 ≤ r`, `d + 1 ≤ N`, and ANY injective `t : Fin N → F`,
    `Module.finrank F (LagrangeStarSubspace d r t) ≤ Nat.choose (N - (d + 1)) r`. -/
theorem lagrange_star_finrank_le {N d r : ℕ} (hr1 : 1 ≤ r) (hdN : d + 1 ≤ N)
    (t : Fin N → F) (ht : Function.Injective t) :
    Module.finrank F (LagrangeStarSubspace d r t) ≤ Nat.choose (N - (d + 1)) r := by
  have hinj := lagrangeRestr_injective hr1 hdN t ht
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one, card_disjRSubset hdN] at hle
  exact hle

/-- In characteristic 2, `wildSchur 2 u = (Matrix.vandermonde u).det`. -/
lemma wildSchur_char2 [CharP F 2] {M : ℕ} (u : Fin M → F) (hu : Function.Injective u) :
    wildSchur 2 u = (Matrix.vandermonde u).det := by
  have hmat : wildVandermonde 2 u = Matrix.vandermonde (fun a => (u a) ^ 2) := by
    ext a b
    have hexp : stretchedExp 2 b.val = 2 * b.val := by
      dsimp only [stretchedExp]
      have h1 : 2 - 1 = 1 := rfl
      rw [h1, Nat.div_one, Nat.mod_one, add_zero, mul_comm]
    simp only [wildVandermonde, Matrix.of_apply, Matrix.vandermonde_apply, hexp, pow_mul]
  have hdet : (wildVandermonde 2 u).det = ((Matrix.vandermonde u).det) ^ 2 := by
    rw [hmat, Matrix.det_vandermonde, Matrix.det_vandermonde]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have hsq : (u k - u i) ^ 2 = u k ^ 2 - u i ^ 2 := by
      calc (u k - u i) ^ 2 = u k ^ 2 - (2 : F) * u k * u i + u i ^ 2 := by ring
        _ = u k ^ 2 + u i ^ 2 := by rw [h2]; ring
        _ = u k ^ 2 - u i ^ 2 + (2 : F) * u i ^ 2 := by ring
        _ = u k ^ 2 - u i ^ 2 := by rw [h2]; ring
    exact hsq.symm
  have hne : (Matrix.vandermonde u).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hu
  dsimp only [wildSchur]
  rw [hdet, sq, mul_div_cancel_right₀ _ hne]

/-- Vandermonde determinant evaluated on the ordered elements of a `Finset (Fin N)`. -/
def finsetVandermonde {N : ℕ} (t : Fin N → F) (S : Finset (Fin N)) : F :=
  (Matrix.vandermonde (fun i : Fin S.card => t (S.orderEmbOfFin rfl i))).det

lemma finsetVandermonde_ne_zero {N : ℕ} (t : Fin N → F) (ht : Function.Injective t)
    (S : Finset (Fin N)) : finsetVandermonde t S ≠ 0 := by
  dsimp only [finsetVandermonde]
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact ht.comp (S.orderEmbOfFin rfl).injective

/-- In characteristic 2, for any `(d + 2)`-subset `S ⊆ Fin N`, `∑ j ∈ S, (t j)^m * Δ(S \ {j}) = 0`
    for all `m ≤ d` (direct specialization of Theorem 3 `wild_schur_sum_eq_zero` to `p = 2`). -/
lemma char2_finsetVandermonde_sum_eq_zero [CharP F 2] {N d : ℕ}
    (t : Fin N → F) (ht : Function.Injective t)
    (S : Finset (Fin N)) (hScard : S.card = d + 2) {m : ℕ} (hm : m ≤ d) :
    ∑ j ∈ S, (t j) ^ m * finsetVandermonde t (S.erase j) = 0 := by
  classical
  have hM : (d + 1) * (2 - 1) + 1 = d + 2 := by omega
  let e : Fin (d + 2) ↪o Fin N := S.orderEmbOfFin hScard
  have hwild := wild_schur_sum_eq_zero (F := F) Nat.prime_two d
    (fun a : Fin ((d + 1) * (2 - 1) + 1) => t (e (Fin.cast hM a)))
    (ht.comp (e.injective.comp (Fin.cast_injective hM))) hm
  have hreidx :
      ∑ j ∈ S, (t j) ^ m * finsetVandermonde t (S.erase j) =
      ∑ a : Fin ((d + 1) * (2 - 1) + 1),
        (t (e (Fin.cast hM a))) ^ m *
          wildSchur 2 ((fun x : Fin ((d + 1) * (2 - 1) + 1) => t (e (Fin.cast hM x))) ∘ a.succAbove) := by
    symm
    refine Finset.sum_nbij (fun a : Fin ((d + 1) * (2 - 1) + 1) => e (Fin.cast hM a)) ?_ ?_ ?_ ?_
    · intro a _; exact S.orderEmbOfFin_mem hScard (Fin.cast hM a)
    · intro a1 _ a2 _ heq
      exact Fin.cast_injective hM (e.injective heq)
    · intro j hj
      have hrange : Set.range e = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S hScard
      rcases (hrange.symm ▸ hj : j ∈ Set.range e) with ⟨i, rfl⟩
      exact ⟨Fin.cast hM.symm i, Finset.mem_univ _, by simp⟩
    · intro a _
      congr 1
      have hinj_sub : Function.Injective ((fun x : Fin ((d + 1) * (2 - 1) + 1) => t (e (Fin.cast hM x))) ∘ a.succAbove) :=
        (ht.comp (e.injective.comp (Fin.cast_injective hM))).comp Fin.succAbove_right_injective
      rw [wildSchur_char2 _ hinj_sub]
      -- Compare the two Vandermonde determinants via equality of strictly monotone embeddings
      let j := e (Fin.cast hM a)
      have hjS : j ∈ S := S.orderEmbOfFin_mem hScard (Fin.cast hM a)
      have her_card : (S.erase j).card = (d + 1) * (2 - 1) := by
        rw [card_erase_of_mem hjS, hScard]; omega
      -- Build the strictly monotone embedding Fin (S.erase j).card ↪o Fin N landing in S.erase j
      let emb1 : Fin (S.erase j).card ↪o Fin N :=
        OrderEmbedding.ofStrictMono (fun b => e (Fin.cast hM (a.succAbove (Fin.cast her_card b))))
          (fun b1 b2 hb => e.strictMono (by
            have h1 : Fin.cast her_card b1 < Fin.cast her_card b2 := hb
            have h2 : a.succAbove (Fin.cast her_card b1) < a.succAbove (Fin.cast her_card b2) :=
              (Fin.succAbove_lt_succAbove_iff (p := a)).mpr h1
            exact h2))
      have hemb1_mem : ∀ b : Fin (S.erase j).card, emb1 b ∈ S.erase j := by
        intro b
        refine Finset.mem_erase.mpr ⟨?_, S.orderEmbOfFin_mem hScard _⟩
        intro hEq
        have h1 : Fin.cast hM (a.succAbove (Fin.cast her_card b)) = Fin.cast hM a := e.injective hEq
        exact Fin.succAbove_ne a (Fin.cast her_card b) (Fin.cast_injective hM h1)
      have hemb_eq : ⇑emb1 = ⇑((S.erase j).orderEmbOfFin rfl) :=
        Finset.orderEmbOfFin_unique (s := S.erase j) rfl hemb1_mem emb1.strictMono
      -- Match Vandermonde determinants via Matrix.det_reindex_self
      dsimp only [finsetVandermonde]
      let eqv : Fin ((d + 1) * (2 - 1)) ≃ Fin (S.erase j).card := finCongr her_card.symm
      have hmat_eq :
          Matrix.vandermonde (fun b : Fin (S.erase j).card => t ((S.erase j).orderEmbOfFin rfl b)) =
          Matrix.reindex eqv eqv
            (Matrix.vandermonde ((fun x : Fin ((d + 1) * (2 - 1) + 1) => t (e (Fin.cast hM x))) ∘ a.succAbove)) := by
        ext b1 b2
        have hpt : (S.erase j).orderEmbOfFin rfl b1 = emb1 b1 :=
          (congrFun hemb_eq b1).symm
        simp only [Matrix.vandermonde_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Function.comp_apply, eqv, finCongr_symm, finCongr_apply, Fin.val_cast, hpt, emb1]
        rfl
      rw [hmat_eq, Matrix.det_reindex_self]
  rw [hreidx]
  exact hwild

/-- **Theorem 3'-C2 (Complete Characteristic-2 Classification of `LagrangeStarSubspace`, All `r, d, N`)**:
    Over ANY field `F` of characteristic `2`, for ANY `1 ≤ r`, `d + 1 ≤ N`, and ANY injective
    `t : Fin N → F`, the dimension of `LagrangeStarSubspace d r t` is EXACTLY
    `Nat.choose (N - (d + 1)) r` (the universal upper bound of Theorem 3'-C1 is ALWAYS attained!). -/
theorem char2_lagrange_star_finrank_eq [CharP F 2] {N d r : ℕ} (hr1 : 1 ≤ r) (hdN : d + 1 ≤ N)
    (t : Fin N → F) (ht : Function.Injective t) :
    Module.finrank F (LagrangeStarSubspace d r t) = Nat.choose (N - (d + 1)) r := by
  classical
  let T₀ := prefixSet N d
  have hT₀card : T₀.card = d + 1 := card_prefixSet hdN
  -- For each r-subset B disjoint from T₀, construct the zero-extended Vandermonde basis vector y_B
  have hbasis : ∀ B : {C : RSubset N r // Disjoint C.val T₀},
      ∃ y : LagrangeStarSubspace d r t,
        ∀ C : {C : RSubset N r // Disjoint C.val T₀},
          lagrangeRestr t y C = if C = B then finsetVandermonde t T₀ else 0 := by
    intro B
    let U : Finset (Fin N) := B.val.val ∪ T₀
    have hUcard : U.card = r + (d + 1) := by
      rw [card_union_of_disjoint B.property, B.val.property, hT₀card]
    let yFun : RSubset N r → F := fun C =>
      if C.val ⊆ U then finsetVandermonde t (U \ C.val) else 0
    have hyMem : yFun ∈ LagrangeStarSubspace d r t := by
      intro A hAcard m hm
      by_cases hAU : A ⊆ U
      · -- Support of nonzero terms is S = U \ A of size (r + d + 1) - (r - 1) = d + 2!
        let S : Finset (Fin N) := U \ A
        have hScard : S.card = d + 2 := by
          rw [card_sdiff_of_subset hAU, hUcard, hAcard]; omega
        have hSsub : S ⊆ Finset.univ \ A := sdiff_subset_sdiff (subset_univ _) subset_rfl
        rw [← Finset.sum_sdiff hSsub]
        have hout : ∑ j ∈ (Finset.univ \ A) \ S,
            (t j) ^ m * evalRSubset yFun (insert j A) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rcases mem_sdiff.mp hj with ⟨hj1, hj2⟩
          have hjA : j ∉ A := (mem_sdiff.mp hj1).2
          have hjU : j ∉ U := fun h => hj2 (mem_sdiff.mpr ⟨h, hjA⟩)
          have hnot : ¬ insert j A ⊆ U := fun h => hjU (h (mem_insert_self j A))
          simp [evalRSubset, yFun, hnot]
        rw [hout, zero_add]
        have hin : ∑ j ∈ S, (t j) ^ m * evalRSubset yFun (insert j A) =
            ∑ j ∈ S, (t j) ^ m * finsetVandermonde t (S.erase j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rcases mem_sdiff.mp hj with ⟨hjU, hjA⟩
          have hins_card : (insert j A).card = r := by rw [card_insert_of_notMem hjA, hAcard]; omega
          have hins_sub : insert j A ⊆ U := insert_subset hjU hAU
          have hcomp : U \ insert j A = S.erase j := by
            ext z; simp only [S, mem_sdiff, mem_insert, mem_erase]; tauto
          simp [evalRSubset, yFun, hins_card, hins_sub, hcomp]
        rw [hin]
        exact char2_finsetVandermonde_sum_eq_zero t ht S hScard hm
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : ¬ insert j A ⊆ U := fun h => hAU ((subset_insert j A).trans h)
        simp [evalRSubset, yFun, hnot]
    refine ⟨⟨yFun, hyMem⟩, fun C => ?_⟩
    dsimp only [lagrangeRestr, LinearMap.coe_mk, AddHom.coe_mk, yFun]
    by_cases hCB : C = B
    · subst hCB
      have hsub : C.val.val ⊆ U := subset_union_left
      have hcomp : U \ C.val.val = T₀ := union_sdiff_cancel_left C.property
      simp [hsub, hcomp]
    · have hnot : ¬ C.val.val ⊆ U := by
        intro h1
        apply hCB
        have hsub : C.val.val ⊆ B.val.val := by
          intro x hx
          rcases mem_union.mp (h1 hx) with hxB | hxT
          · exact hxB
          · exact absurd hxT (Finset.disjoint_left.mp C.property hx)
        have heq_set : C.val.val = B.val.val :=
          eq_of_subset_of_card_le hsub (by rw [C.val.property, B.val.property])
        exact Subtype.ext (Subtype.ext heq_set)
      simp [hCB, hnot]
  -- Hence lagrangeRestr t is surjective (and already injective -> bijective!)
  have hsurj : Function.Surjective (lagrangeRestr (d := d) (r := r) t) := by
    intro g
    choose yB hyB using hbasis
    have hΔne : finsetVandermonde t T₀ ≠ 0 := finsetVandermonde_ne_zero t ht T₀
    refine ⟨∑ B : {C : RSubset N r // Disjoint C.val T₀},
        (g B / finsetVandermonde t T₀) • yB B, ?_⟩
    ext C
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single C]
    · simp [hyB C C, div_mul_cancel₀ _ hΔne]
    · intro B _ hBC
      simp [hyB B C, hBC.symm]
    · intro h; exact absurd (Finset.mem_univ C) h
  have hbij : Function.Bijective (lagrangeRestr (d := d) (r := r) t) :=
    ⟨lagrangeRestr_injective hr1 hdN t ht, hsurj⟩
  have hequiv := LinearEquiv.ofBijective (lagrangeRestr (d := d) (r := r) t) hbij
  rw [hequiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_self, mul_one, card_disjRSubset hdN]

end UniversalUpperBoundAndChar2Classification

end FiniteFieldFermat.Stage5
