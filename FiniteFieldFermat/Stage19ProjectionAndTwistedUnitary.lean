import FiniteFieldFermat.Stage18TwistedCastelnuovoRigidity

/-!
# Stage 19: Center-Projection Invariance, Standard-Form `σ`-Unitary Equivalence & Dual-Pencil Cross-Ratio Frobenius Reciprocity

This module formalizes the three elementary algebraic theorems discovered in Routes B and C,
bridging `σ`-twisted Veronese dependencies with projective center-projections and dual-pencil
cross-ratios over any field `F` and any field automorphism `σ : F ≃+* F`:

1. **Linear-Map & Center-Projection Invariance (`twistedVeroneseDep_map_linear`,
   `twistedVeroneseDep_project_point`)**:
   - Applying any matrix `A : Matrix (Fin (s + 1)) (Fin (r + 1)) F` preserves
     `twistedVeroneseDep σ` with the exact same weight vector `lam`.
   - Center projection from any point `p j₀` of an `(N + 1)`-tuple (via any matrix `A` with
     `A.mulVec (p j₀) = 0`) preserves `twistedVeroneseDep σ` verbatim on the remaining `N` points
     (explaining why projecting Glynn's `10`-arc from 1 or 2 points produces `σ`-twisted
     dependent complete arcs in `ℙ³(𝔽₉)` and `ℙ²(𝔽₉)`).
2. **Standard-Form `[I_{r+1} | M]` `σ`-Unitary Characterization
   (`mem_twistedVeroneseDep_stdArc_iff`, `stdArc_isUnit_det`, `stdArc_entry_ne_zero`,
   `stdArc_inv_entry_ne_zero`, `twistedVeroneseDep_stdArc_ne_bot_iff_twistedUnitary`)**:
   - For a `(2r + 2)`-arc in standard form `stdArc M = [I_{r+1} | M]`, `M` is invertible and
     every entry of `M` and `M⁻¹` is nonzero.
   - `twistedVeroneseDep σ (stdArc M) ≠ ⊥` **if and only if** there exist nowhere-zero
     diagonal scalings `d₁, d₂ : Fin (r + 1) → F` such that
     `(M⁻¹)ᵀ = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂`.
3. **Dual-Pencil Cross-Ratio Frobenius Reciprocity (`twistedUnitary_iff_crossRatio_frob`,
   `twistedVeroneseDep_stdArc_ne_bot_iff_crossRatio_frob`)**:
   - For any `(2r + 2)`-arc `stdArc M`, `twistedVeroneseDep σ (stdArc M) ≠ ⊥` **if and only if**
     for all `i₁, i₂, j₁, j₂ : Fin (r + 1)`,
     `((M⁻¹)ᵀ i₁ j₁ * (M⁻¹)ᵀ i₂ j₂) / ((M⁻¹)ᵀ i₁ j₂ * (M⁻¹)ᵀ i₂ j₁) = σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁))`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage19

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17
open FiniteFieldFermat.Stage18
open scoped Matrix

variable {F : Type*} [Field F]

/-! ## Section 1: Linear-Map & Center-Projection Invariance -/

section ProjectionInvariance

/-- **Linear-Map Functoriality of `twistedVeroneseDep`**:
    Applying any linear map `A : Matrix (Fin (s + 1)) (Fin (r + 1)) F` to the points `p j`
    preserves every `σ`-twisted Veronese dependency `lam` verbatim. -/
theorem twistedVeroneseDep_map_linear (σ : F ≃+* F) {r s N : ℕ}
    (A : Matrix (Fin (s + 1)) (Fin (r + 1)) F)
    {p : Fin N → Fin (r + 1) → F} {lam : Fin N → F}
    (hlam : lam ∈ twistedVeroneseDep σ p) :
    lam ∈ twistedVeroneseDep σ (fun j => A.mulVec (p j)) := by
  rw [mem_twistedVeroneseDep_iff] at hlam ⊢
  intro u v
  have h1 : ∀ j : Fin N,
      lam j * (A.mulVec (p j) u * σ (A.mulVec (p j) v)) =
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        (A u a * σ (A v b)) * (lam j * (p j a * σ (p j b))) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum, hlam a b, mul_zero]

/-- **Center-Projection Invariance of `twistedVeroneseDep`**:
    Projecting an `(N + 1)`-tuple `p` in `ℙʳ(F)` from a point `p j₀` via any projection matrix
    `A : Matrix (Fin (s + 1)) (Fin (r + 1)) F` with `A.mulVec (p j₀) = 0` sends every
    `lam ∈ twistedVeroneseDep σ p` to the restricted dependency `lam ∘ j₀.succAbove`
    on the remaining `N` projected points. -/
theorem twistedVeroneseDep_project_point (σ : F ≃+* F) {r s N : ℕ}
    (A : Matrix (Fin (s + 1)) (Fin (r + 1)) F)
    {p : Fin (N + 1) → Fin (r + 1) → F} (j₀ : Fin (N + 1))
    (hproj : A.mulVec (p j₀) = 0)
    {lam : Fin (N + 1) → F}
    (hlam : lam ∈ twistedVeroneseDep σ p) :
    (fun i : Fin N => lam (j₀.succAbove i)) ∈
      twistedVeroneseDep σ (fun i : Fin N => A.mulVec (p (j₀.succAbove i))) := by
  have hlin := twistedVeroneseDep_map_linear σ A hlam
  rw [mem_twistedVeroneseDep_iff] at hlin ⊢
  intro u v
  have hsplit := hlin u v
  rw [Fin.sum_univ_succAbove _ j₀] at hsplit
  have hj₀ : A.mulVec (p j₀) u = 0 := congr_fun hproj u
  simpa [hj₀] using hsplit

end ProjectionInvariance

/-! ## Section 2: Standard-Form `[I_{r+1} | M]` `σ`-Unitary Characterization -/

section StandardFormTwistedUnitary

/-- Standard-form `(2r + 2)`-point configuration `[I_{r+1} | M]` in `ℙʳ(F)`, where the first
    `r + 1` points are the standard basis vectors `e_0, ..., e_r` and the last `r + 1` points
    are the rows of `M`. -/
def stdArc {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) :
    Fin (2 * r + 2) → Fin (r + 1) → F :=
  fun j =>
    if h : j.1 < r + 1 then
      Pi.single ⟨j.1, h⟩ (1 : F)
    else
      M ⟨j.1 - (r + 1), by omega⟩

private lemma stdArc_left {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (i : Fin (r + 1)) :
    stdArc M ⟨i.1, by omega⟩ = Pi.single i (1 : F) := by
  simp [stdArc, i.2]

private lemma stdArc_right {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (i : Fin (r + 1)) :
    stdArc M ⟨r + 1 + i.1, by omega⟩ = M i := by
  have hnot : ¬ (r + 1 + i.1 < r + 1) := by omega
  simp only [stdArc, hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-- Splitting a sum over `Fin (2 * r + 2)` into its left and right `Fin (r + 1)` halves. -/
private lemma sum_fin_two_mul_add_two {M_add : Type*} [AddCommMonoid M_add] {r : ℕ}
    (f : Fin (2 * r + 2) → M_add) :
    (∑ j : Fin (2 * r + 2), f j) =
      (∑ i : Fin (r + 1), f ⟨i.1, by omega⟩) +
      (∑ i : Fin (r + 1), f ⟨r + 1 + i.1, by omega⟩) := by
  let e : Fin (r + 1) ⊕ Fin (r + 1) ≃ Fin (2 * r + 2) :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr i => ⟨r + 1 + i.1, by omega⟩
      invFun := fun j =>
        if h : j.1 < r + 1 then Sum.inl ⟨j.1, h⟩
        else Sum.inr ⟨j.1 - (r + 1), by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ (r + 1 + i.1 < r + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun j => by
        by_cases h : j.1 < r + 1
        · simp [h]
        · simp only [h, ↓reduceDIte]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

/-- **Exact Matrix Equation for `twistedVeroneseDep` on `[I_{r+1} | M]`**:
    A weight vector `lam : Fin (2 * r + 2) → F` (split into left half `dL` and right half `dR`)
    lies in `twistedVeroneseDep σ (stdArc M)` if and only if
    `Mᵀ * Matrix.diagonal dR * M.map σ = Matrix.diagonal (fun a => -dL a)`. -/
theorem mem_twistedVeroneseDep_stdArc_iff (σ : F ≃+* F) {r : ℕ}
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F) (lam : Fin (2 * r + 2) → F) :
    lam ∈ twistedVeroneseDep σ (stdArc M) ↔
      Mᵀ * Matrix.diagonal (fun i : Fin (r + 1) => lam ⟨r + 1 + i.1, by omega⟩) * M.map σ =
        Matrix.diagonal (fun a : Fin (r + 1) => -lam ⟨a.1, by omega⟩) := by
  rw [mem_twistedVeroneseDep_iff]
  constructor
  · intro h
    ext a b
    have hab := h a b
    rw [sum_fin_two_mul_add_two] at hab
    have hleft :
        (∑ i : Fin (r + 1),
          lam ⟨i.1, by omega⟩ * (stdArc M ⟨i.1, by omega⟩ a * σ (stdArc M ⟨i.1, by omega⟩ b))) =
        if a = b then lam ⟨a.1, by omega⟩ else 0 := by
      simp_rw [stdArc_left]
      rw [Finset.sum_eq_single a]
      · by_cases heq : a = b
        · subst heq; simp
        · simp [heq]
      · intro i _ hia
        simp [Pi.single_eq_of_ne (Ne.symm hia)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hright :
        (∑ i : Fin (r + 1),
          lam ⟨r + 1 + i.1, by omega⟩ *
            (stdArc M ⟨r + 1 + i.1, by omega⟩ a * σ (stdArc M ⟨r + 1 + i.1, by omega⟩ b))) =
        (Mᵀ * Matrix.diagonal (fun i : Fin (r + 1) => lam ⟨r + 1 + i.1, by omega⟩) * M.map σ) a b := by
      simp_rw [stdArc_right]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.map_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hleft, hright] at hab
    simp only [Matrix.diagonal_apply]
    by_cases heq : a = b
    · simp only [heq, ↓reduceIte] at hab ⊢
      exact eq_neg_of_add_eq_zero_right hab
    · simp only [heq, ↓reduceIte, zero_add] at hab ⊢
      exact hab
  · intro hmat a b
    rw [sum_fin_two_mul_add_two]
    have hleft :
        (∑ i : Fin (r + 1),
          lam ⟨i.1, by omega⟩ * (stdArc M ⟨i.1, by omega⟩ a * σ (stdArc M ⟨i.1, by omega⟩ b))) =
        if a = b then lam ⟨a.1, by omega⟩ else 0 := by
      simp_rw [stdArc_left]
      rw [Finset.sum_eq_single a]
      · by_cases heq : a = b
        · subst heq; simp
        · simp [heq]
      · intro i _ hia
        simp [Pi.single_eq_of_ne (Ne.symm hia)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hright :
        (∑ i : Fin (r + 1),
          lam ⟨r + 1 + i.1, by omega⟩ *
            (stdArc M ⟨r + 1 + i.1, by omega⟩ a * σ (stdArc M ⟨r + 1 + i.1, by omega⟩ b))) =
        (Mᵀ * Matrix.diagonal (fun i : Fin (r + 1) => lam ⟨r + 1 + i.1, by omega⟩) * M.map σ) a b := by
      simp_rw [stdArc_right]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.map_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hleft, hright, hmat]
    simp only [Matrix.diagonal_apply]
    by_cases heq : a = b <;> simp [heq]

/-- If `stdArc M` is an arc, then `M` is invertible (`IsUnit M.det`). -/
theorem stdArc_isUnit_det {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1)) :
    IsUnit M.det := by
  classical
  let e : Fin (r + 1) ↪ Fin (2 * r + 2) :=
    ⟨fun i => ⟨r + 1 + i.1, by omega⟩, fun _ _ h => by
      have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) h
      dsimp at hv; exact Fin.ext (by omega)⟩
  let S : Finset (Fin (2 * r + 2)) := Finset.univ.map e
  have hScard : S.card = r + 1 := by simp [S]
  have hliS := harc S (by omega)
  have hliM : LinearIndependent F (fun i : Fin (r + 1) => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let c' : Fin (2 * r + 2) → F := fun x =>
      if h : r + 1 ≤ x.1 then c ⟨x.1 - (r + 1), by omega⟩ else 0
    have hrel : ∑ x : S, c' x.1 • stdArc M x.1 = 0 := by
      rw [Finset.sum_coe_sort S (fun x => c' x • stdArc M x)]
      simp only [S, Finset.sum_map]
      convert hc using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev : (e k).1 = r + 1 + k.1 := rfl
      have hge : r + 1 ≤ (e k).1 := by omega
      have hk_eq : (⟨(e k).1 - (r + 1), by omega⟩ : Fin (r + 1)) = k := Fin.ext (by dsimp; omega)
      simp only [c', hge, ↓reduceDIte, hk_eq]
      exact congr_arg (c k • ·) (stdArc_right M k)
    have hci := Fintype.linearIndependent_iff.mp hliS (fun x => c' x.1) hrel
      ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩
    have hev : (e i).1 = r + 1 + i.1 := rfl
    have hge : r + 1 ≤ (e i).1 := by omega
    have hi_eq : (⟨(e i).1 - (r + 1), by omega⟩ : Fin (r + 1)) = i := Fin.ext (by dsimp; omega)
    simp only [c', hge, ↓reduceDIte, hi_eq] at hci
    exact hci
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact (Matrix.linearIndependent_row_iff_isUnit (A := M)).mp hliM

/-- If `stdArc M` is an arc, then every entry `M i j` is nonzero. -/
theorem stdArc_entry_ne_zero {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1))
    (i j : Fin (r + 1)) :
    M i j ≠ 0 := by
  classical
  intro hzero
  let eL : Fin (r + 1) ↪ Fin (2 * r + 2) :=
    ⟨fun a => ⟨a.1, by omega⟩, fun _ _ h => Fin.ext (congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) h)⟩
  let ri : Fin (2 * r + 2) := ⟨r + 1 + i.1, by omega⟩
  let S : Finset (Fin (2 * r + 2)) := insert ri ((Finset.univ.erase j).map eL)
  have hri_not : ri ∉ (Finset.univ.erase j).map eL := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨a, _, ha⟩
    have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) ha
    change a.1 = r + 1 + i.1 at hv; omega
  have hScard : S.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hri_not, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  have hli := harc S (by omega)
  let c : Fin (2 * r + 2) → F := fun x =>
    if x = ri then 1
    else if h : x.1 < r + 1 then -M i ⟨x.1, h⟩
    else 0
  have hsum : ∑ x : S, c x.1 • stdArc M x.1 = 0 := by
    rw [Finset.sum_coe_sort S (fun x => c x • stdArc M x)]
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_insert hri_not, Finset.sum_map]
    have hri_val : c ri * stdArc M ri b = M i b := by
      simp [c, ri, stdArc_right]
    rw [hri_val]
    have hrest : ∑ a ∈ Finset.univ.erase j, c (eL a) * stdArc M (eL a) b =
        if b = j then 0 else -M i b := by
      have hterm : ∀ a : Fin (r + 1), c (eL a) * stdArc M (eL a) b =
          if b = a then -M i a else 0 := by
        intro a
        have hne : eL a ≠ ri := by
          intro h
          have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) h
          change a.1 = r + 1 + i.1 at hv; omega
        have heL : eL a = ⟨a.1, by omega⟩ := rfl
        have hlt : a.1 < r + 1 := a.2
        rw [heL] at hne ⊢
        simp only [c, hne, ↓reduceIte, hlt, ↓reduceDIte, stdArc_left, Pi.single_apply,
          mul_ite, mul_one, mul_zero]
      simp_rw [hterm]
      by_cases hbj : b = j
      · subst hbj
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun a ha => ?_
        have hba : b ≠ a := Ne.symm (Finset.ne_of_mem_erase ha)
        simp [hba]
      · simp only [hbj, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [Ne.symm hab]
        · intro hb; exact absurd (Finset.mem_erase.mpr ⟨hbj, Finset.mem_univ b⟩) hb
    rw [hrest]
    by_cases hbj : b = j
    · subst hbj; simp [hzero]
    · simp [hbj]
  have h10 := Fintype.linearIndependent_iff.mp hli (fun x => c x.1) hsum
    ⟨ri, Finset.mem_insert_self _ _⟩
  simp [c] at h10

/-- If `stdArc M` is an arc, then every entry `(M⁻¹)ᵀ i j = M⁻¹ j i` is nonzero. -/
theorem stdArc_inv_entry_ne_zero {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1))
    (i j : Fin (r + 1)) :
    M⁻¹ j i ≠ 0 := by
  classical
  intro hzero
  have hunit : IsUnit M.det := stdArc_isUnit_det harc
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  let eR : Fin (r + 1) ↪ Fin (2 * r + 2) :=
    ⟨fun k => ⟨r + 1 + k.1, by omega⟩, fun _ _ h => by
      have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) h
      dsimp at hv; exact Fin.ext (by omega)⟩
  let lj : Fin (2 * r + 2) := ⟨j.1, by omega⟩
  let S : Finset (Fin (2 * r + 2)) := insert lj ((Finset.univ.erase i).map eR)
  have hlj_not : lj ∉ (Finset.univ.erase i).map eR := by
    intro hm
    rcases Finset.mem_map.mp hm with ⟨k, _, hk⟩
    have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) hk
    change r + 1 + k.1 = j.1 at hv; omega
  have hScard : S.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hlj_not, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hli := harc S (by omega)
  let c : Fin (2 * r + 2) → F := fun x =>
    if x = lj then -1
    else if h : r + 1 ≤ x.1 then M⁻¹ j ⟨x.1 - (r + 1), by omega⟩
    else 0
  have hsum : ∑ x : S, c x.1 • stdArc M x.1 = 0 := by
    rw [Finset.sum_coe_sort S (fun x => c x • stdArc M x)]
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_insert hlj_not, Finset.sum_map]
    have hlj_val : c lj * stdArc M lj a = -(if a = j then (1 : F) else 0) := by
      by_cases haj : a = j <;> simp [c, lj, stdArc_left, haj]
    rw [hlj_val]
    have hrest : ∑ k ∈ Finset.univ.erase i, c (eR k) * stdArc M (eR k) a =
        ∑ k : Fin (r + 1), M⁻¹ j k * M k a := by
      have hterm : ∀ k : Fin (r + 1), c (eR k) * stdArc M (eR k) a = M⁻¹ j k * M k a := by
        intro k
        have hne : eR k ≠ lj := by
          intro h
          have hv := congr_arg (Fin.val : Fin (2 * r + 2) → ℕ) h
          change r + 1 + k.1 = j.1 at hv; omega
        have hev : (eR k).1 = r + 1 + k.1 := rfl
        have hge : r + 1 ≤ (eR k).1 := by omega
        have hk_eq : (⟨(eR k).1 - (r + 1), by omega⟩ : Fin (r + 1)) = k := Fin.ext (by dsimp; omega)
        simp only [c, hne, ↓reduceIte, hge, ↓reduceDIte, hk_eq]
        exact congr_arg (M⁻¹ j k * ·) (congr_fun (stdArc_right M k) a)
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ (fun k => M⁻¹ j k * M k a) (Finset.mem_univ i),
        hzero, zero_mul, zero_add]
    rw [hrest]
    have hmul_ja : (∑ k : Fin (r + 1), M⁻¹ j k * M k a) = if j = a then (1 : F) else 0 := by
      have h := congr_fun (congr_fun hmul j) a
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    rw [hmul_ja]
    by_cases hja : j = a
    · subst hja; simp
    · simp [hja, Ne.symm hja]
  have h10 := Fintype.linearIndependent_iff.mp hli (fun x => c x.1) hsum
    ⟨lj, Finset.mem_insert_self _ _⟩
  simp [c] at h10

/-- **Standard-Form `σ`-Unitary Characterization Theorem**:
    For any `(2r + 2)`-arc in standard form `stdArc M = [I_{r+1} | M]`,
    `twistedVeroneseDep σ (stdArc M) ≠ ⊥` **if and only if** there exist nowhere-zero
    diagonal scalings `d₁, d₂ : Fin (r + 1) → F` such that
    `(M⁻¹)ᵀ = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂`. -/
theorem twistedVeroneseDep_stdArc_ne_bot_iff_twistedUnitary (σ : F ≃+* F) {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1)) :
    twistedVeroneseDep σ (stdArc M) ≠ ⊥ ↔
      ∃ d₁ d₂ : Fin (r + 1) → F,
        (∀ i, d₁ i ≠ 0) ∧ (∀ j, d₂ j ≠ 0) ∧
        (M⁻¹)ᵀ = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂ := by
  classical
  have hunit : IsUnit M.det := stdArc_isUnit_det harc
  have hMT_mul : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hunit, Matrix.transpose_one]
  have hM_mulT : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hunit, Matrix.transpose_one]
  constructor
  · intro hne
    obtain ⟨lam, hlam, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hnz : ∀ j : Fin (2 * r + 2), lam j ≠ 0 := by
      have hge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc hlam hlam_ne
      have heq : Finset.univ.filter (fun j : Fin (2 * r + 2) => lam j ≠ 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hge)
      intro j
      have hj : j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => lam j ≠ 0) := by
        rw [heq]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    have hmat := (mem_twistedVeroneseDep_stdArc_iff σ M lam).mp hlam
    let d₁ : Fin (r + 1) → F := fun i => lam ⟨r + 1 + i.1, by omega⟩
    let d₂ : Fin (r + 1) → F := fun a => (-lam ⟨a.1, by omega⟩)⁻¹
    refine ⟨d₁, d₂, fun i => hnz _, fun a => inv_ne_zero (neg_ne_zero.mpr (hnz _)), ?_⟩
    -- Multiply `Mᵀ * diag d₁ * M^σ = diag (-dL)` on the left by `(M⁻¹)ᵀ` and on the right by `diag d₂`
    have hleft : Matrix.diagonal d₁ * M.map σ = (M⁻¹)ᵀ * Matrix.diagonal (fun a => -lam ⟨a.1, by omega⟩) := by
      calc Matrix.diagonal d₁ * M.map σ
          = 1 * (Matrix.diagonal d₁ * M.map σ) := (Matrix.one_mul _).symm
        _ = ((M⁻¹)ᵀ * Mᵀ) * (Matrix.diagonal d₁ * M.map σ) := by rw [hMT_mul]
        _ = (M⁻¹)ᵀ * (Mᵀ * Matrix.diagonal d₁ * M.map σ) := by simp [Matrix.mul_assoc]
        _ = (M⁻¹)ᵀ * Matrix.diagonal (fun a => -lam ⟨a.1, by omega⟩) := by rw [hmat]
    have hdiag_inv : Matrix.diagonal (fun a => -lam ⟨a.1, by omega⟩) * Matrix.diagonal d₂ = 1 := by
      ext a b
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply, d₂]
      by_cases hab : a = b
      · subst hab; simp [mul_inv_cancel₀ (hnz _)]
      · simp [hab]
    calc (M⁻¹)ᵀ
        = (M⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (M⁻¹)ᵀ * (Matrix.diagonal (fun a => -lam ⟨a.1, by omega⟩) * Matrix.diagonal d₂) := by
          rw [hdiag_inv]
      _ = ((M⁻¹)ᵀ * Matrix.diagonal (fun a => -lam ⟨a.1, by omega⟩)) * Matrix.diagonal d₂ := by
          rw [Matrix.mul_assoc]
      _ = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂ := by rw [← hleft]
  · rintro ⟨d₁, d₂, hd₁, hd₂, hunitary⟩
    let lam : Fin (2 * r + 2) → F := fun j =>
      if h : j.1 < r + 1 then -(d₂ ⟨j.1, h⟩)⁻¹
      else d₁ ⟨j.1 - (r + 1), by omega⟩
    have hmem : lam ∈ twistedVeroneseDep σ (stdArc M) := by
      rw [mem_twistedVeroneseDep_stdArc_iff]
      have hdR : (fun i : Fin (r + 1) => lam ⟨r + 1 + i.1, by omega⟩) = d₁ := by
        ext i
        have hnot : ¬ (r + 1 + i.1 < r + 1) := by omega
        simp only [lam, hnot, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hdL : (fun a : Fin (r + 1) => -lam ⟨a.1, by omega⟩) = (fun a => (d₂ a)⁻¹) := by
        ext a
        have hlt : a.1 < r + 1 := a.2
        simp only [lam, hlt, ↓reduceDIte, neg_neg]
      rw [hdR, hdL]
      have hdiag_inv : Matrix.diagonal d₂ * Matrix.diagonal (fun a => (d₂ a)⁻¹) = 1 := by
        ext a b
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp [mul_inv_cancel₀ (hd₂ a)]
        · simp [hab]
      calc Mᵀ * Matrix.diagonal d₁ * M.map σ
          = Mᵀ * (Matrix.diagonal d₁ * M.map σ) * 1 := by simp [Matrix.mul_assoc]
        _ = Mᵀ * (Matrix.diagonal d₁ * M.map σ) * (Matrix.diagonal d₂ * Matrix.diagonal (fun a => (d₂ a)⁻¹)) := by
            rw [hdiag_inv]
        _ = Mᵀ * (Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂) * Matrix.diagonal (fun a => (d₂ a)⁻¹) := by
            simp [Matrix.mul_assoc]
        _ = Mᵀ * (M⁻¹)ᵀ * Matrix.diagonal (fun a => (d₂ a)⁻¹) := by rw [← hunitary]
        _ = 1 * Matrix.diagonal (fun a => (d₂ a)⁻¹) := by rw [hM_mulT]
        _ = Matrix.diagonal (fun a => (d₂ a)⁻¹) := Matrix.one_mul _
    intro hbot
    rw [hbot] at hmem
    have h0 := congr_fun ((Submodule.mem_bot F).mp hmem) ⟨r + 1, by omega⟩
    have hnot : ¬ (r + 1 < r + 1) := by omega
    simp only [lam, hnot, ↓reduceDIte, Pi.zero_apply] at h0
    exact hd₁ ⟨0, by omega⟩ (by simpa using h0)

end StandardFormTwistedUnitary

/-! ## Section 3: Dual-Pencil Cross-Ratio Frobenius Reciprocity -/

section DualPencilCrossRatio

/-- **Matrix-Level Cross-Ratio Frobenius Equivalence**:
    For any two matrices `M, N : Matrix (Fin (r + 1)) (Fin (r + 1)) F` with all entries nonzero,
    `N = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂` for some nowhere-zero `d₁, d₂`
    **if and only if** all `2 × 2` cross-ratios satisfy
    `(N i₁ j₁ * N i₂ j₂) / (N i₁ j₂ * N i₂ j₁) = σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁))`. -/
theorem twistedUnitary_iff_crossRatio_frob (σ : F ≃+* F) {r : ℕ}
    {M N : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (hM : ∀ i j, M i j ≠ 0) (hN : ∀ i j, N i j ≠ 0) :
    (∃ d₁ d₂ : Fin (r + 1) → F,
        (∀ i, d₁ i ≠ 0) ∧ (∀ j, d₂ j ≠ 0) ∧
        N = Matrix.diagonal d₁ * M.map σ * Matrix.diagonal d₂) ↔
      ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
        (N i₁ j₁ * N i₂ j₂) / (N i₁ j₂ * N i₂ j₁) =
          σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁)) := by
  have hσM : ∀ i j, σ (M i j) ≠ 0 := fun i j h0 =>
    hM i j (σ.injective (h0.trans (map_zero σ).symm))
  constructor
  · rintro ⟨d₁, d₂, hd₁, hd₂, hEq⟩ i₁ i₂ j₁ j₂
    have hent : ∀ i j, N i j = d₁ i * σ (M i j) * d₂ j := by
      intro i j
      have h := congr_fun (congr_fun hEq i) j
      simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, mul_assoc] using h
    rw [hent i₁ j₁, hent i₂ j₂, hent i₁ j₂, hent i₂ j₁, map_div₀, map_mul, map_mul]
    have h1 : d₁ i₁ ≠ 0 := hd₁ i₁
    have h2 : d₁ i₂ ≠ 0 := hd₁ i₂
    have h3 : d₂ j₁ ≠ 0 := hd₂ j₁
    have h4 : d₂ j₂ ≠ 0 := hd₂ j₂
    have h5 : σ (M i₁ j₂) ≠ 0 := hσM i₁ j₂
    have h6 : σ (M i₂ j₁) ≠ 0 := hσM i₂ j₁
    field_simp
  · intro hcr
    let z : Fin (r + 1) := ⟨0, by omega⟩
    let d₁ : Fin (r + 1) → F := fun i => N i z / σ (M i z)
    let d₂ : Fin (r + 1) → F := fun j => (N z j * σ (M z z)) / (N z z * σ (M z j))
    refine ⟨d₁, d₂, ?_, ?_, ?_⟩
    · intro i; exact div_ne_zero (hN i z) (hσM i z)
    · intro j; exact div_ne_zero (mul_ne_zero (hN z j) (hσM z z)) (mul_ne_zero (hN z z) (hσM z j))
    · ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, d₁, d₂]
      have h := hcr i z j z
      rw [map_div₀, map_mul, map_mul] at h
      have hNz : N z z ≠ 0 := hN z z
      have hNiz : N i z ≠ 0 := hN i z
      have hNzj : N z j ≠ 0 := hN z j
      have hMz : σ (M z z) ≠ 0 := hσM z z
      have hMiz : σ (M i z) ≠ 0 := hσM i z
      have hMzj : σ (M z j) ≠ 0 := hσM z j
      have hcross : (N i j * N z z) * (σ (M i z) * σ (M z j)) =
          (σ (M i j) * σ (M z z)) * (N i z * N z j) := by
        have := (div_eq_div_iff (mul_ne_zero hNiz hNzj) (mul_ne_zero hMiz hMzj)).mp h
        linear_combination this
      field_simp
      linear_combination hcross

/-- **Dual-Pencil Cross-Ratio Frobenius Reciprocity Theorem**:
    For any `(2r + 2)`-arc in standard form `stdArc M = [I_{r+1} | M]`,
    `twistedVeroneseDep σ (stdArc M) ≠ ⊥` **if and only if** the complementary pencil
    cross-ratios satisfy the Frobenius reciprocity law:
    `((M⁻¹)ᵀ i₁ j₁ * (M⁻¹)ᵀ i₂ j₂) / ((M⁻¹)ᵀ i₁ j₂ * (M⁻¹)ᵀ i₂ j₁) = σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁))`
    for all `i₁, i₂, j₁, j₂ : Fin (r + 1)`. -/
theorem twistedVeroneseDep_stdArc_ne_bot_iff_crossRatio_frob (σ : F ≃+* F) {r : ℕ}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => stdArc M j.1)) :
    twistedVeroneseDep σ (stdArc M) ≠ ⊥ ↔
      ∀ i₁ i₂ j₁ j₂ : Fin (r + 1),
        ((M⁻¹)ᵀ i₁ j₁ * (M⁻¹)ᵀ i₂ j₂) / ((M⁻¹)ᵀ i₁ j₂ * (M⁻¹)ᵀ i₂ j₁) =
          σ ((M i₁ j₁ * M i₂ j₂) / (M i₁ j₂ * M i₂ j₁)) := by
  rw [twistedVeroneseDep_stdArc_ne_bot_iff_twistedUnitary σ harc]
  exact twistedUnitary_iff_crossRatio_frob σ
    (stdArc_entry_ne_zero harc)
    (fun i j => stdArc_inv_entry_ne_zero harc i j)

end DualPencilCrossRatio

end FiniteFieldFermat.Stage19
