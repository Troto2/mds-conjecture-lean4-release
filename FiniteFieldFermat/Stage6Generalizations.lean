import FiniteFieldFermat.Stage5AlgebraicGeneralization

/-!
# Stage 6 Algebraic Generalizations: Universal Arc Upper Bound (G7),
# Wild-Characteristic p-Block Fracture (G3), Generalized Prime-Power Wild Schur (G2),
# Johnson Wild Syzygy Theorems, and Universal Characteristic-2 Arc Saturation

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Section 1 (`UniversalArcUpperBound` — G7)**:
   - `arcStarRestr_injective`: For ANY field `F`, ANY `1 ≤ r`, ANY `d : ℕ`, and ANY MDS arc
     `(X₀, v, α)` with `d + 1 ≤ X₀.card`, restricting a solution of `StarTensorSystem d X₀ α`
     to `r`-subsets disjoint from a fixed `(d + 1)`-subset `T₀ ⊆ X₀` is injective.
   - `arcStar_finrank_le`: `Module.finrank F (ArcStarSubspace d r X₀ α) ≤ C(X₀.card - (d + 1), r)`.

2. **Section 2 (`WildGradeBlockFracture` — G3)**:
   - `wild_grade_forced_zero_band`: Over `[CharP F p]` (`p.Prime`), if `m ≤ r` and `r % p < m % p`,
     then `gradeSum X₀ E α x w m = 0` (forced zero band whenever `p ∤ (r + 1)`).
   - `wild_grade_clean_block_decoupling`: When `p ∣ (r + 1)`, at every block boundary `k = m * p - 1`
     (`1 ≤ m`, `k < r`), both coefficients `((r - k : ℕ) : F)` and `((k + 1 : ℕ) : F)` vanish.

3. **Section 3 (`GeneralizedWildSchur` — G2)**:
   - `wild_schur_sum_eq_zero_of_dvd`: Over `[CharP F p]` (`p.Prime`), for ANY `q ≥ 2` with `p ∣ q`
     (in particular all prime powers `q = p^e`, `e ≥ 1`), any `d : ℕ`, and injective
     `t : Fin ((d + 1) * (q - 1) + 1) → F`,
     `∑ j, (t j)^m * wildSchur q (t ∘ j.succAbove) = 0` for all `m ≤ d`.

4. **Section 4 (`JohnsonWildSyzygies`)**:
   - `johnson_lift_sum_eq_nsmul`: Exact combinatorial double-counting identity
     `∑ A ∈ C.powersetCard (r - 1), ∑ B ∈ A.powersetCard k, U B = (r - k) • ∑ B ∈ C.powersetCard k, U B`.
   - `johnson_lift_sum_eq_zero_of_dvd` & `johnson_wild_syzygy_pairing_eq_zero`: When `p ∣ (r - k)`,
     the Johnson lift vanishes identically on every `r`-subset `C`, injecting `im(d_{k, r-1})` into
     the left kernel (syzygies) of `StarTensorSystem d` for ALL `d ≥ 1` and ALL configurations `X₀`.
   - `johnson_lift_comp_eq_zero_of_dvd`: When `1 ≤ k < r` and `p ∣ (r - k)`,
     `im(d_{k-1, k}) ⊆ ker(d_{k, r-1})`.
   - `char2_johnson_matches_G7_r2` & `char2_johnson_matches_G7_r3`: Exact algebraic identities
     showing the Johnson lower bound matches the G7 upper bound `C(N - 2, r)` in characteristic `2`.

5. **Section 5 (`Char2UniversalArcSaturation`)**:
   - `lagrange_leading_coeff_identity`: Over ANY field `F`, for any polynomial `P` of degree `≤ d`
     and `(d + 1)` distinct nodes `t : S → F`,
     `P.coeff d = ∑ j ∈ S, P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹`.
   - `char2_atomic_sol_mem_arcStar`: Over `[CharP F 2]`, for ANY `r ≥ 1`, ANY `d : ℕ`, and ANY
     MDS arc `(X₀, v, α)` satisfying the Plücker 2D-projection identities, the explicit atomic
     solution `x_T(C) = (∏ k ∈ T \ C, α C (v k))⁻¹` (for `C ⊆ T`) belongs to `ArcStarSubspace d r X₀ α`.
   - `char2_arcStar_finrank_eq`: Over `[CharP F 2]`, for ANY MDS arc `(X₀, v, α)` (no curve
     assumption whatsoever!), `Module.finrank F (ArcStarSubspace d r X₀ α) = C(X₀.card - (d + 1), r)`.
-/

open Finset BigOperators Matrix FiniteFieldFermat.Stage4StarTensorReduction FiniteFieldFermat.Stage5

namespace FiniteFieldFermat.Stage6

/-! ### Section 1: G7 — Universal Upper Bound for Arbitrary MDS Arcs -/

section UniversalArcUpperBound

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- The type of `r`-element subsets of a finite set `X₀ : Finset X` (automatically a `Fintype`). -/
abbrev RSubsetOn (X₀ : Finset X) (r : ℕ) := {C : Finset X // C ∈ X₀.powersetCard r}

/-- Extend a function on `RSubsetOn X₀ r` by `0` outside `X₀.powersetCard r`. -/
def evalRSubsetOn {X₀ : Finset X} {r : ℕ} (y : RSubsetOn X₀ r → F) (C : Finset X) : F :=
  if h : C ∈ X₀.powersetCard r then y ⟨C, h⟩ else 0

@[simp]
lemma evalRSubsetOn_of_mem {X₀ : Finset X} {r : ℕ} (y : RSubsetOn X₀ r → F)
    (C : RSubsetOn X₀ r) : evalRSubsetOn y C.val = y C := by
  simp [evalRSubsetOn, C.property]

/-- The `F`-subspace of solutions to `StarTensorSystem d X₀ α` supported on `RSubsetOn X₀ r`. -/
def ArcStarSubspace (d r : ℕ) (X₀ : Finset X)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) : Submodule F (RSubsetOn X₀ r → F) where
  carrier := {y | StarTensorSystem d X₀ α (evalRSubsetOn y)}
  zero_mem' := by
    intro A _ _ ξ
    refine Finset.sum_eq_zero fun u _ => ?_
    simp [evalRSubsetOn]
  add_mem' := by
    intro y₁ y₂ hy₁ hy₂ A hAsub hAcard ξ
    have hadd : ∀ u ∈ X₀ \ A,
        evalRSubsetOn (y₁ + y₂) (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) =
        evalRSubsetOn y₁ (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) +
        evalRSubsetOn y₂ (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) := by
      intro u _
      by_cases h : insert u A ∈ X₀.powersetCard r
      · simp [evalRSubsetOn, h, add_mul]
      · simp [evalRSubsetOn, h]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, hy₁ A hAsub hAcard ξ,
        hy₂ A hAsub hAcard ξ, add_zero]
  smul_mem' := by
    intro c y hy A hAsub hAcard ξ
    have hsmul : ∀ u ∈ X₀ \ A,
        evalRSubsetOn (c • y) (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) =
        c * (evalRSubsetOn y (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ))) := by
      intro u _
      by_cases h : insert u A ∈ X₀.powersetCard r
      · simp [evalRSubsetOn, h, mul_assoc]
      · simp [evalRSubsetOn, h]
    rw [Finset.sum_congr rfl hsmul, ← Finset.mul_sum, hy A hAsub hAcard ξ, mul_zero]

/-- Restriction map from `ArcStarSubspace d r X₀ α` to `r`-subsets of `X₀` disjoint from `T₀`. -/
def arcStarRestr (d r : ℕ) (X₀ T₀ : Finset X)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) :
    ArcStarSubspace d r X₀ α →ₗ[F] ({C : RSubsetOn X₀ r // Disjoint C.val T₀} → F) where
  toFun y C := y.val C.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **G7 Key Injectivity Theorem (Arbitrary MDS Arcs, Any Field `F`, Any `r ≥ 1`, Any `d`)**:
    Given an arc `(X₀, v, α)` where `α C` vanishes on `v j` for `j ∈ C`, is nonzero on `v j` for
    `j ∈ X₀ \ C`, and is not identically zero on `C`, restricting any `y ∈ ArcStarSubspace d r X₀ α`
    to `r`-subsets disjoint from a fixed `(d + 1)`-subset `T₀ ⊆ X₀` is injective. -/
theorem arcStarRestr_injective {d r : ℕ} (hr1 : 1 ≤ r)
    {X₀ T₀ : Finset X} (hT₀sub : T₀ ⊆ X₀) (hT₀card : T₀.card = d + 1)
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hvan : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ C, α C (v j) = 0)
    (harc : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ X₀ \ C, α C (v j) ≠ 0)
    (hnondeg : ∀ C ⊆ X₀, C.card = r → ∃ w, α C w ≠ 0) :
    Function.Injective (arcStarRestr d r X₀ T₀ α) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  have hdisj0 : ∀ C : RSubsetOn X₀ r, Disjoint C.val T₀ → y.val C = 0 := by
    intro C hC
    exact congrFun (LinearMap.mem_ker.mp hy) ⟨C, hC⟩
  have hind : ∀ s : ℕ, ∀ C : RSubsetOn X₀ r, (C.val ∩ T₀).card = s → y.val C = 0 := by
    intro s
    induction s with
    | zero =>
      intro C hC0
      apply hdisj0 C
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.card_eq_zero.mp hC0
    | succ k ih =>
      intro C hCk1
      have hCsub : C.val ⊆ X₀ := (mem_powersetCard.mp C.property).1
      have hCcard : C.val.card = r := (mem_powersetCard.mp C.property).2
      have hpos : 0 < (C.val ∩ T₀).card := by omega
      rcases Finset.card_pos.mp hpos with ⟨u, hu⟩
      rcases mem_inter.mp hu with ⟨huC, huT⟩
      let A : Finset X := C.val.erase u
      have hAsub : A ⊆ X₀ := (erase_subset u C.val).trans hCsub
      have hAcard : A.card = r - 1 := by rw [card_erase_of_mem huC, hCcard]
      have hATcard : (A ∩ T₀).card = k := by
        have heq : A ∩ T₀ = (C.val ∩ T₀).erase u := by
          ext z; simp only [A, mem_inter, mem_erase]; tauto
        rw [heq, card_erase_of_mem hu, hCk1]; omega
      let S : Finset X := (T₀ \ A).erase u
      have huTA : u ∈ T₀ \ A := mem_sdiff.mpr ⟨huT, notMem_erase u C.val⟩
      have hScard_le : S.card ≤ d := by
        have h1 : (T₀ \ A).card ≤ d + 1 := (card_le_card sdiff_subset).trans (le_of_eq hT₀card)
        have h2 : S.card = (T₀ \ A).card - 1 := card_erase_of_mem huTA
        omega
      rcases hnondeg C.val hCsub hCcard with ⟨w₀, hw₀⟩
      let eS : Fin S.card ≃ S := S.equivFin.symm
      let ξ : Fin d → (Fin (r + 1) → F) := fun ℓ =>
        if hℓ : ℓ.val < S.card then v (eS ⟨ℓ.val, hℓ⟩).val else w₀
      have hstar : StarTensorSystem d X₀ α (evalRSubsetOn y.val) := y.property
      have heq0 := hstar A hAsub hAcard ξ
      have hTsub : T₀ \ A ⊆ X₀ \ A := sdiff_subset_sdiff hT₀sub subset_rfl
      rw [← Finset.sum_sdiff hTsub] at heq0
      have hout : ∑ j ∈ (X₀ \ A) \ (T₀ \ A),
          evalRSubsetOn y.val (insert j A) * (∏ ℓ : Fin d, α (insert j A) (ξ ℓ)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rcases mem_sdiff.mp hj with ⟨hjXA, hjnotTA⟩
        rcases mem_sdiff.mp hjXA with ⟨hjX, hjnotA⟩
        have hjnotT : j ∉ T₀ := fun hT => hjnotTA (mem_sdiff.mpr ⟨hT, hjnotA⟩)
        have hins_mem : insert j A ∈ X₀.powersetCard r := by
          refine mem_powersetCard.mpr ⟨insert_subset hjX hAsub, ?_⟩
          rw [card_insert_of_notMem hjnotA, hAcard]; omega
        have hins_inter : (insert j A ∩ T₀).card = k := by
          have heq : insert j A ∩ T₀ = A ∩ T₀ := by
            ext z; simp only [mem_inter, mem_insert]
            constructor
            · rintro ⟨rfl | hz, hT⟩
              · exact absurd hT hjnotT
              · exact ⟨hz, hT⟩
            · rintro ⟨hz, hT⟩; exact ⟨Or.inr hz, hT⟩
          rw [heq, hATcard]
        have hy0 : evalRSubsetOn y.val (insert j A) = 0 := by
          rw [evalRSubsetOn_of_mem y.val ⟨insert j A, hins_mem⟩]
          exact ih ⟨insert j A, hins_mem⟩ hins_inter
        rw [hy0, zero_mul]
      rw [hout, zero_add] at heq0
      have hkill : ∀ j ∈ T₀ \ A, j ≠ u →
          evalRSubsetOn y.val (insert j A) * (∏ ℓ : Fin d, α (insert j A) (ξ ℓ)) = 0 := by
        intro j hj hju
        have hjS : j ∈ S := mem_erase.mpr ⟨hju, hj⟩
        have hjX : j ∈ X₀ := hT₀sub (mem_sdiff.mp hj).1
        have hjnotA : j ∉ A := (mem_sdiff.mp hj).2
        have hins_sub : insert j A ⊆ X₀ := insert_subset hjX hAsub
        have hins_card : (insert j A).card = r := by
          rw [card_insert_of_notMem hjnotA, hAcard]; omega
        let idx : Fin S.card := eS.symm ⟨j, hjS⟩
        let ℓ₀ : Fin d := ⟨idx.val, lt_of_lt_of_le idx.isLt hScard_le⟩
        have hξℓ₀ : ξ ℓ₀ = v j := by
          simp only [ξ, ℓ₀, idx.isLt, ↓reduceDIte]
          have hfin : (⟨idx.val, idx.isLt⟩ : Fin S.card) = idx := Fin.ext rfl
          rw [hfin]
          exact congrArg (fun p : S => v p.val) (eS.apply_symm_apply ⟨j, hjS⟩)
        have hprod0 : (∏ ℓ : Fin d, α (insert j A) (ξ ℓ)) = 0 := by
          refine Finset.prod_eq_zero (mem_univ ℓ₀) ?_
          rw [hξℓ₀]
          exact hvan (insert j A) hins_sub hins_card j (mem_insert_self j A)
        rw [hprod0, mul_zero]
      rw [Finset.sum_eq_single u (fun j hj hju => hkill j hj hju)
          (fun hu' => absurd huTA hu')] at heq0
      have hins_u : insert u A = C.val := insert_erase huC
      rw [hins_u, evalRSubsetOn_of_mem y.val C] at heq0
      have hprod_ne : (∏ ℓ : Fin d, α C.val (ξ ℓ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
        dsimp only [ξ]
        split_ifs with hℓ
        · let s_el : X := (eS ⟨ℓ.val, hℓ⟩).val
          have hsS : s_el ∈ S := (eS ⟨ℓ.val, hℓ⟩).property
          have hsne : s_el ≠ u := (mem_erase.mp hsS).1
          have hsTA : s_el ∈ T₀ \ A := (mem_erase.mp hsS).2
          have hsX : s_el ∈ X₀ := hT₀sub (mem_sdiff.mp hsTA).1
          have hsnotC : s_el ∉ C.val := by
            intro hsC
            exact (mem_sdiff.mp hsTA).2 (mem_erase.mpr ⟨hsne, hsC⟩)
          exact harc C.val hCsub hCcard s_el (mem_sdiff.mpr ⟨hsX, hsnotC⟩)
        · exact hw₀
      exact (mul_eq_zero.mp heq0).resolve_right hprod_ne
  ext C
  exact hind (C.val ∩ T₀).card C rfl

/-- Cardinality of `r`-subsets of `X₀` disjoint from a `(d + 1)`-subset `T₀ ⊆ X₀`. -/
lemma card_disjRSubsetOn {d r : ℕ} {X₀ T₀ : Finset X}
    (hT₀sub : T₀ ⊆ X₀) (hT₀card : T₀.card = d + 1) :
    Fintype.card {C : RSubsetOn X₀ r // Disjoint C.val T₀} =
      Nat.choose (X₀.card - (d + 1)) r := by
  classical
  rw [Fintype.card_subtype]
  have hcard : (Finset.univ.filter (fun C : RSubsetOn X₀ r => Disjoint C.val T₀)).card =
      ((X₀ \ T₀).powersetCard r).card := by
    refine Finset.card_nbij (fun C : RSubsetOn X₀ r => C.val) ?_ ?_ ?_
    · intro C hC
      have hdisj : Disjoint C.val T₀ := (mem_filter.mp hC).2
      rcases mem_powersetCard.mp C.property with ⟨hCsub, hCcard⟩
      refine mem_powersetCard.mpr ⟨?_, hCcard⟩
      intro z hz
      exact mem_sdiff.mpr ⟨hCsub hz, Finset.disjoint_left.mp hdisj hz⟩
    · intro C₁ _ C₂ _ h; exact Subtype.ext h
    · intro S hS
      rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hSX : S ⊆ X₀ := hSsub.trans sdiff_subset
      have hSdisj : Disjoint S T₀ :=
        Finset.disjoint_left.mpr fun z hz => (mem_sdiff.mp (hSsub hz)).2
      exact ⟨⟨S, mem_powersetCard.mpr ⟨hSX, hScard⟩⟩, mem_filter.mpr ⟨mem_univ _, hSdisj⟩, rfl⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hT₀sub, hT₀card]

/-- **G7 Main Theorem (Universal Upper Bound for Arbitrary MDS Arcs)**:
    For ANY field `F`, ANY `1 ≤ r`, ANY `d : ℕ`, and ANY MDS arc `(X₀, v, α)` with
    `d + 1 ≤ X₀.card`,
    `Module.finrank F (ArcStarSubspace d r X₀ α) ≤ Nat.choose (X₀.card - (d + 1)) r`. -/
theorem arcStar_finrank_le {d r : ℕ} (hr1 : 1 ≤ r)
    {X₀ : Finset X} (hdN : d + 1 ≤ X₀.card)
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hvan : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ C, α C (v j) = 0)
    (harc : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ X₀ \ C, α C (v j) ≠ 0)
    (hnondeg : ∀ C ⊆ X₀, C.card = r → ∃ w, α C w ≠ 0) :
    Module.finrank F (ArcStarSubspace d r X₀ α) ≤ Nat.choose (X₀.card - (d + 1)) r := by
  classical
  rcases Finset.exists_subset_card_eq hdN with ⟨T₀, hT₀sub, hT₀card⟩
  have hinj := arcStarRestr_injective hr1 hT₀sub hT₀card v α hvan harc hnondeg
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, card_disjRSubsetOn hT₀sub hT₀card] at hle
  exact hle

end UniversalArcUpperBound


/-! ### Section 2: G3 — Wild-Characteristic p-Block Fracture & Forced Zero Band -/

section WildGradeBlockFracture

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

private lemma mod_pred_of_mod_pos {m p : ℕ} (hp : 0 < p) (hm : 0 < m % p) :
    (m - 1) % p = m % p - 1 := by
  have h1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this; simp at hm
  have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  have hsub : m - 1 = p * (m / p) + (m % p - 1) := by omega
  have hlt : m % p - 1 < p := by have := Nat.mod_lt m hp; omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **G3 Theorem A (Forced Zero Band when `p ∤ (r + 1)`)**:
    Over a field `F` of prime characteristic `p`, for ANY solution `x` of `StarTensorSystem 1 X₀ α`,
    ANY `E ⊆ X₀`, and ANY `w : Fin (r + 1) → F`, the graded sum `gradeSum X₀ E α x w m`
    vanishes identically whenever `m ≤ r` and `r % p < m % p`. -/
theorem wild_grade_forced_zero_band {p : ℕ} [Fact p.Prime] [CharP F p]
    {r : ℕ} (hr1 : 1 ≤ r) {X₀ E : Finset X} (hE : E ⊆ X₀)
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (hS : StarTensorSystem 1 X₀ α x)
    (w : Fin (r + 1) → F) :
    ∀ m ≤ r, r % p < m % p → gradeSum X₀ E α x w m = 0 := by
  have hp_pos : 0 < p := (Fact.out (p := p.Prime)).pos
  intro m hm hmod
  have hmain : ∀ t : ℕ, ∀ m ≤ r, m % p = r % p + 1 + t → gradeSum X₀ E α x w m = 0 := by
    intro t
    induction t with
    | zero =>
      intro m hm hmeq
      have hmpos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hmeq
      have hkm : m - 1 < r := by omega
      have hrec := star_tensor_d1_grade_recurrence hr1 hE α x hS w hkm
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub] at hrec
      have hm1_mod : (m - 1) % p = r % p := by
        rw [mod_pred_of_mod_pos hp_pos (by omega), hmeq]; omega
      have hdvd_rk : p ∣ (r - (m - 1)) := by
        have hle : m - 1 ≤ r := by omega
        have hq : (m - 1) / p ≤ r / p := Nat.div_le_div_right hle
        have h1 := Nat.div_add_mod r p
        have h2 := Nat.div_add_mod (m - 1) p
        refine ⟨r / p - (m - 1) / p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hcoeff1 : ((r - (m - 1) : ℕ) : F) = 0 :=
        (CharP.cast_eq_zero_iff F p _).mpr hdvd_rk
      have hndvd_m : ¬ (p ∣ m) := by
        intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
      have hcoeff2 : ((m : ℕ) : F) ≠ 0 :=
        fun h => hndvd_m ((CharP.cast_eq_zero_iff F p m).mp h)
      rw [hcoeff1, zero_mul, zero_add] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left hcoeff2
    | succ t ih =>
      intro m hm hmeq
      have hmpos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hmeq
      have hkm : m - 1 < r := by omega
      have hrec := star_tensor_d1_grade_recurrence hr1 hE α x hS w hkm
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub] at hrec
      have hm1_mod : (m - 1) % p = r % p + 1 + t := by
        rw [mod_pred_of_mod_pos hp_pos (by omega), hmeq]; omega
      have hprev : gradeSum X₀ E α x w (m - 1) = 0 := ih (m - 1) (by omega) hm1_mod
      have hndvd_m : ¬ (p ∣ m) := by
        intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega
      have hcoeff2 : ((m : ℕ) : F) ≠ 0 :=
        fun h => hndvd_m ((CharP.cast_eq_zero_iff F p m).mp h)
      rw [hprev, mul_zero, zero_add] at hrec
      exact (mul_eq_zero.mp hrec).resolve_left hcoeff2
  exact hmain (m % p - (r % p + 1)) m hm (by omega)

/-- **G3 Theorem B (Clean Block Decoupling when `p ∣ (r + 1)`)**:
    Over a field `F` of prime characteristic `p`, if `p ∣ (r + 1)`, then at every block boundary
    `k = m * p - 1` (`1 ≤ m`, `k < r`), both coefficients in `star_tensor_d1_grade_recurrence`
    vanish identically (`((r - k : ℕ) : F) = 0` and `((k + 1 : ℕ) : F) = 0`). -/
theorem wild_grade_clean_block_decoupling {p : ℕ} [Fact p.Prime] [CharP F p]
    {r : ℕ} (hdvd : p ∣ (r + 1)) {m : ℕ} (hm1 : 1 ≤ m) (hk : m * p - 1 < r) :
    ((r - (m * p - 1) : ℕ) : F) = 0 ∧ (((m * p - 1) + 1 : ℕ) : F) = 0 := by
  have hp_pos : 0 < p := (Fact.out (p := p.Prime)).pos
  have hmp_pos : 1 ≤ m * p := Nat.mul_pos hm1 hp_pos
  have h1 : (m * p - 1) + 1 = m * p := by omega
  constructor
  · rw [CharP.cast_eq_zero_iff F p]
    rcases hdvd with ⟨c, hc⟩
    have hcm : m ≤ c := by nlinarith
    refine ⟨c - m, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hmp_comm : p * m = m * p := mul_comm p m
    omega
  · rw [h1, CharP.cast_eq_zero_iff F p]
    exact dvd_mul_left p m

end WildGradeBlockFracture


/-! ### Section 3: G2 — Generalized Wild Schur Theorem for All `q ≥ 2` with `p ∣ q` -/

section GeneralizedWildSchur

variable {F : Type*} [Field F]

private lemma not_dvd_stretchedExp_succ_gen {q : ℕ} (hq2 : 2 ≤ q) (b : ℕ) :
    ¬ (q ∣ (stretchedExp q b + 1)) := by
  intro hdvd
  dsimp only [stretchedExp] at hdvd
  have hmod_lt : b % (q - 1) < q - 1 := Nat.mod_lt b (by omega)
  have h1 : (b / (q - 1) * q + (b % (q - 1) + 1)) % q = 0 := by
    have : b / (q - 1) * q + b % (q - 1) + 1 = b / (q - 1) * q + (b % (q - 1) + 1) := by omega
    rw [← this]
    exact Nat.mod_eq_zero_of_dvd hdvd
  rw [mul_comm (b / (q - 1)) q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- **G2 Main Theorem (Generalized Wild Schur for All `q` with `p ∣ q`, Including All `q = p^e`)**:
    Over ANY field `F` of prime characteristic `p`, for ANY `q ≥ 2` with `p ∣ q`, ANY `d : ℕ`,
    and ANY injective `t : Fin ((d + 1) * (q - 1) + 1) → F`, the stretched Schur weights
    `wildSchur q (t ∘ j.succAbove)` annihilate all powers `m ≤ d`. -/
theorem wild_schur_sum_eq_zero_of_dvd {p q : ℕ} [Fact p.Prime] [CharP F p]
    (hq2 : 2 ≤ q) (hpq : p ∣ q) (d : ℕ)
    (t : Fin ((d + 1) * (q - 1) + 1) → F) (ht : Function.Injective t)
    {m : ℕ} (hm : m ≤ d) :
    ∑ j : Fin ((d + 1) * (q - 1) + 1), (t j) ^ m * wildSchur q (t ∘ j.succAbove) = 0 := by
  classical
  let M : ℕ := (d + 1) * (q - 1)
  let P : Polynomial F := ∏ a : Fin (M + 1), (Polynomial.X - Polynomial.C (t a))
  let R : Polynomial F := Polynomial.X ^ m * P
  have hR'_eval : ∀ a : Fin (M + 1),
      (Polynomial.derivative R).eval (t a) = (t a) ^ m * (Polynomial.derivative P).eval (t a) := by
    intro a
    have hPa : P.eval (t a) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    simp [R, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hPa]
  have hR'_coeff_zero : ∀ n : ℕ, q ∣ (n + 1) → (Polynomial.derivative R).coeff n = 0 := by
    intro n hqn
    rw [Polynomial.coeff_derivative]
    have hpn : p ∣ (n + 1) := hpq.trans hqn
    have hzero : ((n + 1 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (n + 1)).mpr hpn
    push_cast at hzero
    rw [hzero, mul_zero]
  let c : Fin M → F := fun b => (Polynomial.derivative R).coeff (stretchedExp q b.val)
  have hR'_lincomb : ∀ a : Fin (M + 1),
      (Polynomial.derivative R).eval (t a) = ∑ b : Fin M, c b * (t a) ^ (stretchedExp q b.val) := by
    intro a
    rw [Polynomial.eval_eq_sum_range' (n := (d + 1) * q)]
    · have hsum_split :
          ∑ n ∈ Finset.range ((d + 1) * q), (Polynomial.derivative R).coeff n * (t a) ^ n =
          ∑ n ∈ (Finset.range ((d + 1) * q)).filter (fun n => ¬ (q ∣ (n + 1))),
            (Polynomial.derivative R).coeff n * (t a) ^ n := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro n hn hnot
        have hqn : q ∣ (n + 1) := by
          by_contra hnd
          exact hnot (Finset.mem_filter.mpr ⟨hn, hnd⟩)
        rw [hR'_coeff_zero n hqn, zero_mul]
      rw [hsum_split]
      symm
      refine Finset.sum_nbij (fun b : Fin M => stretchedExp q b.val) ?_ ?_ ?_ ?_
      · intro b _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have hb : b.val < (d + 1) * (q - 1) := b.isLt
          have hdiv : b.val / (q - 1) < d + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod : b.val % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
          dsimp only [stretchedExp]
          have : b.val / (q - 1) * q + b.val % (q - 1) < (b.val / (q - 1) + 1) * q := by
            rw [add_mul, one_mul]; omega
          have : (b.val / (q - 1) + 1) * q ≤ (d + 1) * q := Nat.mul_le_mul_right q hdiv
          omega
        · exact not_dvd_stretchedExp_succ_gen hq2 b.val
      · intro b1 _ b2 _ heq
        exact Fin.ext ((stretchedExp_strictMono hq2).injective heq)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnr, hndvd⟩
        have hlt : n < (d + 1) * q := Finset.mem_range.mp hnr
        have hmod_lt : n % q < q - 1 := by
          have h1 : n % q < q := Nat.mod_lt n (by omega)
          have h2 : n % q ≠ q - 1 := by
            intro heq
            apply hndvd
            have hdiv := Nat.div_add_mod n q
            refine ⟨n / q + 1, ?_⟩
            rw [mul_add, mul_one]
            omega
          omega
        have hdiv_lt : n / q < d + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        let bval := (n / q) * (q - 1) + n % q
        have hb_lt : bval < M := by
          dsimp only [bval, M]
          have h1 : (n / q) * (q - 1) + n % q < (n / q + 1) * (q - 1) := by
            rw [add_mul, one_mul]; omega
          have h2 : (n / q + 1) * (q - 1) ≤ (d + 1) * (q - 1) := Nat.mul_le_mul_right _ hdiv_lt
          omega
        refine ⟨⟨bval, hb_lt⟩, Finset.mem_univ _, ?_⟩
        dsimp only [stretchedExp, bval]
        have hq_eq : ((n / q) * (q - 1) + n % q) / (q - 1) = n / q := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod_lt, add_zero]
        have hr_eq : ((n / q) * (q - 1) + n % q) % (q - 1) = n % q := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
        rw [hq_eq, hr_eq, mul_comm]
        exact Nat.div_add_mod n q
      · intro b _; rfl
    · have hP_deg : P.natDegree ≤ M + 1 := by
        calc P.natDegree
            ≤ ∑ a : Fin (M + 1), (Polynomial.X - Polynomial.C (t a)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _a : Fin (M + 1), 1 := by
              refine Finset.sum_le_sum fun a _ => ?_
              exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
          _ = M + 1 := by simp
      have hR_deg : R.natDegree ≤ (d + 1) * q := by
        have h1 : R.natDegree ≤ m + P.natDegree :=
          Polynomial.natDegree_mul_le.trans (by simp)
        have hMq : M + 1 + d = (d + 1) * q := by
          dsimp only [M]
          have : (d + 1) * (q - 1) + (d + 1) = (d + 1) * q := by
            rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
          omega
        omega
      by_cases hR0 : R.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hR0, Polynomial.derivative_C, Polynomial.natDegree_zero]
        exact Nat.mul_pos (Nat.succ_pos d) (by omega)
      · have hlt : (Polynomial.derivative R).natDegree < R.natDegree :=
          Polynomial.natDegree_derivative_lt hR0
        omega
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) F :=
    Matrix.of fun a col =>
      Fin.cases ((t a) ^ m * (Polynomial.derivative P).eval (t a))
        (fun b => (t a) ^ (stretchedExp q b.val)) col
  have hB_det : B.det = 0 := by
    let v : Fin (M + 1) → F := Fin.cases (-1 : F) c
    have hv0 : v 0 ≠ 0 := by simp [v]
    have hBv : B.mulVec v = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B, v, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
      rw [← hR'_eval a, hR'_lincomb a]
      have hcomm : ∑ i : Fin M, (t a) ^ stretchedExp q i.val * c i =
          ∑ i : Fin M, c i * (t a) ^ stretchedExp q i.val :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]; ring
    by_contra hdet
    have hinj : Function.Injective B.mulVec := by
      intro x y hxy
      have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
      have h1 : B⁻¹ *ᵥ (B *ᵥ x) = B⁻¹ *ᵥ (B *ᵥ y) := congrArg (B⁻¹ *ᵥ ·) hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using h1
    have hvzero : v = 0 := hinj (by rw [hBv, Matrix.mulVec_zero])
    exact hv0 (by rw [hvzero]; rfl)
  have hlaplace :
      ∑ j : Fin (M + 1), (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
        (wildVandermonde q (t ∘ j.succAbove)).det = 0 := by
    rw [Matrix.det_succ_column_zero] at hB_det
    refine Eq.trans ?_ hB_det
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : B.submatrix j.succAbove Fin.succ = wildVandermonde q (t ∘ j.succAbove) := by
      ext a b; rfl
    simp only [B, Matrix.of_apply, Fin.cases_zero, hsub, mul_assoc]
  have hfactor :
      (-1 : F) ^ M * (Matrix.vandermonde t).det *
        ∑ j : Fin (M + 1), (t j) ^ m * wildSchur q (t ∘ j.succAbove) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ hlaplace
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvan_sub_ne : (Matrix.vandermonde (t ∘ j.succAbove)).det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      exact ht.comp Fin.succAbove_right_injective
    have hws : wildSchur q (t ∘ j.succAbove) * (Matrix.vandermonde (t ∘ j.succAbove)).det =
        (wildVandermonde q (t ∘ j.succAbove)).det := by
      dsimp only [wildSchur]
      exact div_mul_cancel₀ _ hvan_sub_ne
    have hnodal := neg_one_pow_mul_nodal_deriv_mul_vandermonde t j
    rw [← derivative_nodalPoly_eval t j] at hnodal
    calc (-1 : F) ^ M * (Matrix.vandermonde t).det * ((t j) ^ m * wildSchur q (t ∘ j.succAbove))
        = ((-1 : F) ^ M * (Matrix.vandermonde t).det) * ((t j) ^ m * wildSchur q (t ∘ j.succAbove)) := by ring
      _ = ((-1 : F) ^ (j : ℕ) * (Polynomial.derivative P).eval (t j) *
            (Matrix.vandermonde (t ∘ j.succAbove)).det) *
            ((t j) ^ m * wildSchur q (t ∘ j.succAbove)) := by rw [← hnodal]
      _ = (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
            (wildSchur q (t ∘ j.succAbove) * (Matrix.vandermonde (t ∘ j.succAbove)).det) := by ring
      _ = (-1 : F) ^ (j : ℕ) * ((t j) ^ m * (Polynomial.derivative P).eval (t j)) *
            (wildVandermonde q (t ∘ j.succAbove)).det := by rw [hws]
  have hvan_ne : (Matrix.vandermonde t).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact ht
  have hcoeff_ne : (-1 : F) ^ M * (Matrix.vandermonde t).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero M (by norm_num)) hvan_ne
  exact (mul_eq_zero.mp hfactor).resolve_left hcoeff_ne

end GeneralizedWildSchur


/-! ### Section 4: Johnson Wild Syzygy Theorem & Closed-Form Identities -/

section JohnsonWildSyzygies

variable {F : Type*} [Field F] {X : Type*} [DecidableEq X]

/-- Johnson incidence lifting of a `k`-cochain `U` to an `(r - 1)`-cochain:
    `(johnsonLift k U) A = ∑_{B ⊆ A, |B| = k} U B`. -/
def johnsonLift {V : Type*} [AddCommMonoid V] (k : ℕ) (U : Finset X → V) (A : Finset X) : V :=
  ∑ B ∈ A.powersetCard k, U B

/-- **Core Johnson Incidence Double-Counting Identity (Any Abelian Group / Vector Space `V`)**:
    For any `r`-element set `C` and any `k < r`,
    `∑_{A ⊆ C, |A| = r - 1} (johnsonLift k U) A = (r - k) • ∑_{B ⊆ C, |B| = k} U B`. -/
theorem johnson_lift_sum_eq_nsmul {V : Type*} [AddCommMonoid V] {r k : ℕ} (hkr : k < r)
    {C : Finset X} (hC : C.card = r) (U : Finset X → V) :
    ∑ A ∈ C.powersetCard (r - 1), johnsonLift k U A =
      (r - k) • ∑ B ∈ C.powersetCard k, U B := by
  classical
  have hswap :
      ∑ A ∈ C.powersetCard (r - 1), ∑ B ∈ A.powersetCard k, U B =
      ∑ B ∈ C.powersetCard k, ∑ _A ∈ (C.powersetCard (r - 1)).filter (fun A => B ⊆ A), U B := by
    have h1 : ∀ A ∈ C.powersetCard (r - 1),
        ∑ B ∈ A.powersetCard k, U B =
        ∑ B ∈ C.powersetCard k, if B ⊆ A then U B else 0 := by
      intro A hA
      have hAC : A ⊆ C := (mem_powersetCard.mp hA).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext B
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hBA, hBk⟩ => ⟨⟨hBA.trans hAC, hBk⟩, hBA⟩, fun ⟨⟨_, hBk⟩, hBA⟩ => ⟨hBA, hBk⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← Finset.sum_filter]
  dsimp only [johnsonLift]
  rw [hswap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.sum_const]
  congr 1
  rcases mem_powersetCard.mp hB with ⟨hBC, hBcard⟩
  have hbij : ((C.powersetCard (r - 1)).filter (fun A => B ⊆ A)).card = (C \ B).card := by
    symm
    refine Finset.card_nbij (fun u => C.erase u) ?_ ?_ ?_
    · intro u hu
      rcases mem_sdiff.mp hu with ⟨huC, huB⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset u C, ?_⟩, ?_⟩
      · rw [card_erase_of_mem huC, hC]
      · intro z hzB
        exact mem_erase.mpr ⟨fun h => huB (h ▸ hzB), hBC hzB⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have h1 := (mem_sdiff.mp hu₁).1
      by_contra hne
      have : u₁ ∈ C.erase u₂ := mem_erase.mpr ⟨hne, h1⟩
      rw [← heq] at this
      exact (mem_erase.mp this).1 rfl
    · intro A hA
      rcases mem_filter.mp hA with ⟨hAp, hBA⟩
      rcases mem_powersetCard.mp hAp with ⟨hAC, hAcard⟩
      have hdiff_card : (C \ A).card = 1 := by
        rw [card_sdiff_of_subset hAC, hC, hAcard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨u, hu_eq⟩
      have huCA : u ∈ C \ A := by rw [hu_eq]; exact mem_singleton_self u
      rcases mem_sdiff.mp huCA with ⟨huC, huA⟩
      have huB : u ∉ B := fun h => huA (hBA h)
      refine ⟨u, mem_sdiff.mpr ⟨huC, huB⟩, ?_⟩
      ext z
      simp only [mem_erase]
      constructor
      · rintro ⟨hzu, hzC⟩
        by_contra hzA
        have : z ∈ C \ A := mem_sdiff.mpr ⟨hzC, hzA⟩
        rw [hu_eq, mem_singleton] at this
        exact hzu this
      · intro hzA
        exact ⟨fun h => huA (h ▸ hzA), hAC hzA⟩
  rw [hbij, card_sdiff_of_subset hBC, hC, hBcard]

/-- **Johnson Wild Syzygy Vanishing Theorem (All Degrees `d ≥ 1`, All Configurations `X₀`)**:
    Over a field `F` of prime characteristic `p`, if `k < r` and `p ∣ (r - k)`, then for ANY
    `V`-valued `k`-cochain `U`, the Johnson lift `johnsonLift k U` sums to `0` over the
    `(r - 1)`-subsets of EVERY `r`-subset `C`. -/
theorem johnson_lift_sum_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] [CharP F p]
    {V : Type*} [AddCommGroup V] [Module F V]
    {r k : ℕ} (hkr : k < r) (hdvd : p ∣ (r - k))
    {C : Finset X} (hC : C.card = r) (U : Finset X → V) :
    ∑ A ∈ C.powersetCard (r - 1), johnsonLift k U A = 0 := by
  rw [johnson_lift_sum_eq_nsmul hkr hC U, ← Nat.cast_smul_eq_nsmul F (r - k)]
  have h0 : ((r - k : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (r - k)).mpr hdvd
  rw [h0, zero_smul]

/-- **Consequence for Star-Tensor Left Kernel (Syzygy Pairing Vanishes Identically)**:
    For ANY `d ≥ 1`, ANY `X₀`, ANY `α`, ANY `x : Finset X → F`, and ANY scalar-valued `k`-cochain `U`
    with `k < r` and `p ∣ (r - k)`, pairing the star-tensor equations at `(A, ξ)` with `johnsonLift k U A`
    yields an identical zero linear combination of the star-tensor equations! -/
theorem johnson_wild_syzygy_pairing_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    {d r k : ℕ} (hkr : k < r) (hdvd : p ∣ (r - k))
    (X₀ : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (x : Finset X → F) (ξ : Fin d → (Fin (r + 1) → F)) (U : Finset X → F) :
    ∑ A ∈ X₀.powersetCard (r - 1),
      johnsonLift k U A *
        (∑ u ∈ X₀ \ A, x (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ))) = 0 := by
  classical
  have h1 : ∀ A ∈ X₀.powersetCard (r - 1),
      johnsonLift k U A * (∑ u ∈ X₀ \ A, x (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ))) =
      ∑ C ∈ X₀.powersetCard r,
        if A ⊆ C then johnsonLift k U A * (x C * (∏ ℓ : Fin d, α C (ξ ℓ))) else 0 := by
    intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAX, hAcard⟩
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun u => insert u A) ?_ ?_ ?_ ?_
    · intro u hu
      rcases mem_sdiff.mp hu with ⟨huX, huA⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset huX hAX, ?_⟩, subset_insert u A⟩
      rw [card_insert_of_notMem huA, hAcard]; omega
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have h1 := (mem_sdiff.mp hu₁).2
      have : u₁ ∈ insert u₂ A := heq ▸ mem_insert_self u₁ A
      rcases mem_insert.mp this with rfl | hA1
      · rfl
      · exact absurd hA1 h1
    · intro C hC
      rcases mem_filter.mp hC with ⟨hCp, hAC⟩
      rcases mem_powersetCard.mp hCp with ⟨hCX, hCcard⟩
      have hdiff_card : (C \ A).card = 1 := by rw [card_sdiff_of_subset hAC, hCcard, hAcard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨u, hu_eq⟩
      have huCA : u ∈ C \ A := by rw [hu_eq]; exact mem_singleton_self u
      rcases mem_sdiff.mp huCA with ⟨huC, huA⟩
      refine ⟨u, mem_sdiff.mpr ⟨hCX huC, huA⟩, ?_⟩
      ext z
      simp only [mem_insert]
      constructor
      · rintro (rfl | hzA); exact huC; exact hAC hzA
      · intro hzC
        by_cases hzA : z ∈ A
        · exact Or.inr hzA
        · left
          have : z ∈ C \ A := mem_sdiff.mpr ⟨hzC, hzA⟩
          rw [hu_eq, mem_singleton] at this
          exact this
    · intro u _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun C hC => ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hfilt : (X₀.powersetCard (r - 1)).filter (fun A => A ⊆ C) = C.powersetCard (r - 1) := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨⟨_, hAc⟩, hAC⟩ => ⟨hAC, hAc⟩, fun ⟨hAC, hAc⟩ => ⟨⟨hAC.trans (mem_powersetCard.mp hC).1, hAc⟩, hAC⟩⟩
  rw [hfilt, johnson_lift_sum_eq_zero_of_dvd (F := F) hkr hdvd (mem_powersetCard.mp hC).2 U, zero_mul]

/-- **Exact Algebraic Unification Identity (`p = 2, r = 2, k = 0`)**:
    The Johnson wild lower bound `C(N, 2) - 2 * C(N, 1) + 3` equals the G7 upper bound `C(N - 2, 2)`. -/
theorem char2_johnson_matches_G7_r2 (N : ℕ) (hN : 2 ≤ N) :
    Nat.choose N 2 + 3 = 2 * Nat.choose N 1 + Nat.choose (N - 2) 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : Nat.choose (2 + (m + 1)) 2 = Nat.choose (2 + m) 1 + Nat.choose (2 + m) 2 :=
      Nat.choose_succ_succ (2 + m) 1
    have h2 : Nat.choose (m + 1) 2 = Nat.choose m 1 + Nat.choose m 2 :=
      Nat.choose_succ_succ m 1
    have h3 : Nat.choose (2 + (m + 1)) 1 = 2 + (m + 1) := Nat.choose_one_right _
    have h4 : Nat.choose (2 + m) 1 = 2 + m := Nat.choose_one_right _
    have h5 : Nat.choose m 1 = m := Nat.choose_one_right _
    omega

/-- **Exact Algebraic Unification Identity (`p = 2, r = 3, k = 1`)**:
    The Johnson wild lower bound `C(N, 3) - 2 * C(N, 2) + (3 * N - 4)` equals the G7 upper bound `C(N - 2, 3)`. -/
theorem char2_johnson_matches_G7_r3 (N : ℕ) (hN : 2 ≤ N) :
    Nat.choose N 3 + 3 * N = 2 * Nat.choose N 2 + 4 + Nat.choose (N - 2) 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => decide
  | succ m ih =>
    have hN3 : Nat.choose (2 + (m + 1)) 3 = Nat.choose (2 + m) 2 + Nat.choose (2 + m) 3 :=
      Nat.choose_succ_succ (2 + m) 2
    have hN2 : Nat.choose (2 + (m + 1)) 2 = Nat.choose (2 + m) 1 + Nat.choose (2 + m) 2 :=
      Nat.choose_succ_succ (2 + m) 1
    have hm3 : Nat.choose (m + 1) 3 = Nat.choose m 2 + Nat.choose m 3 :=
      Nat.choose_succ_succ m 2
    have hdiff := char2_johnson_matches_G7_r2 (2 + m) (by omega)
    rw [Nat.add_sub_cancel_left] at hdiff
    have hc1 : Nat.choose (2 + m) 1 = 2 + m := Nat.choose_one_right (2 + m)
    omega

/-- **General `k < p` Johnson-Kernel Inclusion**:
    When `k ≥ 1`, `k < r`, and `p ∣ (r - k)`, composing `johnsonLift (k - 1)` with `johnsonLift k`
    gives `(r - k) • johnsonLift (k - 1) = 0`, showing `im(d_{k-1, k}) ⊆ ker(d_{k, r-1})`. -/
theorem johnson_lift_comp_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] [CharP F p]
    {V : Type*} [AddCommGroup V] [Module F V]
    {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) (hdvd : p ∣ (r - k))
    {A : Finset X} (hA : A.card = r - 1) (Y : Finset X → V) :
    johnsonLift k (johnsonLift (k - 1) Y) A = 0 := by
  classical
  have hswap :
      ∑ B ∈ A.powersetCard k, ∑ D ∈ B.powersetCard (k - 1), Y D =
      ∑ D ∈ A.powersetCard (k - 1), ∑ _B ∈ (A.powersetCard k).filter (fun B => D ⊆ B), Y D := by
    have h1 : ∀ B ∈ A.powersetCard k,
        ∑ D ∈ B.powersetCard (k - 1), Y D =
        ∑ D ∈ A.powersetCard (k - 1), if D ⊆ B then Y D else 0 := by
      intro B hB
      have hBA : B ⊆ A := (mem_powersetCard.mp hB).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hDB, hDk⟩ => ⟨⟨hDB.trans hBA, hDk⟩, hDB⟩, fun ⟨⟨_, hDk⟩, hDB⟩ => ⟨hDB, hDk⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.sum_filter]
  dsimp only [johnsonLift]
  rw [hswap]
  refine Finset.sum_eq_zero fun D hD => ?_
  rcases mem_powersetCard.mp hD with ⟨hDA, hDcard⟩
  rw [Finset.sum_const]
  have hbij : ((A.powersetCard k).filter (fun B => D ⊆ B)).card = (A \ D).card := by
    symm
    refine Finset.card_nbij (fun u => insert u D) ?_ ?_ ?_
    · intro u hu
      rcases mem_sdiff.mp hu with ⟨huA, huD⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset huA hDA, ?_⟩, subset_insert u D⟩
      rw [card_insert_of_notMem huD, hDcard]; omega
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have h1 := (mem_sdiff.mp hu₁).2
      have : u₁ ∈ insert u₂ D := heq ▸ mem_insert_self u₁ D
      rcases mem_insert.mp this with rfl | hD1
      · rfl
      · exact absurd hD1 h1
    · intro B hB
      rcases mem_filter.mp hB with ⟨hBp, hDB⟩
      rcases mem_powersetCard.mp hBp with ⟨hBA, hBcard⟩
      have hdiff_card : (B \ D).card = 1 := by rw [card_sdiff_of_subset hDB, hBcard, hDcard]; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨u, hu_eq⟩
      have huBD : u ∈ B \ D := by rw [hu_eq]; exact mem_singleton_self u
      rcases mem_sdiff.mp huBD with ⟨huB, huD⟩
      refine ⟨u, mem_sdiff.mpr ⟨hBA huB, huD⟩, ?_⟩
      ext z
      simp only [mem_insert]
      constructor
      · rintro (rfl | hzD); exact huB; exact hDB hzD
      · intro hzB
        by_cases hzD : z ∈ D
        · exact Or.inr hzD
        · left
          have : z ∈ B \ D := mem_sdiff.mpr ⟨hzB, hzD⟩
          rw [hu_eq, mem_singleton] at this
          exact this
  rw [hbij, card_sdiff_of_subset hDA, hA, hDcard]
  have hsub : (r - 1) - (k - 1) = r - k := by omega
  rw [hsub, ← Nat.cast_smul_eq_nsmul F (r - k)]
  have h0 : ((r - k : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p (r - k)).mpr hdvd
  rw [h0, zero_smul]

end JohnsonWildSyzygies


/-! ### Section 5: Universal Characteristic-2 Saturation Theorem for Arbitrary MDS Arcs -/

section Char2UniversalArcSaturation

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- **Lagrange Leading-Coefficient Identity (Any Field `F`, Any Degree `d`)**:
    For any finite set `S` of cardinality `d + 1`, any function `t : X → F` injective on `S`,
    and any polynomial `P : F[X]` with `P.natDegree ≤ d`,
    `P.coeff d = ∑ j ∈ S, P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹`. -/
theorem lagrange_leading_coeff_identity {d : ℕ} {S : Finset X} (hScard : S.card = d + 1)
    (t : X → F) (ht : Set.InjOn t S) (P : Polynomial F) (hP : P.natDegree ≤ d) :
    P.coeff d = ∑ j ∈ S, P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹ := by
  classical
  let Q : Polynomial F :=
    ∑ j ∈ S, Polynomial.C (P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹) *
      ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))
  -- 1. Q agrees with P at every node `t i` (`i ∈ S`)
  have hQ_eval : ∀ i ∈ S, Q.eval (t i) = P.eval (t i) := by
    intro i hi
    have hmap : Q.eval (t i) = ∑ j ∈ S,
        (Polynomial.C (P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹) *
          ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).eval (t i) :=
      map_sum (Polynomial.evalRingHom (t i)) _ S
    rw [hmap, Finset.sum_eq_single i]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hprod_ne : (∏ k ∈ S.erase i, (t i - t k)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        have hki : k ≠ i := (mem_erase.mp hk).1
        have hkS : k ∈ S := (mem_erase.mp hk).2
        exact sub_ne_zero.mpr (fun h => hki (ht hkS hi h.symm))
      rw [mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]
    · intro j hj hji
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      have hi_er : i ∈ S.erase j := mem_erase.mpr ⟨hji.symm, hi⟩
      have h0 : (∏ k ∈ S.erase j, (t i - t k)) = 0 :=
        Finset.prod_eq_zero hi_er (sub_self (t i))
      rw [h0, mul_zero]
    · intro hi'; exact absurd hi hi'
  -- 2. Q has natDegree ≤ d
  have hQ_deg : Q.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le S _ fun j hj => ?_
    have hprod_deg : (∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).natDegree ≤ d := by
      calc (∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).natDegree
          ≤ ∑ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _k ∈ S.erase j, 1 := by
            refine Finset.sum_le_sum fun k _ => (Polynomial.natDegree_sub_le _ _).trans (by simp)
        _ = (S.erase j).card := by simp
        _ = d := by rw [card_erase_of_mem hj, hScard]; omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans hprod_deg
  -- 3. Hence `P = Q` because `P - Q` has `d + 1` distinct roots `t '' S` and natDegree ≤ d
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hroots_sub : S.image t ⊆ (P - Q).roots.toFinset := by
      intro x hx
      rcases mem_image.mp hx with ⟨i, hiS, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hQ_eval i hiS, sub_self]
    have hcard_img : (S.image t).card = d + 1 := by
      rw [card_image_of_injOn ht, hScard]
    have hle1 : d + 1 ≤ (P - Q).roots.card := by
      calc d + 1 = (S.image t).card := hcard_img.symm
        _ ≤ (P - Q).roots.toFinset.card := card_le_card hroots_sub
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    have hle2 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' _
    have hle3 : (P - Q).natDegree ≤ d :=
      (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ_deg)
    omega
  -- 4. Extract coefficient of X^d from `P = Q`
  have hcoeff_Q : Q.coeff d = ∑ j ∈ S, P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹ := by
    have hsum : Q.coeff d = ∑ j ∈ S,
        (Polynomial.C (P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹) *
          ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).coeff d :=
      map_sum (Polynomial.lcoeff F d) _ S
    rw [hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Polynomial.coeff_C_mul]
    have hmonic : (∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (t k)
    have hdeg_eq : (∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C (t k)]
      have h1 : ∀ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k)).natDegree = 1 :=
        fun k _ => Polynomial.natDegree_X_sub_C (t k)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj, hScard]
      omega
    have hcoeff1 : (∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (t k))).coeff d = 1 := by
      rw [← hdeg_eq]; exact hmonic.leadingCoeff
    rw [hcoeff1, mul_one]
  calc P.coeff d = Q.coeff d := congrArg (fun f => f.coeff d) hPQ
    _ = ∑ j ∈ S, P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹ := hcoeff_Q

private lemma char2_add_self [CharP F 2] (a : F) : a + a = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have : a + a = (2 : F) * a := by ring
  rw [this, h2, zero_mul]

private lemma char2_sub_eq_add [CharP F 2] (a b : F) : a - b = a + b := by
  have hb : -b = b := neg_eq_iff_add_eq_zero.mpr (char2_add_self (F := F) b)
  rw [sub_eq_add_neg, hb]

private lemma prod_linear_deg_and_coeff {ι : Type*} [DecidableEq ι] (I : Finset ι) (c : ι → F × F) :
    (∏ ℓ ∈ I, (Polynomial.C (c ℓ).1 + Polynomial.C (c ℓ).2 * Polynomial.X)).natDegree ≤ I.card ∧
    (∏ ℓ ∈ I, (Polynomial.C (c ℓ).1 + Polynomial.C (c ℓ).2 * Polynomial.X)).coeff I.card =
      ∏ ℓ ∈ I, (c ℓ).2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert ℓ₀ I' hℓ₀ ih =>
    rw [Finset.prod_insert hℓ₀, Finset.prod_insert hℓ₀, card_insert_of_notMem hℓ₀]
    set Q' := ∏ ℓ ∈ I', (Polynomial.C (c ℓ).1 + Polynomial.C (c ℓ).2 * Polynomial.X)
    have hdeg1 : (Polynomial.C (c ℓ₀).1 + Polynomial.C (c ℓ₀).2 * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    constructor
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hQ0 : Q'.coeff (I'.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ0, mul_zero, zero_add, ih.2]

/-- Explicit atomic characteristic-2 star-tensor solution supported on an `(r + d + 1)`-subset `T ⊆ X₀`:
    `x_T(C) = (∏ k ∈ T \ C, α C (v k))⁻¹` for `C ⊆ T`, and `0` otherwise. -/
noncomputable def char2AtomicArcSol {r : ℕ} (X₀ T : Finset X)
    (v : X → (Fin (r + 1) → F)) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F) :
    RSubsetOn X₀ r → F := fun C =>
  if C.val ⊆ T then (∏ k ∈ T \ C.val, α C.val (v k))⁻¹ else 0

/-- **Universal Characteristic-2 Atomic Solution Theorem (Arbitrary MDS Arcs, Any `r ≥ 1`, Any `d`)**:
    Over `[CharP F 2]`, for ANY MDS arc `(X₀, v, α)` satisfying the Plücker 2D-projection
    identities on `(r - 1)`-subsets `A`, the explicit atomic solution `char2AtomicArcSol X₀ T v α`
    for ANY `(r + d + 1)`-subset `T ⊆ X₀` belongs to `ArcStarSubspace d r X₀ α`. -/
theorem char2_atomic_sol_mem_arcStar [CharP F 2] {d r : ℕ} (hr1 : 1 ≤ r)
    {X₀ T : Finset X} (hTsub : T ⊆ X₀) (hTcard : T.card = r + d + 1)
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hvan : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ C, α C (v j) = 0)
    (harc : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ X₀ \ C, α C (v j) ≠ 0)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ j₁ ∈ X₀ \ A, ∀ j₂ ∈ X₀ \ A, j₁ ≠ j₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ j ∈ X₀ \ A,
        α (insert j A) w = c₁ * α (insert j A) (v j₁) + c₂ * α (insert j A) (v j₂))
    (hplucker : ∀ A ⊆ X₀, A.card = r - 1 → ∀ j₁ ∈ X₀ \ A, ∀ j₂ ∈ X₀ \ A, j₁ ≠ j₂ →
      ∀ j ∈ X₀ \ A, ∀ k ∈ X₀ \ A,
        α (insert j₁ A) (v j₂) * α (insert j A) (v k) =
          α (insert j A) (v j₁) * α (insert k A) (v j₂) +
          α (insert k A) (v j₁) * α (insert j A) (v j₂)) :
    char2AtomicArcSol X₀ T v α ∈ ArcStarSubspace d r X₀ α := by
  classical
  intro A hAsub hAcard ξ
  by_cases hAT : A ⊆ T
  · let R : Finset X := T \ A
    have hRsub : R ⊆ X₀ \ A := sdiff_subset_sdiff hTsub subset_rfl
    have hRcard : R.card = d + 2 := by
      rw [card_sdiff_of_subset hAT, hTcard, hAcard]; omega
    rw [← Finset.sum_sdiff hRsub]
    have hout : ∑ u ∈ (X₀ \ A) \ R,
        evalRSubsetOn (char2AtomicArcSol X₀ T v α) (insert u A) *
          (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have huR : u ∉ R := (mem_sdiff.mp hu).2
      have huA : u ∉ A := (mem_sdiff.mp (mem_sdiff.mp hu).1).2
      have huT : u ∉ T := fun h => huR (mem_sdiff.mpr ⟨h, huA⟩)
      have hnot : ¬ (insert u A ⊆ T) := fun h => huT (h (mem_insert_self u A))
      by_cases hm : insert u A ∈ X₀.powersetCard r
      · simp [evalRSubsetOn, hm, char2AtomicArcSol, hnot]
      · simp [evalRSubsetOn, hm]
    rw [hout, zero_add]
    -- Pick two distinct elements `j₁, j₂ ∈ R`
    have hRpos : 0 < R.card := by omega
    rcases Finset.card_pos.mp hRpos with ⟨j₁, hj₁R⟩
    have hR1pos : 0 < (R.erase j₁).card := by rw [card_erase_of_mem hj₁R, hRcard]; omega
    rcases Finset.card_pos.mp hR1pos with ⟨j₂, hj₂_er⟩
    have hj₂ne : j₂ ≠ j₁ := (mem_erase.mp hj₂_er).1
    have hj₂R : j₂ ∈ R := (mem_erase.mp hj₂_er).2
    let S : Finset X := R.erase j₁
    have hScard : S.card = d + 1 := by rw [card_erase_of_mem hj₁R, hRcard]; omega
    let a : X → F := fun j => α (insert j A) (v j₁)
    let b : X → F := fun j => α (insert j A) (v j₂)
    let D : F := b j₁
    have hj₁XA : j₁ ∈ X₀ \ A := hRsub hj₁R
    have hj₂XA : j₂ ∈ X₀ \ A := hRsub hj₂R
    have hD_ne : D ≠ 0 := by
      have hsub : insert j₁ A ⊆ X₀ := insert_subset (mem_sdiff.mp hj₁XA).1 hAsub
      have hcard : (insert j₁ A).card = r := by
        rw [card_insert_of_notMem (mem_sdiff.mp hj₁XA).2, hAcard]; omega
      have hj₂not : j₂ ∈ X₀ \ insert j₁ A := by
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hj₂XA).1, ?_⟩
        simp [hj₂ne, (mem_sdiff.mp hj₂XA).2]
      exact harc (insert j₁ A) hsub hcard j₂ hj₂not
    have ha_j₁ : a j₁ = 0 := by
      have hsub : insert j₁ A ⊆ X₀ := insert_subset (mem_sdiff.mp hj₁XA).1 hAsub
      have hcard : (insert j₁ A).card = r := by
        rw [card_insert_of_notMem (mem_sdiff.mp hj₁XA).2, hAcard]; omega
      exact hvan (insert j₁ A) hsub hcard j₁ (mem_insert_self j₁ A)
    have ha_ne : ∀ j ∈ S, a j ≠ 0 := by
      intro j hj
      have hjne : j ≠ j₁ := (mem_erase.mp hj).1
      have hjR : j ∈ R := (mem_erase.mp hj).2
      have hjXA : j ∈ X₀ \ A := hRsub hjR
      have hsub : insert j A ⊆ X₀ := insert_subset (mem_sdiff.mp hjXA).1 hAsub
      have hcard : (insert j A).card = r := by
        rw [card_insert_of_notMem (mem_sdiff.mp hjXA).2, hAcard]; omega
      have hj₁not : j₁ ∈ X₀ \ insert j A := by
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hj₁XA).1, ?_⟩
        simp [hjne.symm, (mem_sdiff.mp hj₁XA).2]
      exact harc (insert j A) hsub hcard j₁ hj₁not
    let t : X → F := fun j => b j / a j
    have ht_inj : Set.InjOn t S := by
      intro j hj k hk hjk
      by_contra hne
      have hjR : j ∈ R := (mem_erase.mp hj).2
      have hkR : k ∈ R := (mem_erase.mp hk).2
      have hjXA : j ∈ X₀ \ A := hRsub hjR
      have hkXA : k ∈ X₀ \ A := hRsub hkR
      have hpl := hplucker A hAsub hAcard j₁ hj₁XA j₂ hj₂XA hj₂ne.symm j hjXA k hkXA
      have hzero : a j * b k + a k * b j = 0 := by
        have haj : a j ≠ 0 := ha_ne j hj
        have hak : a k ≠ 0 := ha_ne k hk
        have hcross : b j * a k = b k * a j := (div_eq_div_iff haj hak).mp hjk
        have hcomm : a j * b k = a k * b j := by
          calc a j * b k = b k * a j := mul_comm _ _
            _ = b j * a k := hcross.symm
            _ = a k * b j := mul_comm _ _
        rw [hcomm]; exact char2_add_self _
      rw [hzero] at hpl
      have hsub : insert j A ⊆ X₀ := insert_subset (mem_sdiff.mp hjXA).1 hAsub
      have hcard : (insert j A).card = r := by
        rw [card_insert_of_notMem (mem_sdiff.mp hjXA).2, hAcard]; omega
      have hknot : k ∈ X₀ \ insert j A := by
        refine mem_sdiff.mpr ⟨(mem_sdiff.mp hkXA).1, ?_⟩
        simp [Ne.symm hne, (mem_sdiff.mp hkXA).2]
      have hαne : α (insert j A) (v k) ≠ 0 := harc (insert j A) hsub hcard k hknot
      exact mul_ne_zero hD_ne hαne hpl
    have hcoeff_ex : ∀ ℓ : Fin d, ∃ c : F × F, ∀ j ∈ X₀ \ A,
        α (insert j A) (ξ ℓ) = c.1 * a j + c.2 * b j := by
      intro ℓ
      rcases hproj A hAsub hAcard j₁ hj₁XA j₂ hj₂XA hj₂ne.symm (ξ ℓ) with ⟨c₁, c₂, hc⟩
      exact ⟨(c₁, c₂), hc⟩
    choose c hc using hcoeff_ex
    let P : Polynomial F := ∏ ℓ : Fin d, (Polynomial.C (c ℓ).1 + Polynomial.C (c ℓ).2 * Polynomial.X)
    have hP_pair := prod_linear_deg_and_coeff (Finset.univ : Finset (Fin d)) c
    have hP_deg : P.natDegree ≤ d := by simpa using hP_pair.1
    have hP_coeff : P.coeff d = ∏ ℓ : Fin d, (c ℓ).2 := by simpa using hP_pair.2
    -- Split `∑ j ∈ R` into `j₁` and `S = R.erase j₁`
    rw [← Finset.add_sum_erase _ _ hj₁R]
    -- Common scaling factor `K = D^d * (∏ k ∈ S, a k)⁻¹`? Let's compute exact value of each term!
    -- For ANY `j ∈ R`, `T \ insert j A = R.erase j` and `insert j A ∈ X₀.powersetCard r`, `insert j A ⊆ T`.
    have hmem_R : ∀ j ∈ R, insert j A ∈ X₀.powersetCard r ∧ insert j A ⊆ T ∧ T \ insert j A = R.erase j := by
      intro j hj
      have hjT : j ∈ T := (mem_sdiff.mp hj).1
      have hjA : j ∉ A := (mem_sdiff.mp hj).2
      refine ⟨mem_powersetCard.mpr ⟨insert_subset (hTsub hjT) hAsub, ?_⟩, insert_subset hjT hAT, ?_⟩
      · rw [card_insert_of_notMem hjA, hAcard]; omega
      · ext z; simp only [R, mem_sdiff, mem_insert, mem_erase]; tauto
    -- 1. Evaluate the `j = j₁` term:
    --    `α (insert j₁ A) (v k) = a k`? Wait: by `hplucker`, `D * α (insert j₁ A) (v k) = 0 + a k * D`,
    --    so `α (insert j₁ A) (v k) = a k`!!
    have hα_j₁ : ∀ k ∈ S, α (insert j₁ A) (v k) = a k := by
      intro k hk
      have hkXA : k ∈ X₀ \ A := hRsub (mem_erase.mp hk).2
      have hpl := hplucker A hAsub hAcard j₁ hj₁XA j₂ hj₂XA hj₂ne.symm j₁ hj₁XA k hkXA
      change D * α (insert j₁ A) (v k) = a j₁ * b k + a k * D at hpl
      rw [ha_j₁, zero_mul, zero_add, mul_comm (a k) D] at hpl
      exact mul_left_cancel₀ hD_ne hpl
    have hterm_j₁ :
        evalRSubsetOn (char2AtomicArcSol X₀ T v α) (insert j₁ A) *
          (∏ ℓ : Fin d, α (insert j₁ A) (ξ ℓ)) =
        D ^ d * (∏ k ∈ S, a k)⁻¹ * P.coeff d := by
      rcases hmem_R j₁ hj₁R with ⟨hm, hsubT, hsdiff⟩
      simp only [evalRSubsetOn, hm, ↓reduceDIte, char2AtomicArcSol, hsubT, ↓reduceIte, hsdiff]
      have hden : (∏ k ∈ S, α (insert j₁ A) (v k)) = ∏ k ∈ S, a k :=
        Finset.prod_congr rfl fun k hk => hα_j₁ k hk
      have hnum : (∏ ℓ : Fin d, α (insert j₁ A) (ξ ℓ)) = D ^ d * P.coeff d := by
        have hpow : D ^ d = ∏ _ℓ : Fin d, D := by simp
        rw [hP_coeff, hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        rw [hc ℓ j₁ hj₁XA, ha_j₁, mul_zero, zero_add, mul_comm]
      rw [hden, hnum]; ring
    -- 2. Evaluate each `j ∈ S` term:
    have hterm_S : ∀ j ∈ S,
        evalRSubsetOn (char2AtomicArcSol X₀ T v α) (insert j A) *
          (∏ ℓ : Fin d, α (insert j A) (ξ ℓ)) =
        D ^ d * (∏ k ∈ S, a k)⁻¹ * (P.eval (t j) * (∏ k ∈ S.erase j, (t j - t k))⁻¹) := by
      intro j hj
      have hjne : j ≠ j₁ := (mem_erase.mp hj).1
      have hjR : j ∈ R := (mem_erase.mp hj).2
      have hjXA : j ∈ X₀ \ A := hRsub hjR
      have haj_ne : a j ≠ 0 := ha_ne j hj
      rcases hmem_R j hjR with ⟨hm, hsubT, hsdiff⟩
      simp only [evalRSubsetOn, hm, ↓reduceDIte, char2AtomicArcSol, hsubT, ↓reduceIte, hsdiff]
      -- Numerator: `∏ ℓ, α (insert j A) (ξ ℓ) = (a j)^d * P.eval (t j)`
      have hnum : (∏ ℓ : Fin d, α (insert j A) (ξ ℓ)) = (a j) ^ d * P.eval (t j) := by
        have hPeval : P.eval (t j) = ∏ ℓ : Fin d, ((c ℓ).1 + (c ℓ).2 * t j) := by
          simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
        have hpow : (a j) ^ d = ∏ _ℓ : Fin d, a j := by simp
        rw [hPeval, hpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ℓ _ => ?_
        rw [hc ℓ j hjXA]
        dsimp only [t]
        field_simp [haj_ne]
      -- Denominator: split `R.erase j` into `j₁` and `S.erase j`
      have hj₁_er : j₁ ∈ R.erase j := mem_erase.mpr ⟨hjne.symm, hj₁R⟩
      have her_eq : (R.erase j).erase j₁ = S.erase j := by
        ext z; simp only [S, mem_erase]; tauto
      have hden_split : (∏ k ∈ R.erase j, α (insert j A) (v k)) =
          a j * ∏ k ∈ S.erase j, α (insert j A) (v k) := by
        rw [← Finset.mul_prod_erase _ _ hj₁_er, her_eq]
      -- For each `k ∈ S.erase j`, `α (insert j A) (v k) = D⁻¹ * a j * a k * (t j - t k)`!
      have hα_jk : ∀ k ∈ S.erase j,
          α (insert j A) (v k) = D⁻¹ * a j * a k * (t j - t k) := by
        intro k hk
        have hkS : k ∈ S := (mem_erase.mp hk).2
        have hkXA : k ∈ X₀ \ A := hRsub (mem_erase.mp hkS).2
        have hak_ne : a k ≠ 0 := ha_ne k hkS
        have hpl := hplucker A hAsub hAcard j₁ hj₁XA j₂ hj₂XA hj₂ne.symm j hjXA k hkXA
        change D * α (insert j A) (v k) = a j * b k + a k * b j at hpl
        rw [char2_sub_eq_add]
        dsimp only [t]
        apply mul_left_cancel₀ hD_ne
        rw [hpl]
        field_simp [hD_ne, haj_ne, hak_ne]
        ring
      have hcard_Ser : (S.erase j).card = d := by rw [card_erase_of_mem hj, hScard]; omega
      have hprod_aS : a j * (∏ k ∈ S.erase j, a k) = ∏ k ∈ S, a k := Finset.mul_prod_erase S a hj
      have hprod_S_ne : (∏ k ∈ S, a k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => ha_ne k hk
      have hprod_t_ne : (∏ k ∈ S.erase j, (t j - t k)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
        exact sub_ne_zero.mpr (fun h => (mem_erase.mp hk).1 (ht_inj (mem_erase.mp hk).2 hj h.symm))
      have hden_full : (∏ k ∈ R.erase j, α (insert j A) (v k)) =
          (D ^ d)⁻¹ * (a j) ^ d * (∏ k ∈ S, a k) * (∏ k ∈ S.erase j, (t j - t k)) := by
        rw [hden_split, Finset.prod_congr rfl hα_jk]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.prod_const, hcard_Ser, inv_pow]
        calc a j * ((D ^ d)⁻¹ * a j ^ d * (∏ k ∈ S.erase j, a k) * ∏ k ∈ S.erase j, (t j - t k))
            = (D ^ d)⁻¹ * a j ^ d * (a j * ∏ k ∈ S.erase j, a k) * ∏ k ∈ S.erase j, (t j - t k) := by ring
          _ = (D ^ d)⁻¹ * a j ^ d * (∏ k ∈ S, a k) * ∏ k ∈ S.erase j, (t j - t k) := by rw [hprod_aS]
      rw [hden_full, hnum]
      field_simp [hD_ne, haj_ne, hprod_S_ne, hprod_t_ne]
    -- 3. Combine `j₁` and `S` via `lagrange_leading_coeff_identity` + `char2_add_self`!
    rw [hterm_j₁, Finset.sum_congr rfl hterm_S, ← Finset.mul_sum, ← mul_add,
        ← lagrange_leading_coeff_identity hScard t ht_inj P hP_deg,
        char2_add_self, mul_zero]
  · refine Finset.sum_eq_zero fun u _ => ?_
    have hnot : ¬ (insert u A ⊆ T) := fun h => hAT ((subset_insert u A).trans h)
    by_cases hm : insert u A ∈ X₀.powersetCard r
    · simp [evalRSubsetOn, hm, char2AtomicArcSol, hnot]
    · simp [evalRSubsetOn, hm]

/-- **Universal Characteristic-2 Saturation Theorem (Arbitrary MDS Arcs, Any `r ≥ 1`, Any `d`)**:
    Over ANY field `F` of characteristic `2`, for ANY `1 ≤ r`, ANY `d : ℕ`, and ANY MDS arc
    `(X₀, v, α)` with `d + 1 ≤ X₀.card` satisfying the Plücker 2D-projection identities
    (NO curve assumption whatsoever!),
    `Module.finrank F (ArcStarSubspace d r X₀ α) = Nat.choose (X₀.card - (d + 1)) r`. -/
theorem char2_arcStar_finrank_eq [CharP F 2] {d r : ℕ} (hr1 : 1 ≤ r)
    {X₀ : Finset X} (hdN : d + 1 ≤ X₀.card)
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (hvan : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ C, α C (v j) = 0)
    (harc : ∀ C ⊆ X₀, C.card = r → ∀ j ∈ X₀ \ C, α C (v j) ≠ 0)
    (hnondeg : ∀ C ⊆ X₀, C.card = r → ∃ w, α C w ≠ 0)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ j₁ ∈ X₀ \ A, ∀ j₂ ∈ X₀ \ A, j₁ ≠ j₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ j ∈ X₀ \ A,
        α (insert j A) w = c₁ * α (insert j A) (v j₁) + c₂ * α (insert j A) (v j₂))
    (hplucker : ∀ A ⊆ X₀, A.card = r - 1 → ∀ j₁ ∈ X₀ \ A, ∀ j₂ ∈ X₀ \ A, j₁ ≠ j₂ →
      ∀ j ∈ X₀ \ A, ∀ k ∈ X₀ \ A,
        α (insert j₁ A) (v j₂) * α (insert j A) (v k) =
          α (insert j A) (v j₁) * α (insert k A) (v j₂) +
          α (insert k A) (v j₁) * α (insert j A) (v j₂)) :
    Module.finrank F (ArcStarSubspace d r X₀ α) = Nat.choose (X₀.card - (d + 1)) r := by
  classical
  rcases Finset.exists_subset_card_eq hdN with ⟨T₀, hT₀sub, hT₀card⟩
  have hinj := arcStarRestr_injective hr1 hT₀sub hT₀card v α hvan harc hnondeg
  -- Show `arcStarRestr` is ALSO surjective using the atomic basis `char2AtomicArcSol X₀ (C ∪ T₀) v α`!
  have hsurj : Function.Surjective (arcStarRestr d r X₀ T₀ α) := by
    intro g
    -- For each `C₀` disjoint from `T₀`, `x_{C₀ ∪ T₀}` is nonzero at `C₀` and `0` on all other disjoint `C`!
    let atomicAt : {C : RSubsetOn X₀ r // Disjoint C.val T₀} → ArcStarSubspace d r X₀ α := fun C₀ =>
      ⟨char2AtomicArcSol X₀ (C₀.val.val ∪ T₀) v α, by
        have hsub : C₀.val.val ∪ T₀ ⊆ X₀ := union_subset (mem_powersetCard.mp C₀.val.property).1 hT₀sub
        have hcard : (C₀.val.val ∪ T₀).card = r + d + 1 := by
          rw [card_union_of_disjoint C₀.property, (mem_powersetCard.mp C₀.val.property).2, hT₀card]; omega
        exact char2_atomic_sol_mem_arcStar hr1 hsub hcard v α hvan harc hproj hplucker⟩
    have hdiag_ne : ∀ C₀ : {C : RSubsetOn X₀ r // Disjoint C.val T₀},
        (atomicAt C₀).val C₀.val ≠ 0 := by
      intro C₀
      have hsub : C₀.val.val ⊆ C₀.val.val ∪ T₀ := subset_union_left
      simp only [atomicAt, char2AtomicArcSol, hsub, ↓reduceIte, ne_eq, inv_eq_zero]
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      have hkT : k ∈ T₀ := by
        rcases mem_sdiff.mp hk with ⟨hku, hkC⟩
        exact (mem_union.mp hku).resolve_left hkC
      have hknotC : k ∉ C₀.val.val := (mem_sdiff.mp hk).2
      exact harc C₀.val.val (mem_powersetCard.mp C₀.val.property).1
        (mem_powersetCard.mp C₀.val.property).2 k (mem_sdiff.mpr ⟨hT₀sub hkT, hknotC⟩)
    have hoff_zero : ∀ C₀ C : {C : RSubsetOn X₀ r // Disjoint C.val T₀},
        C ≠ C₀ → (atomicAt C₀).val C.val = 0 := by
      intro C₀ C hne
      have hnot : ¬ (C.val.val ⊆ C₀.val.val ∪ T₀) := by
        intro hsub
        have hsub0 : C.val.val ⊆ C₀.val.val := by
          intro z hz
          exact (mem_union.mp (hsub hz)).resolve_right (Finset.disjoint_left.mp C.property hz)
        have heq_set : C.val.val = C₀.val.val :=
          Finset.eq_of_subset_of_card_le hsub0
            (by rw [(mem_powersetCard.mp C.val.property).2, (mem_powersetCard.mp C₀.val.property).2])
        exact hne (Subtype.ext (Subtype.ext heq_set))
      simp only [atomicAt, char2AtomicArcSol, hnot, ↓reduceIte]
    refine ⟨∑ C₀ : {C : RSubsetOn X₀ r // Disjoint C.val T₀},
        (g C₀ * ((atomicAt C₀).val C₀.val)⁻¹) • atomicAt C₀, ?_⟩
    ext C
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcStarRestr,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single C]
    · rw [mul_assoc, inv_mul_cancel₀ (hdiag_ne C), mul_one]
    · intro C₀ _ hne
      rw [hoff_zero C₀ C hne.symm, mul_zero]
    · intro hC'; exact absurd (mem_univ C) hC'
  have hequiv := LinearEquiv.ofBijective (arcStarRestr d r X₀ T₀ α) ⟨hinj, hsurj⟩
  rw [hequiv.finrank_eq, Module.finrank_pi, card_disjRSubsetOn hT₀sub hT₀card]

end Char2UniversalArcSaturation

end FiniteFieldFermat.Stage6
