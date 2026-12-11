import FiniteFieldFermat.Stage15TwistedFrobeniusGale

/-!
# Stage 16: Sharp `2r + 2` Support Bound, Exact Dual Identification & `σ`-Twisted Lift Obstruction

This module establishes the elementary algebraic bridge connecting **Stage 15** (`σ`-twisted
Frobenius Veronese dependencies and `σ`-twisted Gale self-duality) to **1-dimensional arc lift
obstructions** (R1 + R3 synthesis):

1. **Sharp Support Lower Bound (`twistedVeroneseDep_support_card_ge_two_mul_add_two`)**:
   On any arc `p : Fin N → Fin (r + 1) → F` (over any field `F` and any field automorphism
   `σ : F ≃+* F`), every nonzero `lam ∈ twistedVeroneseDep σ p` has support size `≥ 2 * r + 2`
   (sharpening Stage 15's `r + 2` bound to the exact optimum).
2. **Automatic Nowhere-Zero & Dimension `≤ 1` at `N = 2 * r + 2`**:
   At the boundary size `N = 2 * r + 2`, every nonzero `lam ∈ twistedVeroneseDep σ p` is
   automatically nowhere-zero (`twistedVeroneseDep_nowhere_zero_of_card_eq`), and
   `Module.finrank F (twistedVeroneseDep σ p) ≤ 1` (`finrank_twistedVeroneseDep_le_one_of_card_eq`).
3. **Exact Orthogonal Complement Identification (`range_twistedCodewordMap_eq_ker_colSumMap`)**:
   For a `(2r + 2)`-arc with nonzero `lam ∈ twistedVeroneseDep σ p`, the column-dependency space
   `ker (colSumMap p)` equals `{ fun j => lam j * σ (∑ a, α a * p j a) | α : Fin (r + 1) → F }`.
4. **Exact Lift–Extension Equivalence (`liftPoint_arc_iff_isArcExtension_dualTargetPoint`)**:
   Lifting `p` by `z : Fin (2 * r + 2) → F` to `liftPoint p z : Fin (2 * r + 2) → Fin (r + 2) → F`
   yields a `(2r + 2)`-arc in `ℙ^{r+1}(F)` **if and only if** the dual target point
   `dualTargetPoint σ p lam z : Fin (r + 1) → F` (with `a`-th coordinate
   `σ⁻¹ (∑ j, lam j * z j * σ (p j a))`) is an arc extension point of `p` in `ℙ^r(F)`.
   Moreover, `dualTargetPoint σ p lam` is surjective onto `Fin (r + 1) → F`.
5. **Complete-Arc Lift Obstruction (`no_arc_lift_of_complete_of_twistedVeroneseDep`,
   `no_arc_lift_of_complete_of_twistedGaleSelfDual`)**:
   Any complete `(2r + 2)`-arc in `ℙ^r(F)` admitting a nontrivial `σ`-twisted Veronese dependency
   (in particular, any complete `σ`-twisted Gale self-dual simplex union, such as Glynn's `10`-arc
   in `ℙ^4(𝔽_9)` with `σ(x) = x^3` or `RNC_4` with `σ = id`) admits **zero** `(2r + 2)`-arc lifts
   to `ℙ^{r+1}(F)`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage16

open FiniteFieldFermat.Stage4CremonaCastelnuovo
open FiniteFieldFermat.Stage12
open FiniteFieldFermat.Stage15

variable {F : Type*} [Field F]

/-! ## Section 1: Sharp `2r + 2` Support Lower Bound & Uniqueness at `N = 2r + 2` -/

section SharpSupportBound

/-- The linear map sending a weight vector `u : S → F` to the weighted sum of points
    `∑ j : S, u j • p j.1`. Its kernel is the space of linear dependencies among `{p j | j ∈ S}`. -/
def subColSumMap {r N : ℕ} (p : Fin N → Fin (r + 1) → F) (S : Finset (Fin N)) :
    (S → F) →ₗ[F] (Fin (r + 1) → F) where
  toFun u a := ∑ j : S, u j * p j.1 a
  map_add' u v := by
    ext a
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The `F`-linear map sending `β : Fin (r + 1) → F` to the `σ`-twisted codeword
    `j ↦ lam j * ∑ b, β b * σ (p j b)` restricted to `S`. -/
def subTwistedCodewordMap (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F)
    (lam : Fin N → F) (S : Finset (Fin N)) :
    (Fin (r + 1) → F) →ₗ[F] (S → F) where
  toFun β j := lam j.1 * ∑ b : Fin (r + 1), β b * σ (p j.1 b)
  map_add' β₁ β₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c β := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

private lemma span_eq_top_of_arc_subset {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {S : Finset (Fin N)} (hcard : r + 1 ≤ S.card) :
    Submodule.span F (Set.range (fun j : S => p j.1)) = ⊤ := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hliT : LinearIndependent F (fun j : T => p j.1) := harc T (by omega)
  have hspanT : Submodule.span F (Set.range (fun j : T => p j.1)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hliT, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
  refine top_unique ?_
  rw [← hspanT]
  apply Submodule.span_mono
  rintro _ ⟨⟨j, hjT⟩, rfl⟩
  exact ⟨⟨j, hTS hjT⟩, rfl⟩

private lemma subColSumMap_surjective_of_arc {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {S : Finset (Fin N)} (hcard : r + 1 ≤ S.card) :
    Function.Surjective (subColSumMap p S) := by
  have htop := span_eq_top_of_arc_subset harc hcard
  intro v
  have hv : v ∈ Submodule.span F (Set.range (fun j : S => p j.1)) := by
    rw [htop]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  ext a
  have hca := congr_fun hc a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca
  exact hca

private lemma linearForm_eq_zero_of_vanish_on_arc {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    {S : Finset (Fin N)} (hcard : r + 1 ≤ S.card)
    {α : Fin (r + 1) → F} (hvan : ∀ j : S, ∑ a : Fin (r + 1), α a * p j.1 a = 0) :
    α = 0 := by
  let L : (Fin (r + 1) → F) →ₗ[F] F :=
    { toFun := fun v => ∑ a : Fin (r + 1), α a * v a
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  have hker : Submodule.span F (Set.range (fun j : S => p j.1)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hvan j
  rw [span_eq_top_of_arc_subset harc hcard] at hker
  ext a
  have ha : L (Pi.single a 1) = 0 := LinearMap.mem_ker.mp (hker trivial)
  simpa [L, Pi.single_apply] using ha

/-- **Sharp Universal Support Lower Bound (`2r + 2`)**:
    On any arc `p : Fin N → Fin (r + 1) → F`, every nonzero `lam ∈ twistedVeroneseDep σ p`
    has support size `≥ 2 * r + 2`. -/
theorem twistedVeroneseDep_support_card_ge_two_mul_add_two [DecidableEq F] (σ : F ≃+* F)
    {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0) :
    2 * r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card := by
  have hr2 : r + 2 ≤ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card :=
    twistedVeroneseDep_support_card_ge_r_add_two σ harc hlam hne
  generalize hsupp : Finset.univ.filter (fun j : Fin N => lam j ≠ 0) = supp at hr2 ⊢
  have hmem_iff : ∀ j : Fin N, j ∈ supp ↔ lam j ≠ 0 := fun j => by
    rw [← hsupp]; simp
  have hcard : r + 1 ≤ supp.card := by omega
  -- `subColSumMap p supp` is surjective, so `finrank (ker) = supp.card - (r + 1)`
  have hsurj : Function.Surjective (subColSumMap p supp) :=
    subColSumMap_surjective_of_arc harc hcard
  have hrange_top : LinearMap.range (subColSumMap p supp) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (subColSumMap p supp)
  rw [hrange_top, finrank_top, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hrank_null
  -- `subTwistedCodewordMap σ p lam supp` is injective and maps into `ker (subColSumMap p supp)`
  have hinj : Function.Injective (subTwistedCodewordMap σ p lam supp) := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have hvan : ∀ j : supp, ∑ b : Fin (r + 1), σ.symm (β b) * p j.1 b = 0 := by
      intro j
      have hj := congr_fun hβ j
      simp only [subTwistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      have hlam_nz : lam j.1 ≠ 0 := (hmem_iff j.1).mp j.2
      have hsum0 : ∑ b : Fin (r + 1), β b * σ (p j.1 b) = 0 :=
        (mul_eq_zero.mp hj).resolve_left hlam_nz
      have hsymm : σ.symm (∑ b : Fin (r + 1), β b * σ (p j.1 b)) = 0 := by
        rw [hsum0, map_zero]
      simpa [map_sum, map_mul] using hsymm
    have hα0 := linearForm_eq_zero_of_vanish_on_arc harc hcard hvan
    ext b
    have hb := congr_fun hα0 b
    simpa using congr_arg σ hb
  have hle_ker :
      LinearMap.range (subTwistedCodewordMap σ p lam supp) ≤
        LinearMap.ker (subColSumMap p supp) := by
    rintro _ ⟨β, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    simp only [subColSumMap, subTwistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply]
    have hrew : (∑ j : supp, (lam j.1 * ∑ b : Fin (r + 1), β b * σ (p j.1 b)) * p j.1 a) =
        ∑ b : Fin (r + 1), β b * ∑ j : supp, lam j.1 * (p j.1 a * σ (p j.1 b)) := by
      calc (∑ j : supp, (lam j.1 * ∑ b : Fin (r + 1), β b * σ (p j.1 b)) * p j.1 a)
          = ∑ j : supp, ∑ b : Fin (r + 1),
              β b * (lam j.1 * (p j.1 a * σ (p j.1 b))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ b : Fin (r + 1), ∑ j : supp,
              β b * (lam j.1 * (p j.1 a * σ (p j.1 b))) := Finset.sum_comm
        _ = ∑ b : Fin (r + 1), β b * ∑ j : supp, lam j.1 * (p j.1 a * σ (p j.1 b)) := by
              refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hfull : ∑ j : supp, lam j.1 * (p j.1 a * σ (p j.1 b)) =
        ∑ j : Fin N, lam j * (p j a * σ (p j b)) := by
      rw [Finset.sum_coe_sort supp (fun j => lam j * (p j a * σ (p j b)))]
      refine Finset.sum_subset (Finset.subset_univ supp) ?_
      intro j _ hjn
      have hlam0 : lam j = 0 := not_not.mp ((not_iff_not.mpr (hmem_iff j)).mp hjn)
      simp [hlam0]
    rw [hfull, (mem_twistedVeroneseDep_iff σ).mp hlam a b, mul_zero]
  have hfin_range :
      Module.finrank F (LinearMap.range (subTwistedCodewordMap σ p lam supp)) = r + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfin_le :
      Module.finrank F (LinearMap.range (subTwistedCodewordMap σ p lam supp)) ≤
        Module.finrank F (LinearMap.ker (subColSumMap p supp)) :=
    Submodule.finrank_mono hle_ker
  omega

/-- **Automatic Nowhere-Zero at `N = 2r + 2`**:
    On any `(2r + 2)`-arc `p : Fin (2 * r + 2) → Fin (r + 1) → F`, every nonzero
    `lam ∈ twistedVeroneseDep σ p` is nowhere-zero. -/
theorem twistedVeroneseDep_nowhere_zero_of_card_eq (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0) :
    ∀ j : Fin (2 * r + 2), lam j ≠ 0 := by
  classical
  have hge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc hlam hne
  have huniv : Finset.univ.filter (fun j : Fin (2 * r + 2) => lam j ≠ 0) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle : (Finset.univ.filter (fun j : Fin (2 * r + 2) => lam j ≠ 0)).card ≤
        (Finset.univ : Finset (Fin (2 * r + 2))).card := Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
    omega
  intro j
  have hj : j ∈ Finset.univ.filter (fun j : Fin (2 * r + 2) => lam j ≠ 0) := by
    rw [huniv]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

/-- **Uniqueness (`dim ≤ 1`) at `N = 2r + 2`**:
    On any `(2r + 2)`-arc `p : Fin (2 * r + 2) → Fin (r + 1) → F`, the `σ`-twisted Veronese
    dependency space has dimension at most `1`. -/
theorem finrank_twistedVeroneseDep_le_one_of_card_eq (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1)) :
    Module.finrank F (twistedVeroneseDep σ p) ≤ 1 := by
  let ev0 : twistedVeroneseDep σ p →ₗ[F] F :=
    { toFun := fun v => v.1 ⟨0, by omega⟩
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  have hinj : Function.Injective ev0 := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hvn : v.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
    have hnz := twistedVeroneseDep_nowhere_zero_of_card_eq σ harc v.2 hvn ⟨0, by omega⟩
    exact hnz hv
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

end SharpSupportBound

/-! ## Section 2: Exact Orthogonal Complement Identification at `N = 2r + 2` -/

section ExactDualIdentification

/-- The column-sum linear map `u ↦ ∑ j, u j • p j`. Its kernel is the orthogonal complement
    `C_p^⊥` of the row space of `p`. -/
def colSumMap {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    (Fin N → F) →ₗ[F] (Fin (r + 1) → F) where
  toFun u a := ∑ j : Fin N, u j * p j a
  map_add' u v := by
    ext a
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The `F`-linear map sending `β : Fin (r + 1) → F` to the `σ`-twisted codeword
    `j ↦ lam j * ∑ b, β b * σ (p j b)`. -/
def twistedCodewordMap (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F)
    (lam : Fin N → F) :
    (Fin (r + 1) → F) →ₗ[F] (Fin N → F) where
  toFun β j := lam j * ∑ b : Fin (r + 1), β b * σ (p j b)
  map_add' β₁ β₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c β := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- **Exact Orthogonal Complement Identification at `N = 2r + 2`**:
    For any `(2r + 2)`-arc `p` and any nonzero `lam ∈ twistedVeroneseDep σ p`, the column-dependency
    space `ker (colSumMap p)` equals `range (twistedCodewordMap σ p lam)`. -/
theorem range_twistedCodewordMap_eq_ker_colSumMap (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0) :
    LinearMap.range (twistedCodewordMap σ p lam) = LinearMap.ker (colSumMap p) := by
  have hlam_nz := twistedVeroneseDep_nowhere_zero_of_card_eq σ harc hlam hne
  have huniv_card : r + 1 ≤ (Finset.univ : Finset (Fin (2 * r + 2))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  -- 1. `range (twistedCodewordMap) ≤ ker (colSumMap)`
  have hle : LinearMap.range (twistedCodewordMap σ p lam) ≤ LinearMap.ker (colSumMap p) := by
    rintro _ ⟨β, rfl⟩
    rw [LinearMap.mem_ker]
    ext a
    simp only [colSumMap, twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hrew : (∑ j : Fin (2 * r + 2),
          (lam j * ∑ b : Fin (r + 1), β b * σ (p j b)) * p j a) =
        ∑ b : Fin (r + 1), β b * ∑ j : Fin (2 * r + 2), lam j * (p j a * σ (p j b)) := by
      calc (∑ j : Fin (2 * r + 2), (lam j * ∑ b : Fin (r + 1), β b * σ (p j b)) * p j a)
          = ∑ j : Fin (2 * r + 2), ∑ b : Fin (r + 1),
              β b * (lam j * (p j a * σ (p j b))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ b : Fin (r + 1), ∑ j : Fin (2 * r + 2),
              β b * (lam j * (p j a * σ (p j b))) := Finset.sum_comm
        _ = ∑ b : Fin (r + 1), β b * ∑ j : Fin (2 * r + 2),
              lam j * (p j a * σ (p j b)) := by
              refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(mem_twistedVeroneseDep_iff σ).mp hlam a b, mul_zero]
  -- 2. `twistedCodewordMap` is injective, so `finrank (range) = r + 1`
  have hinj : Function.Injective (twistedCodewordMap σ p lam) := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    have hvan : ∀ j : (Finset.univ : Finset (Fin (2 * r + 2))),
        ∑ b : Fin (r + 1), σ.symm (β b) * p j.1 b = 0 := by
      intro j
      have hj := congr_fun hβ j.1
      simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
      have hsum0 : ∑ b : Fin (r + 1), β b * σ (p j.1 b) = 0 :=
        (mul_eq_zero.mp hj).resolve_left (hlam_nz j.1)
      have hsymm : σ.symm (∑ b : Fin (r + 1), β b * σ (p j.1 b)) = 0 := by
        rw [hsum0, map_zero]
      simpa [map_sum, map_mul] using hsymm
    have hα0 := linearForm_eq_zero_of_vanish_on_arc harc huniv_card hvan
    ext b
    simpa using congr_arg σ (congr_fun hα0 b)
  -- 3. `colSumMap p` is surjective, so `finrank (ker) = (2r + 2) - (r + 1) = r + 1`
  have hsurj : Function.Surjective (colSumMap p) := by
    intro v
    obtain ⟨u, hu⟩ := subColSumMap_surjective_of_arc harc huniv_card v
    refine ⟨fun j => u ⟨j, Finset.mem_univ j⟩, ?_⟩
    ext a
    have hua := congr_fun hu a
    simpa [colSumMap, subColSumMap, Finset.sum_coe_sort] using hua
  have hrank_null := LinearMap.finrank_range_add_finrank_ker (colSumMap p)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrank_null
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  omega

/-- Explicit `α`-form of `range_twistedCodewordMap_eq_ker_colSumMap`:
    every column dependency `u ∈ ker (colSumMap p)` has the form
    `u j = lam j * σ (∑ a, α a * p j a)` for some `α : Fin (r + 1) → F`. -/
theorem mem_ker_colSumMap_iff_exists_alpha (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0)
    {u : Fin (2 * r + 2) → F} :
    u ∈ LinearMap.ker (colSumMap p) ↔
      ∃ α : Fin (r + 1) → F, ∀ j : Fin (2 * r + 2),
        u j = lam j * σ (∑ a : Fin (r + 1), α a * p j a) := by
  rw [← range_twistedCodewordMap_eq_ker_colSumMap σ harc hlam hne, LinearMap.mem_range]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun a => σ.symm (β a), fun j => ?_⟩
    simp [twistedCodewordMap, map_sum, map_mul]
  · rintro ⟨α, hα⟩
    refine ⟨fun a => σ (α a), ?_⟩
    ext j
    rw [hα j]
    simp [twistedCodewordMap, map_sum, map_mul]

end ExactDualIdentification

/-! ## Section 3: Exact Lift–Extension Equivalence & Complete-Arc Lift Obstruction (R1 + R3) -/

section LiftObstruction

/-- Lifting a point configuration `p : Fin N → Fin (r + 1) → F` to `ℙ^{r+1}(F)` by appending
    an extra coordinate `z : Fin N → F`. -/
def liftPoint {r N : ℕ} (p : Fin N → Fin (r + 1) → F) (z : Fin N → F) :
    Fin N → Fin (r + 2) → F :=
  fun j => Fin.snoc (p j) (z j)

/-- The `σ`-twisted dual target point `w(z) ∈ F^{r+1}` associated with a lift coordinate `z`:
    `w(z)_a = σ⁻¹ (∑ j, lam j * z j * σ (p j a))`. -/
def dualTargetPoint (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F)
    (lam z : Fin N → F) : Fin (r + 1) → F :=
  fun a => σ.symm (∑ j : Fin N, lam j * z j * σ (p j a))

/-- `w ∈ F^{r+1}` is an **arc extension point** of `p : Fin N → Fin (r + 1) → F` if adding `w`
    to any `r`-subset of `p` yields a linearly independent `(r + 1)`-tuple in `F^{r+1}`. -/
def IsArcExtension {r N : ℕ} (p : Fin N → Fin (r + 1) → F) (w : Fin (r + 1) → F) : Prop :=
  ∀ S : Finset (Fin N), S.card = r →
    LinearIndependent F (Option.elim' w (fun j : S => p j.1))

/-- `p` is a **complete arc** in `ℙ^r(F)` if no point `w ∈ F^{r+1}` extends `p`. -/
def IsCompleteArc {r N : ℕ} (p : Fin N → Fin (r + 1) → F) : Prop :=
  ∀ w : Fin (r + 1) → F, ¬ IsArcExtension p w

/-- Key pairing identity: for any `α : Fin (r + 1) → F`,
    `∑ j, z j * (lam j * σ (∑ a, α a * p j a)) = σ (∑ a, α a * dualTargetPoint σ p lam z a)`. -/
lemma lift_pairing_eq_sigma_dot (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) (lam z : Fin N → F)
    (α' : Fin (r + 1) → F) :
    ∑ j : Fin N, z j * (lam j * σ (∑ a : Fin (r + 1), α' a * p j a)) =
      σ (∑ a : Fin (r + 1), α' a * dualTargetPoint σ p lam z a) := by
  have h1 : σ (∑ a : Fin (r + 1), α' a * dualTargetPoint σ p lam z a) =
      ∑ a : Fin (r + 1), σ (α' a) * ∑ j : Fin N, lam j * z j * σ (p j a) := by
    simp [dualTargetPoint, map_sum, map_mul]
  rw [h1]
  calc (∑ j : Fin N, z j * (lam j * σ (∑ a : Fin (r + 1), α' a * p j a)))
      = ∑ j : Fin N, ∑ a : Fin (r + 1),
          σ (α' a) * (lam j * z j * σ (p j a)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_sum, map_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin (r + 1), ∑ j : Fin N,
          σ (α' a) * (lam j * z j * σ (p j a)) := Finset.sum_comm
    _ = ∑ a : Fin (r + 1), σ (α' a) * ∑ j : Fin N, lam j * z j * σ (p j a) := by
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

private lemma linearIndependent_option_iff_no_vanishing_alpha {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F} {w : Fin (r + 1) → F}
    {S : Finset (Fin N)} (hS : S.card = r) :
    LinearIndependent F (Option.elim' w (fun j : S => p j.1)) ↔
      ∀ α : Fin (r + 1) → F,
        (∑ a : Fin (r + 1), α a * w a = 0) →
        (∀ j ∈ S, ∑ a : Fin (r + 1), α a * p j a = 0) →
        α = 0 := by
  let f : Option S → Fin (r + 1) → F := Option.elim' w (fun j : S => p j.1)
  have hcard : Fintype.card (Option S) = Module.finrank F (Fin (r + 1) → F) := by
    rw [Fintype.card_option, Fintype.card_coe, hS, Module.finrank_fin_fun]
  constructor
  · intro hli α hαw hαS
    have htop : Submodule.span F (Set.range f) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hli, hcard]
    let L : (Fin (r + 1) → F) →ₗ[F] F :=
      { toFun := fun v => ∑ a : Fin (r + 1), α a * v a
        map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
    have hker : Submodule.span F (Set.range f) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      cases x with
      | none => exact hαw
      | some j => exact hαS j.1 j.2
    rw [htop] at hker
    ext a
    have ha : L (Pi.single a 1) = 0 := LinearMap.mem_ker.mp (hker trivial)
    simpa [L, Pi.single_apply] using ha
  · intro hα_imp
    -- Prove `span (range f) = ⊤`, then conclude `LinearIndependent F f` from equal cardinality
    have htop : Submodule.span F (Set.range f) = ⊤ := by
      by_contra hne
      obtain ⟨v, hv⟩ : ∃ v : Fin (r + 1) → F, v ∉ Submodule.span F (Set.range f) := by
        by_contra hall
        push Not at hall
        exact hne (Submodule.eq_top_iff'.mpr hall)
      obtain ⟨L, hLv, hLspan⟩ := Submodule.exists_le_ker_of_notMem hv
      let α : Fin (r + 1) → F := fun a => L (Pi.single a 1)
      have hL_eq : ∀ u : Fin (r + 1) → F, L u = ∑ a : Fin (r + 1), α a * u a := by
        intro u
        have hu : u = ∑ a : Fin (r + 1), u a • Pi.single a (1 : F) := by
          ext b; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hu]
        simp [α, map_sum, map_smul, smul_eq_mul, mul_comm]
      have hαw : ∑ a : Fin (r + 1), α a * w a = 0 := by
        rw [← hL_eq w]
        exact LinearMap.mem_ker.mp (hLspan (Submodule.subset_span ⟨none, rfl⟩))
      have hαS : ∀ j ∈ S, ∑ a : Fin (r + 1), α a * p j a = 0 := by
        intro j hj
        rw [← hL_eq (p j)]
        exact LinearMap.mem_ker.mp (hLspan (Submodule.subset_span ⟨some ⟨j, hj⟩, rfl⟩))
      have hα0 := hα_imp α hαw hαS
      apply hLv
      rw [hL_eq v, hα0]
      simp
    change LinearIndependent F f
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, htop, finrank_top, hcard]

/-- **Main R1 + R3 Synthesis Theorem (Exact Lift–Extension Equivalence)**:
    Let `p : Fin (2 * r + 2) → Fin (r + 1) → F` be a `(2r + 2)`-arc admitting a nonzero
    `lam ∈ twistedVeroneseDep σ p`. Then for ANY lift coordinate vector `z : Fin (2 * r + 2) → F`,
    the lifted points `liftPoint p z` form a `(2r + 2)`-arc in `ℙ^{r+1}(F)` **if and only if**
    `dualTargetPoint σ p lam z` is an arc extension point of `p` in `ℙ^r(F)`. -/
theorem liftPoint_arc_iff_isArcExtension_dualTargetPoint (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0)
    (z : Fin (2 * r + 2) → F) :
    (∀ T : Finset (Fin (2 * r + 2)), T.card = r + 2 →
      LinearIndependent F (fun j : T => liftPoint p z j.1)) ↔
    IsArcExtension p (dualTargetPoint σ p lam z) := by
  have hlam_nz := twistedVeroneseDep_nowhere_zero_of_card_eq σ harc hlam hne
  have huniv_card : r + 1 ≤ (Finset.univ : Finset (Fin (2 * r + 2))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  constructor
  · intro hlift S hS
    rw [linearIndependent_option_iff_no_vanishing_alpha hS]
    intro α hαw hαS
    let T : Finset (Fin (2 * r + 2)) := Sᶜ
    have hTcard : T.card = r + 2 := by
      simp only [T, Finset.card_compl, Fintype.card_fin]; omega
    let u : Fin (2 * r + 2) → F := fun j => lam j * σ (∑ a : Fin (r + 1), α a * p j a)
    have hu_ker : u ∈ LinearMap.ker (colSumMap p) :=
      (mem_ker_colSumMap_iff_exists_alpha σ harc hlam hne).mpr ⟨α, fun _ => rfl⟩
    have hu_z : ∑ j : Fin (2 * r + 2), u j * z j = 0 := by
      have hpair := lift_pairing_eq_sigma_dot σ p lam z α
      have hcomm : ∑ j : Fin (2 * r + 2), u j * z j =
          ∑ j : Fin (2 * r + 2), z j * (lam j * σ (∑ a : Fin (r + 1), α a * p j a)) :=
        Finset.sum_congr rfl fun j _ => by simp only [u]; ring
      rw [hcomm, hpair, hαw, map_zero]
    have hu_S : ∀ j ∈ S, u j = 0 := by
      intro j hj
      simp only [u, hαS j hj, map_zero, mul_zero]
    -- `u` restricted to `T = Sᶜ` gives a linear relation among `{liftPoint p z j | j ∈ T}`
    have hrel : ∑ j : T, u j.1 • liftPoint p z j.1 = 0 := by
      ext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp only [liftPoint, Fin.snoc_last]
        rw [Finset.sum_coe_sort T (fun j => u j * z j)]
        have hsub : ∑ j ∈ T, u j * z j = ∑ j : Fin (2 * r + 2), u j * z j := by
          refine Finset.sum_subset (Finset.subset_univ T) ?_
          intro j _ hjT
          have hjS : j ∈ S := by
            simpa [T] using hjT
          simp [hu_S j hjS]
        rw [hsub, hu_z]
      · simp only [liftPoint, Fin.snoc_castSucc]
        rw [Finset.sum_coe_sort T (fun j => u j * p j a)]
        have hsub : ∑ j ∈ T, u j * p j a = ∑ j : Fin (2 * r + 2), u j * p j a := by
          refine Finset.sum_subset (Finset.subset_univ T) ?_
          intro j _ hjT
          have hjS : j ∈ S := by
            simpa [T] using hjT
          simp [hu_S j hjS]
        rw [hsub]
        exact congr_fun (LinearMap.mem_ker.mp hu_ker) a
    have hliT := hlift T hTcard
    have huT : ∀ j : T, u j.1 = 0 := Fintype.linearIndependent_iff.mp hliT (fun j => u j.1) hrel
    have hvan : ∀ j : (Finset.univ : Finset (Fin (2 * r + 2))),
        ∑ a : Fin (r + 1), α a * p j.1 a = 0 := by
      intro j
      by_cases hjS : j.1 ∈ S
      · exact hαS j.1 hjS
      · have hjT : j.1 ∈ T := Finset.mem_compl.mpr hjS
        have huj0 : u j.1 = 0 := huT ⟨j.1, hjT⟩
        have hσ0 : σ (∑ a : Fin (r + 1), α a * p j.1 a) = 0 :=
          (mul_eq_zero.mp huj0).resolve_left (hlam_nz j.1)
        exact σ.injective (hσ0.trans (map_zero σ).symm)
    exact linearForm_eq_zero_of_vanish_on_arc harc huniv_card hvan
  · intro hext T hTcard
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let u : Fin (2 * r + 2) → F := fun j => if hj : j ∈ T then c ⟨j, hj⟩ else 0
    have hu_ker : u ∈ LinearMap.ker (colSumMap p) := by
      rw [LinearMap.mem_ker]
      ext a
      simp only [colSumMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      have hca := congr_fun hc a.castSucc
      rw [Finset.sum_apply] at hca
      simp only [Pi.smul_apply, smul_eq_mul, liftPoint, Fin.snoc_castSucc, Pi.zero_apply] at hca
      have hsum : ∑ j : Fin (2 * r + 2), u j * p j a = ∑ j : T, c j * p j.1 a := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_coe_sort T (fun j => u j * p j a)]
          refine Finset.sum_congr rfl fun j _ => by simp [u, j.2]
        · intro j _ hjT; simp [u, hjT]
      rw [hsum, hca]
    have hu_z : ∑ j : Fin (2 * r + 2), z j * u j = 0 := by
      have hclast := congr_fun hc (Fin.last (r + 1))
      rw [Finset.sum_apply] at hclast
      simp only [Pi.smul_apply, smul_eq_mul, liftPoint, Fin.snoc_last, Pi.zero_apply] at hclast
      have hsum : ∑ j : Fin (2 * r + 2), z j * u j = ∑ j : T, c j * z j.1 := by
        rw [← Finset.sum_subset (Finset.subset_univ T)]
        · rw [← Finset.sum_coe_sort T (fun j => z j * u j)]
          refine Finset.sum_congr rfl fun j _ => by simp [u, j.2, mul_comm]
        · intro j _ hjT; simp [u, hjT]
      rw [hsum, hclast]
    obtain ⟨α, hα⟩ := (mem_ker_colSumMap_iff_exists_alpha σ harc hlam hne).mp hu_ker
    have hαw : ∑ a : Fin (r + 1), α a * dualTargetPoint σ p lam z a = 0 := by
      have hpair := lift_pairing_eq_sigma_dot σ p lam z α
      have hrew : ∑ j : Fin (2 * r + 2), z j * (lam j * σ (∑ a : Fin (r + 1), α a * p j a)) =
          ∑ j : Fin (2 * r + 2), z j * u j :=
        Finset.sum_congr rfl fun j _ => by rw [← hα j]
      rw [hrew, hu_z] at hpair
      exact σ.injective (hpair.symm.trans (map_zero σ).symm)
    let S : Finset (Fin (2 * r + 2)) := Tᶜ
    have hScard : S.card = r := by
      simp only [S, Finset.card_compl, Fintype.card_fin]; omega
    have hαS : ∀ j ∈ S, ∑ a : Fin (r + 1), α a * p j a = 0 := by
      intro j hj
      have hjT : j ∉ T := Finset.mem_compl.mp hj
      have huj0 : u j = 0 := by simp [u, hjT]
      rw [hα j] at huj0
      have hσ0 : σ (∑ a : Fin (r + 1), α a * p j a) = 0 :=
        (mul_eq_zero.mp huj0).resolve_left (hlam_nz j)
      exact σ.injective (hσ0.trans (map_zero σ).symm)
    have hα0 : α = 0 :=
      (linearIndependent_option_iff_no_vanishing_alpha hScard).mp (hext S hScard) α hαw hαS
    intro j
    have huj : u j.1 = c j := by simp [u, j.2]
    rw [← huj, hα j.1, hα0]
    simp

/-- **Surjectivity of `dualTargetPoint`**:
    Every target point `w ∈ F^{r+1}` is realized as `dualTargetPoint σ p lam z` for some lift
    vector `z : Fin (2 * r + 2) → F`. -/
theorem dualTargetPoint_surjective (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {lam : Fin (2 * r + 2) → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hne : lam ≠ 0) :
    Function.Surjective (dualTargetPoint σ p lam) := by
  have hlam_nz := twistedVeroneseDep_nowhere_zero_of_card_eq σ harc hlam hne
  -- Apply `subColSumMap_surjective_of_arc` to `p` on `Finset.univ`, then twist via `σ` and `lam⁻¹`
  have huniv_card : r + 1 ≤ (Finset.univ : Finset (Fin (2 * r + 2))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  intro w
  obtain ⟨u, hu⟩ := subColSumMap_surjective_of_arc harc huniv_card w
  refine ⟨fun j => (lam j)⁻¹ * σ (u ⟨j, Finset.mem_univ j⟩), ?_⟩
  ext a
  simp only [dualTargetPoint]
  have hua := congr_fun hu a
  simp only [subColSumMap, LinearMap.coe_mk, AddHom.coe_mk] at hua
  have hsum : (∑ j : Fin (2 * r + 2),
        lam j * ((lam j)⁻¹ * σ (u ⟨j, Finset.mem_univ j⟩)) * σ (p j a)) =
      σ (∑ j : (Finset.univ : Finset (Fin (2 * r + 2))), u j * p j.1 a) := by
    rw [map_sum, Finset.sum_coe_sort (Finset.univ : Finset (Fin (2 * r + 2)))
      (fun j => σ (u ⟨j, Finset.mem_univ j⟩ * p j a))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← mul_assoc, mul_inv_cancel₀ (hlam_nz j), one_mul]
  rw [hsum, hua, σ.symm_apply_apply]

/-- **R1 Complete-Arc Lift Obstruction Corollary**:
    If `p : Fin (2 * r + 2) → Fin (r + 1) → F` is a complete `(2r + 2)`-arc in `ℙ^r(F)` and
    `twistedVeroneseDep σ p ≠ ⊥`, then NO lift `liftPoint p z` is a `(2r + 2)`-arc in `ℙ^{r+1}(F)`. -/
theorem no_arc_lift_of_complete_of_twistedVeroneseDep (σ : F ≃+* F) {r : ℕ}
    {p : Fin (2 * r + 2) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hcomp : IsCompleteArc p)
    (hdep : twistedVeroneseDep σ p ≠ ⊥)
    (z : Fin (2 * r + 2) → F) :
    ¬ (∀ T : Finset (Fin (2 * r + 2)), T.card = r + 2 →
        LinearIndependent F (fun j : T => liftPoint p z j.1)) := by
  have ⟨lam, hlam, hne⟩ : ∃ lam, lam ∈ twistedVeroneseDep σ p ∧ lam ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdep
    ext lam
    simp only [Submodule.mem_bot]
    exact ⟨fun h => hall lam h, fun h => h ▸ Submodule.zero_mem _⟩
  rw [liftPoint_arc_iff_isArcExtension_dualTargetPoint σ harc hlam hne z]
  exact hcomp (dualTargetPoint σ p lam z)

private lemma simplexUnion_arc_det_isUnit {r : ℕ} {p : Fin (r + 1) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => simplexUnion p (Fin.cast (by omega) j.1))) :
    IsUnit (Matrix.of (fun u j => p j u)).det := by
  have hli_p : LinearIndependent F p := by
    let emb : Fin (r + 1) → Fin (2 * r + 2) :=
      fun m => Fin.cast (by omega) (Fin.natAdd (r + 1) m)
    have hinj_emb : Function.Injective emb := by
      intro m₁ m₂ hm
      exact Fin.natAdd_injective _ _ (Fin.cast_injective _ hm)
    let S : Finset (Fin (2 * r + 2)) := Finset.univ.image emb
    have hScard : S.card ≤ r + 1 := by
      rw [Finset.card_image_of_injective _ hinj_emb, Finset.card_univ, Fintype.card_fin]
    have hliS := harc S hScard
    rw [Fintype.linearIndependent_iff] at hliS ⊢
    intro c hc
    let e : Fin (r + 1) → S := fun m => ⟨emb m, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩
    have he_bij : Function.Bijective e := by
      constructor
      · intro m₁ m₂ hm; exact hinj_emb (congr_arg Subtype.val hm)
      · rintro ⟨j, hj⟩
        rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩
        exact ⟨m, rfl⟩
    let eqv := Equiv.ofBijective e he_bij
    have hc' : ∑ j : S, c (eqv.symm j) • simplexUnion p (Fin.cast (by omega) j.1) = 0 := by
      rw [← Equiv.sum_comp eqv]
      refine Eq.trans ?_ hc
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcast : Fin.cast (by omega) (emb m) = Fin.natAdd (r + 1) m := by
        ext; simp [emb]
      have hsim : simplexUnion p (Fin.cast (by omega) (emb m)) = p m := by
        rw [hcast]; simp only [simplexUnion, Fin.addCases_right]
      have hval : (eqv m).1 = emb m := rfl
      simp only [Equiv.symm_apply_apply, hval, hsim]
    have h0 := hliS (fun j => c (eqv.symm j)) hc'
    intro m
    simpa [eqv] using h0 (eqv m)
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hsum0 : ∑ m : Fin (r + 1), c m • p m = 0 := by
    ext u
    have hu := congr_fun hc_mul u
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hu
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp hli_p c hsum0))

private lemma simplexUnion_arc_nozero {r : ℕ} {p : Fin (r + 1) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => simplexUnion p (Fin.cast (by omega) j.1))) :
    ∀ Z : Finset (Fin (r + 1)), Z.card ≤ r →
      ∀ m : Fin (r + 1), ∃ u ∉ Z, p m u ≠ 0 := by
  intro Z hZ m
  have hne_compl : Zᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨u, hu⟩ := hne_compl
  refine ⟨u, Finset.mem_compl.mp hu, ?_⟩
  intro hpmu0
  let embL : Fin (r + 1) → Fin (2 * r + 2) :=
    fun v => Fin.cast (by omega) (Fin.castAdd (r + 1) v)
  let jm : Fin (2 * r + 2) := Fin.cast (by omega) (Fin.natAdd (r + 1) m)
  let S₁ : Finset (Fin (2 * r + 2)) := (Finset.univ.erase u).image embL
  let S : Finset (Fin (2 * r + 2)) := insert jm S₁
  have hScard : S.card ≤ r + 1 := by
    have hS₁ : S₁.card ≤ r := by
      calc S₁.card ≤ (Finset.univ.erase u).card := Finset.card_image_le
        _ = r := by simp [Finset.card_erase_of_mem]
    calc S.card ≤ S₁.card + 1 := Finset.card_insert_le _ _
      _ ≤ r + 1 := by omega
  have hliS := harc S hScard
  have hjm_not : jm ∉ S₁ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    have hval := congr_arg Fin.val hv
    simp [jm, embL] at hval; omega
  let c : Fin (2 * r + 2) → F := fun j =>
    if j = jm then 1
    else if hj : j.val < r + 1 then -(p m ⟨j.val, hj⟩) else 0
  have hrel : ∑ j : S, c j.1 • simplexUnion p (Fin.cast (by omega) j.1) = 0 := by
    ext v
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_coe_sort S (fun j => c j * simplexUnion p (Fin.cast (by omega) j) v)]
    rw [Finset.sum_insert hjm_not]
    have hjm_cast : Fin.cast (by omega) jm = Fin.natAdd (r + 1) m := by ext; simp [jm]
    have hjm_val : c jm * simplexUnion p (Fin.cast (by omega) jm) v = p m v := by
      rw [hjm_cast]
      simp only [c, ↓reduceIte, one_mul, simplexUnion, Fin.addCases_right]
    rw [hjm_val]
    have hS₁_sum : ∑ x ∈ S₁, c x * simplexUnion p (Fin.cast (by omega) x) v = -(p m v) := by
      rw [Finset.sum_image (by
        intro v₁ _ v₂ _ hv
        exact Fin.castAdd_injective _ _ (Fin.cast_injective _ hv))]
      have hterm : ∀ w : Fin (r + 1),
          c (embL w) * simplexUnion p (Fin.cast (by omega) (embL w)) v =
            if w = v then -(p m w) else 0 := by
        intro w
        have hne_jm : embL w ≠ jm := by
          intro h; have hval := congr_arg Fin.val h; simp [jm, embL] at hval; omega
        have hw_lt : (embL w).val < r + 1 := by simpa [embL] using w.isLt
        have hw_cast : Fin.cast (by omega) (embL w) = Fin.castAdd (r + 1) w := by
          ext; simp [embL]
        rw [hw_cast]
        have hc_w : c (embL w) = -(p m w) := by
          simp only [c, hne_jm, ↓reduceIte, hw_lt, ↓reduceDIte]
          congr 2
        rw [hc_w]
        by_cases hwv : w = v
        · subst hwv; simp [simplexUnion, stdBasisVec]
        · simp [simplexUnion, stdBasisVec, hwv]
      rw [Finset.sum_congr rfl fun w _ => hterm w]
      by_cases hvu : v = u
      · subst hvu
        rw [hpmu0, neg_zero]
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne : w ≠ v := Finset.ne_of_mem_erase hw
        simp [hne]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne; simp [hne]
        · intro hv_not; exact absurd (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩) hv_not
    rw [hS₁_sum, add_neg_cancel]
  have h0 := Fintype.linearIndependent_iff.mp hliS (fun j => c j.1) hrel ⟨jm, Finset.mem_insert_self _ _⟩
  simp [c] at h0

/-- **Gale Self-Dual Form (Direct Stage 15 + R1 Bridge)**:
    If `p : Fin (r + 1) → Fin (r + 1) → F` is `TwistedGaleSelfDual σ r p` and `simplexUnion p`
    is a complete `(2r + 2)`-arc in `ℙ^r(F)`, then NO lift `liftPoint (simplexUnion p) z`
    is a `(2r + 2)`-arc in `ℙ^{r+1}(F)`. -/
theorem no_arc_lift_of_complete_of_twistedGaleSelfDual (σ : F ≃+* F) {r : ℕ}
    {p : Fin (r + 1) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => simplexUnion p (Fin.cast (by omega) j.1)))
    (hcomp : IsCompleteArc (fun j : Fin (2 * r + 2) => simplexUnion p (Fin.cast (by omega) j)))
    (hgale : TwistedGaleSelfDual σ r p)
    (z : Fin (2 * r + 2) → F) :
    ¬ (∀ T : Finset (Fin (2 * r + 2)), T.card = r + 2 →
        LinearIndependent F (fun j : T =>
          liftPoint (fun i : Fin (2 * r + 2) => simplexUnion p (Fin.cast (by omega) i)) z j.1)) := by
  let q : Fin (2 * r + 2) → Fin (r + 1) → F := fun j => simplexUnion p (Fin.cast (by omega) j)
  have hdet := simplexUnion_arc_det_isUnit harc
  have hnozero := simplexUnion_arc_nozero harc
  obtain ⟨lam, hlam, hlam_nz⟩ :=
    (twistedGaleSelfDual_iff_twistedVeroneseDep_nowhere_zero σ hdet hnozero).mp hgale
  let lam' : Fin (2 * r + 2) → F := fun j => lam (Fin.cast (by omega) j)
  have hlam' : lam' ∈ twistedVeroneseDep σ q := by
    rw [mem_twistedVeroneseDep_iff] at hlam ⊢
    intro a b
    have h0 := hlam a b
    let e : Fin (2 * r + 2) ≃ Fin ((r + 1) + (r + 1)) := finCongr (by omega)
    have hsum : ∑ j : Fin (2 * r + 2), lam' j * (q j a * σ (q j b)) =
        ∑ j : Fin ((r + 1) + (r + 1)),
          lam j * (simplexUnion p j a * σ (simplexUnion p j b)) :=
      Fintype.sum_equiv e _ _ (fun j => by simp only [e, lam', q, finCongr_apply])
    rw [hsum, h0]
  have hne' : lam' ≠ 0 := by
    intro h0
    exact hlam_nz (Fin.cast (by omega) ⟨0, by omega⟩) (congr_fun h0 ⟨0, by omega⟩)
  have hdep : twistedVeroneseDep σ q ≠ ⊥ := by
    intro hbot
    rw [hbot] at hlam'
    exact hne' ((Submodule.mem_bot F).mp hlam')
  exact no_arc_lift_of_complete_of_twistedVeroneseDep (p := q) σ harc hcomp hdep z

end LiftObstruction

end FiniteFieldFermat.Stage16
