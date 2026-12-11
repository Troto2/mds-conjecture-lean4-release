import FiniteFieldFermat.Stage16TwistedLiftObstruction

/-!
# Stage 17: Universal `N - (2r + 1)` Kernel Bound, Multi-Kernel Dual Subspace & Multi-Dimensional `σ`-Twisted Lift Obstruction

This module generalizes **Stage 16** from the critical size `N = 2 * r + 2` to **arbitrary arc size
`N` and arbitrary lift dimension `d`** over any field `F` and any field automorphism `σ : F ≃+* F`:

1. **Universal Dimension Upper Bound (L3 Theorem)**:
   - `twistedVeroneseDep_eq_bot_of_lt`: If `N < 2 * r + 2`, then `twistedVeroneseDep σ p = ⊥`.
   - `finrank_twistedVeroneseDep_le_sub`: If `2 * r + 2 ≤ N`, then
     `Module.finrank F (twistedVeroneseDep σ p) ≤ N - (2 * r + 1)` (i.e. `≤ m + 1` for
     `N = 2 * r + 2 + m`).
2. **Multi-Kernel Total Twisted Dual Subspace (L2 Foundation)**:
   - `totalTwistedDualSubspace σ p := ⨆ (lam : twistedVeroneseDep σ p), LinearMap.range (twistedCodewordMap σ p lam.1)`
   - `totalTwistedDualSubspace_le_ker_colSumMap`: `totalTwistedDualSubspace σ p ≤ LinearMap.ker (colSumMap p)`.
   - `finrank_totalTwistedDualSubspace_bounds`: For any `N`-arc (`r + 1 ≤ N`) admitting a nowhere-zero
     `lam ∈ twistedVeroneseDep σ p`, `r + 1 ≤ finrank (totalTwistedDualSubspace σ p) ≤ N - (r + 1)`.
3. **Multi-Dimensional Lift Hyperplane Incidence Bound & Obstruction (L1 Theorem)**:
   - `multiLift_hyperplane_incidence_le`: If an `N`-arc `p` in `ℙ^r(F)` admitting a nowhere-zero
     `lam ∈ twistedVeroneseDep σ p` lifts by `d` extra coordinates `Z : Fin d → Fin N → F` to an
     `N`-arc in `ℙ^{r+d}(F)` (with `(r + 1) + d ≤ N`), then EVERY nonzero hyperplane `α ∈ F^{r+1}`
     orthogonal to all `d` dual target points `dualTargetPoint σ p lam (Z t)` meets `p` in strictly
     fewer than `N - (r + 1 + d)` points (`S.card + (r + 1 + d) < N`).
   - `multiLift_critical_incidence_lt`: At `N = 2 * r + 2 + m` and critical lift dimension
     `d = m + 1` (with `m + 1 ≤ r`), every nonzero hyperplane containing the `(m + 1)` dual target
     points meets `p` in `< r` points.
   - `exists_nonzero_ortho_of_le`: Whenever `d ≤ r`, any `d` points in `F^{r+1}` lie in some nonzero
     hyperplane `α ≠ 0`.
   - `no_multiLift_of_secant_hyperplane_cover`: If every `d`-tuple of target points lies on a
     hyperplane meeting `p` in at least `N - (r + 1 + d)` points, then NO `d`-dimensional arc lift
     of `p` to `ℙ^{r+d}(F)` exists.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage17

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16

variable {F : Type*} [Field F]

/-! ## Section 1: Universal `N - (2r + 1)` Kernel Dimension Upper Bound (L3 Theorem) -/

section UniversalKernelBound

/-- Below the threshold `2 * r + 2`, every arc `p : Fin N → Fin (r + 1) → F` has trivial
    `σ`-twisted Veronese dependency space. -/
theorem twistedVeroneseDep_eq_bot_of_lt (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hlt : N < 2 * r + 2) :
    twistedVeroneseDep σ p = ⊥ := by
  classical
  ext lam
  simp only [Submodule.mem_bot]
  constructor
  · intro hlam
    by_contra hne
    have hge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc hlam hne
    have hle : (Finset.univ.filter (fun j : Fin N => lam j ≠ 0)).card ≤ N := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin N => lam j ≠ 0))
    omega
  · intro h0
    rw [h0]
    exact Submodule.zero_mem _

/-- **Universal Kernel Dimension Upper Bound (L3 Theorem)**:
    For ANY field `F`, ANY automorphism `σ : F ≃+* F`, and ANY `N`-arc `p` in `ℙ^r(F)` with
    `2 * r + 2 ≤ N`, we have `Module.finrank F (twistedVeroneseDep σ p) ≤ N - (2 * r + 1)`.
    (Writing `N = 2 * r + 2 + m`, this is `finrank ≤ m + 1`.) -/
theorem finrank_twistedVeroneseDep_le_sub (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : 2 * r + 2 ≤ N) :
    Module.finrank F (twistedVeroneseDep σ p) ≤ N - (2 * r + 1) := by
  classical
  set k : ℕ := N - (2 * r + 1)
  have hk_le : k ≤ N := Nat.sub_le N (2 * r + 1)
  let proj : twistedVeroneseDep σ p →ₗ[F] (Fin k → F) :=
    { toFun := fun v i => v.1 ⟨i.1, lt_of_lt_of_le i.2 hk_le⟩
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  have hinj : Function.Injective proj := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hvn : v.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
    have hge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc v.2 hvn
    -- Every `j ∈ supp(v)` must satisfy `k ≤ j.1`, so `supp(v)` has size `≤ N - k = 2 * r + 1`
    let tailSet : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => k ≤ j.1)
    have hsub : Finset.univ.filter (fun j : Fin N => v.1 j ≠ 0) ⊆ tailSet := by
      intro j hj
      have hjne : v.1 j ≠ 0 := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra hlt
      have hjlt : j.1 < k := Nat.lt_of_not_ge hlt
      have hv0 := congr_fun hv ⟨j.1, hjlt⟩
      exact hjne hv0
    have htail_card : tailSet.card ≤ 2 * r + 1 := by
      let headSet : Finset (Fin N) :=
        Finset.univ.image (fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.2 hk_le⟩ : Fin N))
      have hhead_card : headSet.card = k := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro i₁ i₂ h; exact Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)
      have hdisj : Disjoint headSet tailSet := by
        rw [Finset.disjoint_left]
        intro j hjh hjt
        rcases Finset.mem_image.mp hjh with ⟨i, _, rfl⟩
        have hge_k : k ≤ i.1 := (Finset.mem_filter.mp hjt).2
        omega
      have hunion_le : (headSet ∪ tailSet).card ≤ N := by
        simpa using Finset.card_le_univ (headSet ∪ tailSet)
      rw [Finset.card_union_of_disjoint hdisj, hhead_card] at hunion_le
      omega
    have hle := le_trans (Finset.card_le_card hsub) htail_card
    omega
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fin_fun] using hfin

end UniversalKernelBound

/-! ## Section 2: Multi-Kernel Total Twisted Dual Subspace (L2 Foundation) -/

section MultiKernelDual

/-- The total `σ`-twisted dual subspace `W_tot := ∑_{lam ∈ twistedVeroneseDep σ p} diag(lam) · σ(C_p)`
    inside `F^N`. -/
def totalTwistedDualSubspace (σ : F ≃+* F) {r N : ℕ} (p : Fin N → Fin (r + 1) → F) :
    Submodule F (Fin N → F) :=
  ⨆ (lam : twistedVeroneseDep σ p), LinearMap.range (twistedCodewordMap σ p lam.1)

/-- For every `p` and every `σ`, `totalTwistedDualSubspace σ p ≤ LinearMap.ker (colSumMap p)`. -/
theorem totalTwistedDualSubspace_le_ker_colSumMap (σ : F ≃+* F) {r N : ℕ}
    (p : Fin N → Fin (r + 1) → F) :
    totalTwistedDualSubspace σ p ≤ LinearMap.ker (colSumMap p) := by
  refine iSup_le fun lam => ?_
  rintro _ ⟨β, rfl⟩
  rw [LinearMap.mem_ker]
  ext a
  simp only [colSumMap, twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hrew : (∑ j : Fin N, (lam.1 j * ∑ b : Fin (r + 1), β b * σ (p j b)) * p j a) =
      ∑ b : Fin (r + 1), β b * ∑ j : Fin N, lam.1 j * (p j a * σ (p j b)) := by
    calc (∑ j : Fin N, (lam.1 j * ∑ b : Fin (r + 1), β b * σ (p j b)) * p j a)
        = ∑ j : Fin N, ∑ b : Fin (r + 1), β b * (lam.1 j * (p j a * σ (p j b))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin (r + 1), ∑ j : Fin N, β b * (lam.1 j * (p j a * σ (p j b))) := Finset.sum_comm
      _ = ∑ b : Fin (r + 1), β b * ∑ j : Fin N, lam.1 j * (p j a * σ (p j b)) := by
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  rw [hrew]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [(mem_twistedVeroneseDep_iff σ).mp lam.2 a b, mul_zero]

private lemma span_eq_top_of_arc_univ {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    (hN : r + 1 ≤ N) :
    Submodule.span F (Set.range p) = ⊤ := by
  have huniv : r + 1 ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hN
  obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq huniv
  have hliT : LinearIndependent F (fun j : T => p j.1) := harc T (by omega)
  have hspanT : Submodule.span F (Set.range (fun j : T => p j.1)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hliT, Fintype.card_coe, hTcard, Module.finrank_fin_fun]
  refine top_unique ?_
  rw [← hspanT]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨j.1, rfl⟩

private lemma linearForm_eq_zero_of_vanish_univ {r N : ℕ} {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 → LinearIndependent F (fun j : S => p j.1))
    (hN : r + 1 ≤ N) {α : Fin (r + 1) → F}
    (hvan : ∀ j : Fin N, ∑ a : Fin (r + 1), α a * p j a = 0) :
    α = 0 := by
  let L : (Fin (r + 1) → F) →ₗ[F] F :=
    { toFun := fun v => ∑ a : Fin (r + 1), α a * v a
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring }
  have hker : Submodule.span F (Set.range p) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hvan j
  rw [span_eq_top_of_arc_univ harc hN] at hker
  ext a
  have ha : L (Pi.single a 1) = 0 := LinearMap.mem_ker.mp (hker trivial)
  simpa [L, Pi.single_apply] using ha

/-- **Dimension Bounds for `totalTwistedDualSubspace`**:
    For any `N`-arc `p` (`r + 1 ≤ N`) admitting a nowhere-zero `lam ∈ twistedVeroneseDep σ p`,
    `r + 1 ≤ finrank (totalTwistedDualSubspace σ p) ≤ N - (r + 1)`. -/
theorem finrank_totalTwistedDualSubspace_bounds (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : r + 1 ≤ N)
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hlam_nz : ∀ j : Fin N, lam j ≠ 0) :
    r + 1 ≤ Module.finrank F (totalTwistedDualSubspace σ p) ∧
      Module.finrank F (totalTwistedDualSubspace σ p) ≤ N - (r + 1) := by
  constructor
  · -- Lower bound: `range (twistedCodewordMap σ p lam) ≤ totalTwistedDualSubspace σ p`
    have hinj : Function.Injective (twistedCodewordMap σ p lam) := by
      rw [injective_iff_map_eq_zero]
      intro β hβ
      have hvan : ∀ j : Fin N, ∑ b : Fin (r + 1), σ.symm (β b) * p j b = 0 := by
        intro j
        have hj := congr_fun hβ j
        simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
        have hsum0 : ∑ b : Fin (r + 1), β b * σ (p j b) = 0 :=
          (mul_eq_zero.mp hj).resolve_left (hlam_nz j)
        have hsymm : σ.symm (∑ b : Fin (r + 1), β b * σ (p j b)) = 0 := by
          rw [hsum0, map_zero]
        simpa [map_sum, map_mul] using hsymm
      have hα0 := linearForm_eq_zero_of_vanish_univ harc hN hvan
      ext b
      simpa using congr_arg σ (congr_fun hα0 b)
    have hle : LinearMap.range (twistedCodewordMap σ p lam) ≤ totalTwistedDualSubspace σ p :=
      le_iSup (fun (v : twistedVeroneseDep σ p) => LinearMap.range (twistedCodewordMap σ p v.1))
        ⟨lam, hlam⟩
    have hfin_eq : Module.finrank F (LinearMap.range (twistedCodewordMap σ p lam)) = r + 1 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    rw [← hfin_eq]
    exact Submodule.finrank_mono hle
  · -- Upper bound: `totalTwistedDualSubspace ≤ ker (colSumMap p)`, which has `finrank = N - (r + 1)`
    have hsurj : Function.Surjective (colSumMap p) := by
      intro v
      have hv : v ∈ Submodule.span F (Set.range p) := by
        rw [span_eq_top_of_arc_univ harc hN]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      ext a
      have hca := congr_fun hc a
      simpa [colSumMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hca
    have hrank_null := LinearMap.finrank_range_add_finrank_ker (colSumMap p)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrank_null
    have hle := Submodule.finrank_mono (totalTwistedDualSubspace_le_ker_colSumMap σ p)
    omega

end MultiKernelDual

/-! ## Section 3: Multi-Dimensional `σ`-Twisted Lift Incidence Bound & Obstruction (L1 Theorem) -/

section MultiDimLiftObstruction

/-- Lifting a point configuration `p : Fin N → Fin (r + 1) → F` by `d` extra coordinate vectors
    `Z : Fin d → Fin N → F` into `ℙ^{r+d}(F)`. -/
def multiLiftPoint {r d N : ℕ} (p : Fin N → Fin (r + 1) → F) (Z : Fin d → Fin N → F) :
    Fin N → Fin ((r + 1) + d) → F :=
  fun j => Fin.addCases (p j) (fun t => Z t j)

/-- **Multi-Dimensional Lift Hyperplane Incidence Bound (L1 Main Theorem)**:
    Let `p : Fin N → Fin (r + 1) → F` be an `N`-arc admitting a nowhere-zero
    `lam ∈ twistedVeroneseDep σ p`. Suppose `Z : Fin d → Fin N → F` lifts `p` to an `N`-arc
    `multiLiftPoint p Z` in `ℙ^{r+d}(F)` with `(r + 1) + d ≤ N`.
    Then EVERY nonzero hyperplane `α ∈ F^{r+1}` orthogonal to all `d` dual target points
    `dualTargetPoint σ p lam (Z t)` meets `p` in strictly fewer than `N - (r + 1 + d)` points:
    `(Finset.univ.filter (fun j => ∑ a, α a * p j a = 0)).card + ((r + 1) + d) < N`. -/
theorem multiLift_hyperplane_incidence_le [DecidableEq F] (σ : F ≃+* F) {r d N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : (r + 1) + d ≤ N)
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hlam_nz : ∀ j : Fin N, lam j ≠ 0)
    {Z : Fin d → Fin N → F}
    (hlift : ∀ T : Finset (Fin N), T.card = (r + 1) + d →
      LinearIndependent F (fun j : T => multiLiftPoint p Z j.1))
    {α : Fin (r + 1) → F} (hα_ne : α ≠ 0)
    (horth : ∀ t : Fin d, ∑ a : Fin (r + 1), α a * dualTargetPoint σ p lam (Z t) a = 0) :
    (Finset.univ.filter (fun j : Fin N => ∑ a : Fin (r + 1), α a * p j a = 0)).card +
      ((r + 1) + d) < N := by
  set S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ∑ a : Fin (r + 1), α a * p j a = 0)
  by_contra hge
  have hSc_le : Sᶜ.card ≤ (r + 1) + d := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hN_card : (r + 1) + d ≤ Fintype.card (Fin N) := by simpa using hN
  obtain ⟨T, hScT, hTcard⟩ := Finset.exists_superset_card_eq hSc_le hN_card
  let u : Fin N → F := fun j => lam j * σ (∑ a : Fin (r + 1), α a * p j a)
  have hu_ker : u ∈ LinearMap.ker (colSumMap p) := by
    have hmem : u ∈ LinearMap.range (twistedCodewordMap σ p lam) := by
      refine ⟨fun b => σ (α b), ?_⟩
      ext j
      simp [u, twistedCodewordMap, map_sum, map_mul]
    have hle : LinearMap.range (twistedCodewordMap σ p lam) ≤ LinearMap.ker (colSumMap p) :=
      le_trans (le_iSup (fun (v : twistedVeroneseDep σ p) =>
        LinearMap.range (twistedCodewordMap σ p v.1)) ⟨lam, hlam⟩)
        (totalTwistedDualSubspace_le_ker_colSumMap σ p)
    exact hle hmem
  have hu_Z : ∀ t : Fin d, ∑ j : Fin N, u j * Z t j = 0 := by
    intro t
    have hpair := lift_pairing_eq_sigma_dot σ p lam (Z t) α
    have hcomm : ∑ j : Fin N, u j * Z t j =
        ∑ j : Fin N, Z t j * (lam j * σ (∑ a : Fin (r + 1), α a * p j a)) :=
      Finset.sum_congr rfl fun j _ => by simp only [u]; ring
    rw [hcomm, hpair, horth t, map_zero]
  have hu_zero_outside : ∀ j : Fin N, j ∉ T → u j = 0 := by
    intro j hjT
    have hjS : j ∈ S := by
      by_contra hnotS
      exact hjT (hScT (Finset.mem_compl.mpr hnotS))
    have hvan : ∑ a : Fin (r + 1), α a * p j a = 0 := (Finset.mem_filter.mp hjS).2
    simp only [u, hvan, map_zero, mul_zero]
  have hrel : ∑ j : T, u j.1 • multiLiftPoint p Z j.1 = 0 := by
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Fin.addCases (fun a => ?_) (fun t => ?_) i
    · have hpt : ∀ j : T, multiLiftPoint p Z j.1 (Fin.castAdd d a) = p j.1 a := fun j => by
        simp only [multiLiftPoint, Fin.addCases_left]
      simp only [hpt]
      rw [Finset.sum_coe_sort T (fun j => u j * p j a)]
      have hsub : ∑ j ∈ T, u j * p j a = ∑ j : Fin N, u j * p j a := by
        refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
        simp [hu_zero_outside j hjT]
      rw [hsub]
      exact congr_fun (LinearMap.mem_ker.mp hu_ker) a
    · have hpt : ∀ j : T, multiLiftPoint p Z j.1 (Fin.natAdd (r + 1) t) = Z t j.1 := fun j => by
        simp only [multiLiftPoint, Fin.addCases_right]
      simp only [hpt]
      rw [Finset.sum_coe_sort T (fun j => u j * Z t j)]
      have hsub : ∑ j ∈ T, u j * Z t j = ∑ j : Fin N, u j * Z t j := by
        refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
        simp [hu_zero_outside j hjT]
      rw [hsub, hu_Z t]
  have huT : ∀ j : T, u j.1 = 0 :=
    Fintype.linearIndependent_iff.mp (hlift T hTcard) (fun j => u j.1) hrel
  have hvan_all : ∀ j : Fin N, ∑ a : Fin (r + 1), α a * p j a = 0 := by
    intro j
    have huj0 : u j = 0 := by
      by_cases hjT : j ∈ T
      · exact huT ⟨j, hjT⟩
      · exact hu_zero_outside j hjT
    have hσ0 : σ (∑ a : Fin (r + 1), α a * p j a) = 0 :=
      (mul_eq_zero.mp huj0).resolve_left (hlam_nz j)
    exact σ.injective (hσ0.trans (map_zero σ).symm)
  exact hα_ne (linearForm_eq_zero_of_vanish_univ harc (by omega) hvan_all)

/-- **Critical Lift Threshold (`N = 2 * r + 2 + m`, `d = m + 1`)**:
    When lifting an `(2 * r + 2 + m)`-arc by `d = m + 1` dimensions (with `m + 1 ≤ r`),
    every nonzero hyperplane containing the `m + 1` dual target points meets `p` in `< r` points. -/
theorem multiLift_critical_incidence_lt [DecidableEq F] (σ : F ≃+* F) {r m : ℕ}
    {p : Fin (2 * r + 2 + m) → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin (2 * r + 2 + m)), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hm : m + 1 ≤ r)
    {lam : Fin (2 * r + 2 + m) → F} (hlam : lam ∈ twistedVeroneseDep σ p)
    (hlam_nz : ∀ j : Fin (2 * r + 2 + m), lam j ≠ 0)
    {Z : Fin (m + 1) → Fin (2 * r + 2 + m) → F}
    (hlift : ∀ T : Finset (Fin (2 * r + 2 + m)), T.card = (r + 1) + (m + 1) →
      LinearIndependent F (fun j : T => multiLiftPoint p Z j.1))
    {α : Fin (r + 1) → F} (hα_ne : α ≠ 0)
    (horth : ∀ t : Fin (m + 1),
      ∑ a : Fin (r + 1), α a * dualTargetPoint σ p lam (Z t) a = 0) :
    (Finset.univ.filter (fun j : Fin (2 * r + 2 + m) =>
      ∑ a : Fin (r + 1), α a * p j a = 0)).card < r := by
  have hlt := multiLift_hyperplane_incidence_le σ harc (by omega) hlam hlam_nz hlift hα_ne horth
  omega

/-- Whenever `d ≤ r`, any `d`-tuple of points in `F^{r+1}` admits a nonzero orthogonal hyperplane
    `α ∈ F^{r+1} \ {0}`. -/
theorem exists_nonzero_ortho_of_le {r d : ℕ} (hd : d ≤ r)
    (w : Fin d → Fin (r + 1) → F) :
    ∃ α : Fin (r + 1) → F, α ≠ 0 ∧ ∀ t : Fin d, ∑ a : Fin (r + 1), α a * w t a = 0 := by
  let evalMap : (Fin (r + 1) → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun α t => ∑ a : Fin (r + 1), α a * w t a
      map_add' := fun α₁ α₂ => by
        ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α => by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hrank := LinearMap.finrank_range_add_finrank_ker evalMap
  rw [Module.finrank_fin_fun] at hrank
  have hrange_le : Module.finrank F (LinearMap.range evalMap) ≤ d := by
    calc Module.finrank F (LinearMap.range evalMap)
        ≤ Module.finrank F (Fin d → F) := Submodule.finrank_le _
      _ = d := Module.finrank_fin_fun F
  have hker_pos : 0 < Module.finrank F (LinearMap.ker evalMap) := by omega
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨α, hα_mem, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨α, hα_ne, fun t => congr_fun (LinearMap.mem_ker.mp hα_mem) t⟩

/-- **Multi-Dimensional Lift Obstruction Criterion**:
    If `p : Fin N → Fin (r + 1) → F` is an `N`-arc admitting a nowhere-zero
    `lam ∈ twistedVeroneseDep σ p`, `(r + 1) + d ≤ N`, and every `d`-tuple of points in `F^{r+1}`
    lies on some nonzero hyperplane meeting `p` in at least `N - (r + 1 + d)` points, then NO
    `d`-dimensional arc lift `multiLiftPoint p Z` of `p` to `ℙ^{r+d}(F)` exists. -/
theorem no_multiLift_of_secant_hyperplane_cover [DecidableEq F] (σ : F ≃+* F) {r d N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : (r + 1) + d ≤ N)
    {lam : Fin N → F} (hlam : lam ∈ twistedVeroneseDep σ p) (hlam_nz : ∀ j : Fin N, lam j ≠ 0)
    (hcover : ∀ w : Fin d → Fin (r + 1) → F,
      ∃ α : Fin (r + 1) → F, α ≠ 0 ∧
        (∀ t : Fin d, ∑ a : Fin (r + 1), α a * w t a = 0) ∧
        N ≤ (Finset.univ.filter (fun j : Fin N =>
          ∑ a : Fin (r + 1), α a * p j a = 0)).card + ((r + 1) + d))
    (Z : Fin d → Fin N → F) :
    ¬ (∀ T : Finset (Fin N), T.card = (r + 1) + d →
        LinearIndependent F (fun j : T => multiLiftPoint p Z j.1)) := by
  intro hlift
  obtain ⟨α, hα_ne, horth, hge⟩ := hcover (fun t => dualTargetPoint σ p lam (Z t))
  have hlt := multiLift_hyperplane_incidence_le σ harc hN hlam hlam_nz hlift hα_ne horth
  omega

end MultiDimLiftObstruction

end FiniteFieldFermat.Stage17
