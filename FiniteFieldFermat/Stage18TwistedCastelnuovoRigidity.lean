import FiniteFieldFermat.Stage17MultiDimTwistedLift

/-!
# Stage 18: Maximal-Rank `σ`-Twisted Veronese Rigidity, Exact L2 Dual Exhaustion & `ℙ¹` Fixed-Subfield Theorem

This module proves the **Route A** rigidity theorems at the Stage 17 upper bound
`Module.finrank F (twistedVeroneseDep σ p) = N - (2 * r + 1)` over any field `F` and any field
automorphism `σ : F ≃+* F`:

1. **Exact Sub-Arc Inheritance (`exists_twistedVeroneseDep_supported_on_of_finrank_eq`)**:
   If an `N`-arc `p` (`2 * r + 2 ≤ N`) attains `finrank (twistedVeroneseDep σ p) = N - (2 * r + 1)`,
   then **every** `(2r + 2)`-subset `T ⊆ Fin N` is the exact support of a nonzero
   `lam ∈ twistedVeroneseDep σ p` (so `twistedVeroneseDep σ p` is itself an
   `[N, N - (2r + 1), 2r + 2]` MDS code, and every `(2r + 2)`-sub-arc is `σ`-twisted Gale self-dual).
2. **Uniqueness on `(2r + 2)`-Subsets (`twistedVeroneseDep_unique_supported_on`)**:
   Any two vectors in `twistedVeroneseDep σ p` supported inside a `(2r + 2)`-subset `T` are
   linearly dependent (scalar multiples).
3. **Exact Multi-Kernel Dual Exhaustion — L2 Part 1 Theorem (`totalTwistedDualSubspace_eq_ker_colSumMap_of_finrank_eq`)**:
   At the maximal dimension `finrank (twistedVeroneseDep σ p) = N - (2 * r + 1)`, the total
   `σ`-twisted dual subspace `totalTwistedDualSubspace σ p` **equals** the entire orthogonal
   complement `LinearMap.ker (colSumMap p)`.
4. **Exact `ℙ¹` Cross-Ratio & Fixed-Subfield Rigidity (`p1_four_points_twistedVeroneseDep_ne_bot_iff`,
   `p1_twistedVeroneseDep_finrank_eq_iff_fixed_subfield`)**:
   - Four normalized points `![1, 0], ![0, 1], ![1, 1], ![1, t]` in `ℙ¹(F)` (`t ≠ 0, 1`) admit a
     nonzero `σ`-twisted Veronese dependency **if and only if** `σ t = t` (the cross-ratio lies in
     the fixed subfield `F^σ`).
   - For `m + 4` normalized points `![1, 0], ![0, 1], ![1, 1], ![1, t 0], ..., ![1, t m]` in `ℙ¹(F)`,
     `Module.finrank F (twistedVeroneseDep σ p) = m + 1` **if and only if** `∀ j, σ (t j) = t j`.

Pure-kernel Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace FiniteFieldFermat.Stage18

open FiniteFieldFermat.Stage15
open FiniteFieldFermat.Stage16
open FiniteFieldFermat.Stage17

variable {F : Type*} [Field F]

/-! ## Section 1: Exact `(2r + 2)`-Subset Support Inheritance & Uniqueness -/

section MaximalKernelSupport

/-- **Exact `(2r + 2)`-Subset Support Inheritance**:
    If an `N`-arc `p` (`2 * r + 2 ≤ N`) attains the Stage 17 upper bound
    `Module.finrank F (twistedVeroneseDep σ p) = N - (2 * r + 1)`, then every `(2r + 2)`-subset
    `T ⊆ Fin N` is the exact support of some `lam ∈ twistedVeroneseDep σ p`. -/
theorem exists_twistedVeroneseDep_supported_on_of_finrank_eq (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : 2 * r + 2 ≤ N)
    (hmax : Module.finrank F (twistedVeroneseDep σ p) = N - (2 * r + 1))
    (T : Finset (Fin N)) (hT : T.card = 2 * r + 2) :
    ∃ lam ∈ twistedVeroneseDep σ p, ∀ j : Fin N, lam j ≠ 0 ↔ j ∈ T := by
  classical
  let Tc : Finset (Fin N) := Tᶜ
  let res : twistedVeroneseDep σ p →ₗ[F] (Tc → F) :=
    { toFun := fun v j => v.1 j.1
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  have hrank := LinearMap.finrank_range_add_finrank_ker res
  have hrange_le : Module.finrank F (LinearMap.range res) ≤ N - (2 * r + 2) := by
    calc Module.finrank F (LinearMap.range res)
        ≤ Module.finrank F (Tc → F) := Submodule.finrank_le _
      _ = Fintype.card Tc := Module.finrank_fintype_fun_eq_card F
      _ = Tc.card := Fintype.card_coe Tc
      _ = N - (2 * r + 2) := by simp only [Tc, Finset.card_compl, Fintype.card_fin, hT]
  have hker_pos : 0 < Module.finrank F (LinearMap.ker res) := by omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hlam_ne : v.1 ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
  have hzero_compl : ∀ j : Fin N, j ∉ T → v.1 j = 0 := by
    intro j hjT
    exact congr_fun (LinearMap.mem_ker.mp hv_ker) ⟨j, Finset.mem_compl.mpr hjT⟩
  have hsupp_sub : Finset.univ.filter (fun j : Fin N => v.1 j ≠ 0) ⊆ T := by
    intro j hj
    have hjne : v.1 j ≠ 0 := (Finset.mem_filter.mp hj).2
    by_contra hjT
    exact hjne (hzero_compl j hjT)
  have hsupp_ge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc v.2 hlam_ne
  have hsupp_eq : Finset.univ.filter (fun j : Fin N => v.1 j ≠ 0) = T :=
    Finset.eq_of_subset_of_card_le hsupp_sub (by omega)
  refine ⟨v.1, v.2, fun j => ?_⟩
  rw [← hsupp_eq]
  simp

/-- **Uniqueness up to Scalar on `(2r + 2)`-Subsets**:
    If `lam₁, lam₂ ∈ twistedVeroneseDep σ p` are both supported inside a `(2r + 2)`-subset `T`
    and `lam₁ ≠ 0`, then `lam₂ = c • lam₁` for some `c : F`. -/
theorem twistedVeroneseDep_unique_supported_on (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    {T : Finset (Fin N)} (hT : T.card = 2 * r + 2)
    {lam₁ lam₂ : Fin N → F}
    (h₁ : lam₁ ∈ twistedVeroneseDep σ p) (h₂ : lam₂ ∈ twistedVeroneseDep σ p)
    (hsupp₁ : ∀ j : Fin N, j ∉ T → lam₁ j = 0)
    (hsupp₂ : ∀ j : Fin N, j ∉ T → lam₂ j = 0)
    (hne₁ : lam₁ ≠ 0) :
    ∃ c : F, lam₂ = c • lam₁ := by
  classical
  have hge₁ := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc h₁ hne₁
  have hsub₁ : Finset.univ.filter (fun j : Fin N => lam₁ j ≠ 0) ⊆ T := by
    intro j hj
    by_contra hjT
    exact (Finset.mem_filter.mp hj).2 (hsupp₁ j hjT)
  have hsupp_eq₁ : Finset.univ.filter (fun j : Fin N => lam₁ j ≠ 0) = T :=
    Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have hT_nonempty : T.Nonempty := by
    rw [← Finset.card_pos, hT]; omega
  obtain ⟨j₀, hj₀⟩ := hT_nonempty
  have hj₀_nz : lam₁ j₀ ≠ 0 := by
    have : j₀ ∈ Finset.univ.filter (fun j : Fin N => lam₁ j ≠ 0) := by rw [hsupp_eq₁]; exact hj₀
    exact (Finset.mem_filter.mp this).2
  let c : F := lam₂ j₀ * (lam₁ j₀)⁻¹
  refine ⟨c, ?_⟩
  have hdiff_mem : lam₂ - c • lam₁ ∈ twistedVeroneseDep σ p :=
    Submodule.sub_mem _ h₂ (Submodule.smul_mem _ c h₁)
  by_contra hne_eq
  have hdiff_ne : lam₂ - c • lam₁ ≠ 0 := sub_ne_zero.mpr hne_eq
  have hdiff_ge := twistedVeroneseDep_support_card_ge_two_mul_add_two σ harc hdiff_mem hdiff_ne
  have hdiff_sub : Finset.univ.filter (fun j : Fin N => (lam₂ - c • lam₁) j ≠ 0) ⊆ T.erase j₀ := by
    intro j hj
    have hjne : (lam₂ - c • lam₁) j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hjeq
      subst hjeq
      apply hjne
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c, mul_assoc,
        inv_mul_cancel₀ hj₀_nz, mul_one, sub_self]
    · by_contra hjT
      apply hjne
      simp [hsupp₁ j hjT, hsupp₂ j hjT]
  have hcard_le := Finset.card_le_card hdiff_sub
  rw [Finset.card_erase_of_mem hj₀, hT] at hcard_le
  omega

end MaximalKernelSupport

/-! ## Section 2: Exact Multi-Kernel Dual Exhaustion (L2 Part 1 Theorem) -/

section ExactDualExhaustion

/-- **L2 Part 1 Theorem (Exact Multi-Kernel Dual Exhaustion)**:
    If an `N`-arc `p` (`2 * r + 2 ≤ N`) attains the maximal `σ`-twisted Veronese kernel dimension
    `Module.finrank F (twistedVeroneseDep σ p) = N - (2 * r + 1)`, then the total `σ`-twisted
    dual subspace `totalTwistedDualSubspace σ p` equals the ENTIRE orthogonal complement
    `LinearMap.ker (colSumMap p)`. -/
theorem totalTwistedDualSubspace_eq_ker_colSumMap_of_finrank_eq (σ : F ≃+* F) {r N : ℕ}
    {p : Fin N → Fin (r + 1) → F}
    (harc : ∀ S : Finset (Fin N), S.card ≤ r + 1 →
      LinearIndependent F (fun j : S => p j.1))
    (hN : 2 * r + 2 ≤ N)
    (hmax : Module.finrank F (twistedVeroneseDep σ p) = N - (2 * r + 1)) :
    totalTwistedDualSubspace σ p = LinearMap.ker (colSumMap p) := by
  classical
  have hle : totalTwistedDualSubspace σ p ≤ LinearMap.ker (colSumMap p) :=
    totalTwistedDualSubspace_le_ker_colSumMap σ p
  -- First compute `finrank (ker (colSumMap p)) = N - (r + 1)`
  have hker_finrank : Module.finrank F (LinearMap.ker (colSumMap p)) = N - (r + 1) := by
    have huniv : r + 1 ≤ (Finset.univ : Finset (Fin N)).card := by simpa using (by omega : r + 1 ≤ N)
    obtain ⟨U, _, hUcard⟩ := Finset.exists_subset_card_eq huniv
    have hliU := harc U (by omega)
    have htop : Submodule.span F (Set.range p) = ⊤ := by
      refine top_unique ?_
      have hspanU : Submodule.span F (Set.range (fun j : U => p j.1)) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hliU, Fintype.card_coe, hUcard, Module.finrank_fin_fun]
      rw [← hspanU]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
    have hsurj : Function.Surjective (colSumMap p) := by
      intro v
      have hv : v ∈ Submodule.span F (Set.range p) := by rw [htop]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      ext a
      have hca := congr_fun hc a
      simpa [colSumMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hca
    have hrank := LinearMap.finrank_range_add_finrank_ker (colSumMap p)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrank
    omega
  -- Now prove `N - (r + 1) ≤ finrank (totalTwistedDualSubspace σ p)` by exhibiting:
  -- (a) an `(r + 1)`-dimensional subspace `W₀ ≤ totalTwistedDualSubspace` supported in `T₀ = {j | j.1 < 2r + 2}`,
  -- (b) `m = N - (2r + 2)` vectors `v_s ∈ totalTwistedDualSubspace` forming a diagonal basis on `{j | 2r + 2 ≤ j.1}`.
  let T₀ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 < 2 * r + 2)
  have hT₀_card : T₀.card = 2 * r + 2 := by
    let e : Fin (2 * r + 2) ↪ Fin N :=
      ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h)⟩
    have hT₀_eq : T₀ = Finset.univ.map e := by
      ext j
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hT₀_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨lam₀, hlam₀, hsupp₀⟩ :=
    exists_twistedVeroneseDep_supported_on_of_finrank_eq σ harc hN hmax T₀ hT₀_card
  let W₀ : Submodule F (Fin N → F) := LinearMap.range (twistedCodewordMap σ p lam₀)
  have hW₀_le : W₀ ≤ totalTwistedDualSubspace σ p :=
    le_iSup (fun (v : twistedVeroneseDep σ p) => LinearMap.range (twistedCodewordMap σ p v.1))
      ⟨lam₀, hlam₀⟩
  -- `W₀` has dimension `r + 1`
  have hW₀_finrank : Module.finrank F W₀ = r + 1 := by
    have hinj : Function.Injective (twistedCodewordMap σ p lam₀) := by
      rw [injective_iff_map_eq_zero]
      intro β hβ
      have hT₀_sub : r + 1 ≤ T₀.card := by omega
      obtain ⟨U, hUT₀, hUcard⟩ := Finset.exists_subset_card_eq hT₀_sub
      have hliU := harc U (by omega)
      have htopU : Submodule.span F (Set.range (fun j : U => p j.1)) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hliU, Fintype.card_coe, hUcard, Module.finrank_fin_fun]
      let L : (Fin (r + 1) → F) →ₗ[F] F :=
        { toFun := fun v => ∑ b : Fin (r + 1), σ.symm (β b) * v b
          map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring }
      have hkerL : Submodule.span F (Set.range (fun j : U => p j.1)) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hj := congr_fun hβ j.1
        simp only [twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hj
        have hlam₀_nz : lam₀ j.1 ≠ 0 := (hsupp₀ j.1).mpr (hUT₀ j.2)
        have hsum0 : ∑ b : Fin (r + 1), β b * σ (p j.1 b) = 0 :=
          (mul_eq_zero.mp hj).resolve_left hlam₀_nz
        have hsymm : σ.symm (∑ b : Fin (r + 1), β b * σ (p j.1 b)) = 0 := by
          rw [hsum0, map_zero]
        simpa [L, map_sum, map_mul] using hsymm
      rw [htopU] at hkerL
      ext b
      have hb : L (Pi.single b 1) = 0 := LinearMap.mem_ker.mp (hkerL trivial)
      have hσb : σ.symm (β b) = 0 := by simpa [L, Pi.single_apply] using hb
      simpa using congr_arg σ hσb
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  -- Consider the tail restriction map `tailRes : totalTwistedDualSubspace σ p →ₗ[F] (T₀c → F)`
  let T₀c : Finset (Fin N) := T₀ᶜ
  let tailRes : totalTwistedDualSubspace σ p →ₗ[F] (T₀c → F) :=
    { toFun := fun u j => u.1 j.1
      map_add' := fun u v => rfl
      map_smul' := fun c u => rfl }
  -- (a) `W₀` maps into `ker tailRes` (since `lam₀` vanishes on `T₀ᶜ`), so `r + 1 ≤ finrank (ker tailRes)`
  have hker_ge : r + 1 ≤ Module.finrank F (LinearMap.ker tailRes) := by
    let incl : W₀ →ₗ[F] LinearMap.ker tailRes :=
      { toFun := fun u => ⟨⟨u.1, hW₀_le u.2⟩, by
          rw [LinearMap.mem_ker]
          ext ⟨j, hj⟩
          obtain ⟨β, hβ⟩ := u.2
          have hjnot : j ∉ T₀ := Finset.mem_compl.mp hj
          have hlam₀_0 : lam₀ j = 0 := not_not.mp ((not_iff_not.mpr (hsupp₀ j)).mpr hjnot)
          change u.1 j = 0
          rw [← hβ]
          simp [twistedCodewordMap, hlam₀_0]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj_incl : Function.Injective incl := by
      intro u₁ u₂ h
      exact Subtype.ext (congr_arg (fun x => x.1.1) h)
    rw [← hW₀_finrank]
    exact LinearMap.finrank_le_finrank_of_injective hinj_incl
  -- (b) `tailRes` is surjective onto `T₀ᶜ → F`: for each `j₁ ∈ T₀ᶜ`, take `T₁ = (T₀.erase j_last) ∪ {j₁}`
  have htail_surj : Function.Surjective tailRes := by
    -- Show every standard basis vector `Pi.single j₁ 1` is in `range tailRes`
    have hrange_top : LinearMap.range tailRes = ⊤ := by
      rw [eq_top_iff]
      intro y _
      have hy : y = ∑ j₁ : T₀c, y j₁ • Pi.single j₁ (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy]
      refine Submodule.sum_mem _ fun j₁ _ => Submodule.smul_mem _ _ ?_
      -- Build `T₁` of size `2r + 2` containing `j₁` and `2r + 1` elements of `T₀`
      have hT₀_ne : T₀.Nonempty := by rw [← Finset.card_pos, hT₀_card]; omega
      obtain ⟨j_drop, hj_drop⟩ := hT₀_ne
      let T₁ : Finset (Fin N) := insert j₁.1 (T₀.erase j_drop)
      have hj₁_not : j₁.1 ∉ T₀.erase j_drop := fun h =>
        (Finset.mem_compl.mp j₁.2) (Finset.mem_of_mem_erase h)
      have hT₁_card : T₁.card = 2 * r + 2 := by
        rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_erase_of_mem hj_drop, hT₀_card]
        omega
      obtain ⟨lam₁, hlam₁, hsupp₁⟩ :=
        exists_twistedVeroneseDep_supported_on_of_finrank_eq σ harc hN hmax T₁ hT₁_card
      have hlam₁_j₁ : lam₁ j₁.1 ≠ 0 := (hsupp₁ j₁.1).mpr (Finset.mem_insert_self _ _)
      -- Since `p` is an arc, `p j₁.1 ≠ 0`, so pick coordinate `a₀` with `p j₁.1 a₀ ≠ 0`
      have hp_ne : p j₁.1 ≠ 0 := by
        have hli1 := harc {j₁.1} (by simp)
        intro h0
        have hrel : (∑ x : ({j₁.1} : Finset (Fin N)), (1 : F) • p x.1) = 0 := by
          simp [h0]
        have h10 := Fintype.linearIndependent_iff.mp hli1 (fun _ => 1) hrel
          ⟨j₁.1, Finset.mem_singleton_self _⟩
        exact one_ne_zero h10
      obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin (r + 1), p j₁.1 a₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hp_ne (funext hall)
      have hσp_ne : σ (p j₁.1 a₀) ≠ 0 := fun h0 => ha₀ (σ.injective (h0.trans (map_zero σ).symm))
      let c_scale : F := (lam₁ j₁.1 * σ (p j₁.1 a₀))⁻¹
      let β : Fin (r + 1) → F := Pi.single a₀ c_scale
      let w : Fin N → F := twistedCodewordMap σ p lam₁ β
      have hw_mem : w ∈ totalTwistedDualSubspace σ p :=
        le_iSup (fun (v : twistedVeroneseDep σ p) => LinearMap.range (twistedCodewordMap σ p v.1))
          ⟨lam₁, hlam₁⟩ ⟨β, rfl⟩
      refine ⟨⟨w, hw_mem⟩, ?_⟩
      ext ⟨j, hj⟩
      simp only [tailRes, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hjeq : (⟨j, hj⟩ : T₀c) = j₁
      · have hj_eq : j = j₁.1 := congr_arg Subtype.val hjeq
        simp only [↓reduceIte, hj_eq, w, twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk, β]
        rw [Finset.sum_eq_single a₀]
        · simp only [Pi.single_eq_same, c_scale]
          rw [← mul_assoc, mul_comm (lam₁ j₁.1) _, mul_assoc]
          exact inv_mul_cancel₀ (mul_ne_zero hlam₁_j₁ hσp_ne)
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · intro ha; exact absurd (Finset.mem_univ a₀) ha
      · have hj_ne : j ≠ j₁.1 := fun h => hjeq (Subtype.ext h)
        have hj_notT₁ : j ∉ T₁ := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | her
          · exact hj_ne rfl
          · exact (Finset.mem_compl.mp hj) (Finset.mem_of_mem_erase her)
        have hlam₁_0 : lam₁ j = 0 := not_not.mp ((not_iff_not.mpr (hsupp₁ j)).mpr hj_notT₁)
        simp only [hjeq, ↓reduceIte, w, twistedCodewordMap, LinearMap.coe_mk, AddHom.coe_mk,
          hlam₁_0, zero_mul]
    exact LinearMap.range_eq_top.mp hrange_top
  -- Combine rank-nullity of `tailRes` to get `finrank (totalTwistedDualSubspace σ p) ≥ N - (r + 1)`
  have htail_rank := LinearMap.finrank_range_add_finrank_ker tailRes
  rw [LinearMap.range_eq_top.mpr htail_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at htail_rank
  have hT₀c_card : T₀c.card = N - (2 * r + 2) := by
    simp only [T₀c, Finset.card_compl, Fintype.card_fin, hT₀_card]
  rw [hT₀c_card] at htail_rank
  have htot_le : Module.finrank F (totalTwistedDualSubspace σ p) ≤ N - (r + 1) := by
    rw [← hker_finrank]
    exact Submodule.finrank_mono hle
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  omega

end ExactDualExhaustion

/-! ## Section 3: Exact `ℙ¹` Cross-Ratio & Fixed-Subfield Rigidity -/

section P1FixedSubfieldRigidity

/-- Normalized four points `![1, 0], ![0, 1], ![1, 1], ![1, t]` in `ℙ¹(F)`. -/
def p1FourPts (t : F) : Fin 4 → Fin 2 → F
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![0, 1]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![1, t]

/-- **Exact `ℙ¹` Cross-Ratio Fixed-Subfield Lemma**:
    Four distinct normalized points `![1, 0], ![0, 1], ![1, 1], ![1, t]` in `ℙ¹(F)` (`t ≠ 0`, `t ≠ 1`)
    admit a nonzero `σ`-twisted Veronese dependency **if and only if** `σ t = t`. -/
theorem p1_four_points_twistedVeroneseDep_ne_bot_iff (σ : F ≃+* F) (t : F) :
    twistedVeroneseDep σ (p1FourPts t) ≠ ⊥ ↔ σ t = t := by
  constructor
  · intro hne
    obtain ⟨lam, hlam, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [mem_twistedVeroneseDep_iff] at hlam
    have h00 := hlam 0 0
    have h01 := hlam 0 1
    have h10 := hlam 1 0
    have h11 := hlam 1 1
    simp only [Fin.sum_univ_four, p1FourPts, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, map_one, mul_zero, mul_one, one_mul, add_zero, zero_add] at h00 h01 h10 h11
    -- From `h01 : lam 2 + lam 3 * σ t = 0` and `h10 : lam 2 + lam 3 * t = 0`:
    have hdiff : lam 3 * (σ t - t) = 0 := by linear_combination h01 - h10
    have hlam3_ne : lam 3 ≠ 0 := by
      intro h3
      simp only [h3, zero_mul, add_zero] at h01 h00 h11
      have hlam2 : lam 2 = 0 := h01
      rw [hlam2, add_zero] at h00
      rw [hlam2, add_zero] at h11
      apply hlam_ne
      ext i
      fin_cases i
      · exact h00
      · exact h11
      · exact hlam2
      · exact h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hlam3_ne)
  · intro hfix
    let lam : Fin 4 → F := ![t - 1, t * (1 - t), -t, 1]
    have hmem : lam ∈ twistedVeroneseDep σ (p1FourPts t) := by
      rw [mem_twistedVeroneseDep_iff]
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, lam, p1FourPts, hfix] <;> ring
    intro hbot
    rw [hbot] at hmem
    have h3 := congr_fun ((Submodule.mem_bot F).mp hmem) 3
    simp [lam] at h3

/-- Normalized `m + 4` points `![1, 0], ![0, 1], ![1, 1], ![1, t 0], ..., ![1, t m]` in `ℙ¹(F)`. -/
def p1NormPts {m : ℕ} (t : Fin (m + 1) → F) : Fin (m + 4) → Fin 2 → F :=
  fun i =>
    if h0 : i.1 = 0 then ![1, 0]
    else if h1 : i.1 = 1 then ![0, 1]
    else if h2 : i.1 = 2 then ![1, 1]
    else ![1, t ⟨i.1 - 3, by omega⟩]

/-- **Exact `ℙ¹` Fixed-Subfield Rigidity Theorem (Route A)**:
    For `m + 4` normalized distinct points `p1NormPts t` in `ℙ¹(F)` (forming an `(m + 4)`-arc),
    the `σ`-twisted Veronese dependency space attains the Stage 17 upper bound `m + 1`
    **if and only if** every coordinate `t j` lies in the fixed subfield `F^σ` (`σ (t j) = t j`). -/
theorem p1_twistedVeroneseDep_finrank_eq_iff_fixed_subfield (σ : F ≃+* F) {m : ℕ}
    {t : Fin (m + 1) → F}
    (harc : ∀ S : Finset (Fin (m + 4)), S.card ≤ 2 →
      LinearIndependent F (fun j : S => p1NormPts t j.1)) :
    Module.finrank F (twistedVeroneseDep σ (p1NormPts t)) = m + 1 ↔
      ∀ j : Fin (m + 1), σ (t j) = t j := by
  constructor
  · intro hmax j
    let i0 : Fin (m + 4) := ⟨0, by omega⟩
    let i1 : Fin (m + 4) := ⟨1, by omega⟩
    let i2 : Fin (m + 4) := ⟨2, by omega⟩
    let ij : Fin (m + 4) := ⟨j.1 + 3, by omega⟩
    let T : Finset (Fin (m + 4)) := {i0, i1, i2, ij}
    have hT_card : T.card = 4 := by
      have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i0, i2] at this
      have h0j : i0 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i0, ij] at this
      have h12 : i1 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this
      have h1j : i1 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i1, ij] at this
      have h2j : i2 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i2, ij] at this
      simp [T, h01, h02, h0j, h12, h1j, h2j]
    have hmax' : Module.finrank F (twistedVeroneseDep σ (p1NormPts t)) = (m + 4) - (2 * 1 + 1) := by
      omega
    obtain ⟨lam, hlam, hsupp⟩ :=
      exists_twistedVeroneseDep_supported_on_of_finrank_eq σ harc (by omega) hmax' T hT_card
    -- Restrict `lam` to the 4 indices `{i0, i1, i2, ij}` to get a nonzero dependency on `p1FourPts (t j)`
    let lam4 : Fin 4 → F := ![lam i0, lam i1, lam i2, lam ij]
    have hlam4_mem : lam4 ∈ twistedVeroneseDep σ (p1FourPts (t j)) := by
      rw [mem_twistedVeroneseDep_iff] at hlam ⊢
      intro a b
      have h0 := hlam a b
      have hsub : ∑ x : Fin (m + 4), lam x * (p1NormPts t x a * σ (p1NormPts t x b)) =
          ∑ x ∈ T, lam x * (p1NormPts t x a * σ (p1NormPts t x b)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) fun x _ hxT => ?_
        have hlam0 : lam x = 0 := not_not.mp ((not_iff_not.mpr (hsupp x)).mpr hxT)
        simp [hlam0]
      rw [hsub] at h0
      have h01 : i0 ≠ i1 := by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i0, i2] at this
      have h0j : i0 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i0, ij] at this
      have h12 : i1 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this
      have h1j : i1 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i1, ij] at this
      have h2j : i2 ≠ ij := by intro h; have := congr_arg Fin.val h; simp [i2, ij] at this
      have hp0 : p1NormPts t i0 = ![1, 0] := by simp [p1NormPts, i0]
      have hp1 : p1NormPts t i1 = ![0, 1] := by simp [p1NormPts, i1]
      have hp2 : p1NormPts t i2 = ![1, 1] := by simp [p1NormPts, i2]
      have hpj : p1NormPts t ij = ![1, t j] := by
        simp only [p1NormPts, ij]
        have hne1 : j.1 + 3 ≠ 1 := by omega
        have hne2 : j.1 + 3 ≠ 2 := by omega
        simp [hne1, hne2]
      rw [← h0]
      simp [Fin.sum_univ_four, T, h01, h02, h0j, h12, h1j, h2j,
        lam4, p1FourPts, hp0, hp1, hp2, hpj, add_assoc]
    have hlam4_ne : lam4 ≠ 0 := by
      intro h0
      have h3 : lam ij = 0 := congr_fun h0 3
      exact (hsupp ij).mpr (by simp [T]) h3
    have hne_bot : twistedVeroneseDep σ (p1FourPts (t j)) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hlam4_mem
      exact hlam4_ne ((Submodule.mem_bot F).mp hlam4_mem)
    exact (p1_four_points_twistedVeroneseDep_ne_bot_iff σ (t j)).mp hne_bot
  · intro hfix
    -- Upper bound `≤ m + 1` from Stage 17
    have hle : Module.finrank F (twistedVeroneseDep σ (p1NormPts t)) ≤ m + 1 := by
      have h := finrank_twistedVeroneseDep_le_sub σ harc (r := 1) (N := m + 4) (by omega)
      omega
    -- Lower bound `≥ m + 1`: `twistedVeroneseDep` is the kernel of a linear map to `Fin 3 → F`
    -- (since `σ` fixes every entry of `p1NormPts t`, the `(0,1)` and `(1,0)` equations coincide!)
    have hfix_pt : ∀ i : Fin (m + 4), ∀ a : Fin 2, σ (p1NormPts t i a) = p1NormPts t i a := by
      intro i a
      simp only [p1NormPts]
      split_ifs
      · fin_cases a <;> simp
      · fin_cases a <;> simp
      · fin_cases a <;> simp
      · fin_cases a
        · simp
        · simp [hfix]
    let M3 : (Fin (m + 4) → F) →ₗ[F] (Fin 3 → F) :=
      { toFun := fun lam k =>
          match k with
          | ⟨0, _⟩ => ∑ i : Fin (m + 4), lam i * (p1NormPts t i 0 * p1NormPts t i 0)
          | ⟨1, _⟩ => ∑ i : Fin (m + 4), lam i * (p1NormPts t i 0 * p1NormPts t i 1)
          | ⟨2, _⟩ => ∑ i : Fin (m + 4), lam i * (p1NormPts t i 1 * p1NormPts t i 1)
        map_add' := fun u v => by
          ext k; fin_cases k <;> simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext k; fin_cases k <;>
            simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
    have hker_le : LinearMap.ker M3 ≤ twistedVeroneseDep σ (p1NormPts t) := by
      intro lam hlam
      rw [mem_twistedVeroneseDep_iff]
      intro a b
      have h0 := congr_fun (LinearMap.mem_ker.mp hlam) 0
      have h1 := congr_fun (LinearMap.mem_ker.mp hlam) 1
      have h2 := congr_fun (LinearMap.mem_ker.mp hlam) 2
      fin_cases a <;> fin_cases b
      · simpa [M3, hfix_pt] using h0
      · simpa [M3, hfix_pt] using h1
      · convert h1 using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hf0 : σ (p1NormPts t i 0) = p1NormPts t i 0 := hfix_pt i 0
        change lam i * (p1NormPts t i 1 * σ (p1NormPts t i 0)) =
          lam i * (p1NormPts t i 0 * p1NormPts t i 1)
        rw [hf0]; ring
      · simpa [M3, hfix_pt] using h2
    have hrank := LinearMap.finrank_range_add_finrank_ker M3
    rw [Module.finrank_fin_fun] at hrank
    have hrange_le : Module.finrank F (LinearMap.range M3) ≤ 3 := by
      calc Module.finrank F (LinearMap.range M3)
          ≤ Module.finrank F (Fin 3 → F) := Submodule.finrank_le _
        _ = 3 := Module.finrank_fin_fun F
    have hge : m + 1 ≤ Module.finrank F (twistedVeroneseDep σ (p1NormPts t)) := by
      have hmono := Submodule.finrank_mono hker_le
      omega
    omega

end P1FixedSubfieldRigidity

end FiniteFieldFermat.Stage18
