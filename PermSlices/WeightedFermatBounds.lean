import Mathlib

/-!
# Weighted Fermat Polarization Bounds and Solver-Free Complex $n \ge 11$ Obstruction

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms)
formalizing Sections 6.2--6.3 of the paper:

1. **Mirandola--Zémor Schur-Product Kneser Theorem** (`schur_kneser`):
   Over any infinite field `K` and finite index type `ι`, for any subspaces `S, T : Submodule K (ι → K)`,
   `finrank K (hadamardProd S T) + finrank K (schurStab (hadamardProd S T)) ≥ finrank K S + finrank K T`.
   Proved completely from first principles via Lagrange-interpolation block decomposition of unital
   subalgebras of `ι → K`, Dyson's `e`-transform induction, and infinite-field hyperplane avoidance.
2. **Sharp Weighted $N/3$ Bound** (`weighted_fermat_N_div_3`, Theorem 6.6):
   Under `NoZeroWeightSubset w`, any subspace `U ≤ (ι → K)` satisfying `U ⊥_w U` and
   `(U ⊙ U) ⊥_w U` has `3 * finrank K U ≤ Fintype.card ι`.
3. **Sharp Weighted $N/(2m)$ Bound** (`weighted_fermat_N_div_2m`, Theorem 6.8):
   For any `m ≥ 2`, if `⟨U^i, U^j⟩_w = 0` for all `1 ≤ i, j ≤ m`, then
   `m * finrank K U ≤ Fintype.card ι / 2 + m - 1`.
4. **Identical-Weight Fermat $(2,3)$-Diagonalization on $J_n$ & Complex $n \ge 11$ Theorem**
   (added in Part 4).
-/

namespace PermSlices.WeightedFermatBounds

open scoped BigOperators
open Module Finset

/-! ## Part 1: Subalgebras of `ι → K`, Hyperplane Avoidance, and Schur-Product Kneser -/

section SchurKneser

variable {K : Type*} [Field K] {ι : Type*}

/-- Hadamard (coordinatewise) product of two subspaces of `ι → K`. -/
def hadamardProd (S T : Submodule K (ι → K)) : Submodule K (ι → K) :=
  Submodule.span K {z : ι → K | ∃ s ∈ S, ∃ t ∈ T, z = s * t}

lemma mul_mem_hadamardProd {S T : Submodule K (ι → K)} {s t : ι → K}
    (hs : s ∈ S) (ht : t ∈ T) : s * t ∈ hadamardProd S T :=
  Submodule.subset_span ⟨s, hs, t, ht, rfl⟩

lemma hadamardProd_mono {S₁ S₂ T₁ T₂ : Submodule K (ι → K)}
    (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) : hadamardProd S₁ T₁ ≤ hadamardProd S₂ T₂ := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨s, hs, t, ht, rfl⟩
  exact mul_mem_hadamardProd (hS hs) (hT ht)

lemma hadamardProd_comm (S T : Submodule K (ι → K)) :
    hadamardProd S T = hadamardProd T S := by
  apply le_antisymm <;>
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨a, ha, b, hb, rfl⟩
    rw [mul_comm]
    exact mul_mem_hadamardProd hb ha

/-- Linear map given by coordinatewise multiplication by a fixed vector `x : ι → K`. -/
def mulVecLM (x : ι → K) : (ι → K) →ₗ[K] (ι → K) where
  toFun v := x * v
  map_add' u v := mul_add x u v
  map_smul' c v := by ext i; simp [mul_left_comm]

lemma mulVecLM_apply (x v : ι → K) : mulVecLM x v = x * v := rfl

lemma mulVecLM_bijective {x : ι → K} (hx : ∀ i, x i ≠ 0) :
    Function.Bijective (mulVecLM x) := by
  constructor
  · intro u v h
    ext i
    have hi : x i * u i = x i * v i := congr_fun h i
    exact mul_left_cancel₀ (hx i) hi
  · intro v
    refine ⟨fun i => (x i)⁻¹ * v i, ?_⟩
    ext i
    simp [mulVecLM, mul_inv_cancel_left₀ (hx i)]

/-- Coordinatewise multiplication by a nowhere-zero vector preserves `finrank`. -/
lemma finrank_map_mulVecLM {x : ι → K} (hx : ∀ i, x i ≠ 0) (V : Submodule K (ι → K)) :
    Module.finrank K (V.map (mulVecLM x)) = Module.finrank K V :=
  (Submodule.equivMapOfInjective (mulVecLM x) (mulVecLM_bijective hx).1 V).finrank_eq.symm

/-- Stabilizer unital subalgebra `St(V) = {a ∈ K^ι : a * V ⊆ V}`. -/
def schurStab (V : Submodule K (ι → K)) : Subalgebra K (ι → K) where
  carrier := {a : ι → K | ∀ v ∈ V, a * v ∈ V}
  mul_mem' := fun ha hb v hv => by
    rw [mul_assoc]
    exact ha _ (hb v hv)
  one_mem' := fun v hv => by simpa using hv
  add_mem' := fun ha hb v hv => by
    rw [add_mul]
    exact V.add_mem (ha v hv) (hb v hv)
  zero_mem' := fun v _ => by simp
  algebraMap_mem' := fun c v hv => by
    have : algebraMap K (ι → K) c * v = c • v := by ext i; simp
    rw [this]
    exact V.smul_mem c hv

/-- Equivalence relation induced by a unital subalgebra `H ≤ (ι → K)`:
    `i ~ j` iff every element of `H` takes the same value at `i` and `j`. -/
def subalgSetoid (H : Subalgebra K (ι → K)) : Setoid ι where
  r i j := ∀ a ∈ H, a i = a j
  iseqv := ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm, fun h1 h2 a ha => (h1 a ha).trans (h2 a ha)⟩

/-- Indicator vector of an equivalence class `c : Quotient (subalgSetoid H)`. -/
noncomputable def blockIndicator (H : Subalgebra K (ι → K))
    (c : Quotient (subalgSetoid H)) : ι → K :=
  open Classical in fun i => if Quotient.mk (subalgSetoid H) i = c then 1 else 0

noncomputable instance subalgQuotientFintype [Fintype ι] (H : Subalgebra K (ι → K)) :
    Fintype (Quotient (subalgSetoid H)) :=
  haveI : Finite (Quotient (subalgSetoid H)) :=
    Finite.of_surjective _ Quotient.mk_surjective
  Fintype.ofFinite _

/-- Every block indicator `e_c` belongs to `H` (proved by Lagrange interpolation in `H`). -/
lemma blockIndicator_mem [Fintype ι] (H : Subalgebra K (ι → K)) (c : Quotient (subalgSetoid H)) :
    blockIndicator H c ∈ H := by
  classical
  obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
  have hsep : ∀ d : Quotient (subalgSetoid H), d ≠ Quotient.mk (subalgSetoid H) i₀ →
      ∃ f ∈ H, (∀ i, Quotient.mk (subalgSetoid H) i = Quotient.mk (subalgSetoid H) i₀ → f i = 1) ∧
               (∀ j, Quotient.mk (subalgSetoid H) j = d → f j = 0) := by
    intro d hd
    obtain ⟨j₀, rfl⟩ := Quotient.exists_rep d
    have hnot : ¬ (subalgSetoid H).r i₀ j₀ := fun h => hd (Quotient.sound h).symm
    change ¬ (∀ a ∈ H, a i₀ = a j₀) at hnot
    push Not at hnot
    obtain ⟨a, haH, hne⟩ := hnot
    let denom : K := a i₀ - a j₀
    have hdenom : denom ≠ 0 := sub_ne_zero.mpr hne
    let f : ι → K := denom⁻¹ • (a - algebraMap K (ι → K) (a j₀))
    refine ⟨f, H.smul_mem (H.sub_mem haH (H.algebraMap_mem (a j₀))) denom⁻¹, ?_, ?_⟩
    · intro i hi
      have hrel : (subalgSetoid H).r i i₀ := Quotient.exact hi
      have hai : a i = a i₀ := hrel a haH
      simp [f, hai, denom, inv_mul_cancel₀ hdenom]
    · intro j hj
      have hrel : (subalgSetoid H).r j j₀ := Quotient.exact hj
      have haj : a j = a j₀ := hrel a haH
      simp [f, haj]
  choose f hfH hf1 hf0 using hsep
  let S : Finset (Quotient (subalgSetoid H)) :=
    Finset.univ.filter (fun d => d ≠ Quotient.mk (subalgSetoid H) i₀)
  let prod_f : ι → K := ∏ d ∈ S.attach, f d.1 (Finset.mem_filter.mp d.2).2
  have hprod_mem : prod_f ∈ H := H.prod_mem fun d _ => hfH d.1 (Finset.mem_filter.mp d.2).2
  have hprod_eq : prod_f = blockIndicator H (Quotient.mk (subalgSetoid H) i₀) := by
    ext i
    simp only [prod_f, blockIndicator, Finset.prod_apply]
    by_cases hi : Quotient.mk (subalgSetoid H) i = Quotient.mk (subalgSetoid H) i₀
    · simp only [hi, ↓reduceIte]
      exact Finset.prod_eq_one fun d _ => hf1 d.1 (Finset.mem_filter.mp d.2).2 i hi
    · simp only [hi, ↓reduceIte]
      have hmem : Quotient.mk (subalgSetoid H) i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_attach S ⟨Quotient.mk (subalgSetoid H) i, hmem⟩) ?_
      exact hf0 _ hi i rfl
  rwa [← hprod_eq]

/-- Every element of `H` is a linear combination of the block indicators `blockIndicator H c`. -/
lemma mem_subalgebra_eq_sum_blockIndicator [Fintype ι] (H : Subalgebra K (ι → K))
    {a : ι → K} (ha : a ∈ H) :
    ∃ coeff : Quotient (subalgSetoid H) → K,
      a = ∑ c : Quotient (subalgSetoid H), coeff c • blockIndicator H c := by
  classical
  let coeff : Quotient (subalgSetoid H) → K :=
    Quotient.lift (fun i => a i) (fun i j hij => hij a ha)
  refine ⟨coeff, ?_⟩
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Quotient.mk (subalgSetoid H) i)]
  · simp [coeff, blockIndicator]
  · intro c _ hc
    simp [blockIndicator, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two unital subalgebras of `ι → K` with the same induced `Setoid ι` are equal. -/
lemma subalgebra_eq_of_setoid_eq [Fintype ι] {H₁ H₂ : Subalgebra K (ι → K)}
    (h : subalgSetoid H₁ = subalgSetoid H₂) : H₁ = H₂ := by
  have hsub : ∀ A B : Subalgebra K (ι → K), subalgSetoid A = subalgSetoid B → A ≤ B := by
    intro A B hAB a ha
    obtain ⟨coeff, rfl⟩ := mem_subalgebra_eq_sum_blockIndicator A ha
    refine B.sum_mem fun c _ => B.smul_mem ?_ (coeff c)
    obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
    have hbi : blockIndicator A (Quotient.mk (subalgSetoid A) i₀) =
        blockIndicator B (Quotient.mk (subalgSetoid B) i₀) := by
      ext i
      simp only [blockIndicator]
      by_cases hi : Quotient.mk (subalgSetoid A) i = Quotient.mk (subalgSetoid A) i₀
      · have hi' : Quotient.mk (subalgSetoid B) i = Quotient.mk (subalgSetoid B) i₀ :=
          Quotient.sound (hAB ▸ Quotient.exact hi)
        simp [hi, hi']
      · have hi' : Quotient.mk (subalgSetoid B) i ≠ Quotient.mk (subalgSetoid B) i₀ :=
          fun h' => hi (Quotient.sound (hAB.symm ▸ Quotient.exact h'))
        simp [hi, hi']
    rw [hbi]
    exact blockIndicator_mem B _
  exact le_antisymm (hsub H₁ H₂ h) (hsub H₂ H₁ h.symm)

/-- The block indicators form a `K`-basis of `H`, so `finrank K H = card (Quotient (subalgSetoid H))`. -/
lemma subalgebra_finrank_eq_card_quotient [Fintype ι] (H : Subalgebra K (ι → K)) :
    Module.finrank K H = Fintype.card (Quotient (subalgSetoid H)) := by
  classical
  let b : Quotient (subalgSetoid H) → H := fun c => ⟨blockIndicator H c, blockIndicator_mem H c⟩
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    obtain ⟨i₀, rfl⟩ := Quotient.exists_rep c
    have hval := congr_fun (congr_arg Subtype.val hg) i₀
    have hsum : (∑ d : Quotient (subalgSetoid H), g d * blockIndicator H d i₀) = 0 := by
      have hmap := congr_arg H.val hg
      rw [map_sum, map_zero] at hmap
      have hpt := congr_fun hmap i₀
      simpa [b, Finset.sum_apply] using hpt
    rw [Finset.sum_eq_single (Quotient.mk (subalgSetoid H) i₀)] at hsum
    · simpa [blockIndicator] using hsum
    · intro d _ hd
      simp [blockIndicator, Ne.symm hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hspan : Submodule.span K (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ _
    obtain ⟨coeff, hEq⟩ := mem_subalgebra_eq_sum_blockIndicator H ha
    have : (⟨a, ha⟩ : H) = ∑ c : Quotient (subalgSetoid H), coeff c • b c := by
      apply Subtype.ext
      simpa [b] using hEq
    rw [this]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  let basis := Basis.mk hli (le_of_eq hspan.symm)
  exact Module.finrank_eq_card_basis basis

/-- Over an infinite field `K`, a finite collection of proper submodules cannot cover a vector space. -/
lemma exists_not_mem_finset_proper_submodules {V : Type*} [AddCommGroup V] [Module K V]
    [Infinite K] {α : Type*} (s : Finset α) (W : α → Submodule K V)
    (hproper : ∀ a ∈ s, W a ≠ ⊤) :
    ∃ v : V, ∀ a ∈ s, v ∉ W a := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a₀ s ha₀ ih =>
    obtain ⟨u, hu⟩ := ih (fun a ha => hproper a (Finset.mem_insert_of_mem ha))
    by_cases hu0 : u ∉ W a₀
    · refine ⟨u, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hu0
      · exact hu a ha'
    · push Not at hu0
      have hne : W a₀ ≠ ⊤ := hproper a₀ (Finset.mem_insert_self a₀ s)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W a₀ := by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.mpr fun x _ => h x)
      -- For each `a ∈ s`, at most one scalar `c : K` satisfies `u + c • w ∈ W a`.
      have hbad : ∀ a ∈ s, Set.Subsingleton {c : K | u + c • w ∈ W a} := by
        intro a ha c₁ hc₁ c₂ hc₂
        by_contra hne_c
        have hsub : (c₁ - c₂) • w ∈ W a := by
          have : (c₁ - c₂) • w = (u + c₁ • w) - (u + c₂ • w) := by
            rw [sub_smul]; abel
          rw [this]
          exact (W a).sub_mem hc₁ hc₂
        have hw_mem : w ∈ W a := by
          have := (W a).smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_c), one_smul] at this
        have hu_mem : u ∈ W a := by
          have := (W a).sub_mem hc₁ ((W a).smul_mem c₁ hw_mem)
          simpa using this
        exact hu a ha hu_mem
      have hfin : (⋃ a ∈ (s : Set α), {c : K | u + c • w ∈ W a}).Finite :=
        s.finite_toSet.biUnion fun a ha => (hbad a ha).finite
      have hfin0 : (({0} : Set K) ∪ ⋃ a ∈ (s : Set α), {c : K | u + c • w ∈ W a}).Finite :=
        (Set.finite_singleton 0).union hfin
      obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hfin0).nonempty
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq, true_and, not_or, not_exists] at hc
      refine ⟨u + c • w, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · intro hmem
        have hcw : c • w ∈ W a := by
          have := (W a).sub_mem hmem hu0
          simpa using this
        have hw' : w ∈ W a := by
          have := (W a).smul_mem c⁻¹ hcw
          rwa [smul_smul, inv_mul_cancel₀ hc.1, one_smul] at this
        exact hw hw'
      · exact hc.2 a ha'

/-- A subspace `S ≤ (ι → K)` has full support if every coordinate is nonzero on some element of `S`. -/
def HasFullSupport (S : Submodule K (ι → K)) : Prop :=
  ∀ i : ι, ∃ s ∈ S, s i ≠ 0

/-- Coordinate-zero hyperplane `{x ∈ S : x i = 0}` as a submodule of `S`. -/
def coordZeroSubmodule (S : Submodule K (ι → K)) (i : ι) : Submodule K S :=
  LinearMap.ker ((LinearMap.proj i).comp S.subtype)

/-- Over an infinite field, a full-support subspace contains a nowhere-zero vector. -/
lemma exists_nowhere_zero_of_fullSupport [Fintype ι] [Infinite K] {S : Submodule K (ι → K)}
    (hS : HasFullSupport S) : ∃ s ∈ S, ∀ i : ι, s i ≠ 0 := by
  let W : ι → Submodule K S := coordZeroSubmodule S
  have hproper : ∀ i ∈ (Finset.univ : Finset ι), W i ≠ ⊤ := by
    intro i _ htop
    obtain ⟨s, hs, hsi⟩ := hS i
    have : (⟨s, hs⟩ : S) ∈ W i := by rw [htop]; trivial
    exact hsi this
  obtain ⟨⟨s, hs⟩, hns⟩ := exists_not_mem_finset_proper_submodules Finset.univ W hproper
  exact ⟨s, hs, fun i => hns i (Finset.mem_univ i)⟩

/-- Over an infinite field, the nowhere-zero vectors in a full-support subspace span the subspace. -/
lemma span_nowhere_zero_eq_top [Fintype ι] [Infinite K] {S : Submodule K (ι → K)}
    (hS : HasFullSupport S) :
    Submodule.span K {x : S | ∀ i : ι, x.1 i ≠ 0} = ⊤ := by
  by_contra hne
  let W : Option ι → Submodule K S := fun o =>
    match o with
    | none => Submodule.span K {x : S | ∀ i : ι, x.1 i ≠ 0}
    | some i => coordZeroSubmodule S i
  have hproper : ∀ o ∈ (Finset.univ : Finset (Option ι)), W o ≠ ⊤ := by
    intro o _
    cases o with
    | none => exact hne
    | some i =>
      intro htop
      obtain ⟨s, hs, hsi⟩ := hS i
      have : (⟨s, hs⟩ : S) ∈ W (some i) := by rw [htop]; trivial
      exact hsi this
  obtain ⟨x, hx⟩ := exists_not_mem_finset_proper_submodules Finset.univ W hproper
  have hnz : ∀ i : ι, x.1 i ≠ 0 := fun i => hx (some i) (Finset.mem_univ _)
  exact hx none (Finset.mem_univ _) (Submodule.subset_span hnz)

/-- **Mirandola--Zémor Key Lemma (Lemma 3.6)**:
    For `1 ∈ S` and full-support `T`, there exist a unital subalgebra `H` and subspace `V` with
    `H * V ⊆ V`, `T ≤ V ≤ S ⊙ T`, and `finrank V + finrank H ≥ finrank S + finrank T`. -/
lemma kneser_key_lemma_one [Fintype ι] [Infinite K] :
    ∀ k : ℕ, ∀ S T : Submodule K (ι → K),
      Module.finrank K S = k → (1 : ι → K) ∈ S → HasFullSupport T →
      ∃ (H : Subalgebra K (ι → K)) (V : Submodule K (ι → K)),
        (∀ a ∈ H, ∀ v ∈ V, a * v ∈ V) ∧
        T ≤ V ∧ V ≤ hadamardProd S T ∧
        Module.finrank K S + Module.finrank K T ≤ Module.finrank K V + Module.finrank K H := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S T hk h1S hT
    by_cases hST : hadamardProd S T ≤ T
    · -- Case 1: `S ⊙ T ≤ T`, so `S ≤ St(T)` and we take `V = T`, `H = St(T)`.
      refine ⟨schurStab T, T, fun a ha v hv => ha v hv, le_rfl, ?_, ?_⟩
      · intro t ht
        have : (1 : ι → K) * t = t := one_mul t
        rw [← this]
        exact mul_mem_hadamardProd h1S ht
      · have hS_le : S ≤ (schurStab T).toSubmodule := fun s hs t ht =>
          hST (mul_mem_hadamardProd hs ht)
        have hfin : Module.finrank K S ≤ Module.finrank K (schurStab T) :=
          Submodule.finrank_mono hS_le
        omega
    · -- Case 2: `S ⊙ T ≰ T`, so some nowhere-zero `e ∈ T` satisfies `e * S ≰ T`.
      have hex : ∃ e ∈ T, (∀ i, e i ≠ 0) ∧ ¬ (S.map (mulVecLM e) ≤ T) := by
        by_contra hall
        push Not at hall
        -- Then every nowhere-zero `e ∈ T` satisfies `e * S ≤ T`.
        -- Since nowhere-zero vectors span `T`, `T * S ≤ T`, contradicting `hST`.
        apply hST
        rw [hadamardProd_comm]
        refine Submodule.span_le.mpr ?_
        rintro z ⟨t, ht, s, hs, rfl⟩
        have hmem_span : (⟨t, ht⟩ : T) ∈ Submodule.span K {x : T | ∀ i : ι, x.1 i ≠ 0} := by
          rw [span_nowhere_zero_eq_top hT]; trivial
        -- Induct on `Submodule.span` to show `t * s ∈ T`.
        refine Submodule.span_induction (p := fun (x : T) _ => x.1 * s ∈ T) ?_ ?_ ?_ ?_ hmem_span
        · intro x hx
          exact hall x.1 x.2 hx ⟨s, hs, rfl⟩
        · simp
        · intro x y _ _ hx hy
          show (x.1 + y.1) * s ∈ T
          rw [add_mul]
          exact T.add_mem hx hy
        · intro c x _ hx
          show (c • x.1) * s ∈ T
          rw [smul_mul_assoc]
          exact T.smul_mem c hx
      obtain ⟨e, heT, he_nz, he_not_le⟩ := hex
      let eInv : ι → K := fun i => (e i)⁻¹
      have heInv_nz : ∀ i, eInv i ≠ 0 := fun i => inv_ne_zero (he_nz i)
      have he_mul_inv : e * eInv = 1 := by ext i; simp [eInv, mul_inv_cancel₀ (he_nz i)]
      have heInv_mul : eInv * e = 1 := by ext i; simp [eInv, inv_mul_cancel₀ (he_nz i)]
      -- Dyson transform: `S' = S ⊓ (e⁻¹ * T)`, `T' = T ⊔ (e * S)`.
      let S' : Submodule K (ι → K) := S ⊓ T.map (mulVecLM eInv)
      let T' : Submodule K (ι → K) := T ⊔ S.map (mulVecLM e)
      have h1S' : (1 : ι → K) ∈ S' := by
        refine ⟨h1S, ⟨e, heT, ?_⟩⟩
        exact heInv_mul
      have hT_le_T' : T ≤ T' := le_sup_left
      have hT'_full : HasFullSupport T' := fun i =>
        let ⟨t, ht, hti⟩ := hT i
        ⟨t, hT_le_T' ht, hti⟩
      have hS'_lt : S' < S := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro hEq
        apply he_not_le
        rintro _ ⟨s, hs, rfl⟩
        have hs' : s ∈ T.map (mulVecLM eInv) := by
          have : s ∈ S' := hEq.symm ▸ hs
          exact this.2
        obtain ⟨t, ht, hts⟩ := hs'
        have : e * s = t := by
          rw [← hts, mulVecLM_apply, ← mul_assoc, he_mul_inv, one_mul]
        rw [mulVecLM_apply, this]
        exact ht
      have hS'_dim_lt : Module.finrank K S' < k := by
        rw [← hk]
        exact Submodule.finrank_lt_finrank_of_lt hS'_lt
      -- Dimension identity: `finrank S' + finrank T' = finrank S + finrank T`.
      have hS'_map_eq : S'.map (mulVecLM e) = T ⊓ S.map (mulVecLM e) := by
        ext v
        simp only [Submodule.mem_map, Submodule.mem_inf, mulVecLM_apply]
        constructor
        · rintro ⟨s, ⟨hsS, ⟨t, htT, hts⟩⟩, rfl⟩
          refine ⟨?_, ⟨s, hsS, rfl⟩⟩
          have : e * s = t := by rw [← hts, mulVecLM_apply, ← mul_assoc, he_mul_inv, one_mul]
          rwa [this]
        · rintro ⟨hvT, ⟨s, hsS, rfl⟩⟩
          refine ⟨s, ⟨hsS, ⟨e * s, hvT, ?_⟩⟩, rfl⟩
          rw [mulVecLM_apply, ← mul_assoc, heInv_mul, one_mul]
      have hdim_eq : Module.finrank K S' + Module.finrank K T' =
          Module.finrank K S + Module.finrank K T := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq T (S.map (mulVecLM e))
        rw [← hS'_map_eq, finrank_map_mulVecLM he_nz S', finrank_map_mulVecLM he_nz S] at h1
        change Module.finrank K T' + Module.finrank K S' = Module.finrank K T + Module.finrank K S at h1
        omega
      -- Product containment: `S' ⊙ T' ≤ S ⊙ T`.
      have hprod_le : hadamardProd S' T' ≤ hadamardProd S T := by
        refine Submodule.span_le.mpr ?_
        rintro z ⟨s', ⟨hs'S, ⟨t₀, ht₀T, ht₀s'⟩⟩, t', ht', rfl⟩
        rcases Submodule.mem_sup.mp ht' with ⟨t₁, ht₁T, _, ⟨s₁, hs₁S, rfl⟩, rfl⟩
        rw [mul_add]
        refine (hadamardProd S T).add_mem (mul_mem_hadamardProd hs'S ht₁T) ?_
        have : s' * (mulVecLM e s₁) = s₁ * t₀ := by
          rw [← ht₀s']
          ext i
          simp only [Pi.mul_apply, mulVecLM_apply, eInv]
          field_simp [he_nz i]
        rw [this]
        exact mul_mem_hadamardProd hs₁S ht₀T
      -- Apply induction hypothesis to `(S', T')`.
      obtain ⟨H, V, hHV, hT'V, hVle, hdim⟩ := ih (Module.finrank K S') hS'_dim_lt S' T' rfl h1S' hT'_full
      exact ⟨H, V, hHV, hT_le_T'.trans hT'V, hVle.trans hprod_le, by omega⟩

/-- General Key Lemma for any nowhere-zero `x ∈ S`. -/
lemma kneser_key_lemma [Fintype ι] [Infinite K] {S T : Submodule K (ι → K)}
    (hT : HasFullSupport T) {x : ι → K} (hxS : x ∈ S) (hx_nz : ∀ i, x i ≠ 0) :
    ∃ (H : Subalgebra K (ι → K)) (V : Submodule K (ι → K)),
      (∀ a ∈ H, ∀ v ∈ V, a * v ∈ V) ∧
      T.map (mulVecLM x) ≤ V ∧ V ≤ hadamardProd S T ∧
      Module.finrank K S + Module.finrank K T ≤ Module.finrank K V + Module.finrank K H := by
  let xInv : ι → K := fun i => (x i)⁻¹
  have hxInv_nz : ∀ i, xInv i ≠ 0 := fun i => inv_ne_zero (hx_nz i)
  have hx_inv : xInv * x = 1 := by ext i; simp [xInv, inv_mul_cancel₀ (hx_nz i)]
  have hx_mul_inv : x * xInv = 1 := by ext i; simp [xInv, mul_inv_cancel₀ (hx_nz i)]
  let S₁ : Submodule K (ι → K) := S.map (mulVecLM xInv)
  have h1S₁ : (1 : ι → K) ∈ S₁ := ⟨x, hxS, hx_inv⟩
  obtain ⟨H, V₁, hHV₁, hTV₁, hV₁le, hdim⟩ :=
    kneser_key_lemma_one (Module.finrank K S₁) S₁ T rfl h1S₁ hT
  let V : Submodule K (ι → K) := V₁.map (mulVecLM x)
  refine ⟨H, V, ?_, Submodule.map_mono hTV₁, ?_, ?_⟩
  · rintro a ha _ ⟨v₁, hv₁, rfl⟩
    refine ⟨a * v₁, hHV₁ a ha v₁ hv₁, ?_⟩
    simp only [mulVecLM_apply]
    ring
  · rintro _ ⟨v₁, hv₁, rfl⟩
    have hv₁_mem : v₁ ∈ hadamardProd S₁ T := hV₁le hv₁
    refine Submodule.span_induction
      (p := fun z _ => mulVecLM x z ∈ hadamardProd S T) ?_ ?_ ?_ ?_ hv₁_mem
    · rintro z ⟨_, ⟨s, hsS, rfl⟩, t, htT, rfl⟩
      have : mulVecLM x (mulVecLM xInv s * t) = s * t := by
        simp only [mulVecLM_apply]
        rw [← mul_assoc, ← mul_assoc, hx_mul_inv, one_mul]
      rw [this]
      exact mul_mem_hadamardProd hsS htT
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact (hadamardProd S T).add_mem ha hb
    · intro c a _ ha
      rw [map_smul]
      exact (hadamardProd S T).smul_mem c ha
  · rw [finrank_map_mulVecLM hx_nz V₁]
    rw [finrank_map_mulVecLM hxInv_nz S] at hdim
    exact hdim

/-- **Mirandola--Zémor Schur-Product Kneser Theorem (Full-Support Case)**:
    Over an infinite field `K`, for any full-support subspaces `S, T ≤ (ι → K)`,
    `finrank S + finrank T ≤ finrank (S ⊙ T) + finrank (St(S ⊙ T))`. -/
theorem schur_kneser_full_support [Fintype ι] [Infinite K] {S T : Submodule K (ι → K)}
    (hS : HasFullSupport S) (hT : HasFullSupport T) :
    Module.finrank K S + Module.finrank K T ≤
      Module.finrank K (hadamardProd S T) + Module.finrank K (schurStab (hadamardProd S T)) := by
  classical
  -- For each nowhere-zero `x : S`, choose `(H_x, V_x)` from `kneser_key_lemma`.
  let Snz : Set S := {x : S | ∀ i : ι, x.1 i ≠ 0}
  have hchoose : ∀ x : S, x ∈ Snz →
      ∃ (H : Subalgebra K (ι → K)) (V : Submodule K (ι → K)),
        (∀ a ∈ H, ∀ v ∈ V, a * v ∈ V) ∧
        T.map (mulVecLM x.1) ≤ V ∧ V ≤ hadamardProd S T ∧
        Module.finrank K S + Module.finrank K T ≤ Module.finrank K V + Module.finrank K H :=
    fun x hx => kneser_key_lemma hT x.2 hx
  -- Classify each `x ∈ Snz` by the `Setoid ι` of its stabilizer `H_x` (finitely many possibilities!).
  choose Hx Vx hspec using hchoose
  let setoidOf (x : S) (hx : x ∈ Snz) : Setoid ι :=
    subalgSetoid (Hx x hx)
  -- Claim: some `R : Setoid ι` has `{x ∈ Snz | setoidOf x hx = R}` spanning `S`.
  have hex_span : ∃ R : Setoid ι,
      Submodule.span K {x : S | ∃ hx : x ∈ Snz, setoidOf x hx = R} = ⊤ := by
    by_contra hnone
    push Not at hnone
    -- Combine the `Fintype.card ι` coordinate hyperplanes with the finitely many `span` submodules.
    have : Finite (Setoid ι) :=
      Finite.of_injective (fun R : Setoid ι => R.r) (fun R₁ R₂ h => by cases R₁; cases R₂; simp_all)
    let _ : Fintype (Setoid ι) := Fintype.ofFinite (Setoid ι)
    let W : ι ⊕ Setoid ι → Submodule K S := fun o =>
      match o with
      | Sum.inl i => coordZeroSubmodule S i
      | Sum.inr R => Submodule.span K {x : S | ∃ hx : x ∈ Snz, setoidOf x hx = R}
    have hproper : ∀ o ∈ (Finset.univ : Finset (ι ⊕ Setoid ι)), W o ≠ ⊤ := by
      intro o _
      cases o with
      | inl i =>
        intro htop
        obtain ⟨s, hs, hsi⟩ := hS i
        have : (⟨s, hs⟩ : S) ∈ W (Sum.inl i) := by rw [htop]; trivial
        exact hsi this
      | inr R => exact hnone R
    obtain ⟨x, hx⟩ := exists_not_mem_finset_proper_submodules Finset.univ W hproper
    have hnz : x ∈ Snz := fun i => hx (Sum.inl i) (Finset.mem_univ _)
    exact hx (Sum.inr (setoidOf x hnz)) (Finset.mem_univ _)
      (Submodule.subset_span ⟨hnz, rfl⟩)
  obtain ⟨R, hR_span⟩ := hex_span
  let A : Set S := {x : S | ∃ hx : x ∈ Snz, setoidOf x hx = R}
  -- Pick one element `x₀ ∈ A` (nonempty since `S` has full support, or if `ι` is empty `finrank = 0`).
  by_cases hA_emp : A = ∅
  · have hS_bot : (⊤ : Submodule K S) = ⊥ := by
      have h1 : Submodule.span K A = ⊤ := hR_span
      rw [hA_emp, Submodule.span_empty] at h1
      exact h1.symm
    have hS0 : Module.finrank K S = 0 := by
      have : Subsingleton S := by
        constructor; intro a b
        have ha : a = 0 := by
          have : a ∈ (⊥ : Submodule K S) := by rw [← hS_bot]; trivial
          exact this
        have hb : b = 0 := by
          have : b ∈ (⊥ : Submodule K S) := by rw [← hS_bot]; trivial
          exact this
        rw [ha, hb]
      exact Module.finrank_zero_of_subsingleton
    -- If `S = ⊥` and `S` has full support, then `ι` is empty, so `T = ⊥` too.
    have hι_emp : IsEmpty ι := ⟨fun i => by
      obtain ⟨s, hs, hsi⟩ := hS i
      have : (⟨s, hs⟩ : S) = 0 := by
        have : (⟨s, hs⟩ : S) ∈ (⊥ : Submodule K S) := by rw [← hS_bot]; trivial
        exact this
      have hs0 : s = 0 := congr_arg Subtype.val this
      exact hsi (by simp [hs0])⟩
    have hT0 : Module.finrank K T = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨x₀, hx₀A⟩ := Set.nonempty_iff_ne_empty.mpr hA_emp
  obtain ⟨hx₀_nz, hR₀⟩ := hx₀A
  let H₀ : Subalgebra K (ι → K) := Hx x₀ hx₀_nz
  let V₀ : Submodule K (ι → K) := Vx x₀ hx₀_nz
  have hspec₀ := hspec x₀ hx₀_nz
  -- Show `H₀ ≤ schurStab (hadamardProd S T)` because `H₀` stabilizes `V_x` for every `x ∈ A`,
  -- and `∑_{x ∈ A} V_x = hadamardProd S T`.
  have hH₀_le : H₀ ≤ schurStab (hadamardProd S T) := by
    intro a ha z hz
    -- Induct on `z ∈ hadamardProd S T`.
    refine Submodule.span_induction
      (p := fun w _ => a * w ∈ hadamardProd S T) ?_ ?_ ?_ ?_ hz
    · rintro w ⟨s, hsS, t, htT, rfl⟩
      have hs_mem : (⟨s, hsS⟩ : S) ∈ Submodule.span K A := by rw [hR_span]; trivial
      refine Submodule.span_induction
        (p := fun (x : S) _ => a * (x.1 * t) ∈ hadamardProd S T) ?_ ?_ ?_ ?_ hs_mem
      · rintro x ⟨hx_nz, hRx⟩
        have hspecx := hspec x hx_nz
        have hHeq : Hx x hx_nz = H₀ := subalgebra_eq_of_setoid_eq (hRx.trans hR₀.symm)
        have haHx : a ∈ Hx x hx_nz := hHeq.symm ▸ ha
        have hxt_Vx : x.1 * t ∈ Vx x hx_nz := hspecx.2.1 ⟨t, htT, rfl⟩
        exact hspecx.2.2.1 (hspecx.1 a haHx (x.1 * t) hxt_Vx)
      · simp
      · intro x y _ _ hx hy
        show a * ((x.1 + y.1) * t) ∈ hadamardProd S T
        rw [add_mul, mul_add]
        exact (hadamardProd S T).add_mem hx hy
      · intro c x _ hx
        show a * ((c • x.1) * t) ∈ hadamardProd S T
        rw [smul_mul_assoc, mul_smul_comm]
        exact (hadamardProd S T).smul_mem c hx
    · simp
    · intro u v _ _ hu hv
      rw [mul_add]
      exact (hadamardProd S T).add_mem hu hv
    · intro c u _ hu
      rw [mul_smul_comm]
      exact (hadamardProd S T).smul_mem c hu
  have hV₀_dim : Module.finrank K V₀ ≤ Module.finrank K (hadamardProd S T) :=
    Submodule.finrank_mono hspec₀.2.2.1
  have hH₀_dim : Module.finrank K H₀ ≤ Module.finrank K (schurStab (hadamardProd S T)) :=
    Submodule.finrank_mono (show H₀.toSubmodule ≤ (schurStab (hadamardProd S T)).toSubmodule from hH₀_le)
  have hdim₀ : Module.finrank K S + Module.finrank K T ≤ Module.finrank K V₀ + Module.finrank K H₀ :=
    hspec₀.2.2.2
  omega

end SchurKneser

/-! ## Part 2: Weighted Bilinear Pairing and Sharp Weighted $N/3$ Bound (Theorem 6.6) -/

section WeightedFermat

variable {K : Type*} [Field K] {ι : Type*}

/-- Weighted symmetric bilinear pairing `⟨x, y⟩_w = ∑ a, w a * x a * y a`. -/
def wPair [Fintype ι] (w : ι → K) (x y : ι → K) : K :=
  ∑ a : ι, w a * x a * y a

/-- No nonempty subset of coordinates has zero weight sum. -/
def NoZeroWeightSubset (w : ι → K) : Prop :=
  ∀ B : Finset ι, B.Nonempty → ∑ a ∈ B, w a ≠ 0

lemma weight_ne_zero_of_noZeroWeight {w : ι → K} (hw : NoZeroWeightSubset w) (a : ι) :
    w a ≠ 0 := by
  have := hw {a} (Finset.singleton_nonempty a)
  simpa using this

/-- Weighted orthogonal complement `W^{⊥_w} = {x : ∀ y ∈ W, wPair w x y = 0}`. -/
def wPerp [Fintype ι] (w : ι → K) (W : Submodule K (ι → K)) : Submodule K (ι → K) where
  carrier := {x : ι → K | ∀ y ∈ W, wPair w x y = 0}
  add_mem' := fun {x₁ x₂} hx₁ hx₂ z hzW => by
    simp only [wPair, Pi.add_apply]
    have : ∑ a : ι, w a * (x₁ a + x₂ a) * z a =
        (∑ a : ι, w a * x₁ a * z a) + ∑ a : ι, w a * x₂ a * z a := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    change wPair w x₁ z + wPair w x₂ z = 0
    rw [hx₁ z hzW, hx₂ z hzW, add_zero]
  zero_mem' := fun y _ => by simp [wPair]
  smul_mem' := fun c x hx y hyW => by
    simp only [wPair, Pi.smul_apply, smul_eq_mul]
    have : ∑ a : ι, w a * (c * x a) * y a = c * ∑ a : ι, w a * x a * y a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [this]
    change c * wPair w x y = 0
    rw [hx y hyW, mul_zero]


/-- Dual restriction map `x ↦ (y ↦ wPair w x y)` from `ι → K` to `Module.Dual K W`. -/
def wRestrictDual [Fintype ι] (w : ι → K) (W : Submodule K (ι → K)) :
    (ι → K) →ₗ[K] Module.Dual K W where
  toFun x :=
    { toFun := fun y => wPair w x y.1
      map_add' := fun y₁ y₂ => by
        simp only [wPair, Submodule.coe_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun c y => by
        simp only [wPair, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  map_add' x₁ x₂ := by
    ext ⟨y, hy⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wPair, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' c x := by
    ext ⟨y, hy⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, wPair, Pi.smul_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

lemma ker_wRestrictDual [Fintype ι] (w : ι → K) (W : Submodule K (ι → K)) :
    LinearMap.ker (wRestrictDual w W) = wPerp w W := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    wRestrictDual, LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]
  rfl

lemma wRestrictDual_surjective [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hw : ∀ a : ι, w a ≠ 0) (W : Submodule K (ι → K)) :
    Function.Surjective (wRestrictDual w W) := by
  intro φ
  obtain ⟨p, hp⟩ := W.exists_isCompl
  let proj : (ι → K) →ₗ[K] W := W.projectionOnto p hp
  let ψ : (ι → K) →ₗ[K] K := φ.comp proj
  let x : ι → K := fun a => (w a)⁻¹ * ψ (Pi.single a 1)
  refine ⟨x, ?_⟩
  ext ⟨y, hy⟩
  change wPair w x y = φ ⟨y, hy⟩
  have hy_exp : y = ∑ a : ι, y a • Pi.single a (1 : K) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  have hψy : ψ y = wPair w x y := by
    conv_lhs => rw [hy_exp]
    simp only [map_sum, map_smul, smul_eq_mul, wPair, x]
    refine Finset.sum_congr rfl fun a _ => ?_
    field_simp [hw a]
  rw [← hψy]
  change φ (W.projectionOnto p hp (⟨y, hy⟩ : W)) = φ ⟨y, hy⟩
  rw [Submodule.projectionOnto_apply_left hp ⟨y, hy⟩]

lemma finrank_add_finrank_wPerp [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hw : ∀ a : ι, w a ≠ 0) (W : Submodule K (ι → K)) :
    Module.finrank K W + Module.finrank K (wPerp w W) = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (wRestrictDual w W)
  rw [LinearMap.range_eq_top.mpr (wRestrictDual_surjective hw W), finrank_top,
    Subspace.dual_finrank_eq, ker_wRestrictDual, Module.finrank_pi] at h
  exact h

lemma finrank_add_le_of_wPair_eq_zero [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hw : ∀ a : ι, w a ≠ 0) {W₁ W₂ : Submodule K (ι → K)}
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, wPair w x y = 0) :
    Module.finrank K W₁ + Module.finrank K W₂ ≤ Fintype.card ι := by
  have hle : W₁ ≤ wPerp w W₂ := horth
  have h1 : Module.finrank K W₁ ≤ Module.finrank K (wPerp w W₂) := Submodule.finrank_mono hle
  have h2 := finrank_add_finrank_wPerp hw W₂
  omega

lemma finrank_isotropic_le_half [Fintype ι] [DecidableEq ι] {w : ι → K}
    (hw : ∀ a : ι, w a ≠ 0) {W : Submodule K (ι → K)}
    (hiso : ∀ x ∈ W, ∀ y ∈ W, wPair w x y = 0) :
    2 * Module.finrank K W ≤ Fintype.card ι := by
  have := finrank_add_le_of_wPair_eq_zero hw hiso
  omega

/-- Coordinate restriction linear map `(ι → K) →ₗ[K] (α → K)` along `f : α → ι`. -/
def restrictLM {α : Type*} (f : α → ι) : (ι → K) →ₗ[K] (α → K) where
  toFun v a := v (f a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finrank_le_sum_block_projections [Fintype ι] {Q : Type*} [Fintype Q]
    (proj : ι → Q) (V : Submodule K (ι → K)) :
    Module.finrank K V ≤
      ∑ c : Q, Module.finrank K (V.map (restrictLM (Subtype.val : {a : ι // proj a = c} → ι))) := by
  classical
  let T := ∀ c : Q, V.map (restrictLM (Subtype.val : {a : ι // proj a = c} → ι))
  let Φ : V →ₗ[K] T :=
    { toFun := fun v c => ⟨restrictLM Subtype.val v.1, ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    intro v₁ v₂ h
    apply Subtype.ext
    ext a
    have hc := congr_fun h (proj a)
    have ha := congr_fun (congr_arg Subtype.val hc) ⟨a, rfl⟩
    exact ha
  have hle : Module.finrank K V ≤ Module.finrank K T := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hle
  exact hle


private lemma wPair_symm [Fintype ι] (w x y : ι → K) : wPair w x y = wPair w y x :=
  Finset.sum_congr rfl fun _ _ => by ring

private lemma wPair_add_left [Fintype ι] (w a b y : ι → K) :
    wPair w (a + b) y = wPair w a y + wPair w b y := by
  simp only [wPair, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma wPair_add_right [Fintype ι] (w x a b : ι → K) :
    wPair w x (a + b) = wPair w x a + wPair w x b := by
  rw [wPair_symm, wPair_add_left, wPair_symm w a, wPair_symm w b]

private lemma wPair_smul_left [Fintype ι] (w : ι → K) (c : K) (a y : ι → K) :
    wPair w (c • a) y = c * wPair w a y := by
  simp only [wPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma wPair_smul_right [Fintype ι] (w : ι → K) (c : K) (x a : ι → K) :
    wPair w x (c • a) = c * wPair w x a := by
  rw [wPair_symm, wPair_smul_left, wPair_symm]

private lemma finrank_sup_span_one_of_notMem [Fintype ι] [Nonempty ι]
    (V : Submodule K (ι → K)) (h1 : (1 : ι → K) ∉ V) :
    Module.finrank K ↥(V ⊔ Submodule.span K {(1 : ι → K)}) = Module.finrank K V + 1 := by
  let K1 : Submodule K (ι → K) := Submodule.span K {(1 : ι → K)}
  have h1_ne : (1 : ι → K) ≠ 0 := by
    obtain ⟨a₀⟩ := ‹Nonempty ι›; intro h; have := congr_fun h a₀; simp at this
  have hinf : V ⊓ K1 = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvV, hvK⟩
    rcases Submodule.mem_span_singleton.mp hvK with ⟨α, rfl⟩
    by_cases hα : α = 0
    · simp [hα]
    · exfalso; apply h1
      have := V.smul_mem α⁻¹ hvV
      rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
  have h := Submodule.finrank_sup_add_finrank_inf_eq V K1
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1_ne] at h
  exact h

/-! ## Part 3: Sharp Weighted $N/(2m)$ Bound for Arbitrary Even Degree $2m$ (Theorem 6.8) -/

/-- Recursive Hadamard powers: `U^0 = K·1`, `U^{r+1} = U^r ⊙ U`. -/
def hadamardPow (U : Submodule K (ι → K)) : ℕ → Submodule K (ι → K)
  | 0 => Submodule.span K {(1 : ι → K)}
  | r + 1 => hadamardProd (hadamardPow U r) U

lemma hadamardPow_one (U : Submodule K (ι → K)) : hadamardPow U 1 = U := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨x, hx, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
    have : (α • (1 : ι → K)) * u = α • u := by ext i; simp
    rw [this]
    exact U.smul_mem α hu
  · intro u hu
    have : (1 : ι → K) * u = u := one_mul u
    rw [← this]
    exact mul_mem_hadamardProd (Submodule.subset_span (Set.mem_singleton _)) hu

lemma one_mem_hadamardPow {U : Submodule K (ι → K)} (h1 : (1 : ι → K) ∈ U) :
    ∀ r : ℕ, (1 : ι → K) ∈ hadamardPow U r
  | 0 => Submodule.subset_span (Set.mem_singleton _)
  | r + 1 => by
    have : (1 : ι → K) * (1 : ι → K) = 1 := one_mul 1
    rw [← this]
    exact mul_mem_hadamardProd (one_mem_hadamardPow h1 r) h1

lemma schurStab_hadamardProd_right (V W : Submodule K (ι → K)) :
    schurStab V ≤ schurStab (hadamardProd V W) := by
  intro a ha z hz
  refine Submodule.span_induction (p := fun u _ => a * u ∈ hadamardProd V W) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_hadamardProd (ha v hv) hw
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact (hadamardProd V W).add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact (hadamardProd V W).smul_mem c hx

lemma schurStab_hadamardPow_mono (U : Submodule K (ι → K)) {r s : ℕ} (hrs : r ≤ s) :
    schurStab (hadamardPow U r) ≤ schurStab (hadamardPow U s) := by
  induction hrs with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (schurStab_hadamardProd_right _ U)

/-- Iterative Schur-Product Kneser bound for Hadamard powers of a subspace containing `1`. -/
lemma schur_kneser_iterated [Fintype ι] [Infinite K] {U : Submodule K (ι → K)}
    (h1 : (1 : ι → K) ∈ U) :
    ∀ m : ℕ, 1 ≤ m →
      m * Module.finrank K U ≤
        Module.finrank K (hadamardPow U m) +
        (m - 1) * Module.finrank K (schurStab (hadamardPow U m)) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, hadamardPow_one]
      simp
    | succ r =>
      have hr : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have ih' := ih hr
      have hfull_r : HasFullSupport (hadamardPow U (r + 1)) :=
        fun i => ⟨1, one_mem_hadamardPow h1 (r + 1), one_ne_zero⟩
      have hfull_U : HasFullSupport U := fun i => ⟨1, h1, one_ne_zero⟩
      have hk := schur_kneser_full_support hfull_r hfull_U
      have hstab_mono : Module.finrank K (schurStab (hadamardPow U (r + 1))) ≤
          Module.finrank K (schurStab (hadamardPow U (r + 2))) :=
        Submodule.finrank_mono (show (schurStab (hadamardPow U (r + 1))).toSubmodule ≤
          (schurStab (hadamardPow U (r + 2))).toSubmodule from
          schurStab_hadamardPow_mono U (Nat.le_succ _))
      change Module.finrank K (hadamardPow U (r + 1)) + Module.finrank K U ≤
        Module.finrank K (hadamardPow U (r + 2)) +
        Module.finrank K (schurStab (hadamardPow U (r + 2))) at hk
      have hmul : r * Module.finrank K (schurStab (hadamardPow U (r + 1))) ≤
          r * Module.finrank K (schurStab (hadamardPow U (r + 2))) :=
        Nat.mul_le_mul_left r hstab_mono
      change (r + 2) * Module.finrank K U ≤
        Module.finrank K (hadamardPow U (r + 2)) +
        (r + 1) * Module.finrank K (schurStab (hadamardPow U (r + 2)))
      have hih : (r + 1) * Module.finrank K U ≤
          Module.finrank K (hadamardPow U (r + 1)) +
          r * Module.finrank K (schurStab (hadamardPow U (r + 1))) := by
        simpa using ih'
      have hstep : (r + 2) * Module.finrank K U = (r + 1) * Module.finrank K U + Module.finrank K U := by
        ring
      have hstep2 : (r + 1) * Module.finrank K (schurStab (hadamardPow U (r + 2))) =
          r * Module.finrank K (schurStab (hadamardPow U (r + 2))) +
          Module.finrank K (schurStab (hadamardPow U (r + 2))) := by ring
      omega

/-- `(U ⊔ K·1)^r = K·1 ⊔ (⨆_{1 ≤ k ≤ r} U^k)` for all `r ≥ 1`. -/
lemma hadamardPow_sup_one (U : Submodule K (ι → K)) :
    ∀ m : ℕ, 1 ≤ m →
      hadamardPow (U ⊔ Submodule.span K {(1 : ι → K)}) m =
        Submodule.span K {(1 : ι → K)} ⊔ ⨆ j ∈ Finset.Icc 1 m, hadamardPow U j := by
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [hadamardPow_one, Finset.Icc_self, Finset.iSup_singleton, hadamardPow_one]; exact sup_comm (a := U) (b := Submodule.span K {(1 : ι → K)})
    | succ r =>
      have ih' := ih (by omega)
      let K1 := Submodule.span K {(1 : ι → K)}
      let Wr := ⨆ j ∈ Finset.Icc 1 (r + 1), hadamardPow U j
      let Wr1 := ⨆ j ∈ Finset.Icc 1 (r + 2), hadamardPow U j
      have hWr_le : Wr ≤ Wr1 := iSup₂_le fun j hj => by
        simp only [Finset.mem_Icc] at hj; exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩) le_rfl
      refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (one_mem_hadamardPow (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) (r + 2))))
        (iSup₂_le fun j hj => ?_))
      · change hadamardProd (hadamardPow (U ⊔ K1) (r + 1)) (U ⊔ K1) ≤ K1 ⊔ Wr1
        rw [ih']
        refine Submodule.span_le.mpr fun _ ⟨a, ha, b, hb, h⟩ => h ▸ ?_
        rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        rcases Submodule.mem_sup.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        rw [show (a₁ + a₂) * (b₁ + b₂) = a₁ * b₂ + (a₁ * b₁ + a₂ * b₂ + a₂ * b₁) by ring]
        refine Submodule.add_mem _ ?_ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
        · rcases Submodule.mem_span_singleton.mp ha₁ with ⟨α, rfl⟩
          rcases Submodule.mem_span_singleton.mp hb₂ with ⟨β, rfl⟩
          rw [show (α • (1 : ι → K)) * (β • (1 : ι → K)) = (α * β) • 1 by ext i; simp]
          exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
        · rcases Submodule.mem_span_singleton.mp ha₁ with ⟨α, rfl⟩
          rw [show (α • (1 : ι → K)) * b₁ = α • b₁ by ext i; simp]
          exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by simp) (by rw [hadamardPow_one]; exact U.smul_mem α hb₁)))
        · rcases Submodule.mem_span_singleton.mp hb₂ with ⟨β, rfl⟩
          rw [show a₂ * (β • (1 : ι → K)) = β • a₂ by ext i; simp [mul_comm]]
          exact Submodule.mem_sup_right (hWr_le (Wr.smul_mem β ha₂))
        · have hle : Wr ≤ Wr1.comap (mulVecLM b₁) := iSup₂_le fun j hj x hx => by
            simp only [Submodule.mem_comap, mulVecLM_apply, Finset.mem_Icc] at hj ⊢
            rw [mul_comm]
            exact Submodule.mem_iSup_of_mem (j + 1) (Submodule.mem_iSup_of_mem
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (mul_mem_hadamardProd hx hb₁))
          have hmem := hle ha₂; simp only [Submodule.mem_comap, mulVecLM_apply] at hmem
          exact Submodule.mem_sup_right (by rwa [mul_comm] at hmem)
      · simp only [Finset.mem_Icc] at hj
        by_cases hle : j ≤ r + 1
        · intro x hx; rw [← mul_one x]
          exact mul_mem_hadamardProd (ih'.symm ▸ Submodule.mem_sup_right
            (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨hj.1, hle⟩) hx)))
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        · have hj_eq : j = r + 2 := by omega
          subst hj_eq
          have hmono : ∀ t, hadamardPow U t ≤ hadamardPow (U ⊔ K1) t := fun t => by
            induction t with | zero => exact le_rfl | succ _ iht => exact hadamardProd_mono iht le_sup_left
          exact hmono (r + 2)

/-- Non-degeneracy of `wPair w` on any unital subalgebra `H ≤ (ι → K)` under `NoZeroWeightSubset w`:
    any `wPair`-isotropic subspace `T ≤ H` satisfies `2 * finrank K T ≤ finrank K H`. -/
lemma finrank_isotropic_in_subalgebra_le_half [Fintype ι] [DecidableEq ι]
    {w : ι → K} (hw : NoZeroWeightSubset w) (H : Subalgebra K (ι → K))
    {T : Submodule K (ι → K)} (hTH : T ≤ H.toSubmodule)
    (hiso : ∀ x ∈ T, ∀ y ∈ T, wPair w x y = 0) :
    2 * Module.finrank K T ≤ Module.finrank K H := by
  classical
  let Q := Quotient (subalgSetoid H)
  let proj : ι → Q := Quotient.mk (subalgSetoid H)
  let wQ : Q → K := fun c => ∑ a ∈ Finset.univ.filter (fun i : ι => proj i = c), w a
  have hwQ_nz : ∀ c : Q, wQ c ≠ 0 := fun c =>
    let ⟨i₀, hi₀⟩ := Quotient.exists_rep c
    hw _ ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let toQ : H.toSubmodule →ₗ[K] (Q → K) :=
    { toFun := fun a c => Quotient.lift (fun i => a.1 i) (fun _ _ (hij : (subalgSetoid H).r _ _) => hij a.1 a.2) c
      map_add' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl
      map_smul' := fun _ _ => funext fun c => by obtain ⟨i, rfl⟩ := Quotient.exists_rep c; rfl }
  have htoQ_inj : Function.Injective toQ := fun _ _ h => Subtype.ext (funext fun i => congr_fun h (proj i))
  have hpair_eq : ∀ a b : H.toSubmodule, wPair wQ (toQ a) (toQ b) = wPair w a.1 b.1 := fun a b => by
    unfold wPair
    rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [wQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hic : proj i = c := (Finset.mem_filter.mp hi).2
    rw [show toQ a c = a.1 i by rw [← hic]; rfl, show toQ b c = b.1 i by rw [← hic]; rfl]
  let T_in_H : Submodule K H.toSubmodule := T.comap H.toSubmodule.subtype
  have hTQ_dim : Module.finrank K (T_in_H.map toQ) = Module.finrank K T := by
    have hmap : T_in_H.map H.toSubmodule.subtype = T := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, T_in_H]
      exact ⟨fun ⟨_, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hTH hx⟩, hx, rfl⟩⟩
    exact (Submodule.equivMapOfInjective toQ htoQ_inj T_in_H).finrank_eq.symm.trans
      (hmap ▸ (Submodule.equivMapOfInjective H.toSubmodule.subtype Subtype.val_injective T_in_H).finrank_eq)
  have hhalf := finrank_isotropic_le_half hwQ_nz (W := T_in_H.map toQ) fun _ ⟨a, ha, hae⟩ _ ⟨b, hb, hbe⟩ => by
    rw [← hae, ← hbe, hpair_eq]; exact hiso a.1 ha b.1 hb
  rwa [hTQ_dim, ← subalgebra_finrank_eq_card_quotient H] at hhalf

private lemma wPair_iSup_Icc_eq_zero [Fintype ι] (w : ι → K) (U : Submodule K (ι → K))
    {a₁ b₁ a₂ b₂ : ℕ}
    (h : ∀ i j, a₁ ≤ i → i ≤ b₁ → a₂ ≤ j → j ≤ b₂ →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    ∀ x ∈ (⨆ i ∈ Finset.Icc a₁ b₁, hadamardPow U i),
    ∀ y ∈ (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j), wPair w x y = 0 := by
  have hL : (⨆ i ∈ Finset.Icc a₁ b₁, hadamardPow U i) ≤
      wPerp w (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j) :=
    iSup₂_le fun i hi x hx => by
      simp only [Finset.mem_Icc] at hi
      have hR : (⨆ j ∈ Finset.Icc a₂ b₂, hadamardPow U j) ≤ wPerp w (Submodule.span K {x}) :=
        iSup₂_le fun j hj y hy z hz => by
          simp only [Finset.mem_Icc] at hj
          rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
          rw [wPair_smul_right, wPair_symm, h i j hi.1 hi.2 hj.1 hj.2 x hx y hy, mul_zero]
      intro y hy; rw [wPair_symm]; exact hR hy x (Submodule.subset_span (Set.mem_singleton x))
  exact fun x hx y hy => hL hx y hy

/-- Shared lower bound on `Wm := ⨆ j ∈ Icc 1 m, U^j` when `Wm` is `wPair`-isotropic:
    `m * finrank K U ≤ finrank K Wm + (m - 1)`. -/
private lemma finrank_Wm_lower_of_isotropic [Fintype ι] [DecidableEq ι] [Infinite K] [Nonempty ι]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K)) {m : ℕ} (hm : 1 ≤ m)
    (hWm_iso : ∀ x ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j),
      ∀ y ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j), wPair w x y = 0) :
    m * Module.finrank K U ≤ Module.finrank K ↥(⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) + (m - 1) := by
  let Wm : Submodule K (ι → K) := ⨆ j ∈ Finset.Icc 1 m, hadamardPow U j
  let K1 : Submodule K (ι → K) := Submodule.span K {(1 : ι → K)}
  have h1_not_Wm : (1 : ι → K) ∉ Wm := fun h1 => by
    have h0 := hWm_iso 1 h1 1 h1
    rw [show wPair w 1 1 = ∑ a : ι, w a by simp [wPair]] at h0
    exact hw Finset.univ Finset.univ_nonempty h0
  have hU_le_Wm : U ≤ Wm := by
    rw [← hadamardPow_one U]
    exact le_iSup₂_of_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) le_rfl
  let Utilde : Submodule K (ι → K) := U ⊔ K1
  have hUtilde_dim : Module.finrank K Utilde = Module.finrank K U + 1 :=
    finrank_sup_span_one_of_notMem U (fun h => h1_not_Wm (hU_le_Wm h))
  have hUm_eq : hadamardPow Utilde m = K1 ⊔ Wm := hadamardPow_sup_one U m hm
  have hUm_dim : Module.finrank K (hadamardPow Utilde m) = 1 + Module.finrank K Wm := by
    rw [hUm_eq, sup_comm, finrank_sup_span_one_of_notMem Wm h1_not_Wm]; omega
  let Sm := schurStab (hadamardPow Utilde m)
  have hkneser : m * (Module.finrank K U + 1) ≤ (1 + Module.finrank K Wm) + (m - 1) * Module.finrank K Sm := by
    have h := schur_kneser_iterated
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)) : (1 : ι → K) ∈ Utilde) m hm
    rwa [hUtilde_dim, hUm_dim] at h
  have hSm_le : Sm.toSubmodule ≤ K1 ⊔ Wm := fun a ha => by
    have h := ha 1 (one_mem_hadamardPow
      (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) m)
    rwa [mul_one, hUm_eq] at h
  let T : Submodule K (ι → K) := Sm.toSubmodule ⊓ Wm
  have hT_codim : Module.finrank K Sm ≤ Module.finrank K T + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Sm.toSubmodule Wm
    have hsup_dim : Module.finrank K ↥(Sm.toSubmodule ⊔ Wm) ≤ 1 + Module.finrank K Wm := by
      have := Submodule.finrank_mono (sup_le hSm_le le_sup_right)
      rw [← hUm_eq, hUm_dim] at this; exact this
    change Module.finrank K ↥(Sm.toSubmodule ⊔ Wm) + Module.finrank K T =
      Module.finrank K Sm + Module.finrank K Wm at h
    omega
  have hT_half : 2 * Module.finrank K T ≤ Module.finrank K Sm :=
    finrank_isotropic_in_subalgebra_le_half hw Sm inf_le_left (fun x hx y hy => hWm_iso x hx.2 y hy.2)
  have hmul_le : (m - 1) * Module.finrank K Sm ≤ (m - 1) * 2 := Nat.mul_le_mul_left (m - 1) (by omega)
  have hdist : m * (Module.finrank K U + 1) = m * Module.finrank K U + m := by ring
  change m * Module.finrank K U ≤ Module.finrank K Wm + (m - 1); omega

/-- **Theorem 6.8 (Sharp Weighted $N/(2m)$ Bound for Arbitrary Even Degree $2m$)**:
    Over an infinite field `K` (in particular any `CharZero` field), if `w : ι → K` has no
    nonempty zero-weight subset, `m ≥ 2`, and `U ≤ (ι → K)` satisfies `⟨U^i, U^j⟩_w = 0` for all
    `1 ≤ i, j ≤ m`, then `m * finrank K U ≤ Fintype.card ι / 2 + m - 1`. -/
theorem weighted_fermat_N_div_2m [Fintype ι] [DecidableEq ι] [Infinite K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {m : ℕ} (hm : 2 ≤ m)
    (horth : ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    m * Module.finrank K U ≤ Fintype.card ι / 2 + m - 1 := by
  classical
  by_cases hι : IsEmpty ι
  · rw [Module.finrank_zero_of_subsingleton (M := U), mul_zero]; omega
  have : Nonempty ι := not_isEmpty_iff.mp hι
  have hWm_iso := wPair_iSup_Icc_eq_zero w U horth
  have hWm_dim := finrank_isotropic_le_half (weight_ne_zero_of_noZeroWeight hw) hWm_iso
  have hlow := finrank_Wm_lower_of_isotropic hw U (by omega) hWm_iso
  omega

/-! ## Part 3b: Sharp Weighted $N/(2m+1)$ Bound, $N/3$ Corollary, Unified $N/k$ Bound, and Polarization -/

/-- Helper: Hadamard power commutes with coordinate restriction. -/
lemma hadamardPow_map_restrict [Fintype ι] {ι' : Type*} [Fintype ι']
    (f : ι' → ι) (U : Submodule K (ι → K)) :
    ∀ r : ℕ, 1 ≤ r → hadamardPow (U.map (restrictLM f)) r = (hadamardPow U r).map (restrictLM f)
  | 0, h => by omega
  | 1, _ => by rw [hadamardPow_one, hadamardPow_one]
  | r + 2, _ => by
    have ih := hadamardPow_map_restrict f U (r + 1) (by omega)
    change hadamardProd (hadamardPow (U.map (restrictLM f)) (r + 1)) (U.map (restrictLM f)) =
      (hadamardProd (hadamardPow U (r + 1)) U).map (restrictLM f)
    rw [ih]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x * y, mul_mem_hadamardProd hx hy, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine Submodule.span_induction (p := fun w _ => restrictLM f w ∈ _)
        (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact mul_mem_hadamardProd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
        (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun _ _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hz

private lemma mul_mem_iSup_hadamardPow [Fintype ι] (U : Submodule K (ι → K))
    {a b : ℕ} {v u : ι → K} (hv : v ∈ ⨆ j ∈ Finset.Icc a b, hadamardPow U j) (hu : u ∈ U) :
    v * u ∈ ⨆ j ∈ Finset.Icc (a + 1) (b + 1), hadamardPow U j := by
  have hle : (⨆ j ∈ Finset.Icc a b, hadamardPow U j) ≤
      Submodule.comap (LinearMap.mulRight K u) (⨆ j ∈ Finset.Icc (a + 1) (b + 1), hadamardPow U j) :=
    iSup₂_le fun j hj t ht => by
      simp only [Finset.mem_Icc] at hj
      exact Submodule.mem_iSup_of_mem (j + 1)
        (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (mul_mem_hadamardProd ht hu))
  exact hle hv

private lemma schurStab_WmU_mul_mem [Fintype ι] (U : Submodule K (ι → K)) (m : ℕ) (hm : 1 ≤ m)
    {a : ι → K} (ha : a ∈ schurStab (hadamardProd (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) U)) :
    ∀ r : ℕ, 1 ≤ r →
      ∀ x ∈ (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j), ∀ y ∈ hadamardPow U r,
      a * (x * y) ∈ (⨆ j ∈ Finset.Icc 2 (m + r), hadamardPow U j)
  | 0, hr, _, _, _, _ => by omega
  | 1, _, x, hx, y, hy => by
    rw [hadamardPow_one] at hy
    have hle : hadamardProd (⨆ j ∈ Finset.Icc 1 m, hadamardPow U j) U ≤
        ⨆ j ∈ Finset.Icc 2 (m + 1), hadamardPow U j :=
      Submodule.span_le.mpr fun _ ⟨_, hv, _, hu, h⟩ => h ▸ mul_mem_iSup_hadamardPow U hv hu
    exact hle (ha (x * y) (mul_mem_hadamardProd hx hy))
  | r + 2, _, x, hx, y, hy => by
    have ih := schurStab_WmU_mul_mem U m hm ha (r + 1) (by omega) x hx
    refine Submodule.span_induction
      (p := fun v _ => a * (x * v) ∈ ⨆ j ∈ Finset.Icc 2 (m + (r + 2)), hadamardPow U j)
      (by rintro _ ⟨y₁, hy₁, u, hu, rfl⟩
          rw [show a * (x * (y₁ * u)) = (a * (x * y₁)) * u by ring]
          have hsub : (⨆ j ∈ Finset.Icc 3 (m + (r + 1) + 1), hadamardPow U j) ≤
              ⨆ j ∈ Finset.Icc 2 (m + (r + 2)), hadamardPow U j :=
            iSup₂_le fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) le_rfl
          exact hsub (mul_mem_iSup_hadamardPow U (ih y₁ hy₁) hu))
      (by simp)
      (fun v₁ v₂ _ _ h₁ h₂ => by rw [show a * (x * (v₁ + v₂)) = a * (x * v₁) + a * (x * v₂) by ring]; exact Submodule.add_mem _ h₁ h₂)
      (fun c v _ hv => by rw [show a * (x * (c • v)) = c • (a * (x * v)) by ext i; simp; ring]; exact Submodule.smul_mem _ c hv)
      hy

/-- **Sharp Weighted $N/(2m+1)$ Bound for Arbitrary Odd Degree $2m+1$**:
    Over an infinite field `K`, if `w : ι → K` has no nonempty zero-weight subset, `m ≥ 1`,
    and `U ≤ (ι → K)` satisfies `⟨U^i, U^j⟩_w = 0` for all `i, j ≥ 1` with `i + j ≤ 2*m + 1`,
    then `(2 * m + 1) * finrank K U ≤ Fintype.card ι + 2 * (m - 1)`. -/
theorem weighted_fermat_N_div_odd [Fintype ι] [DecidableEq ι] [Infinite K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {m : ℕ} (hm : 1 ≤ m)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ 2 * m + 1 →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    (2 * m + 1) * Module.finrank K U ≤ Fintype.card ι + 2 * (m - 1) := by
  classical
  -- Step 1: Shrink `ι` to the support `ι' = {a : ι // ∃ u ∈ U, u a ≠ 0}`.
  let ι' := {a : ι // ∃ u ∈ U, u a ≠ 0}
  let res : (ι → K) →ₗ[K] (ι' → K) := restrictLM Subtype.val
  let U' : Submodule K (ι' → K) := U.map res
  let w' : ι' → K := fun a => w a.1
  have hdimU' : Module.finrank K U' = Module.finrank K U := by
    have hinj : Function.Injective (res.domRestrict U) := fun u₁ u₂ h => Subtype.ext <| funext fun a => by
      by_cases ha : ∃ u ∈ U, u a ≠ 0
      · exact congr_fun h ⟨a, ha⟩
      · push Not at ha; rw [ha u₁.1 u₁.2, ha u₂.1 u₂.2]
    have h1 := LinearMap.finrank_range_of_inj hinj
    rwa [show LinearMap.range (res.domRestrict U) = U' by ext v; simp [U', Submodule.mem_map]] at h1
  by_cases hι' : IsEmpty ι'
  · rw [← hdimU', Module.finrank_zero_of_subsingleton (M := U'), mul_zero]; omega
  have : Nonempty ι' := not_isEmpty_iff.mp hι'
  have hU'_full : HasFullSupport U' := fun a => let ⟨u, hu, hua⟩ := a.2; ⟨res u, ⟨u, hu, rfl⟩, hua⟩
  have hw' : NoZeroWeightSubset w' := fun B hB => by
    rw [show ∑ a ∈ B, w' a = ∑ a ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩, w a from
      (Finset.sum_map B ⟨Subtype.val, Subtype.val_injective⟩ w).symm]
    exact hw _ hB.map
  have hU_vanish : ∀ r : ℕ, 1 ≤ r → ∀ x ∈ hadamardPow U r, ∀ a : ι, (¬ ∃ u ∈ U, u a ≠ 0) → x a = 0 := by
    intro r hr; induction r with
    | zero => omega
    | succ r _ =>
      intro x hx a hna
      cases r with
      | zero => rw [hadamardPow_one] at hx; push Not at hna; exact hna x hx
      | succ r' =>
        refine Submodule.span_induction (p := fun v _ => v a = 0)
          (by rintro _ ⟨_, _, u, hu, rfl⟩; push Not at hna; simp [hna u hu])
          rfl (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ hv => by simp [hv]) hx
  have horth' : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ 2 * m + 1 →
      ∀ x ∈ hadamardPow U' i, ∀ y ∈ hadamardPow U' j, wPair w' x y = 0 := by
    intro i j hi hj hij x hx y hy
    rw [hadamardPow_map_restrict Subtype.val U i hi] at hx
    rw [hadamardPow_map_restrict Subtype.val U j hj] at hy
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    have hres : wPair w' (res x₀) (res y₀) = wPair w x₀ y₀ := by
      unfold wPair
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ι => ∃ u ∈ U, u a ≠ 0)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a : ι => ¬ ∃ u ∈ U, u a ≠ 0), w a * x₀ a * y₀ a = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [hU_vanish i hi x₀ hx₀ a (Finset.mem_filter.mp ha).2]
      rw [hz, add_zero]
      exact Finset.sum_bij (fun (a : ι') _ => a.1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hres]; exact horth i j hi hj hij x₀ hx₀ y₀ hy₀
  have h_one_perp : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * m + 1 → ∀ z ∈ hadamardPow U' r, wPair w' z 1 = 0 := by
    intro r hr hrm z hz
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    refine Submodule.span_induction (p := fun v _ => wPair w' v 1 = 0)
      (by rintro _ ⟨x, hx, y, hy, rfl⟩
          rw [show wPair w' (x * y) 1 = wPair w' x y from Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]]
          rw [← hadamardPow_one U'] at hy
          exact horth' r' 1 (by omega) le_rfl (by omega) x hx y hy)
      (by simp [wPair])
      (fun a b _ _ ha hb => by rw [wPair_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [wPair_smul_left, ha, mul_zero]) hz
  -- Step 2: Set `Wm = ⨆ j ∈ Icc 1 m, U'^j` and `Y = Wm ⊙ U'`.
  let Wm : Submodule K (ι' → K) := ⨆ j ∈ Finset.Icc 1 m, hadamardPow U' j
  let Y : Submodule K (ι' → K) := hadamardProd Wm U'
  have hU'_le_Wm : U' ≤ Wm := by
    rw [← hadamardPow_one U']; exact le_iSup₂_of_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) le_rfl
  have hWm_full : HasFullSupport Wm := fun a => let ⟨u, hu, hua⟩ := hU'_full a; ⟨u, hU'_le_Wm hu, hua⟩
  have hY_le : Y ≤ ⨆ j ∈ Finset.Icc 2 (m + 1), hadamardPow U' j :=
    Submodule.span_le.mpr fun _ ⟨_, hv, _, hu, h⟩ => h ▸ mul_mem_iSup_hadamardPow U' hv hu
  have hY_perp_Wm : ∀ z ∈ Y, ∀ y ∈ Wm, wPair w' z y = 0 := fun z hz y hy =>
    wPair_iSup_Icc_eq_zero w' U' (fun i j hi₁ hi₂ hj₁ hj₂ => horth' i j (by omega) hj₁ (by omega))
      z (hY_le hz) y hy
  have h2m_perp_one : ∀ r_max ≤ 2 * m + 1,
      ∀ z ∈ (⨆ j ∈ Finset.Icc 2 r_max, hadamardPow U' j), wPair w' z 1 = 0 := fun r_max hr z hz => by
    have hle : (⨆ j ∈ Finset.Icc 2 r_max, hadamardPow U' j) ≤
        wPerp w' (Submodule.span K {(1 : ι' → K)}) :=
      iSup₂_le fun j hj v hv t ht => by
        rcases Submodule.mem_span_singleton.mp ht with ⟨c, rfl⟩
        simp only [Finset.mem_Icc] at hj
        rw [wPair_smul_right, h_one_perp j hj.1 (by omega) v hv, mul_zero]
    exact hle hz 1 (Submodule.subset_span (Set.mem_singleton _))
  -- Step 3: Kneser on `Wm ⊙ U' = Y` + per-block orthogonality on `S = schurStab Y`.
  let S := schurStab Y
  let Q := Quotient (subalgSetoid S)
  let proj : ι' → Q := Quotient.mk (subalgSetoid S)
  have hkneser_Y : Module.finrank K Wm + Module.finrank K U' ≤ Module.finrank K Y + Fintype.card Q := by
    have hk := schur_kneser_full_support hWm_full hU'_full
    rw [subalgebra_finrank_eq_card_quotient S] at hk; omega
  have hblock : ∀ c : Q,
      Module.finrank K (Y.map (restrictLM (Subtype.val : {a : ι' // proj a = c} → ι'))) +
      Module.finrank K (Wm.map (restrictLM (Subtype.val : {a : ι' // proj a = c} → ι'))) + 1 ≤
      Fintype.card {a : ι' // proj a = c} := by
    intro c
    let Bc := {a : ι' // proj a = c}
    let res_c : (ι' → K) →ₗ[K] (Bc → K) := restrictLM Subtype.val
    let wc : Bc → K := fun a => w' a.1
    let ec : ι' → K := blockIndicator S c
    have hecS : ec ∈ S := blockIndicator_mem S c
    obtain ⟨a₀, ha₀⟩ := Quotient.exists_rep c
    have : Nonempty Bc := ⟨⟨a₀, ha₀⟩⟩
    have hpair_ec : ∀ z y : ι' → K, wPair wc (res_c z) (res_c y) = wPair w' (ec * z) y := fun z y => by
      unfold wPair
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ι' => proj a = c)]
      have hz : ∑ a ∈ Finset.univ.filter (fun a : ι' => ¬ proj a = c), w' a * (ec * z) a * y a = 0 :=
        Finset.sum_eq_zero fun a ha => by simp [ec, blockIndicator, proj, (Finset.mem_filter.mp ha).2]
      rw [hz, add_zero]
      exact Finset.sum_bij (fun (a : Bc) _ => a.1)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ => by have ha2 : Quotient.mk (subalgSetoid S) a.1 = c := a.2
                       simp [wc, res_c, restrictLM, ec, blockIndicator, ha2])
    have h1_not_Wc : (1 : Bc → K) ∉ Wm.map res_c := by
      rintro ⟨u, huWm, hu1⟩
      have hec_eq : ec = ec * (u * u) := funext fun a => by
        by_cases ha : proj a = c
        · have hua : u a = 1 := congr_fun hu1 ⟨a, ha⟩
          simp [ec, blockIndicator, proj, ha, hua]
        · simp [ec, blockIndicator, proj, ha]
      have hec_mem : ec * (u * u) ∈ ⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j := by
        have hle_u : Wm ≤ Submodule.comap ((LinearMap.mulLeft K ec).comp (LinearMap.mulLeft K u))
            (⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j) :=
          iSup₂_le fun r hr y hy => by
            simp only [Finset.mem_Icc] at hr
            have hmono : (⨆ j ∈ Finset.Icc 2 (m + r), hadamardPow U' j) ≤
                ⨆ j ∈ Finset.Icc 2 (2 * m), hadamardPow U' j :=
              iSup₂_le fun j hj => by
                simp only [Finset.mem_Icc] at hj
                exact le_iSup₂_of_le j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩) le_rfl
            exact hmono (schurStab_WmU_mul_mem U' m hm hecS r hr.1 u huWm y hy)
        exact hle_u huWm
      have hsum0 : wPair w' ec 1 = 0 := h2m_perp_one (2 * m) (by omega) ec (hec_eq ▸ hec_mem)
      have hsum_eq : wPair w' ec 1 = ∑ a ∈ Finset.univ.filter (fun a : ι' => proj a = c), w' a := by
        rw [show wPair w' ec 1 = wPair wc (res_c 1) (res_c 1) by rw [hpair_ec, mul_one]]
        exact Finset.sum_bij (fun (a : Bc) _ => a.1) (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => by simp [wc, res_c, restrictLM])
      exact hw' _ ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩ (hsum_eq ▸ hsum0)
    have horth_c : ∀ x ∈ Y.map res_c, ∀ y ∈ Wm.map res_c ⊔ Submodule.span K {(1 : Bc → K)},
        wPair wc x y = 0 := by
      rintro _ ⟨z, hzY, rfl⟩ y hy
      rcases Submodule.mem_sup.mp hy with ⟨_, ⟨u, huWm, rfl⟩, v, hvK1, rfl⟩
      rcases Submodule.mem_span_singleton.mp hvK1 with ⟨α, rfl⟩
      rw [wPair_add_right, wPair_smul_right, hpair_ec z u, hY_perp_Wm (ec * z) (hecS z hzY) u huWm,
        show (1 : Bc → K) = res_c 1 from rfl, hpair_ec z 1,
        h2m_perp_one (m + 1) (by omega) (ec * z) (hY_le (hecS z hzY)), mul_zero, add_zero]
    have hle := finrank_add_le_of_wPair_eq_zero (fun (a : Bc) => weight_ne_zero_of_noZeroWeight hw' a.1) horth_c
    rwa [finrank_sup_span_one_of_notMem (Wm.map res_c) h1_not_Wc] at hle
  have h2Wm_U' : 2 * Module.finrank K Wm + Module.finrank K U' ≤ Fintype.card ι := by
    have h1 := finrank_le_sum_block_projections proj Y
    have h2' := finrank_le_sum_block_projections proj Wm
    have h3' := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hblock c
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] at h3'
    have hcard_sum : ∑ c : Q, Fintype.card {a : ι' // proj a = c} = Fintype.card ι' := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun ⟨_, a⟩ => a.1, fun a => ⟨proj a, ⟨a, rfl⟩⟩,
         fun ⟨_, ⟨_, ha⟩⟩ => by subst ha; rfl, fun _ => rfl⟩
    have hcard_le : Fintype.card ι' ≤ Fintype.card ι := Fintype.card_subtype_le _
    omega
  -- Step 4: Lower-bound `finrank K Wm` via `finrank_Wm_lower_of_isotropic`.
  have hWm_iso := wPair_iSup_Icc_eq_zero w' U' (a₁ := 1) (b₁ := m) (a₂ := 1) (b₂ := m) fun i j hi₁ hi₂ hj₁ hj₂ => horth' i j hi₁ hj₁ (by omega)
  have hWm_lower : m * Module.finrank K U' ≤ Module.finrank K Wm + (m - 1) := finrank_Wm_lower_of_isotropic hw' U' hm hWm_iso
  rw [← hdimU']
  have hring : (2 * m + 1) * Module.finrank K U' = 2 * (m * Module.finrank K U') + Module.finrank K U' := by ring
  omega

/-- **Theorem 6.6 (Sharp Weighted $N/3$ Bound for Fermat $(2,3)$-Subspaces)**:
    Immediate `m = 1` specialization of `weighted_fermat_N_div_odd`. -/
theorem weighted_fermat_N_div_3 [Fintype ι] [DecidableEq ι] [Infinite K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    (h2 : ∀ x ∈ U, ∀ y ∈ U, wPair w x y = 0)
    (h3 : ∀ x ∈ hadamardProd U U, ∀ y ∈ U, wPair w x y = 0) :
    3 * Module.finrank K U ≤ Fintype.card ι := by
  have h := weighted_fermat_N_div_odd hw U (m := 1) le_rfl fun i j hi hj hij x hx y hy => by
    have : (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hadamardPow_one] at hx hy; exact h2 x hx y hy
    · change x ∈ hadamardProd (hadamardPow U 1) U at hx
      rw [hadamardPow_one] at hx hy; exact h3 x hx y hy
    · change y ∈ hadamardProd (hadamardPow U 1) U at hy
      rw [hadamardPow_one] at hx hy; rw [wPair_symm]; exact h3 y hy x hx
  simpa using h

/-- **Unified Weighted Fermat $(2,\dots,k)$ Bound (All $k \ge 2$)**:
    Over an infinite field `K`, if `w : ι → K` has no nonempty zero-weight subset and
    `U ≤ (ι → K)` satisfies `⟨U^i, U^j⟩_w = 0` for all `i, j ≥ 1` with `i + j ≤ k`, then
    `k * finrank K U ≤ Fintype.card ι + k - 2`. -/
theorem weighted_fermat_N_div_k [Fintype ι] [DecidableEq ι] [Infinite K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {k : ℕ} (hk : 2 ≤ k)
    (horth : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0) :
    k * Module.finrank K U ≤ Fintype.card ι + k - 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · by_cases hm1 : m = 1
    · subst hm1
      have hiso : ∀ x ∈ U, ∀ y ∈ U, wPair w x y = 0 := fun x hx y hy => by
        rw [← hadamardPow_one U] at hx hy; exact horth 1 1 le_rfl le_rfl (by omega) x hx y hy
      have h2 := finrank_isotropic_le_half (weight_ne_zero_of_noZeroWeight hw) hiso
      omega
    · have h2m := weighted_fermat_N_div_2m hw U (m := m) (by omega) fun i j hi him hj hjm x hx y hy =>
        horth i j hi hj (by omega) x hx y hy
      have : (m + m) * Module.finrank K U = 2 * (m * Module.finrank K U) := by ring
      omega
  · have hodd := weighted_fermat_N_div_odd hw U (m := m) (by omega) horth
    omega

/-- Inclusion-exclusion polarization identity:
    `∑ S : Finset (Fin r), (-1)^(r - |S|) * (∑ i ∈ S, x i)^r = r! * ∏ i, x i`. -/
private lemma polarize_prod_identity {R : Type*} [CommRing R] (r : ℕ) (x : Fin r → R) :
    ∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) * (∑ i ∈ S, x i) ^ r =
      (Nat.factorial r : R) * ∏ i : Fin r, x i := by
  have hexp : ∀ S : Finset (Fin r),
      (∑ i ∈ S, x i) ^ r =
        ∑ f : Fin r → Fin r, if Finset.univ.image f ⊆ S then ∏ t : Fin r, x (f t) else 0 := fun S => by
    rw [Finset.sum_pow', ← Finset.sum_filter]
    refine Finset.sum_congr (by ext f; simp [Finset.image_subset_iff]) (fun _ _ => rfl)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin r → Fin r,
      (∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) *
          if Finset.univ.image f ⊆ S then ∏ t : Fin r, x (f t) else 0) =
      if Function.Surjective f then ∏ t : Fin r, x (f t) else 0 := fun f => by
    let I : Finset (Fin r) := Finset.univ.image f
    let F := Finset.univ.filter (fun S : Finset (Fin r) => I ⊆ S)
    rw [show (∑ S : Finset (Fin r), (-1 : R) ^ (r - S.card) * if I ⊆ S then ∏ t, x (f t) else 0) =
        (∑ S ∈ F, (-1 : R) ^ (r - S.card)) * ∏ t, x (f t) by
      rw [Finset.sum_mul, Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring]
    by_cases hsurj : Function.Surjective f
    · have hI : I = Finset.univ := by ext a; simpa [I] using hsurj a
      have hF : F = {Finset.univ} := by ext S; simp [F, hI, Finset.univ_subset_iff]
      simp [hF, hsurj]
    · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r, a₀ ∉ I := by
        by_contra hall; push Not at hall; exact hsurj fun a => by simpa [I] using hall a
      have hsum0 : ∑ S ∈ F, (-1 : R) ^ (r - S.card) = 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun S => a₀ ∈ S)]
        have hbij : ∑ S ∈ F.filter (fun S => a₀ ∈ S), (-1 : R) ^ (r - S.card) =
            -(∑ S ∈ F.filter (fun S => a₀ ∉ S), (-1 : R) ^ (r - S.card)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun S _ => S.erase a₀)
            (fun S hS => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hS ⊢
              exact ⟨fun b hb => Finset.mem_erase.mpr ⟨fun h => ha₀ (h ▸ hb), hS.1 hb⟩, Finset.notMem_erase a₀ S⟩)
            (fun S₁ h₁ S₂ h₂ h => by rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
            (fun T hT => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hT
              exact ⟨insert a₀ T, by simp [F, hT.1.trans (Finset.subset_insert a₀ T)], Finset.erase_insert hT.2⟩)
            (fun S hS => by
              have hmem := (Finset.mem_filter.mp hS).2
              have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
              have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, hmem⟩
              rw [show r - (S.erase a₀).card = (r - S.card) + 1 by rw [Finset.card_erase_of_mem hmem]; omega,
                pow_succ]; ring)
        rw [hbij, neg_add_cancel]
      simp [hsurj, hsum0]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  have hprod_eq : ∀ f ∈ Finset.univ.filter (fun f : Fin r → Fin r => Function.Surjective f),
      ∏ t : Fin r, x (f t) = ∏ i : Fin r, x i := fun f hf =>
    Fintype.prod_bijective f ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2,
      (Finset.mem_filter.mp hf).2⟩ _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin r → Fin r => Function.Surjective f)).card =
      Fintype.card (Equiv.Perm (Fin r)) :=
    Finset.card_bij (fun f hf => Equiv.ofBijective f
        ⟨Finite.injective_iff_surjective.mpr (Finset.mem_filter.mp hf).2, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg (fun e : Equiv.Perm (Fin r) => (e : Fin r → Fin r)) h)
      (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.surjective⟩, by ext a; rfl⟩)
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

/-- Over a `CharZero` field, vanishing of power sums `∑ a, w a * (x a)^j = 0` for all `x ∈ U`
    and `2 ≤ j ≤ k` polarizes to `⟨U^i, U^j⟩_w = 0` for all `i, j ≥ 1` with `i + j ≤ k`. -/
theorem polarize_fermat_k [Fintype ι] [CharZero K]
    (w : ι → K) (U : Submodule K (ι → K)) (k : ℕ)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j ≤ k →
      ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, wPair w x y = 0 := by
  have hmult : ∀ (r : ℕ), 2 ≤ r → r ≤ k → ∀ (u : Fin r → (ι → K)), (∀ t, u t ∈ U) →
      ∑ a : ι, w a * ∏ t : Fin r, u t a = 0 := fun r hr hrk u hu => by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) : (Nat.factorial r : K) ≠ 0)
    rw [mul_zero, Finset.mul_sum,
      show ∑ a : ι, (Nat.factorial r : K) * (w a * ∏ t, u t a) =
        ∑ a : ι, w a * ((Nat.factorial r : K) * ∏ t, u t a) from Finset.sum_congr rfl fun _ _ => by ring]
    simp_rw [← polarize_prod_identity r (fun t => u t _), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [show ∑ a : ι, w a * ((-1 : K) ^ (r - S.card) * (∑ t ∈ S, u t a) ^ r) =
        (-1 : K) ^ (r - S.card) * ∑ a : ι, w a * ((∑ t ∈ S, u t) a) ^ r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_apply]; ring,
      hpow r hr hrk (∑ t ∈ S, u t) (U.sum_mem fun t _ => hu t), mul_zero]
  have hprod_span : ∀ (r : ℕ), 1 ≤ r → hadamardPow U r ≤ Submodule.span K
      {z : ι → K | ∃ u : Fin r → (ι → K), (∀ t, u t ∈ U) ∧ z = ∏ t : Fin r, u t} := by
    intro r hr; induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => rw [hadamardPow_one]; exact fun z hz => Submodule.subset_span ⟨fun _ => z, fun _ => hz, by simp⟩
      | succ r' =>
        refine Submodule.span_le.mpr fun _ ⟨x, hx, y, hy, h⟩ => h ▸ Submodule.span_induction
          (p := fun v _ => v * y ∈ _)
          (by rintro _ ⟨u, hu, rfl⟩
              refine Submodule.subset_span ⟨Fin.snoc u y,
                fun t => Fin.lastCases (by simp [hy]) (fun i => by simp [hu i]) t, ?_⟩
              symm; rw [Fin.prod_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc])
          (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
          (fun _ _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) (ih (by omega) hx)
  have hpow_mul : ∀ i j : ℕ, ∀ x ∈ hadamardPow U i, ∀ y ∈ hadamardPow U j, x * y ∈ hadamardPow U (i + j) := by
    intro i j; induction j with
    | zero =>
      intro x hx y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨α, rfl⟩
      rw [show x * (α • (1 : ι → K)) = α • x by ext a; simp; ring, Nat.add_zero]
      exact (hadamardPow U i).smul_mem α hx
    | succ j ih =>
      intro x hx y hy
      refine Submodule.span_induction (p := fun v _ => x * v ∈ hadamardPow U (i + (j + 1)))
        (by rintro _ ⟨y₁, hy₁, u, hu, rfl⟩
            rw [show x * (y₁ * u) = (x * y₁) * u by ring, ← Nat.add_assoc]
            exact mul_mem_hadamardProd (ih x hx y₁ hy₁) hu)
        (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact (hadamardPow U _).add_mem ha hb)
        (fun _ _ _ ha => by rw [mul_smul_comm]; exact (hadamardPow U _).smul_mem _ ha) hy
  intro i j hi hj hij x hx y hy
  rw [show wPair w x y = ∑ a : ι, w a * (x * y) a from Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]]
  refine Submodule.span_induction (p := fun v _ => ∑ a : ι, w a * v a = 0)
    (by rintro _ ⟨u, hu, rfl⟩
        rw [show ∑ a : ι, w a * (∏ t, u t) a = ∑ a : ι, w a * ∏ t, u t a from
          Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_apply]]
        exact hmult (i + j) (by omega) hij u hu)
    (by simp)
    (fun _ _ _ _ ha hb => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero])
    (fun c a _ ha => by
      rw [show ∑ i : ι, w i * (c • a) i = c * ∑ i : ι, w i * a i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp; ring, ha, mul_zero])
    (hprod_span (i + j) (by omega) (hpow_mul i j x hx y hy))

/-- **Conjecture 2 Resolved (Unified Weighted Fermat $(2,\dots,k)$ Bound over Characteristic 0)**:
    Over any `CharZero` field `K`, if `w : ι → K` has no nonempty zero-weight subset and
    `U ≤ (ι → K)` satisfies `∑ a, w a * (x a)^j = 0` for all `x ∈ U` and `2 ≤ j ≤ k`, then
    `k * finrank K U ≤ Fintype.card ι + k - 2`. -/
theorem weighted_fermat_N_div_k_of_power_sum [Fintype ι] [DecidableEq ι] [CharZero K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    {k : ℕ} (hk : 2 ≤ k)
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ j = 0) :
    k * Module.finrank K U ≤ Fintype.card ι + k - 2 :=
  weighted_fermat_N_div_k hw U hk (polarize_fermat_k w U k hpow)

/-! ## Part 3c: Quartic Fermat Defect Master Inequality, Zero-Gram $Q_4/Q_5$ Bounds, and Block-Gap Bound -/

/-- **Unconditional Quartic Fermat Defect Master Inequality (Proposition `prop:Q4-defect-block`(1))**:
    Over an infinite field `K`, if `w : ι → K` has no nonempty zero-weight subset and `U ≤ (ι → K)`
    satisfies `U ⊥_w U` and `(U ⊙ U) ⊥_w U`, then with `W₃ := ⨆ j ∈ Icc 1 3, U^j`,
    quartic defect `r := finrank K (U^3) - finrank K ↥(U^3 ⊓ wPerp w U)`, and
    `q₃ := finrank K (schurStab (K·1 ⊔ W₃))`, we have
    `4 * finrank K U ≤ Fintype.card ι + r + 2 * q₃ - 2`. -/
theorem quartic_fermat_defect_master_ineq [Fintype ι] [DecidableEq ι] [Infinite K]
    {w : ι → K} (hw : NoZeroWeightSubset w) (U : Submodule K (ι → K))
    (h2 : ∀ x ∈ U, ∀ y ∈ U, wPair w x y = 0)
    (h3 : ∀ x ∈ hadamardProd U U, ∀ y ∈ U, wPair w x y = 0) :
    let K1 : Submodule K (ι → K) := Submodule.span K {(1 : ι → K)}
    let W3 : Submodule K (ι → K) := ⨆ j ∈ Finset.Icc 1 3, hadamardPow U j
    4 * Module.finrank K U ≤
      Fintype.card ι +
        (Module.finrank K (hadamardPow U 3) - Module.finrank K ↥(hadamardPow U 3 ⊓ wPerp w U)) +
        2 * Module.finrank K (schurStab (K1 ⊔ W3)) - 2 := by
  classical
  intro K1 W3
  by_cases hι : IsEmpty ι
  · rw [Module.finrank_zero_of_subsingleton (M := U), mul_zero]; omega
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let P : Submodule K (ι → K) := wPerp w U
  have hU_le_P : U ≤ P := fun x hx y hy => h2 x hx y hy
  have hU2_le_P : hadamardPow U 2 ≤ P := by
    change hadamardProd (hadamardPow U 1) U ≤ P
    rw [hadamardPow_one]; exact fun x hx y hy => h3 x hx y hy
  have hW3_eq : W3 = (U ⊔ hadamardPow U 2) ⊔ hadamardPow U 3 := by
    apply le_antisymm
    · refine iSup₂_le fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [hadamardPow_one]; exact le_sup_left.trans le_sup_left
      · exact le_sup_right.trans le_sup_left
      · exact le_sup_right
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [← hadamardPow_one U]; exact le_iSup₂_of_le 1 (by simp) le_rfl
      · exact le_iSup₂_of_le 2 (by simp) le_rfl
      · exact le_iSup₂_of_le 3 (by simp) le_rfl
  -- Compare `W3` and `U^3` modulo `P = wPerp w U`: since `U ⊔ U^2 ≤ P`, `W3.map P.mkQ = (U^3).map P.mkQ`.
  have hmap_eq : W3.map P.mkQ = (hadamardPow U 3).map P.mkQ := by
    rw [hW3_eq, Submodule.map_sup]
    have hbot : (U ⊔ hadamardPow U 2).map P.mkQ = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨v, hv, rfl⟩; exact (Submodule.Quotient.mk_eq_zero P).mpr (sup_le hU_le_P hU2_le_P hv)
    rw [hbot, bot_sup_eq]
  have hrank_eq : ∀ V : Submodule K (ι → K),
      Module.finrank K (V.map P.mkQ) + Module.finrank K ↥(V ⊓ P) = Module.finrank K V := fun V => by
    have h := LinearMap.finrank_range_add_finrank_ker (P.mkQ.domRestrict V)
    have hr : LinearMap.range (P.mkQ.domRestrict V) = V.map P.mkQ := by
      ext z; simp [Submodule.mem_map]
    have hk : Module.finrank K (LinearMap.ker (P.mkQ.domRestrict V)) = Module.finrank K ↥(V ⊓ P) := by
      let e : LinearMap.ker (P.mkQ.domRestrict V) ≃ₗ[K] ↥(V ⊓ P) :=
        { toFun := fun v => ⟨v.1.1, v.1.2, (Submodule.Quotient.mk_eq_zero P).mp v.2⟩
          invFun := fun v => ⟨⟨v.1, v.2.1⟩, (Submodule.Quotient.mk_eq_zero P).mpr v.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact e.finrank_eq
    rw [hr, hk] at h; exact h
  have hW3_r := hrank_eq W3
  have hU3_r := hrank_eq (hadamardPow U 3)
  rw [hmap_eq] at hW3_r
  have hW3P_le : Module.finrank K ↥(W3 ⊓ P) ≤ Module.finrank K P := Submodule.finrank_mono inf_le_right
  have hP_dim : Module.finrank K U + Module.finrank K P = Fintype.card ι :=
    finrank_add_finrank_wPerp (weight_ne_zero_of_noZeroWeight hw) U
  -- Apply `schur_kneser_iterated` to `(U ⊔ K1)^3 = K1 ⊔ W3`.
  have h1_not_U : (1 : ι → K) ∉ U := fun h1 => by
    have h0 := h2 1 h1 1 h1
    rw [show wPair w 1 1 = ∑ a : ι, w a by simp [wPair]] at h0
    exact hw Finset.univ Finset.univ_nonempty h0
  let Utilde : Submodule K (ι → K) := U ⊔ K1
  have hUt_dim : Module.finrank K Utilde = Module.finrank K U + 1 :=
    finrank_sup_span_one_of_notMem U h1_not_U
  have hUt3_eq : hadamardPow Utilde 3 = K1 ⊔ W3 := hadamardPow_sup_one U 3 (by omega)
  have hUt3_dim_le : Module.finrank K (hadamardPow Utilde 3) ≤ 1 + Module.finrank K W3 := by
    rw [hUt3_eq]
    have h := Submodule.finrank_sup_add_finrank_inf_eq K1 W3
    have h1ne : (1 : ι → K) ≠ 0 := by
      obtain ⟨a₀⟩ := ‹Nonempty ι›; intro h; have := congr_fun h a₀; simp at this
    rw [finrank_span_singleton h1ne] at h; omega
  have hkneser := schur_kneser_iterated
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)) : (1 : ι → K) ∈ Utilde)
    3 (by omega)
  rw [hUt_dim, hUt3_eq] at hkneser
  have hUt3_dim_le' : Module.finrank K ↥(K1 ⊔ W3) ≤ 1 + Module.finrank K W3 := by
    rwa [hUt3_eq] at hUt3_dim_le
  dsimp only [P] at hW3_r hU3_r hW3P_le hP_dim
  omega

/-- Constant weight `1` on any finite type has no nonempty zero-weight subset in characteristic `0`. -/
lemma const_one_noZeroWeightSubset [Fintype ι] [CharZero K] :
    NoZeroWeightSubset (fun _ : ι => (1 : K)) := fun B hB hsum => by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero, Finset.card_eq_zero] at hsum
  exact hB.ne_empty hsum

/-- **Zero-Gram $Q_4$ Bound (Proposition `prop:zero-gram-Q5`, $k = 4$)**:
    Over any `CharZero` field `K`, any subspace `W ≤ (Fin n × Fin n → K)` on which the pure
    power sums `∑ x_{ij}^j = 0` vanish for `j = 2, 3, 4` satisfies `4 * finrank K W ≤ n^2 + 2`. -/
theorem zero_gram_Q4_bound [CharZero K] {n : ℕ} (W : Submodule K (Fin n × Fin n → K))
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ 4 → ∀ x ∈ W, ∑ a : Fin n × Fin n, (x a) ^ j = 0) :
    4 * Module.finrank K W ≤ n ^ 2 + 2 := by
  have h := weighted_fermat_N_div_k_of_power_sum (K := K) (ι := Fin n × Fin n)
    const_one_noZeroWeightSubset W (k := 4) (by omega)
    (fun j hj2 hj4 x hx => by simpa using hpow j hj2 hj4 x hx)
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using h

/-- **Zero-Gram $Q_5$ Bound (Proposition `prop:zero-gram-Q5`, $k = 5$)**:
    Over any `CharZero` field `K`, any subspace `W ≤ (Fin n × Fin n → K)` on which the pure
    power sums `∑ x_{ij}^j = 0` vanish for `j = 2, 3, 4, 5` satisfies `5 * finrank K W ≤ n^2 + 2`. -/
theorem zero_gram_Q5_bound [CharZero K] {n : ℕ} (W : Submodule K (Fin n × Fin n → K))
    (hpow : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ x ∈ W, ∑ a : Fin n × Fin n, (x a) ^ j = 0) :
    5 * Module.finrank K W ≤ n ^ 2 + 2 := by
  have h := weighted_fermat_N_div_odd (K := K) (ι := Fin n × Fin n)
    const_one_noZeroWeightSubset W (m := 2) (by omega)
    (polarize_fermat_k (fun _ => (1 : K)) W 5
      (fun j hj2 hj5 x hx => by simpa using hpow j hj2 hj5 x hx))
  simpa [Fintype.card_prod, Fintype.card_fin, sq] using h

end WeightedFermat


/-! ## Part 4: Identical-Weight Fermat $(2,3)$-Diagonalization on $J_n$ and Complex $n \ge 11$ Theorem -/

section ComplexN11

variable {K : Type*} [Field K]

/-- All-ones `n × n` matrix `J_n`. -/
def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun _ _ => 1

/-- Normalized 1st, 2nd, and 3rd permanental forms at `J_n`. -/
def Q1 {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, X i j

def Q2 {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
    if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then X i₁ j₁ * X i₂ j₂ else 0

def Q3 {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
  ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
    if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
      X i₁ j₁ * X i₂ j₂ * X i₃ j₃
    else 0

/-- 2-element inclusion-exclusion on `Fin n`. -/
lemma sum_ne_pair {n : ℕ} (f g : Fin n → K) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i * g j else 0) =
    (∑ i : Fin n, f i) * (∑ j : Fin n, g j) - ∑ i : Fin n, f i * g i := by
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if i ≠ j then f i * g j else 0) =
      f i * (∑ j : Fin n, g j) - f i * g i := by
    intro i
    have hsplit : (∑ j : Fin n, f i * g j) =
        (∑ j : Fin n, if i ≠ j then f i * g j else 0) + f i * g i := by
      have : ∑ j : Fin n, f i * g j =
          (∑ j : Fin n, if i ≠ j then f i * g j else 0) +
          (∑ j : Fin n, if i = j then f i * g j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : i = j <;> simp [h]
      rw [this]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← Finset.mul_sum] at hsplit
    exact eq_sub_of_add_eq hsplit.symm
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- 3-element inclusion-exclusion on `Fin n`. -/
lemma sum_distinct_triple {n : ℕ} (a b c : Fin n → K) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * b j * c k else 0) =
    (∑ i, a i) * (∑ j, b j) * (∑ k, c k)
    - (∑ i, a i * b i) * (∑ k, c k)
    - (∑ i, a i * c i) * (∑ j, b j)
    - (∑ j, b j * c j) * (∑ i, a i)
    + 2 * ∑ i, a i * b i * c i := by
  have hinner : ∀ i j : Fin n, i ≠ j →
      (∑ k : Fin n, if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * b j * c k else 0) =
      a i * b j * ((∑ k : Fin n, c k) - c i - c j) := by
    intro i j hij
    have h1 : (∑ k : Fin n, if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * b j * c k else 0) =
        a i * b j * ∑ k : Fin n, if i ≠ k ∧ j ≠ k then c k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i ≠ k ∧ j ≠ k <;> simp [hij, h]
    rw [h1]
    congr 1
    have htot : (∑ k : Fin n, c k) =
        (∑ k : Fin n, if i ≠ k ∧ j ≠ k then c k else 0) + c i + c j := by
      have hsplit : (∑ k : Fin n, c k) =
          (∑ k : Fin n, if i ≠ k ∧ j ≠ k then c k else 0) +
          (∑ k : Fin n, if k = i then c k else 0) +
          (∑ k : Fin n, if k = j then c k else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Ne.symm hij]
          · simp [Ne.symm hki, Ne.symm hkj, hki, hkj]
      rw [hsplit]
      have hci : (∑ k : Fin n, if k = i then c k else 0) = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hcj : (∑ k : Fin n, if k = j then c k else 0) = c j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hci, hcj]
    linear_combination -htot
  have hstep1 :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i * b j * c k else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then a i * b j * ((∑ k : Fin n, c k) - c i - c j) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · rw [hinner i j hij]; simp [hij]
  rw [hstep1]
  have hsplit3 :
      (∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then a i * b j * ((∑ k : Fin n, c k) - c i - c j) else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a i * b j else 0) * (∑ k : Fin n, c k) -
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (a i * c i) * b j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a i * (b j * c j) else 0) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp [hij]; ring
    · simp [hij]
  rw [hsplit3, sum_ne_pair a b, sum_ne_pair (fun i => a i * c i) b,
    sum_ne_pair a (fun j => b j * c j)]
  have hdiag1 : (∑ i : Fin n, (a i * c i) * b i) = ∑ i : Fin n, a i * b i * c i :=
    Finset.sum_congr rfl fun i _ => by ring
  have hdiag2 : (∑ i : Fin n, a i * (b i * c i)) = ∑ i : Fin n, a i * b i * c i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hdiag1, hdiag2]
  ring

/-- `Q2(X)` for any matrix `X` with zero column sums (`∑ i, X i j = 0`). -/
lemma Q2_of_colSum_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    Q2 X = (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) - ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 := by
  unfold Q2
  have htot : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := by
    rw [Finset.sum_comm (f := fun i j => X i j)]; simp [hcol]
  have h1 : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ →
      (∑ j₁ : Fin n, ∑ j₂ : Fin n, if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then X i₁ j₁ * X i₂ j₂ else 0) =
      (∑ j₁ : Fin n, X i₁ j₁) * (∑ j₂ : Fin n, X i₂ j₂) - ∑ j : Fin n, X i₁ j * X i₂ j := by
    intro i₁ i₂ hne
    have : (∑ j₁ : Fin n, ∑ j₂ : Fin n, if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then X i₁ j₁ * X i₂ j₂ else 0) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ ≠ j₂ then X i₁ j₁ * X i₂ j₂ else 0 := by
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      simp [hne]
    rw [this, sum_ne_pair (X i₁) (X i₂)]
  have h2 :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then X i₁ j₁ * X i₂ j₂ else 0) =
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, if i₁ ≠ i₂ then (∑ j, X i₁ j) * (∑ j, X i₂ j) else 0) -
      ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, if i₁ ≠ i₂ then X i₁ j * X i₂ j else 0 := by
    have hswap : (∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, if i₁ ≠ i₂ then X i₁ j * X i₂ j else 0) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, if i₁ ≠ i₂ then X i₁ j * X i₂ j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    by_cases hne : i₁ = i₂
    · simp [hne]
    · rw [h1 i₁ i₂ hne]; simp [hne]
  rw [h2, sum_ne_pair (fun i => ∑ j, X i j) (fun i => ∑ j, X i j)]
  have hcol_term : (∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n,
      if i₁ ≠ i₂ then X i₁ j * X i₂ j else 0) =
      -(∑ i : Fin n, ∑ j : Fin n, X i j * X i j) := by
    have hper : ∀ j : Fin n, (∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if i₁ ≠ i₂ then X i₁ j * X i₂ j else 0) = -(∑ i : Fin n, X i j * X i j) := by
      intro j
      rw [sum_ne_pair (fun i => X i j) (fun i => X i j), hcol j]
      ring
    simp_rw [hper, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun j i => X i j * X i j)]
  rw [hcol_term, htot]
  have hsq1 : ∑ i : Fin n, (∑ j : Fin n, X i j) * (∑ j : Fin n, X i j) =
      ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hsq2 : ∑ i : Fin n, ∑ j : Fin n, X i j * X i j =
      ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsq1, hsq2]
  ring

/-- `Q3(X)` for any matrix `X` with zero column sums (`∑ i, X i j = 0`):
    `Q3(X) = 4 ∑_{i,j} X_{ij}^3 - 6 ∑_{i,j} R_i X_{ij}^2 + 2 ∑_i R_i^3` where `R_i = ∑_j X_{ij}`. -/
lemma Q3_of_colSum_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) K)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    Q3 X = 4 * (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3) -
           6 * (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, X i k) * (X i j) ^ 2) +
           2 * (∑ i : Fin n, (∑ k : Fin n, X i k) ^ 3) := by
  let R : Fin n → K := fun i => ∑ j : Fin n, X i j
  have hR_sum : ∑ i : Fin n, R i = 0 := by
    change ∑ i : Fin n, ∑ j : Fin n, X i j = 0
    rw [Finset.sum_comm (f := fun i j => X i j)]; simp [hcol]
  unfold Q3
  have hstep1 :
      (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
       ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
         if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
           X i₁ j₁ * X i₂ j₂ * X i₃ j₃
         else 0) =
      (∑ i₁, ∑ i₂, ∑ i₃, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then R i₁ * R i₂ * R i₃ else 0)
      - (∑ i₁, ∑ i₂, ∑ i₃, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j, X i₁ j * X i₂ j) * R i₃ else 0)
      - (∑ i₁, ∑ i₂, ∑ i₃, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j, X i₁ j * X i₃ j) * R i₂ else 0)
      - (∑ i₁, ∑ i₂, ∑ i₃, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j, X i₂ j * X i₃ j) * R i₁ else 0)
      + 2 * (∑ i₁, ∑ i₂, ∑ i₃, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then ∑ j, X i₁ j * X i₂ j * X i₃ j else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ?_
    by_cases hi : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃
    · have hinner : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
            X i₁ j₁ * X i₂ j₂ * X i₃ j₃ else 0) =
          ∑ j₁ : Fin n, ∑ j₂ : Fin n, ∑ j₃ : Fin n,
          if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then X i₁ j₁ * X i₂ j₂ * X i₃ j₃ else 0 := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
        simp [hi]
      rw [hinner, sum_distinct_triple (X i₁) (X i₂) (X i₃)]
      simp [hi, R]
    · simp only [hi, ↓reduceIte, sub_self, mul_zero, add_zero]
      refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun j₃ _ => ?_
      have hnot : ¬ (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) :=
        fun h => hi ⟨h.1, h.2.1, h.2.2.1⟩
      simp [hnot]
  rw [hstep1]
  have hT1 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then R i₁ * R i₂ * R i₃ else 0) =
      2 * ∑ i : Fin n, (R i) ^ 3 := by
    rw [sum_distinct_triple R R R, hR_sum]
    have hcube : ∑ i : Fin n, R i * R i * R i = ∑ i : Fin n, (R i) ^ 3 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hcube]; ring
  have hT2 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j : Fin n, X i₁ j * X i₂ j) * R i₃ else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, R i * (X i j) ^ 2 := by
    have hswap : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j : Fin n, X i₁ j * X i₂ j) * R i₃ else 0) =
        ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * R i₃ else 0 := by
      have hite : ∀ i₁ i₂ i₃ : Fin n,
          (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j : Fin n, X i₁ j * X i₂ j) * R i₃ else 0) =
          ∑ j : Fin n, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * R i₃ else 0 := by
        intro i₁ i₂ i₃
        by_cases hi : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ <;> simp [hi, Finset.sum_mul]
      simp_rw [hite]
      calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ j : Fin n,
              (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * R i₃ else 0)
          = ∑ p : Fin n × Fin n × Fin n, ∑ j : Fin n,
              (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then X p.1 j * X p.2.1 j * R p.2.2 else 0) := by
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ j : Fin n, ∑ p : Fin n × Fin n × Fin n,
              (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then X p.1 j * X p.2.1 j * R p.2.2 else 0) :=
            Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
              (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * R i₃ else 0) := by
            simp_rw [Fintype.sum_prod_type]
    rw [hswap]
    have hper : ∀ j : Fin n,
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * R i₃ else 0) =
        2 * ∑ i : Fin n, R i * (X i j) ^ 2 := by
      intro j
      rw [sum_distinct_triple (fun i => X i j) (fun i => X i j) R, hcol j, hR_sum]
      have : ∑ i : Fin n, X i j * X i j * R i = ∑ i : Fin n, R i * (X i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    simp_rw [hper, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => R i * (X i j) ^ 2)]
    congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hT3 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j : Fin n, X i₁ j * X i₃ j) * R i₂ else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, R i * (X i j) ^ 2 := by
    rw [← hT2]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ?_
    by_cases h12 : i₁ = i₂ <;> by_cases h13 : i₁ = i₃ <;> by_cases h23 : i₂ = i₃ <;>
      simp [h12, h13, h23, eq_comm]
  have hT4 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then (∑ j : Fin n, X i₂ j * X i₃ j) * R i₁ else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, R i * (X i j) ^ 2 := by
    rw [← hT3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ?_
    by_cases h12 : i₁ = i₂ <;> by_cases h13 : i₁ = i₃ <;> by_cases h23 : i₂ = i₃ <;>
      simp [h12, h13, h23, eq_comm]
  have hT5 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
      if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then ∑ j : Fin n, X i₁ j * X i₂ j * X i₃ j else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3 := by
    have hswap : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
        if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then ∑ j : Fin n, X i₁ j * X i₂ j * X i₃ j else 0) =
        ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * X i₃ j else 0 := by
      have hite : ∀ i₁ i₂ i₃ : Fin n,
          (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then ∑ j : Fin n, X i₁ j * X i₂ j * X i₃ j else 0) =
          ∑ j : Fin n, if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * X i₃ j else 0 := by
        intro i₁ i₂ i₃
        by_cases hi : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ <;> simp [hi]
      simp_rw [hite]
      calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ j : Fin n,
              (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * X i₃ j else 0)
          = ∑ p : Fin n × Fin n × Fin n, ∑ j : Fin n,
              (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then X p.1 j * X p.2.1 j * X p.2.2 j else 0) := by
            simp_rw [Fintype.sum_prod_type]
        _ = ∑ j : Fin n, ∑ p : Fin n × Fin n × Fin n,
              (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then X p.1 j * X p.2.1 j * X p.2.2 j else 0) :=
            Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
              (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * X i₃ j else 0) := by
            simp_rw [Fintype.sum_prod_type]
    rw [hswap]
    have hper : ∀ j : Fin n,
        (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n,
          if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ then X i₁ j * X i₂ j * X i₃ j else 0) =
        2 * ∑ i : Fin n, (X i j) ^ 3 := by
      intro j
      rw [sum_distinct_triple (fun i => X i j) (fun i => X i j) (fun i => X i j), hcol j]
      have : ∑ i : Fin n, X i j * X i j * X i j = ∑ i : Fin n, (X i j) ^ 3 :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    simp_rw [hper, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => (X i j) ^ 3)]
  rw [hT1, hT2, hT3, hT4, hT5]
  ring

/-- Weight vector `Λ = (+1^{× n²}, γ_n^{× n})` on `(Fin n × Fin n) ⊕ Fin n` where `γ_n = -n³/(n-2)²`. -/
def JnWeight (n : ℕ) : (Fin n × Fin n) ⊕ Fin n → K
  | Sum.inl _ => 1
  | Sum.inr _ => -((n : K) ^ 3) / ((n - 2 : K) ^ 2)

/-- Linear embedding `Φ : M_n(K) → ((Fin n × Fin n) ⊕ Fin n → K)` diagonalizing `Q2` and `Q3`
    simultaneously on the zero-column-sum subspace `V_ds(J_n) ⊕ V_row(J_n)`. -/
def JnDiagMap (n : ℕ) : Matrix (Fin n) (Fin n) K →ₗ[K] ((Fin n × Fin n) ⊕ Fin n → K) where
  toFun X := fun idx =>
    let u : Fin n → K := fun i => (∑ j : Fin n, X i j) / (n : K)
    let α : Fin n → K := fun i => -((n - 2 : K) / 2) * u i
    match idx with
    | Sum.inl (i, j) => (X i j - u i) + α i
    | Sum.inr i => α i
  map_add' X Y := by
    ext idx
    cases idx with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp only [Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
      ring
    | inr i =>
      simp only [Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
      ring
  map_smul' c X := by
    ext idx
    cases idx with
    | inl p =>
      rcases p with ⟨i, j⟩
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
      ring
    | inr i =>
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
      ring

private lemma cast_sub_two_ne_zero [CharZero K] {n : ℕ} (hn : 4 ≤ n) :
    ((n : K) - 2) ≠ 0 := by
  have hcast : ((n - 2 : ℕ) : K) = (n : K) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  rw [← hcast]
  exact Nat.cast_ne_zero.mpr (by omega)

lemma JnDiagMap_injective [CharZero K] {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (JnDiagMap (K := K) n) := by
  intro X Y h
  have hn2 : (n : K) - 2 ≠ 0 := cast_sub_two_ne_zero hn
  ext i j
  have hα := congr_fun h (Sum.inr i)
  have hY := congr_fun h (Sum.inl (i, j))
  simp only [JnDiagMap, LinearMap.coe_mk, AddHom.coe_mk] at hα hY
  have hu : (∑ k : Fin n, X i k) / (n : K) = (∑ k : Fin n, Y i k) / (n : K) := by
    have hcoeff : -(((n : K) - 2) / 2) ≠ 0 := by
      intro hc; apply hn2; linear_combination -2 * hc
    exact mul_left_cancel₀ hcoeff hα
  linear_combination hY + (1 + ((n : K) - 2) / 2) * hu

/-- **Lemma 6.5 (Identical-Weight Fermat $(2,3)$-Diagonalization on $V_{\mathrm{ds}}(J_n) \oplus V_{\mathrm{row}}(J_n)$)**:
    For every `n ≥ 4` and every `X ∈ M_n(K)` with zero column sums (`∑ i, X i j = 0`),
    setting `v = JnDiagMap n X`, we have simultaneously:
    `Q2 X = ∑ idx, JnWeight n idx * (v idx)^2` and
    `Q3 X = 4 * ∑ idx, JnWeight n idx * (v idx)^3`. -/
theorem Jn_fermat_23_diagonalization [CharZero K] {n : ℕ} (hn : 4 ≤ n)
    (X : Matrix (Fin n) (Fin n) K) (hcol : ∀ j : Fin n, ∑ i : Fin n, X i j = 0) :
    Q2 X = ∑ idx, JnWeight (K := K) n idx * (JnDiagMap n X idx) ^ 2 ∧
    Q3 X = 4 * ∑ idx, JnWeight (K := K) n idx * (JnDiagMap n X idx) ^ 3 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : (n : K) - 2 ≠ 0 := cast_sub_two_ne_zero hn
  let u : Fin n → K := fun i => (∑ j : Fin n, X i j) / (n : K)
  let D : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => X i j - u i
  have hR_eq : ∀ i : Fin n, ∑ j : Fin n, X i j = (n : K) * u i := by
    intro i; simp only [u]; field_simp [hn0]
  have hD_row : ∀ i : Fin n, ∑ j : Fin n, D i j = 0 := by
    intro i
    simp only [D, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hR_eq i, sub_self]
  have hX_eq : ∀ i j : Fin n, X i j = D i j + u i := fun i j => by simp [D]
  have hsumX2 : ∀ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 =
      (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (u i) ^ 2 := by
    intro i
    have hexp : ∀ j : Fin n, (X i j) ^ 2 = (D i j) ^ 2 + 2 * u i * D i j + (u i) ^ 2 :=
      fun j => by rw [hX_eq i j]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hD_row i, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumX3 : ∀ i : Fin n, ∑ j : Fin n, (X i j) ^ 3 =
      (∑ j : Fin n, (D i j) ^ 3) + 3 * u i * (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (u i) ^ 3 := by
    intro i
    have hexp : ∀ j : Fin n, (X i j) ^ 3 =
        (D i j) ^ 3 + 3 * u i * (D i j) ^ 2 + 3 * (u i) ^ 2 * D i j + (u i) ^ 3 :=
      fun j => by rw [hX_eq i j]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hD_row i, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let α : Fin n → K := fun i => -(((n : K) - 2) / 2) * u i
  have hsumY2 : ∀ i : Fin n, ∑ j : Fin n, (D i j + α i) ^ 2 =
      (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (α i) ^ 2 := by
    intro i
    have hexp : ∀ j : Fin n, (D i j + α i) ^ 2 = (D i j) ^ 2 + 2 * α i * D i j + (α i) ^ 2 :=
      fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hD_row i, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumY3 : ∀ i : Fin n, ∑ j : Fin n, (D i j + α i) ^ 3 =
      (∑ j : Fin n, (D i j) ^ 3) + 3 * α i * (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (α i) ^ 3 := by
    intro i
    have hexp : ∀ j : Fin n, (D i j + α i) ^ 3 =
        (D i j) ^ 3 + 3 * α i * (D i j) ^ 2 + 3 * (α i) ^ 2 * D i j + (α i) ^ 3 :=
      fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hD_row i, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · rw [Q2_of_colSum_zero X hcol, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hRHS : (∑ i : Fin n, ∑ j : Fin n, JnWeight (K := K) n (Sum.inl (i, j)) * (JnDiagMap n X (Sum.inl (i, j))) ^ 2) +
        (∑ i : Fin n, JnWeight (K := K) n (Sum.inr i) * (JnDiagMap n X (Sum.inr i)) ^ 2) =
        ∑ i : Fin n, ((∑ j : Fin n, (D i j) ^ 2) + (n : K) * (α i) ^ 2 +
          (-((n : K) ^ 3) / ((n : K) - 2) ^ 2) * (α i) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin n, JnWeight (K := K) n (Sum.inl (i, j)) * (JnDiagMap n X (Sum.inl (i, j))) ^ 2) =
          (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (α i) ^ 2 := by
        simpa [JnWeight, JnDiagMap, D, u, α] using hsumY2 i
      rw [h1]
      rfl
    rw [hRHS]
    have hLHS : (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) - ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 =
        ∑ i : Fin n, ((∑ j : Fin n, (D i j) ^ 2) + (n : K) * (u i) ^ 2 - ((n : K) * u i) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsumX2 i, hR_eq i]
    rw [hLHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]
    field_simp [hn2]
    ring
  · rw [Q3_of_colSum_zero X hcol, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hRHS : 4 * ((∑ i : Fin n, ∑ j : Fin n, JnWeight (K := K) n (Sum.inl (i, j)) * (JnDiagMap n X (Sum.inl (i, j))) ^ 3) +
        (∑ i : Fin n, JnWeight (K := K) n (Sum.inr i) * (JnDiagMap n X (Sum.inr i)) ^ 3)) =
        ∑ i : Fin n, 4 * ((∑ j : Fin n, (D i j) ^ 3) + 3 * α i * (∑ j : Fin n, (D i j) ^ 2) +
          (n : K) * (α i) ^ 3 + (-((n : K) ^ 3) / ((n : K) - 2) ^ 2) * (α i) ^ 3) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∑ j : Fin n, JnWeight (K := K) n (Sum.inl (i, j)) * (JnDiagMap n X (Sum.inl (i, j))) ^ 3) =
          (∑ j : Fin n, (D i j) ^ 3) + 3 * α i * (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (α i) ^ 3 := by
        simpa [JnWeight, JnDiagMap, D, u, α] using hsumY3 i
      rw [h1]
      rfl
    rw [hRHS]
    have hLHS : 4 * (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 3) -
        6 * (∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, X i k) * (X i j) ^ 2) +
        2 * (∑ i : Fin n, (∑ k : Fin n, X i k) ^ 3) =
        ∑ i : Fin n, (4 * ((∑ j : Fin n, (D i j) ^ 3) + 3 * u i * (∑ j : Fin n, (D i j) ^ 2) + (n : K) * (u i) ^ 3) -
          6 * (((n : K) * u i) * ((∑ j : Fin n, (D i j) ^ 2) + (n : K) * (u i) ^ 2)) +
          2 * ((n : K) * u i) ^ 3) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsumX3 i, ← Finset.mul_sum, hsumX2 i, hR_eq i]
    rw [hLHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]
    field_simp [hn2]
    ring

/-- Number-theoretic no-zero-weight-subset check for `JnWeight n` for all `n ≥ 7`. -/
lemma Jn_no_zero_sum_subset [CharZero K] {n : ℕ} (hn : 7 ≤ n) :
    NoZeroWeightSubset (JnWeight (K := K) n) := by
  intro B hB hsum
  let B₁ := B.filter (fun x => Sum.isLeft x)
  let B₂ := B.filter (fun x => Sum.isRight x)
  let k : ℕ := B₁.card
  let r : ℕ := B₂.card
  have hk_le : k ≤ n * n := by
    have h1 : B₁.card ≤ (Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isLeft x)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
    have h2 : (Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isLeft x)).card = n * n := by
      have : Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isLeft x) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  have hr_le : r ≤ n := by
    have h1 : B₂.card ≤ (Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isRight x)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
    have h2 : (Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isRight x)).card = n := by
      have : Finset.univ.filter (fun x : (Fin n × Fin n) ⊕ Fin n => Sum.isRight x) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp
      rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  have hkr_pos : 1 ≤ k + r := by
    have hunion : B = B₁ ∪ B₂ := by
      ext x; cases x <;> simp [B₁, B₂]
    have hdisj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      cases x <;> simp [B₁, B₂] at hx₁ hx₂
    have hcard : B.card = k + r := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have := Finset.card_pos.mpr hB
    omega
  have hsum_eq : (∑ x ∈ B, JnWeight (K := K) n x) =
      (k : K) + (r : K) * (-((n : K) ^ 3) / ((n - 2 : K) ^ 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun x => Sum.isLeft x)]
    have hL : ∑ x ∈ B₁, JnWeight (K := K) n x = (k : K) := by
      have : ∀ x ∈ B₁, JnWeight (K := K) n x = 1 := by
        intro x hx; cases x with
        | inl _ => rfl
        | inr _ => simp [B₁] at hx
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : ∑ x ∈ B.filter (fun x => ¬ Sum.isLeft x), JnWeight (K := K) n x =
        (r : K) * (-((n : K) ^ 3) / ((n - 2 : K) ^ 2)) := by
      have hneg : B.filter (fun x => ¬ Sum.isLeft x) = B₂ := by
        ext x; cases x <;> simp [B₂]
      rw [hneg]
      have : ∀ x ∈ B₂, JnWeight (K := K) n x = -((n : K) ^ 3) / ((n - 2 : K) ^ 2) := by
        intro x hx; cases x with
        | inl _ => simp [B₂] at hx
        | inr _ => rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hL, hR]
  rw [hsum_eq] at hsum
  have hn2 : (n : K) - 2 ≠ 0 := cast_sub_two_ne_zero (by omega)
  have hEqK : (k : K) * ((n - 2 : ℕ) : K) ^ 2 = (r : K) * (n : K) ^ 3 := by
    have hcast : ((n - 2 : ℕ) : K) = (n : K) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    rw [hcast]
    field_simp [hn2] at hsum
    linear_combination hsum
  have hEqN : k * (n - 2) ^ 2 = r * n ^ 3 := by exact_mod_cast hEqK
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', zero_mul] at hEqN
    have hn2_pos : 0 < (n - 2) ^ 2 := Nat.pow_pos (by omega)
    have hk0 : k = 0 := (Nat.mul_eq_zero.mp hEqN).resolve_right (by omega)
    omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    rw [hk', zero_mul] at hEqN
    have hn3_pos : 0 < n ^ 3 := Nat.pow_pos (by omega)
    have hr0 : r = 0 := (Nat.mul_eq_zero.mp hEqN.symm).resolve_right (by omega)
    omega
  by_cases hn7 : n = 7
  · subst hn7
    have hdvd : 343 ∣ k * 25 := ⟨r, by omega⟩
    have hcop : Nat.Coprime 343 25 := by decide
    have h343 : 343 ∣ k := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) h343
    omega
  · by_cases hn8 : n = 8
    · subst hn8
      have hsimp : k * 9 = r * 128 := by omega
      have hdvd : 128 ∣ k * 9 := ⟨r, by omega⟩
      have hcop : Nat.Coprime 128 9 := by decide
      have h128 : 128 ∣ k := hcop.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by omega) h128
      omega
    · have hn9 : 9 ≤ n := by omega
      let d := Nat.gcd (n ^ 3) ((n - 2) ^ 2)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pow_pos (by omega))
      have hd_le8 : d ≤ 8 := by
        have hg : Nat.gcd n (n - 2) ∣ 2 := by
          have h1 : Nat.gcd n (n - 2) ∣ n := Nat.gcd_dvd_left _ _
          have h2 : Nat.gcd n (n - 2) ∣ n - 2 := Nat.gcd_dvd_right _ _
          have hsub : Nat.gcd n (n - 2) ∣ n - (n - 2) := Nat.dvd_sub h1 h2
          rwa [show n - (n - 2) = 2 by omega] at hsub
        rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hn_eq : n = 2 * m := by omega
          have hn2_eq : n - 2 = 2 * (m - 1) := by omega
          have hcop_m : Nat.Coprime m (m - 1) := by
            have hsub : Nat.gcd m (m - 1) ∣ m - (m - 1) :=
              Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
            rw [show m - (m - 1) = 1 by omega] at hsub
            exact Nat.eq_one_of_dvd_one hsub
          have hcop_pow : Nat.Coprime (m ^ 3) ((m - 1) ^ 2) := (hcop_m.pow_left 3).pow_right 2
          have hd_eq : d = 4 * Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2) := by
            show Nat.gcd (n ^ 3) ((n - 2) ^ 2) = 4 * Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2)
            rw [hn2_eq, hn_eq]
            have h1 : (2 * m) ^ 3 = 4 * (2 * m ^ 3) := by ring
            have h2 : (2 * (m - 1)) ^ 2 = 4 * ((m - 1) ^ 2) := by ring
            rw [h1, h2, Nat.gcd_mul_left]
          have hgcd2 : Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2) ∣ 2 := by
            have h1 : Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2) ∣ m ^ 3 * 2 := by
              rw [mul_comm]; exact Nat.gcd_dvd_left _ _
            have h2 := Nat.gcd_dvd_right (2 * m ^ 3) ((m - 1) ^ 2)
            have hcop' : Nat.Coprime (Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2)) (m ^ 3) :=
              Nat.Coprime.coprime_dvd_left h2 hcop_pow.symm
            exact hcop'.dvd_of_dvd_mul_left h1
          have hle2 : Nat.gcd (2 * m ^ 3) ((m - 1) ^ 2) ≤ 2 := Nat.le_of_dvd (by decide) hgcd2
          omega
        · have hcop_n : Nat.Coprime n (n - 2) := by
            have hodd : ¬ (2 ∣ n) := by omega
            have hne2 : Nat.gcd n (n - 2) ≠ 2 := fun h => hodd (h ▸ Nat.gcd_dvd_left _ _)
            have hle2 : Nat.gcd n (n - 2) ≤ 2 := Nat.le_of_dvd (by decide) hg
            have hpos : 0 < Nat.gcd n (n - 2) := Nat.gcd_pos_of_pos_left _ (by omega)
            omega
          have hd1 : d = 1 := (hcop_n.pow_left 3).pow_right 2
          omega
      have hcop_div : Nat.Coprime (n ^ 3 / d) ((n - 2) ^ 2 / d) :=
        Nat.coprime_div_gcd_div_gcd hd_pos
      have hmul_div : k * ((n - 2) ^ 2 / d) = r * (n ^ 3 / d) := by
        have h1 : d * (k * ((n - 2) ^ 2 / d)) = d * (r * (n ^ 3 / d)) := by
          have hd1 : d * ((n - 2) ^ 2 / d) = (n - 2) ^ 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
          have hd2 : d * (n ^ 3 / d) = n ^ 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
          calc d * (k * ((n - 2) ^ 2 / d)) = k * (d * ((n - 2) ^ 2 / d)) := by ring
            _ = k * (n - 2) ^ 2 := by rw [hd1]
            _ = r * n ^ 3 := hEqN
            _ = r * (d * (n ^ 3 / d)) := by rw [hd2]
            _ = d * (r * (n ^ 3 / d)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hd_pos h1
      have hdvd_k : (n ^ 3 / d) ∣ k :=
        hcop_div.dvd_of_dvd_mul_right ⟨r, by linarith⟩
      have hle_k : n ^ 3 / d ≤ k := Nat.le_of_dvd hk_pos hdvd_k
      have hmul_le : n ^ 3 ≤ d * k := by
        have hd2 : d * (n ^ 3 / d) = n ^ 3 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        nlinarith
      have h8k : d * k ≤ 8 * (n * n) := by nlinarith
      have hcube : 8 * (n * n) < n ^ 3 := by nlinarith
      omega

/-- Polarization of `∑ w_a x_a^2 = 0` and `∑ w_a x_a^3 = 0` on a `K`-subspace (`CharZero K`). -/
lemma polarize_fermat_23 [CharZero K] {ι : Type*} [Fintype ι] (w : ι → K) (U : Submodule K (ι → K))
    (h2 : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ 2 = 0)
    (h3 : ∀ x ∈ U, ∑ a : ι, w a * (x a) ^ 3 = 0) :
    (∀ x ∈ U, ∀ y ∈ U, wPair w x y = 0) ∧
    (∀ x ∈ hadamardProd U U, ∀ y ∈ U, wPair w x y = 0) := by
  have hp := polarize_fermat_k w U 3 fun j hj2 hj3 x hx => by
    have : j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl
    · exact h2 x hx
    · exact h3 x hx
  refine ⟨fun x hx y hy => hp 1 1 le_rfl le_rfl (by omega) x (by rwa [hadamardPow_one]) y (by rwa [hadamardPow_one]),
    fun x hx y hy => hp 2 1 (by omega) le_rfl (by omega) x ?_ y (by rwa [hadamardPow_one])⟩
  change x ∈ hadamardProd (hadamardPow U 1) U; rwa [hadamardPow_one]

private lemma exists_perm_map2 {α : Type*} [DecidableEq α] {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ τ : Equiv.Perm α, τ a₁ = b₁ ∧ τ a₂ = b₂ := by
  let τ₁ := Equiv.swap a₁ b₁
  let τ₂ := Equiv.swap (τ₁ a₂) b₂
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, τ₁, τ₂, Equiv.swap_apply_left]
    have h1 : Equiv.swap a₁ b₁ a₂ ≠ b₁ := by
      intro h
      have := (Equiv.swap a₁ b₁).injective (h.trans (Equiv.swap_apply_left a₁ b₁).symm)
      exact ha this.symm
    exact Equiv.swap_apply_of_ne_of_ne h1.symm hb
  · simp [τ₂]

private lemma exists_perm_map3 {α : Type*} [DecidableEq α] {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    ∃ τ : Equiv.Perm α, τ a₁ = b₁ ∧ τ a₂ = b₂ ∧ τ a₃ = b₃ := by
  obtain ⟨τ₁, h1, h2⟩ := exists_perm_map2 ha12 hb12
  let τ₂ := Equiv.swap (τ₁ a₃) b₃
  refine ⟨τ₂ * τ₁, ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1, τ₂]
    have hne : τ₁ a₃ ≠ b₁ := fun h => ha13 (τ₁.injective (h.trans h1.symm)).symm
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hb13
  · simp only [Equiv.Perm.mul_apply, h2, τ₂]
    have hne : τ₁ a₃ ≠ b₂ := fun h => ha23 (τ₁.injective (h.trans h2.symm)).symm
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hb23
  · simp [τ₂]

private lemma Q3_eq_zero_of_powersetCard3_sum_zero [CharZero K] {n : ℕ} (hn : 4 ≤ n)
    (X : Matrix (Fin n) (Fin n) K)
    (hc3 : ∑ σ : Equiv.Perm (Fin n),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, ∏ i ∈ S, X (σ i) i = 0) :
    Q3 X = 0 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have h02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
  have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
  have h3_sum : ∀ σ : Equiv.Perm (Fin n),
      (6 : K) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, ∏ j ∈ S, X (σ j) j) =
      ∑ p : Fin n × Fin n × Fin n,
        if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
          X (σ p.1) p.1 * X (σ p.2.1) p.2.1 * X (σ p.2.2) p.2.2
        else 0 := by
    intro σ
    let f : Fin n → K := fun j => X (σ j) j
    have htriple : (∑ p : Fin n × Fin n × Fin n,
        if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then f p.1 * f p.2.1 * f p.2.2 else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
          ∑ p ∈ Finset.univ.filter
            (fun p : Fin n × Fin n × Fin n =>
              (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧
              ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = S),
            f p.1 * f p.2.1 * f p.2.2 := by
      rw [← Finset.sum_filter (p := fun p : Fin n × Fin n × Fin n => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun p : Fin n × Fin n × Fin n => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2))
        (t := (Finset.univ : Finset (Fin n)).powersetCard 3)
        (g := fun p : Fin n × Fin n × Fin n => ({p.1, p.2.1, p.2.2} : Finset (Fin n)))
        (f := fun p => f p.1 * f p.2.1 * f p.2.2)
        (fun p hp => by
          have h := (Finset.mem_filter.mp hp).2
          refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.2]
          simp [h.1, h.2.1])]
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1; ext p; simp
    rw [htriple, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2
    have hprod_abc : (∏ j ∈ ({a, b, c} : Finset (Fin n)), f j) = f a * f b * f c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]; ring
    rw [hprod_abc]
    let T6 : Finset (Fin n × Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
        (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧
        ({p.1, p.2.1, p.2.2} : Finset (Fin n)) = {a, b, c})
    have hT6_eq : T6 = {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [T6, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hEq⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hEq ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hEq ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hEq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
          simp_all
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨hab, hac, hbc⟩, rfl⟩
        · exact ⟨⟨hac, hab, hbc.symm⟩, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨⟨hab.symm, hbc, hac⟩, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨⟨hbc, hab.symm, hac.symm⟩, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨⟨hac.symm, hbc.symm, hab⟩, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
        · exact ⟨⟨hbc.symm, hac.symm, hab.symm⟩, by ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind⟩
    have hsum6 : ∑ p ∈ T6, f p.1 * f p.2.1 * f p.2.2 = 6 * (f a * f b * f c) := by
      rw [hT6_eq]
      rw [Finset.sum_insert (by simp [hab, hac, hbc])]
      rw [Finset.sum_insert (by simp [hab, hac, hbc])]
      rw [Finset.sum_insert (by simp [hab, hac, hbc])]
      rw [Finset.sum_insert (by simp [hab, hbc, hac.symm])]
      rw [Finset.sum_insert (by simp [hab, hab.symm])]
      rw [Finset.sum_singleton]
      ring
    exact hsum6.symm
  have hc3' : (∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n × Fin n × Fin n,
      if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
        X (σ p.1) p.1 * X (σ p.2.1) p.2.1 * X (σ p.2.2) p.2.2
      else 0) = 0 := by
    simp_rw [← h3_sum, ← Finset.mul_sum, hc3, mul_zero]
  let c3 : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    σ z0 = z0 ∧ σ z1 = z1 ∧ σ z2 = z2)).card
  have hc3_pos : 0 < c3 := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩⟩
  have hcard3 : ∀ i₁ i₂ i₃ j₁ j₂ j₃ : Fin n,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ → j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ j₁ = i₁ ∧ σ j₂ = i₂ ∧ σ j₃ = i₃)).card = c3 := by
    intro i₁ i₂ i₃ j₁ j₂ j₃ hi12 hi13 hi23 hj12 hj13 hj23
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_perm_map3 h01 h02 h12 hj12 hj13 hj23
    obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_perm_map3 h01 h02 h12 hi12 hi13 hi23
    refine Finset.card_bij (fun σ _ => ρ⁻¹ * σ * τ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by simp [hτ1, hσ.1, ← hρ1], by simp [hτ2, hσ.2.1, ← hρ2], by simp [hτ3, hσ.2.2, ← hρ3]⟩
    · intro σ₁ _ σ₂ _ h
      have h1 := congr_arg (fun g => ρ * g * τ⁻¹) h
      simpa [mul_assoc] using h1
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨ρ * σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · have hinv : τ.symm j₁ = z0 := (Equiv.symm_apply_eq τ).mpr hτ1.symm
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv, hσ.1, hρ1]
      · have hinv : τ.symm j₂ = z1 := (Equiv.symm_apply_eq τ).mpr hτ2.symm
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv, hσ.2.1, hρ2]
      · have hinv : τ.symm j₃ = z2 := (Equiv.symm_apply_eq τ).mpr hτ3.symm
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv, hσ.2.2, hρ3]
      · simp [mul_assoc]
  have hQ3 : (∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n × Fin n × Fin n,
      if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
        X (σ p.1) p.1 * X (σ p.2.1) p.2.1 * X (σ p.2.2) p.2.2
      else 0) = (c3 : K) * Q3 X := by
    rw [Finset.sum_comm]
    have hinner : ∀ p : Fin n × Fin n × Fin n, (∑ σ : Equiv.Perm (Fin n),
        if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
          X (σ p.1) p.1 * X (σ p.2.1) p.2.1 * X (σ p.2.2) p.2.2 else 0) =
        ∑ q : Fin n × Fin n × Fin n,
          if q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
             p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
            (c3 : K) * (X q.1 p.1 * X q.2.1 p.2.1 * X q.2.2 p.2.2) else 0 := by
      intro ⟨j₁, j₂, j₃⟩
      by_cases hj : j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃
      · have hL : (∑ σ : Equiv.Perm (Fin n),
            if j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
              X (σ j₁) j₁ * X (σ j₂) j₂ * X (σ j₃) j₃ else 0) =
            ∑ σ : Equiv.Perm (Fin n), X (σ j₁) j₁ * X (σ j₂) j₂ * X (σ j₃) j₃ :=
          Finset.sum_congr rfl fun _ _ => by simp [hj]
        rw [hL, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂, σ j₃))
          (f := fun σ => X (σ j₁) j₁ * X (σ j₂) j₂ * X (σ j₃) j₃)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ⟨i₁, i₂, i₃⟩ _ => ?_
        by_cases hi : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃
        · rw [show (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
              (c3 : K) * (X i₁ j₁ * X i₂ j₂ * X i₃ j₃) else 0) =
              (c3 : K) * (X i₁ j₁ * X i₂ j₂ * X i₃ j₃) by simp [hi, hj]]
          have hconst' : ∀ σ ∈ Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂, σ j₃) = (i₁, i₂, i₃)),
              X (σ j₁) j₁ * X (σ j₂) j₂ * X (σ j₃) j₃ = X i₁ j₁ * X i₂ j₂ * X i₃ j₃ := by
            intro σ hσ
            have hEq := (Finset.mem_filter.mp hσ).2
            simp only [Prod.mk.injEq] at hEq
            rw [hEq.1, hEq.2.1, hEq.2.2]
          rw [Finset.sum_congr rfl hconst', Finset.sum_const, nsmul_eq_mul]
          have hfilt_eq : Finset.univ.filter
              (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂, σ j₃) = (i₁, i₂, i₃)) =
              Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j₁ = i₁ ∧ σ j₂ = i₂ ∧ σ j₃ = i₃) := by
            ext σ; simp [Prod.mk.injEq]
          rw [hfilt_eq, hcard3 i₁ i₂ i₃ j₁ j₂ j₃ hi.1 hi.2.1 hi.2.2 hj.1 hj.2.1 hj.2.2]
        · rw [show (if i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ then
              (c3 : K) * (X i₁ j₁ * X i₂ j₂ * X i₃ j₃) else 0) = 0 by
              have hnot : ¬ (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃) :=
                fun h => hi ⟨h.1, h.2.1, h.2.2.1⟩
              simp [hnot]]
          refine Finset.sum_eq_zero fun σ hσ => ?_
          exfalso
          have hEq := (Finset.mem_filter.mp hσ).2
          simp only [Prod.mk.injEq] at hEq
          apply hi
          exact ⟨fun h => hj.1 (σ.injective (hEq.1.trans (h.trans hEq.2.1.symm))),
                 fun h => hj.2.1 (σ.injective (hEq.1.trans (h.trans hEq.2.2.symm))),
                 fun h => hj.2.2 (σ.injective (hEq.2.1.trans (h.trans hEq.2.2.symm)))⟩
      · simp [hj]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_prod_type]
    unfold Q3
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun j₁ _ =>
      Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
    by_cases h : i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ <;> simp [h]
  rw [hQ3] at hc3'
  exact (mul_eq_zero.mp hc3').resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Extracting `Q1 X = 0`, `Q2 X = 0`, `Q3 X = 0` from `∀ t : K, (J_n + t • X).permanent = n!`. -/
lemma Q123_eq_zero_of_permanent_const [CharZero K] {n : ℕ} (hn : 4 ≤ n)
    (X : Matrix (Fin n) (Fin n) K)
    (hconst : ∀ t : K, (allOnesMat n + t • X).permanent = (Nat.factorial n : K)) :
    Q1 X = 0 ∧ Q2 X = 0 ∧ Q3 X = 0 := by
  let P : Polynomial K :=
    ((allOnesMat (K := K) n).map Polynomial.C +
      (Polynomial.X : Polynomial K) • X.map Polynomial.C).permanent
  have heval : ∀ t : K, P.eval t = (Polynomial.C (Nat.factorial n : K)).eval t := by
    intro t
    have h1 : P.eval t = (allOnesMat n + t • X).permanent := by
      change (Polynomial.evalRingHom t) P = (allOnesMat n + t • X).permanent
      simp only [P, Matrix.permanent, map_sum, map_prod]
      refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
      simp [allOnesMat]; ring
    rw [h1, hconst t, Polynomial.eval_C]
  have hP_eq : P = Polynomial.C (Nat.factorial n : K) := Polynomial.funext heval
  have hcoeff0 : ∀ k : ℕ, 1 ≤ k → P.coeff k = 0 := by
    intro k hk
    rw [hP_eq, Polynomial.coeff_C]
    simp [show k ≠ 0 by omega]
  have hcoeff_formula : ∀ k : ℕ,
      P.coeff k = ∑ σ : Equiv.Perm (Fin n),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ S, X (σ i) i := by
    intro k
    change Polynomial.lcoeff K k P = _
    simp only [P, Matrix.permanent, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : (∏ i : Fin n,
        ((allOnesMat (K := K) n).map Polynomial.C +
          (Polynomial.X : Polynomial K) • X.map Polynomial.C) (σ i) i) =
        ∑ S : Finset (Fin n),
          Polynomial.C (∏ i ∈ S, X (σ i) i) * (Polynomial.X : Polynomial K) ^ S.card := by
      have hterm : ∀ i : Fin n,
          ((allOnesMat (K := K) n).map Polynomial.C +
            (Polynomial.X : Polynomial K) • X.map Polynomial.C) (σ i) i =
          (Polynomial.C (X (σ i) i) * Polynomial.X) + 1 := by
        intro i; simp [allOnesMat]; ring
      simp_rw [hterm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
        ← map_prod]
    rw [hprod, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S.card = k)]
    have hz : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ S.card = k),
        (if k = S.card then ∏ i ∈ S, X (σ i) i else 0) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : S.card ≠ k := (Finset.mem_filter.mp hS).2
      simp [Ne.symm hne]
    rw [hz, add_zero]
    have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp [(Finset.mem_powersetCard.mp hS).2]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  have h02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
  have h12 : z1 ≠ z2 := by simp [z1, z2, Fin.ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- `Q1 X = 0`
    have hc1 := hcoeff0 1 (by omega)
    rw [hcoeff_formula 1] at hc1
    have h1_sum : ∀ σ : Equiv.Perm (Fin n),
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, ∏ i ∈ S, X (σ i) i) =
        ∑ j : Fin n, X (σ j) j := by
      intro σ; rw [Finset.powersetCard_one, Finset.sum_map]; simp
    simp_rw [h1_sum] at hc1
    let c1 : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ z0 = z0)).card
    have hc1_pos : 0 < c1 := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hcard1 : ∀ i j : Fin n,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i)).card = c1 := by
      intro i j
      let τ := Equiv.swap z0 j
      let ρ := Equiv.swap z0 i
      refine Finset.card_bij (fun σ _ => ρ⁻¹ * σ * τ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [τ, ρ, hσ]
      · intro σ₁ _ σ₂ _ h
        have h1 := congr_arg (fun g => ρ * g * τ⁻¹) h
        simpa [mul_assoc] using h1
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨ρ * σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [τ, ρ, hσ]
        · simp [mul_assoc]
    have hQ1 : (∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, X (σ j) j) = (c1 : K) * Q1 X := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n, (∑ σ : Equiv.Perm (Fin n), X (σ j) j) =
          ∑ i : Fin n, (c1 : K) * X i j := by
        intro j
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun σ : Equiv.Perm (Fin n) => σ j) (f := fun σ => X (σ j) j)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst' : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = i),
            X (σ j) j = X i j := fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
        rw [Finset.sum_congr rfl hconst', Finset.sum_const, nsmul_eq_mul, hcard1 i j]
      simp_rw [hinner]
      rw [Finset.sum_comm (f := fun j i => (c1 : K) * X i j)]
      simp only [Q1, Finset.mul_sum]
    rw [hQ1] at hc1
    exact (mul_eq_zero.mp hc1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · -- `Q2 X = 0`
    have hc2 := hcoeff0 2 (by omega)
    rw [hcoeff_formula 2] at hc2
    have h2_sum : ∀ σ : Equiv.Perm (Fin n),
        (2 : K) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, ∏ j ∈ S, X (σ j) j) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ ≠ j₂ then X (σ j₁) j₁ * X (σ j₂) j₂ else 0 := by
      intro σ
      let f : Fin n → K := fun j => X (σ j) j
      have hpair : (∑ j₁ : Fin n, ∑ j₂ : Fin n, if j₁ ≠ j₂ then f j₁ * f j₂ else 0) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) = S),
              f p.1 * f p.2 := by
        rw [← Finset.sum_product', ← Finset.sum_filter (p := fun p : Fin n × Fin n => p.1 ≠ p.2)]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2))
          (t := (Finset.univ : Finset (Fin n)).powersetCard 2)
          (g := fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)))
          (f := fun p => f p.1 * f p.2)
          (fun p hp => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair (Finset.mem_filter.mp hp).2⟩)]
        refine Finset.sum_congr rfl fun S _ => ?_
        congr 1; ext p; simp
      rw [hpair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      have hfilt : (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin n)) = {a, b}) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, hEq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self x {y}
          have hy : y ∈ ({a, b} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, rfl⟩
          · exact ⟨hab.symm, Finset.pair_comm _ _⟩
      rw [hfilt, Finset.sum_pair (by intro h; exact hab (Prod.mk.inj h).1),
        Finset.prod_pair hab]
      ring
    have hc2' : (∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n × Fin n,
        if p.1 ≠ p.2 then X (σ p.1) p.1 * X (σ p.2) p.2 else 0) = 0 := by
      simp_rw [Fintype.sum_prod_type, ← h2_sum, ← Finset.mul_sum, hc2, mul_zero]
    let c2 : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ z0 = z0 ∧ σ z1 = z1)).card
    have hc2_pos : 0 < c2 := Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have hcard2 : ∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j₁ = i₁ ∧ σ j₂ = i₂)).card = c2 := by
      intro i₁ i₂ j₁ j₂ hi hj
      obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_map2 h01 hj
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_perm_map2 h01 hi
      refine Finset.card_bij (fun σ _ => ρ⁻¹ * σ * τ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact ⟨by simp [hτ1, hσ.1, ← hρ1], by simp [hτ2, hσ.2, ← hρ2]⟩
      · intro σ₁ _ σ₂ _ h
        have h1 := congr_arg (fun g => ρ * g * τ⁻¹) h
        simpa [mul_assoc] using h1
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        refine ⟨ρ * σ * τ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · have hinv : τ.symm j₁ = z0 := (Equiv.symm_apply_eq τ).mpr hτ1.symm
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv, hσ.1, hρ1]
        · have hinv : τ.symm j₂ = z1 := (Equiv.symm_apply_eq τ).mpr hτ2.symm
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hinv, hσ.2, hρ2]
        · simp [mul_assoc]
    have hQ2 : (∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n × Fin n,
        if p.1 ≠ p.2 then X (σ p.1) p.1 * X (σ p.2) p.2 else 0) = (c2 : K) * Q2 X := by
      rw [Finset.sum_comm]
      have hinner : ∀ p : Fin n × Fin n, (∑ σ : Equiv.Perm (Fin n),
          if p.1 ≠ p.2 then X (σ p.1) p.1 * X (σ p.2) p.2 else 0) =
          ∑ q : Fin n × Fin n,
            if q.1 ≠ q.2 ∧ p.1 ≠ p.2 then (c2 : K) * (X q.1 p.1 * X q.2 p.2) else 0 := by
        intro ⟨j₁, j₂⟩
        by_cases hj : j₁ ≠ j₂
        · have hL : (∑ σ : Equiv.Perm (Fin n), if j₁ ≠ j₂ then X (σ j₁) j₁ * X (σ j₂) j₂ else 0) =
              ∑ σ : Equiv.Perm (Fin n), X (σ j₁) j₁ * X (σ j₂) j₂ :=
            Finset.sum_congr rfl fun _ _ => by simp [hj]
          rw [hL, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂))
            (f := fun σ => X (σ j₁) j₁ * X (σ j₂) j₂)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun ⟨i₁, i₂⟩ _ => ?_
          by_cases hi : i₁ ≠ i₂
          · rw [show (if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (c2 : K) * (X i₁ j₁ * X i₂ j₂) else 0) =
                (c2 : K) * (X i₁ j₁ * X i₂ j₂) by simp [hi, hj]]
            have hconst' : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂) = (i₁, i₂)),
                X (σ j₁) j₁ * X (σ j₂) j₂ = X i₁ j₁ * X i₂ j₂ := by
              intro σ hσ; have hEq := Prod.mk.inj (Finset.mem_filter.mp hσ).2; rw [hEq.1, hEq.2]
            rw [Finset.sum_congr rfl hconst', Finset.sum_const, nsmul_eq_mul]
            have hfilt_eq : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (σ j₁, σ j₂) = (i₁, i₂)) =
                Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ j₁ = i₁ ∧ σ j₂ = i₂) := by
              ext σ; simp [Prod.mk.injEq]
            rw [hfilt_eq, hcard2 i₁ i₂ j₁ j₂ hi hj]
          · rw [show (if i₁ ≠ i₂ ∧ j₁ ≠ j₂ then (c2 : K) * (X i₁ j₁ * X i₂ j₂) else 0) = 0 by simp [hi]]
            refine Finset.sum_eq_zero fun σ hσ => ?_
            exfalso
            have hEq := Prod.mk.inj (Finset.mem_filter.mp hσ).2
            push Not at hi
            exact hj (σ.injective (hEq.1.trans (hi.trans hEq.2.symm)))
        · simp [hj]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type]
      unfold Q2
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases h : i₁ ≠ i₂ ∧ j₁ ≠ j₂ <;> simp [h]
    rw [hQ2] at hc2'
    exact (mul_eq_zero.mp hc2').resolve_left (Nat.cast_ne_zero.mpr (by omega))
  · -- `Q3 X = 0`
    have hc3 := hcoeff0 3 (by omega)
    rw [hcoeff_formula 3] at hc3
    exact Q3_eq_zero_of_powersetCard3_sum_zero hn X hc3

/-- **Theorem 6.7 (Part 1, Solver-Free Dimension Bound at $J_n$ for All $n \ge 7$)**:
    Over any characteristic-$0$ field `K` (in particular `ℂ`), for every `n ≥ 7` and every
    linear subspace `W ≤ M_n(K)` satisfying `(J_n + X).permanent = n!` identically on `W`,
    `Module.finrank K W ≤ (n^2 + n) / 3 + (n - 1)`. -/
theorem complex_n11_Jn_bound [CharZero K] {n : ℕ} (hn : 7 ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hflat : ∀ X ∈ W, (allOnesMat n + X).permanent = (Nat.factorial n : K)) :
    Module.finrank K W ≤ (n * n + n) / 3 + (n - 1) := by
  have hQ : ∀ X ∈ W, Q1 X = 0 ∧ Q2 X = 0 ∧ Q3 X = 0 := fun X hX =>
    Q123_eq_zero_of_permanent_const (by omega) X (fun t => hflat (t • X) (W.smul_mem t hX))
  let sumLM : (Fin n → K) →ₗ[K] K :=
    { toFun := fun v => ∑ j : Fin n, v j
      map_add' := fun u v => Finset.sum_add_distrib
      map_smul' := fun c u => by simp [← Finset.mul_sum] }
  let zeroSumSub : Submodule K (Fin n → K) := LinearMap.ker sumLM
  let colMap : W →ₗ[K] zeroSumSub :=
    { toFun := fun X => ⟨fun j => ∑ i : Fin n, X.1 i j, by
        show ∑ j : Fin n, ∑ i : Fin n, X.1 i j = 0
        rw [Finset.sum_comm (f := fun j i => X.1 i j)]
        exact (hQ X.1 X.2).1⟩
      map_add' := fun X Y => by
        apply Subtype.ext; ext j; simp [Finset.sum_add_distrib]
      map_smul' := fun c X => by
        apply Subtype.ext; ext j; simp [← Finset.mul_sum] }
  have hzeroSum_dim : Module.finrank K zeroSumSub ≤ n - 1 := by
    have hsurj : Function.Surjective sumLM := by
      intro c
      let j0 : Fin n := ⟨0, by omega⟩
      refine ⟨Pi.single j0 c, ?_⟩
      simp [sumLM]
    have h := LinearMap.finrank_range_add_finrank_ker sumLM
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at h
    change 1 + Module.finrank K zeroSumSub = n at h
    omega
  let W' : Submodule K (Matrix (Fin n) (Fin n) K) := (LinearMap.ker colMap).map W.subtype
  have hW_le : Module.finrank K W ≤ Module.finrank K W' + (n - 1) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker colMap
    have h2 : Module.finrank K (LinearMap.range colMap) ≤ Module.finrank K zeroSumSub :=
      Submodule.finrank_le _
    have h3 : Module.finrank K W' = Module.finrank K (LinearMap.ker colMap) :=
      (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker colMap)).finrank_eq.symm
    omega
  let U : Submodule K ((Fin n × Fin n) ⊕ Fin n → K) := W'.map (JnDiagMap n)
  have hU_dim : Module.finrank K U = Module.finrank K W' :=
    (Submodule.equivMapOfInjective (JnDiagMap n) (JnDiagMap_injective (by omega)) W').finrank_eq.symm
  have hU2 : ∀ v ∈ U, ∑ idx, JnWeight (K := K) n idx * (v idx) ^ 2 = 0 := by
    rintro _ ⟨X, ⟨⟨X₀, hX₀W⟩, hcolX₀, rfl⟩, rfl⟩
    simp only [Submodule.coe_subtype]
    have hcol : ∀ j : Fin n, ∑ i : Fin n, X₀ i j = 0 := fun j =>
      congr_fun (congr_arg Subtype.val hcolX₀) j
    have hdiag := (Jn_fermat_23_diagonalization (by omega) X₀ hcol).1
    rw [← hdiag]
    exact (hQ X₀ hX₀W).2.1
  have hU3 : ∀ v ∈ U, ∑ idx, JnWeight (K := K) n idx * (v idx) ^ 3 = 0 := by
    rintro _ ⟨X, ⟨⟨X₀, hX₀W⟩, hcolX₀, rfl⟩, rfl⟩
    simp only [Submodule.coe_subtype]
    have hcol : ∀ j : Fin n, ∑ i : Fin n, X₀ i j = 0 := fun j =>
      congr_fun (congr_arg Subtype.val hcolX₀) j
    have hdiag := (Jn_fermat_23_diagonalization (by omega) X₀ hcol).2
    have hq3 : Q3 X₀ = 0 := (hQ X₀ hX₀W).2.2
    rw [hq3] at hdiag
    exact (mul_eq_zero.mp hdiag.symm).resolve_left (by norm_num)
  have ⟨hU_orth2, hU_orth3⟩ := polarize_fermat_23 (JnWeight n) U hU2 hU3
  have hN3 := weighted_fermat_N_div_3 (Jn_no_zero_sum_subset hn) U hU_orth2 hU_orth3
  have hcard : Fintype.card ((Fin n × Fin n) ⊕ Fin n) = n * n + n := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hcard, hU_dim] at hN3
  omega

/-- **Theorem 6.7 (Part 2, Solver-Free Non-Existence at $J_n$ for All $n \ge 11$)**:
    Over any characteristic-$0$ field `K` (in particular `ℂ`), for every `n ≥ 11`, no
    `n * (n - 1) / 2`-dimensional flat permanent slice passes through the all-ones matrix `J_n`. -/
theorem complex_n11_no_slice_at_Jn [CharZero K] {n : ℕ} (hn : 11 ≤ n)
    (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hflat : ∀ X ∈ W, (allOnesMat n + X).permanent = (Nat.factorial n : K)) :
    Module.finrank K W ≠ n * (n - 1) / 2 := by
  have hbound := complex_n11_Jn_bound (by omega : 7 ≤ n) W hflat
  intro hdim
  rw [hdim] at hbound
  have hstrict : (n * n + n) / 3 + (n - 1) < n * (n - 1) / 2 := by
    have h6 : 3 * (n * (n - 1)) ≥ 2 * (n * n + n) + 6 * (n - 1) + 6 := by
      have : n - 1 + 1 = n := by omega
      nlinarith
    omega
  omega

end ComplexN11

end PermSlices.WeightedFermatBounds
