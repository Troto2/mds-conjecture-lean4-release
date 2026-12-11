import FiniteFieldFermat.Stage6Generalizations

/-!
# Stage 7: Higher-Degree Mixed Johnson–Schur Wild Syzygies & Exact Rank Lower Bounds

Pure-kernel Lean 4 formalization (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Higher-Degree Mixed Johnson–Schur Wild Syzygies (Section 1)**:
   - `arcStar_eval_homog_eq_zero`: Every element `y ∈ ArcStarSubspace d r X₀ α` annihilates
     ALL homogeneous degree-`d` multivariate polynomials evaluated at `αVec (insert u A)`
     (valid in arbitrary characteristic, with no polarization or `char F > d` hypothesis!).
   - `johnson_higher_degree_wild_syzygy_pairing_eq_zero`: For any `k < r` with `p ∣ (r - k)`
     and ANY degree-`d` homogeneous polynomial family `U : Finset X → MvPolynomial (Fin (r + 1)) F`,
     the Johnson lift `(johnsonLift k U)(A)` defines a universal degree-`d` wild syzygy
     annihilating all `y : RSubsetOn X₀ r → F`.
   - `johnson_higher_degree_lift_comp_eq_zero_of_dvd`: Exact kernel inclusion
     `im(d_{k-1, k}) ⊆ ker(d_{k, r-1})` on degree-`d` homogeneous polynomial families.

2. **Exact Star-Tensor Constraint Map & Johnson Rank Lower Bound (Section 2)**:
   - `ker_arcStarConstraintMap_eq`: Realizes `ArcStarSubspace d r X₀ α` as the exact kernel
     of a linear map into the `(d + 1) * C(N, r - 1)`-dimensional constraint space on any MDS arc.
   - `arcStar_finrank_ge_of_dual_syzygy`: Exact rank-nullity lower bound: for any subspace `W`
     of syzygies annihilating the range of `arcStarConstraintMap`,
     `finrank S_d + (d + 1) * C(N, r - 1) ≥ C(N, r) + finrank W`.
   - `johnson_exact_seq_rank_eq` & `arcStar_finrank_ge_of_johnson_exact_seq`: Exact rank formula
     and universal lower bound for any exact Johnson sequence `0 → Q_{k-1} → Q_k → Syz`, giving
     `finrank S_d + (d + 1) * C(N, r - 1) + C(r + d + 1 - k, d) * C(N, k - 1) ≥ C(N, r) + C(r + d - k, d) * C(N, k)`.

3. **Universal Characteristic-2 All-Tiers Binomial-Shift Unification (Section 3)**:
   - `binomial_shift_alternating_sum`: For ALL `r, d, N` with `d + 1 ≤ N`,
     `C(N - d - 1, r) = ∑_{m=0}^r (-1)^{r - m} C(r + d - m, d) C(N, m)`.
   - `char2_all_tiers_eq_G7`: Proves for ALL `r ≥ 2`, `d ≥ 1`, `N ≥ d + 1` that summing the
     unified mixed Johnson–Schur tier formula `Δ(N, r, k, d)` over all `k ≡ r (mod 2)` (`k ≤ r - 2`)
     reproduces the exact G7 upper bound `C(N - d - 1, r)` identically.

4. **Verified Specializations & Sniper-Hit Witnesses (Section 4)**:
   - Exact closed forms for `(r=4, k=1, d=2)`, `(r=4, k=1, d=3)`, `(r=5, k=2, d=1)`, `(r=5, k=2, d=2)`,
     plus exact arithmetic witness identities at `(N=14, r=4, k=1, d=2) ↦ 34` and
     `(N=13, r=5, k=2, d=1) ↦ 104`.
-/

namespace FiniteFieldFermat.Stage7

open Finset BigOperators FiniteFieldFermat.Stage6

/-! ### Section 1: Higher-Degree Mixed Johnson–Schur Wild Syzygies -/

section HigherDegreeJohnsonSyzygies

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- Coordinate vector of the linear functional `α C : (Fin (r + 1) → F) →ₗ[F] F`
    in the standard basis `Pi.single i 1`. -/
def alphaVec {r : ℕ} (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (C : Finset X) : Fin (r + 1) → F :=
  fun i => α C (Pi.single i 1)

/-- Helper: every degree-`d` multi-index `s : Fin (r + 1) →₀ ℕ` (with `s.sum (fun _ e => e) = d`)
    can be written as a `Fin d`-indexed tuple of standard basis indices whose product of
    evaluations equals `s.prod (fun i e => v i ^ e)`. -/
private lemma exists_tuple_prod_eq_finsupp_prod {m d : ℕ} (s : Fin m →₀ ℕ)
    (hs : s.sum (fun _ e => e) = d) :
    ∃ ι : Fin d → Fin m, ∀ (v : Fin m → F),
      (∏ ℓ : Fin d, v (ι ℓ)) = s.prod (fun i e => v i ^ e) := by
  classical
  -- Build a List of length `d` containing `s i` copies of each `i : Fin m`
  let L : List (Fin m) := (List.finRange m).flatMap (fun i => List.replicate (s i) i)
  have hL_len : L.length = d := by
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    have hsum : ((List.finRange m).map (fun i => s i)).sum = ∑ i : Fin m, s i := by
      rw [Finset.sum_eq_multiset_sum]
      rfl
    rw [hsum]
    have hs' : ∑ i : Fin m, s i = s.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype]
      intro _; rfl
    rw [hs', hs]
  let ι : Fin d → Fin m := fun ℓ => L.get (ℓ.cast hL_len.symm)
  refine ⟨ι, fun v => ?_⟩
  have hprod_list : (∏ ℓ : Fin d, v (ι ℓ)) = (L.map v).prod := by
    rw [← List.prod_ofFn]
    have hofFn : List.ofFn (fun ℓ : Fin d => v (ι ℓ)) = L.map v := by
      apply List.ext_getElem
      · simp [hL_len]
      · intro n hn1 hn2
        simp [ι]
    rw [hofFn]
  rw [hprod_list]
  have hmap : L.map v = (List.finRange m).flatMap (fun i => List.replicate (s i) (v i)) := by
    simp [L, List.map_flatMap, List.map_replicate]
  have hprod_fm : ∀ (l : List (Fin m)) (g : Fin m → List F),
      (l.flatMap g).prod = (l.map (fun i => (g i).prod)).prod := by
    intro l g
    induction l with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
  rw [hmap, hprod_fm]
  simp only [List.prod_replicate]
  have hprod_fin : ((List.finRange m).map (fun i => v i ^ s i)).prod =
      ∏ i : Fin m, v i ^ s i := by
    rw [Finset.prod_eq_multiset_prod]
    rfl
  rw [hprod_fin]
  symm
  exact Finsupp.prod_fintype s (fun i e => v i ^ e) (fun _ => pow_zero _)

/-- Every element `y ∈ ArcStarSubspace d r X₀ α` annihilates every degree-`d` monomial
    evaluated at `alphaVec α (insert u A)` (no characteristic restriction!). -/
theorem arcStar_eval_monomial_eq_zero {d r : ℕ} {X₀ : Finset X}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {y : RSubsetOn X₀ r → F} (hy : y ∈ ArcStarSubspace d r X₀ α)
    {A : Finset X} (hAsub : A ⊆ X₀) (hAcard : A.card = r - 1)
    (s : Fin (r + 1) →₀ ℕ) (hs : s.sum (fun _ e => e) = d) :
    ∑ u ∈ X₀ \ A, evalRSubsetOn y (insert u A) *
      MvPolynomial.eval (alphaVec α (insert u A)) (MvPolynomial.monomial s (1 : F)) = 0 := by
  rcases exists_tuple_prod_eq_finsupp_prod (F := F) s hs with ⟨ι, hι⟩
  have hstar := hy A hAsub hAcard (fun ℓ => Pi.single (ι ℓ) 1)
  convert hstar using 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MvPolynomial.eval_monomial, one_mul, ← hι (alphaVec α (insert u A))]
  rfl

/-- **Universal Higher-Degree Homogeneous Annihilation (Arbitrary Field `F`)**:
    Every `y ∈ ArcStarSubspace d r X₀ α` annihilates EVERY homogeneous degree-`d`
    multivariate polynomial `P ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) F d`
    evaluated at `alphaVec α (insert u A)`. -/
theorem arcStar_eval_homog_eq_zero {d r : ℕ} {X₀ : Finset X}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {y : RSubsetOn X₀ r → F} (hy : y ∈ ArcStarSubspace d r X₀ α)
    {A : Finset X} (hAsub : A ⊆ X₀) (hAcard : A.card = r - 1)
    {P : MvPolynomial (Fin (r + 1)) F} (hP : P.IsHomogeneous d) :
    ∑ u ∈ X₀ \ A, evalRSubsetOn y (insert u A) *
      MvPolynomial.eval (alphaVec α (insert u A)) P = 0 := by
  classical
  have hP_eq : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) :=
    P.as_sum
  have heval_sum : ∀ u, MvPolynomial.eval (alphaVec α (insert u A)) P =
      ∑ s ∈ P.support, P.coeff s *
        MvPolynomial.eval (alphaVec α (insert u A)) (MvPolynomial.monomial s (1 : F)) := by
    intro u
    conv_lhs => rw [hP_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [MvPolynomial.eval_monomial, one_mul]
  simp_rw [heval_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hdeg : s.sum (fun _ e => e) = d := by
    have hmem : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hdeg_s := hP hmem
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg_s
  have hfact : ∑ u ∈ X₀ \ A,
      evalRSubsetOn y (insert u A) *
        (P.coeff s *
          MvPolynomial.eval (alphaVec α (insert u A)) (MvPolynomial.monomial s (1 : F))) =
      P.coeff s *
        ∑ u ∈ X₀ \ A,
          evalRSubsetOn y (insert u A) *
            MvPolynomial.eval (alphaVec α (insert u A)) (MvPolynomial.monomial s (1 : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hfact, arcStar_eval_monomial_eq_zero hy hAsub hAcard s hdeg, mul_zero]

/-- **Higher-Degree Mixed Johnson–Schur Wild-Syzygy Pairing Theorem (Any `d`, Any `k < r`, `p ∣ r - k`)**:
    Over `[CharP F p]`, if `k < r` and `p ∣ (r - k)`, then for ANY degree-`d` polynomial family
    `U : Finset X → MvPolynomial (Fin (r + 1)) F` and ANY vector `y : RSubsetOn X₀ r → F`,
    the Johnson lift `johnsonLift k U` defines an exact wild syzygy:
    `∑ A ∈ X₀.powersetCard (r - 1), ∑ u ∈ X₀ \ A, y(A ∪ {u}) * eval(αVec(A ∪ {u})) ((johnsonLift k U) A) = 0`. -/
theorem johnson_higher_degree_wild_syzygy_pairing_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    {r k : ℕ} (hkr : k < r) (hdvd : p ∣ (r - k))
    (X₀ : Finset X) (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (U : Finset X → MvPolynomial (Fin (r + 1)) F)
    (y : RSubsetOn X₀ r → F) :
    ∑ A ∈ X₀.powersetCard (r - 1),
      ∑ u ∈ X₀ \ A,
        evalRSubsetOn y (insert u A) *
          MvPolynomial.eval (alphaVec α (insert u A)) (johnsonLift k U A) = 0 := by
  classical
  -- Rewrite as a double sum over `(C, A)` with `C ∈ X₀.powersetCard r` and `A ∈ C.powersetCard (r - 1)`
  have h1 : ∀ A ∈ X₀.powersetCard (r - 1),
      ∑ u ∈ X₀ \ A,
        evalRSubsetOn y (insert u A) *
          MvPolynomial.eval (alphaVec α (insert u A)) (johnsonLift k U A) =
      ∑ C ∈ X₀.powersetCard r,
        if A ⊆ C then
          evalRSubsetOn y C * MvPolynomial.eval (alphaVec α C) (johnsonLift k U A)
        else 0 := by
    intro A hA
    rcases mem_powersetCard.mp hA with ⟨hAsub, hAcard⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun u => insert u A) ?_ ?_ ?_ ?_
    · intro u hu
      rcases mem_sdiff.mp hu with ⟨huX, huA⟩
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset huX hAsub, ?_⟩, subset_insert u A⟩
      rw [card_insert_of_notMem huA, hAcard]; omega
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hu₁A : u₁ ∉ A := (mem_sdiff.mp hu₁).2
      have : u₁ ∈ insert u₂ A := heq ▸ mem_insert_self u₁ A
      rcases mem_insert.mp this with rfl | hA1
      · rfl
      · exact absurd hA1 hu₁A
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
  rw [← Finset.sum_filter]
  have hfilt : (X₀.powersetCard (r - 1)).filter (fun A => A ⊆ C) = C.powersetCard (r - 1) := by
    ext A
    simp only [mem_filter, mem_powersetCard]
    have hCX : C ⊆ X₀ := (mem_powersetCard.mp hC).1
    exact ⟨fun ⟨⟨_, hcard⟩, hAC⟩ => ⟨hAC, hcard⟩, fun ⟨hAC, hcard⟩ => ⟨⟨hAC.trans hCX, hcard⟩, hAC⟩⟩
  rw [hfilt, ← Finset.mul_sum, ← map_sum]
  rw [johnson_lift_sum_eq_zero_of_dvd (F := F) hkr hdvd (mem_powersetCard.mp hC).2 U, map_zero, mul_zero]

/-- **Higher-Degree Johnson Complex Kernel Inclusion (`im(d_{k-1, k}) ⊆ ker(d_{k, r-1})`)**:
    Immediate specialization of `johnson_lift_comp_eq_zero_of_dvd` to `MvPolynomial (Fin (r + 1)) F`. -/
theorem johnson_higher_degree_lift_comp_eq_zero_of_dvd {p : ℕ} [Fact p.Prime] [CharP F p]
    {r k : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) (hdvd : p ∣ (r - k))
    {A : Finset X} (hA : A.card = r - 1)
    (Y : Finset X → MvPolynomial (Fin (r + 1)) F) :
    johnsonLift k (johnsonLift (k - 1) Y) A = 0 :=
  johnson_lift_comp_eq_zero_of_dvd (F := F) hk1 hkr hdvd hA Y

end HigherDegreeJohnsonSyzygies


/-! ### Section 2: Exact Constraint Map, Syzygy Rank-Nullity Lower Bound & Johnson Exact-Sequence Rank -/

section ExactRankLowerBound

variable {F : Type*} [Field F] {X : Type*} [LinearOrder X]

/-- `(r - 1)`-subsets of `X₀`. -/
abbrev Rm1SubsetOn (X₀ : Finset X) (r : ℕ) : Type _ :=
  { A : Finset X // A ∈ X₀.powersetCard (r - 1) }

/-- Explicit `(d + 1)`-coordinate star-tensor constraint map on `(r - 1)`-subsets of `X₀`,
    defined using any choice of two distinct reference points `j₁ A, j₂ A ∈ X₀ \ A` for each `A`. -/
def arcStarConstraintMap (d r : ℕ) (X₀ : Finset X)
    (v : X → (Fin (r + 1) → F))
    (α : Finset X → (Fin (r + 1) → F) →ₗ[F] F)
    (j₁ j₂ : Rm1SubsetOn X₀ r → X) :
    (RSubsetOn X₀ r → F) →ₗ[F] (Rm1SubsetOn X₀ r → Fin (d + 1) → F) where
  toFun y A t :=
    ∑ u ∈ X₀ \ A.val,
      evalRSubsetOn y (insert u A.val) *
        (α (insert u A.val) (v (j₁ A))) ^ (t.val) *
        (α (insert u A.val) (v (j₂ A))) ^ (d - t.val)
  map_add' y₁ y₂ := by
    ext A t
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hm : insert u A.val ∈ X₀.powersetCard r
    · simp only [evalRSubsetOn, hm, ↓reduceDIte, Pi.add_apply]; ring
    · simp only [evalRSubsetOn, hm, ↓reduceDIte]; ring
  map_smul' c y := by
    ext A t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hm : insert u A.val ∈ X₀.powersetCard r
    · simp only [evalRSubsetOn, hm, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [evalRSubsetOn, hm, ↓reduceDIte]; ring

/-- Helper: expand `∏ ℓ : Fin d, (c₁ ℓ * a + c₂ ℓ * b)` as a linear combination of
    `a ^ t * b ^ (d - t)` (`t : Fin (d + 1)`). -/
private lemma prod_linear_combo_exists_coeffs {d : ℕ} (c₁ c₂ : Fin d → F) :
    ∃ coeff : Fin (d + 1) → F, ∀ a b : F,
      (∏ ℓ : Fin d, (c₁ ℓ * a + c₂ ℓ * b)) =
        ∑ t : Fin (d + 1), coeff t * a ^ (t.val) * b ^ (d - t.val) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 1, fun a b => ?_⟩
    simp
  | succ m ih =>
    rcases ih (fun ℓ => c₁ ℓ.castSucc) (fun ℓ => c₂ ℓ.castSucc) with ⟨coeff, hcoeff⟩
    let c1m := c₁ (Fin.last m)
    let c2m := c₂ (Fin.last m)
    let coeff' : Fin (m + 2) → F := fun t =>
      (if h1 : 0 < t.val then c1m * coeff ⟨t.val - 1, by omega⟩ else 0) +
      (if h2 : t.val < m + 1 then c2m * coeff ⟨t.val, h2⟩ else 0)
    refine ⟨coeff', fun a b => ?_⟩
    rw [Fin.prod_univ_castSucc, hcoeff a b]
    have hsplit : (∑ t : Fin (m + 1), coeff t * a ^ t.val * b ^ (m - t.val)) * (c1m * a + c2m * b) =
        (∑ t : Fin (m + 1), c1m * coeff t * a ^ (t.val + 1) * b ^ (m - t.val)) +
        (∑ t : Fin (m + 1), c2m * coeff t * a ^ t.val * b ^ (m - t.val + 1)) := by
      rw [mul_add, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> ring
    rw [hsplit]
    have hR : ∑ t : Fin (m + 2), coeff' t * a ^ t.val * b ^ (m + 1 - t.val) =
        (∑ t : Fin (m + 2), (if h1 : 0 < t.val then c1m * coeff ⟨t.val - 1, by omega⟩ else 0) *
          a ^ t.val * b ^ (m + 1 - t.val)) +
        (∑ t : Fin (m + 2), (if h2 : t.val < m + 1 then c2m * coeff ⟨t.val, h2⟩ else 0) *
          a ^ t.val * b ^ (m + 1 - t.val)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [coeff']; ring
    rw [hR]
    congr 1
    · conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Fin.val_succ, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Nat.add_sub_add_right]
    · conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht : t.val < m + 1 := t.isLt
      simp only [Fin.val_castSucc, ht, ↓reduceDIte]
      have hsub : m + 1 - t.val = m - t.val + 1 := by omega
      rw [hsub]

/-- **Exact Kernel Realization of `ArcStarSubspace`**:
    On any arc satisfying the 2D-projection property `hproj` on `(r - 1)`-subsets,
    `ArcStarSubspace d r X₀ α` equals the exact kernel of `arcStarConstraintMap`. -/
theorem ker_arcStarConstraintMap_eq {d r : ℕ} {X₀ : Finset X}
    {v : X → (Fin (r + 1) → F)}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {j₁ j₂ : Rm1SubsetOn X₀ r → X}
    (hj₁ : ∀ A, j₁ A ∈ X₀ \ A.val) (hj₂ : ∀ A, j₂ A ∈ X₀ \ A.val)
    (hne : ∀ A, j₁ A ≠ j₂ A)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ p₁ ∈ X₀ \ A, ∀ p₂ ∈ X₀ \ A, p₁ ≠ p₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ u ∈ X₀ \ A,
        α (insert u A) w = c₁ * α (insert u A) (v p₁) + c₂ * α (insert u A) (v p₂)) :
    LinearMap.ker (arcStarConstraintMap d r X₀ v α j₁ j₂) = ArcStarSubspace d r X₀ α := by
  ext y
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
  constructor
  · intro hker A hAsub hAcard ξ
    let A' : Rm1SubsetOn X₀ r := ⟨A, mem_powersetCard.mpr ⟨hAsub, hAcard⟩⟩
    have hcoeff_ex : ∀ ℓ : Fin d, ∃ c : F × F, ∀ u ∈ X₀ \ A,
        α (insert u A) (ξ ℓ) = c.1 * α (insert u A) (v (j₁ A')) + c.2 * α (insert u A) (v (j₂ A')) := by
      intro ℓ
      rcases hproj A hAsub hAcard (j₁ A') (hj₁ A') (j₂ A') (hj₂ A') (hne A') (ξ ℓ) with ⟨c₁, c₂, hc⟩
      exact ⟨(c₁, c₂), hc⟩
    choose c hc using hcoeff_ex
    rcases prod_linear_combo_exists_coeffs (fun ℓ => (c ℓ).1) (fun ℓ => (c ℓ).2) with ⟨coeff, hpoly⟩
    have hrew : ∀ u ∈ X₀ \ A,
        (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) =
          ∑ t : Fin (d + 1), coeff t *
            (α (insert u A) (v (j₁ A'))) ^ t.val * (α (insert u A) (v (j₂ A'))) ^ (d - t.val) := by
      intro u hu
      have h1 : (∏ ℓ : Fin d, α (insert u A) (ξ ℓ)) =
          ∏ ℓ : Fin d, ((c ℓ).1 * α (insert u A) (v (j₁ A')) + (c ℓ).2 * α (insert u A) (v (j₂ A'))) :=
        Finset.prod_congr rfl fun ℓ _ => hc ℓ u hu
      rw [h1, hpoly]
    calc ∑ u ∈ X₀ \ A, evalRSubsetOn y (insert u A) * (∏ ℓ : Fin d, α (insert u A) (ξ ℓ))
        = ∑ u ∈ X₀ \ A, evalRSubsetOn y (insert u A) *
            (∑ t : Fin (d + 1), coeff t *
              (α (insert u A) (v (j₁ A'))) ^ t.val * (α (insert u A) (v (j₂ A'))) ^ (d - t.val)) :=
          Finset.sum_congr rfl fun u hu => by rw [hrew u hu]
      _ = ∑ t : Fin (d + 1), coeff t *
            (arcStarConstraintMap d r X₀ v α j₁ j₂ y A' t) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [arcStarConstraintMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ t : Fin (d + 1), coeff t * 0 := by
          refine Finset.sum_congr rfl fun t _ => by rw [hker A' t]
      _ = 0 := by simp
  · intro hy A' t
    rcases mem_powersetCard.mp A'.2 with ⟨hAsub, hAcard⟩
    let ξ : Fin d → (Fin (r + 1) → F) := fun ℓ =>
      if ℓ.val < t.val then v (j₁ A') else v (j₂ A')
    have hstar := hy A'.val hAsub hAcard ξ
    convert hstar using 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_assoc]
    congr 1
    -- Show `(α u (v j₁))^t * (α u (v j₂))^(d - t) = ∏ ℓ : Fin d, α u (ξ ℓ)`
    have hsplit : (∏ ℓ : Fin d, α (insert u A'.val) (ξ ℓ)) =
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d => ℓ.val < t.val), α (insert u A'.val) (v (j₁ A'))) *
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ : Fin d => ¬ ℓ.val < t.val), α (insert u A'.val) (v (j₂ A'))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ℓ : Fin d => ℓ.val < t.val)]
      congr 1
      · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        simp only [ξ, (mem_filter.mp hℓ).2, ↓reduceIte]
      · refine Finset.prod_congr rfl fun ℓ hℓ => ?_
        simp only [ξ, (mem_filter.mp hℓ).2, ↓reduceIte]
    rw [hsplit, Finset.prod_const, Finset.prod_const]
    have hcard1 : (Finset.univ.filter (fun ℓ : Fin d => ℓ.val < t.val)).card = t.val := by
      have hle : t.val ≤ d := Nat.lt_succ_iff.mp t.isLt
      have hbij : (Finset.univ.filter (fun ℓ : Fin d => ℓ.val < t.val)).card = (Finset.range t.val).card := by
        refine Finset.card_nbij (fun ℓ => ℓ.val) ?_ ?_ ?_
        · intro ℓ hℓ; exact mem_range.mpr (mem_filter.mp hℓ).2
        · intro a _ b _ h; exact Fin.ext h
        · intro n hn
          have hn' : n < t.val := mem_range.mp hn
          exact ⟨⟨n, lt_of_lt_of_le hn' hle⟩, mem_filter.mpr ⟨mem_univ _, hn'⟩, rfl⟩
      rw [hbij, card_range]
    have hcard2 : (Finset.univ.filter (fun ℓ : Fin d => ¬ ℓ.val < t.val)).card = d - t.val := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
        (p := fun ℓ : Fin d => ℓ.val < t.val)
      rw [hcard1, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [hcard1, hcard2]

/-- **Universal Syzygy Rank-Nullity Lower Bound (General Linear Algebra)**:
    If `f : V →ₗ[F] E` is a linear map between finite-dimensional spaces and `W ≤ Module.Dual F E`
    is ANY subspace of linear functionals annihilating `LinearMap.range f` (i.e. syzygies), then
    `finrank F (LinearMap.ker f) + finrank F E ≥ finrank F V + finrank F W`. -/
theorem finrank_ker_add_finrank_codomain_ge_of_dual_syzygy
    {V E : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (f : V →ₗ[F] E) (W : Submodule F (Module.Dual F E))
    (hsyz : ∀ φ ∈ W, ∀ y : V, φ (f y) = 0) :
    Module.finrank F (LinearMap.ker f) + Module.finrank F E ≥
      Module.finrank F V + Module.finrank F W := by
  -- Restriction map `res : Module.Dual F E →ₗ[F] Module.Dual F (LinearMap.range f)`
  let res : Module.Dual F E →ₗ[F] Module.Dual F (LinearMap.range f) :=
    (LinearMap.range f).subtype.dualMap
  have hWle : W ≤ LinearMap.ker res := by
    intro φ hφ
    rw [LinearMap.mem_ker]
    ext ⟨e, he⟩
    rcases he with ⟨y, rfl⟩
    exact hsyz φ hφ y
  have hle_ker : Module.finrank F W ≤ Module.finrank F (LinearMap.ker res) :=
    Submodule.finrank_mono hWle
  -- `res = subtype.dualMap` is surjective since `subtype` is injective
  have hres_surj : Function.Surjective res :=
    LinearMap.dualMap_surjective_of_injective Subtype.val_injective
  have hrange_eq : Module.finrank F (LinearMap.range res) = Module.finrank F (LinearMap.range f) := by
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Subspace.dual_finrank_eq]
  have hrn_res := LinearMap.finrank_range_add_finrank_ker res
  have hdual_E : Module.finrank F (Module.Dual F E) = Module.finrank F E := Subspace.dual_finrank_eq
  rw [hrange_eq, hdual_E] at hrn_res
  have hrn_f := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- **Exact Star-Tensor Syzygy Lower Bound**:
    For any MDS arc satisfying `hproj` and any subspace `W` of dual syzygies annihilating
    `arcStarConstraintMap d r X₀ v α j₁ j₂`,
    `finrank F (ArcStarSubspace d r X₀ α) + (d + 1) * C(X₀.card, r - 1) ≥ C(X₀.card, r) + finrank F W`. -/
theorem arcStar_finrank_ge_of_dual_syzygy {d r : ℕ} {X₀ : Finset X}
    {v : X → (Fin (r + 1) → F)}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {j₁ j₂ : Rm1SubsetOn X₀ r → X}
    (hj₁ : ∀ A, j₁ A ∈ X₀ \ A.val) (hj₂ : ∀ A, j₂ A ∈ X₀ \ A.val)
    (hne : ∀ A, j₁ A ≠ j₂ A)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ p₁ ∈ X₀ \ A, ∀ p₂ ∈ X₀ \ A, p₁ ≠ p₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ u ∈ X₀ \ A,
        α (insert u A) w = c₁ * α (insert u A) (v p₁) + c₂ * α (insert u A) (v p₂))
    (W : Submodule F (Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F)))
    (hsyz : ∀ φ ∈ W, ∀ y : RSubsetOn X₀ r → F, φ (arcStarConstraintMap d r X₀ v α j₁ j₂ y) = 0) :
    Module.finrank F (ArcStarSubspace d r X₀ α) + (d + 1) * Nat.choose X₀.card (r - 1) ≥
      Nat.choose X₀.card r + Module.finrank F W := by
  have hge := finrank_ker_add_finrank_codomain_ge_of_dual_syzygy
    (arcStarConstraintMap d r X₀ v α j₁ j₂) W hsyz
  rw [ker_arcStarConstraintMap_eq hj₁ hj₂ hne hproj] at hge
  have hdom : Module.finrank F (RSubsetOn X₀ r → F) = Nat.choose X₀.card r := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
        Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard]
  have hcod : Module.finrank F (Rm1SubsetOn X₀ r → Fin (d + 1) → F) =
      (d + 1) * Nat.choose X₀.card (r - 1) := by
    rw [Module.finrank_pi_fintype]
    have hinner : ∀ _A : Rm1SubsetOn X₀ r, Module.finrank F (Fin (d + 1) → F) = d + 1 := fun _ => by
      rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, Module.finrank_self, mul_one,
          Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl (fun A _ => hinner A), Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, mul_comm]
  rw [hdom, hcod] at hge
  exact hge

/-- **Exact Johnson Sequence Rank Theorem**:
    Given an exact sequence `0 → Qprev →[g] Qcur →[h] Syz` of finite-dimensional `F`-vector spaces
    (meaning `g` is injective and `LinearMap.ker h = LinearMap.range g`),
    `finrank F (LinearMap.range h) + finrank F Qprev = finrank F Qcur`. -/
theorem johnson_exact_seq_rank_eq
    {Qprev Qcur Syz : Type*}
    [AddCommGroup Qprev] [Module F Qprev] [FiniteDimensional F Qprev]
    [AddCommGroup Qcur] [Module F Qcur] [FiniteDimensional F Qcur]
    [AddCommGroup Syz] [Module F Syz] [FiniteDimensional F Syz]
    (g : Qprev →ₗ[F] Qcur) (h : Qcur →ₗ[F] Syz)
    (hg_inj : Function.Injective g)
    (hexact : LinearMap.ker h = LinearMap.range g) :
    Module.finrank F (LinearMap.range h) + Module.finrank F Qprev = Module.finrank F Qcur := by
  have hrn_h := LinearMap.finrank_range_add_finrank_ker h
  have hrn_g := LinearMap.finrank_range_add_finrank_ker g
  have hker_g : Module.finrank F (LinearMap.ker g) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hg_inj, finrank_bot]
  rw [hexact] at hrn_h
  omega

/-- **Exact Mixed Johnson–Schur Star-Tensor Dimension Lower Bound**:
    Combining `arcStar_finrank_ge_of_dual_syzygy` with `johnson_exact_seq_rank_eq`:
    if the `k`-th Johnson lift `h : Qcur →ₗ[F] Dual(E)` has exact kernel `range g`
    with `finrank Qcur = C(r + d - k, d) * C(N, k)` and
    `finrank Qprev = C(r + d + 1 - k, d) * C(N, k - 1)`, then
    `finrank S_d + (d + 1) * C(N, r - 1) + C(r + d + 1 - k, d) * C(N, k - 1) ≥ C(N, r) + C(r + d - k, d) * C(N, k)`. -/
theorem arcStar_finrank_ge_of_johnson_exact_seq {d r k : ℕ} {X₀ : Finset X}
    {v : X → (Fin (r + 1) → F)}
    {α : Finset X → (Fin (r + 1) → F) →ₗ[F] F}
    {j₁ j₂ : Rm1SubsetOn X₀ r → X}
    (hj₁ : ∀ A, j₁ A ∈ X₀ \ A.val) (hj₂ : ∀ A, j₂ A ∈ X₀ \ A.val)
    (hne : ∀ A, j₁ A ≠ j₂ A)
    (hproj : ∀ A ⊆ X₀, A.card = r - 1 → ∀ p₁ ∈ X₀ \ A, ∀ p₂ ∈ X₀ \ A, p₁ ≠ p₂ →
      ∀ w : Fin (r + 1) → F, ∃ c₁ c₂ : F, ∀ u ∈ X₀ \ A,
        α (insert u A) w = c₁ * α (insert u A) (v p₁) + c₂ * α (insert u A) (v p₂))
    {Qprev Qcur : Type*}
    [AddCommGroup Qprev] [Module F Qprev] [FiniteDimensional F Qprev]
    [AddCommGroup Qcur] [Module F Qcur] [FiniteDimensional F Qcur]
    (g : Qprev →ₗ[F] Qcur)
    (h : Qcur →ₗ[F] Module.Dual F (Rm1SubsetOn X₀ r → Fin (d + 1) → F))
    (hg_inj : Function.Injective g)
    (hexact : LinearMap.ker h = LinearMap.range g)
    (hsyz : ∀ q : Qcur, ∀ y : RSubsetOn X₀ r → F,
      h q (arcStarConstraintMap d r X₀ v α j₁ j₂ y) = 0)
    (hdim_cur : Module.finrank F Qcur = Nat.choose (r + d - k) d * Nat.choose X₀.card k)
    (hdim_prev : Module.finrank F Qprev = Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1)) :
    Module.finrank F (ArcStarSubspace d r X₀ α) +
      (d + 1) * Nat.choose X₀.card (r - 1) +
      Nat.choose (r + d + 1 - k) d * Nat.choose X₀.card (k - 1) ≥
      Nat.choose X₀.card r + Nat.choose (r + d - k) d * Nat.choose X₀.card k := by
  have hge := arcStar_finrank_ge_of_dual_syzygy hj₁ hj₂ hne hproj (LinearMap.range h)
    (by
      intro φ hφ y
      rcases hφ with ⟨q, rfl⟩
      exact hsyz q y)
  have hrk := johnson_exact_seq_rank_eq g h hg_inj hexact
  rw [hdim_cur, hdim_prev] at hrk
  omega

end ExactRankLowerBound


/-! ### Section 3: Universal Characteristic-2 All-Tiers Binomial-Shift Unification -/

section UniversalChar2AllTiersUnification

/-- Signed unified mixed Johnson–Schur wild-syzygy tier formula:
    `Δ_ℤ(N, r, k, d) = C(r + d - k, d) * C(N, k) - C(r + d + 1 - k, d) * C(N, k - 1)`
    (with the second term equal to `0` when `k = 0`). -/
def deltaZ (N r k d : ℕ) : ℤ :=
  (Nat.choose (r + d - k) d : ℤ) * (Nat.choose N k : ℤ) -
    if k = 0 then 0 else (Nat.choose (r + d + 1 - k) d : ℤ) * (Nat.choose N (k - 1) : ℤ)

/-- **Universal Binomial-Shift Alternating Sum Identity (All `r, d, N` with `d + 1 ≤ N`)**:
    `C(N - d - 1, r) = ∑ m ∈ range (r + 1), (-1)^(r - m) * C(r + d - m, d) * C(N, m)`.
    Proved by clean induction on `d` using Pascal's identity! -/
theorem binomial_shift_alternating_sum :
    ∀ (d r N : ℕ), d + 1 ≤ N →
      (Nat.choose (N - (d + 1)) r : ℤ) =
        ∑ m ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - m) * (Nat.choose (r + d - m) d : ℤ) * (Nat.choose N m : ℤ) := by
  intro d
  induction d with
  | zero =>
    -- Base case `d = 0`: `C(N - 1, r) = ∑_{m=0}^r (-1)^{r-m} C(N, m)`
    intro r
    induction r with
    | zero =>
      intro N _
      simp
    | succ r ih =>
      intro N hN
      have hpascal : (Nat.choose (N - 1) (r + 1) : ℤ) + (Nat.choose (N - 1) r : ℤ) =
          (Nat.choose N (r + 1) : ℤ) := by
        have h1 : N - 1 + 1 = N := by omega
        have h2 := Nat.choose_succ_succ (N - 1) r
        simp only [Nat.succ_eq_add_one, h1] at h2
        omega
      rw [Finset.sum_range_succ]
      simp only [Nat.add_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, mul_one]
      have hsum_neg : ∑ m ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r + 1 - m) * (Nat.choose N m : ℤ) =
          -(∑ m ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r - m) * (Nat.choose N m : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : r + 1 - m = (r - m) + 1 := by omega
        rw [hexp, pow_succ]; ring
      have hih := ih N hN
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hih
      rw [hsum_neg, ← hih]
      linarith
  | succ d ih =>
    -- Inductive step `d → d + 1`: apply `d = 0` to `N - (d + 1)` and swap sums!
    intro r N hN
    -- By Pascal on `N - (d + 2)`: `C(N - (d+2), r) = ∑_{j=0}^r (-1)^{r-j} C(N - (d+1), j)`
    have hstep : (Nat.choose (N - (d + 2)) r : ℤ) =
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - j) * (Nat.choose (N - (d + 1)) j : ℤ) := by
      have h0 : (Nat.choose ((N - (d + 1)) - 1) r : ℤ) =
          ∑ j ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (r - j) * (Nat.choose (r + 0 - j) 0 : ℤ) * (Nat.choose (N - (d + 1)) j : ℤ) := by
        -- Prove directly by induction on r (same as d=0 case)
        have hbase : ∀ (r' M : ℕ), 1 ≤ M →
            (Nat.choose (M - 1) r' : ℤ) =
              ∑ j ∈ Finset.range (r' + 1), (-1 : ℤ) ^ (r' - j) * (Nat.choose M j : ℤ) := by
          intro r'
          induction r' with
          | zero => intro M _; simp
          | succ r' ihr =>
            intro M hM
            have hpascal : (Nat.choose (M - 1) (r' + 1) : ℤ) + (Nat.choose (M - 1) r' : ℤ) =
                (Nat.choose M (r' + 1) : ℤ) := by
              have h1 : M - 1 + 1 = M := by omega
              have h2 := Nat.choose_succ_succ (M - 1) r'
              simp only [Nat.succ_eq_add_one, h1] at h2
              omega
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
            have hneg : ∑ j ∈ Finset.range (r' + 1), (-1 : ℤ) ^ (r' + 1 - j) * (Nat.choose M j : ℤ) =
                -(∑ j ∈ Finset.range (r' + 1), (-1 : ℤ) ^ (r' - j) * (Nat.choose M j : ℤ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjr : j ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hexp : r' + 1 - j = (r' - j) + 1 := by omega
              rw [hexp, pow_succ]; ring
            rw [hneg, ← ihr M hM]; linarith
        simpa using hbase r (N - (d + 1)) (by omega)
      have hsub : (N - (d + 1)) - 1 = N - (d + 2) := by omega
      rw [hsub] at h0
      simpa using h0
    rw [hstep]
    -- Substitute `ih j N` for each `j ≤ r`
    have hsub_ih : ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - j) * (Nat.choose (N - (d + 1)) j : ℤ) =
        ∑ j ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (r - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j N (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hexp : (r - j) + (j - m) = r - m := by omega
      calc (-1 : ℤ) ^ (r - j) * ((-1 : ℤ) ^ (j - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ))
          = ((-1 : ℤ) ^ (r - j) * (-1 : ℤ) ^ (j - m)) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) := by ring
        _ = (-1 : ℤ) ^ ((r - j) + (j - m)) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) := by rw [← pow_add]
        _ = (-1 : ℤ) ^ (r - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) := by rw [hexp]
    rw [hsub_ih]
    -- Swap sums: `∑_{j=0}^r ∑_{m=0}^j = ∑_{m=0}^r ∑_{j=m}^r`
    have hswap :
        ∑ j ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (r - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) =
        ∑ m ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (r - m) *
            (∑ j ∈ Finset.Ico m (r + 1), (Nat.choose (j + d - m) d : ℤ)) *
            (Nat.choose N m : ℤ) := by
      have h1 : ∀ j ∈ Finset.range (r + 1),
          ∑ m ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (r - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ) =
          ∑ m ∈ Finset.range (r + 1),
            if m ≤ j then
              (-1 : ℤ) ^ (r - m) * (Nat.choose (j + d - m) d : ℤ) * (Nat.choose N m : ℤ)
            else 0 := by
        intro j hj
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (r + 1)).filter (fun j => m ≤ j) = Finset.Ico m (r + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt, Finset.mul_sum, Finset.sum_mul]
    rw [hswap]
    -- Apply hockey-stick identity: `∑_{j=m}^r C(j + d - m, d) = C(r + d + 1 - m, d + 1)`
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hhockey : (∑ j ∈ Finset.Ico m (r + 1), (Nat.choose (j + d - m) d : ℤ)) =
        (Nat.choose (r + (d + 1) - m) (d + 1) : ℤ) := by
      norm_cast
      have hreidx : ∑ j ∈ Finset.Ico m (r + 1), Nat.choose (j + d - m) d =
          ∑ t ∈ Finset.range (r - m + 1), Nat.choose (t + d) d := by
        refine Finset.sum_nbij (fun j => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at h; omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_range] at ht
          refine ⟨t + m, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
      rw [hreidx]
      -- Standard hockey-stick by induction on `K = r - m`
      have hhs : ∀ K : ℕ, ∑ t ∈ Finset.range (K + 1), Nat.choose (t + d) d =
          Nat.choose (K + d + 1) (d + 1) := by
        intro K
        induction K with
        | zero => simp
        | succ K ihK =>
          rw [Finset.sum_range_succ, ihK]
          have h2 : K + 1 + d = K + d + 1 := by omega
          have h1 : K + 1 + d + 1 = (K + d + 1) + 1 := by omega
          have hp := Nat.choose_succ_succ (K + d + 1) d
          simp only [Nat.succ_eq_add_one] at hp
          rw [h1, h2]
          omega
      rw [hhs (r - m)]
      congr 1; omega
    rw [hhockey]

/-- Helper: pairing consecutive terms of an alternating sum `∑_{m=0}^{n} (-1)^{n-m} f m`
    into pairs `f(n - 2j) - f(n - 2j - 1)`. -/
private lemma alternating_sum_eq_sum_pairs (f : ℕ → ℤ) :
    ∀ n : ℕ,
      (∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * f m) =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (f (n - 2 * j) - if n - 2 * j = 0 then 0 else f (n - 2 * j - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp [Finset.sum_range_succ]; ring
    | n + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrem : ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 2 - m) * f m =
          ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * f m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : n + 2 - m = (n - m) + 2 := by omega
        rw [hexp, pow_add]; norm_num
      rw [hrem, ih n (by omega)]
      have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
      conv_rhs => rw [hdiv, Finset.sum_range_succ']
      simp only [mul_zero, Nat.sub_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
      have htop : (-1 : ℤ) ^ (n + 2 - (n + 1)) * f (n + 1) = -f (n + 1) := by
        have h1 : n + 2 - (n + 1) = 1 := by omega
        rw [h1, pow_one]; ring
      rw [htop]
      have hshift : ∑ j ∈ Finset.range (n / 2 + 1),
          (f (n + 2 - 2 * (j + 1)) -
            if n + 2 - 2 * (j + 1) = 0 then 0 else f (n + 2 - 2 * (j + 1) - 1)) =
          ∑ j ∈ Finset.range (n / 2 + 1),
            (f (n - 2 * j) - if n - 2 * j = 0 then 0 else f (n - 2 * j - 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
        rw [hsub]
      have hsub1 : n + 2 - 1 = n + 1 := by omega
      rw [hshift, hsub1]
      ring

/-- **Universal Characteristic-2 All-Tiers Unification Theorem (ALL `r ≥ 2`, ALL `d ≥ 1`, ALL `N ≥ d + 1`)**:
    The characteristic-2 G7 saturation bound `C(N - d - 1, r)` is IDENTICALLY equal to
    the tame baseline `C(N, r) - (d + 1) * C(N, r - 1)` PLUS the sum of ALL characteristic-2
    mixed Johnson–Schur wild-syzygy tiers `deltaZ N r (r - 2 - 2 * j) d`:
    `C(N - d - 1, r) = C(N, r) - (d + 1) * C(N, r - 1) + ∑_{j=0}^{(r-2)/2} Δ_ℤ(N, r, r - 2 - 2j, d)`. -/
theorem char2_all_tiers_eq_G7 {r d N : ℕ} (hr2 : 2 ≤ r) (hN : d + 1 ≤ N) :
    (Nat.choose (N - (d + 1)) r : ℤ) =
      (Nat.choose N r : ℤ) - ((d + 1 : ℕ) : ℤ) * (Nat.choose N (r - 1) : ℤ) +
        ∑ j ∈ Finset.range ((r - 2) / 2 + 1), deltaZ N r (r - 2 - 2 * j) d := by
  rw [binomial_shift_alternating_sum d r N hN]
  let f : ℕ → ℤ := fun m => (Nat.choose (r + d - m) d : ℤ) * (Nat.choose N m : ℤ)
  have hsum : ∑ m ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ (r - m) * (Nat.choose (r + d - m) d : ℤ) * (Nat.choose N m : ℤ) =
      ∑ m ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - m) * f m := by
    refine Finset.sum_congr rfl fun m _ => by dsimp only [f]; ring
  rw [hsum, alternating_sum_eq_sum_pairs f r]
  have hdiv : r / 2 + 1 = ((r - 2) / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ']
  have hr0 : r ≠ 0 := by omega
  simp only [mul_zero, Nat.sub_zero, hr0, ↓reduceIte]
  have hf_r : f r = (Nat.choose N r : ℤ) := by
    dsimp only [f]
    have h1 : r + d - r = d := by omega
    rw [h1, Nat.choose_self]; simp
  have hf_r1 : f (r - 1) = ((d + 1 : ℕ) : ℤ) * (Nat.choose N (r - 1) : ℤ) := by
    dsimp only [f]
    have h1 : r + d - (r - 1) = d + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
  rw [hf_r, hf_r1]
  have htail : ∑ j ∈ Finset.range ((r - 2) / 2 + 1),
      (f (r - 2 * (j + 1)) - if r - 2 * (j + 1) = 0 then 0 else f (r - 2 * (j + 1) - 1)) =
      ∑ j ∈ Finset.range ((r - 2) / 2 + 1), deltaZ N r (r - 2 - 2 * j) d := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : r - 2 * (j + 1) = r - 2 - 2 * j := by omega
    rw [hk]
    dsimp only [deltaZ, f]
    split_ifs with h0
    · rfl
    · have h1 : r + d - (r - 2 - 2 * j - 1) = r + d + 1 - (r - 2 - 2 * j) := by omega
      rw [h1]
  rw [htail]
  ring

end UniversalChar2AllTiersUnification


/-! ### Section 4: Concrete Verified Higher-Degree & `k ≥ 2` Specialization Identities -/

section ConcreteSpecializations

/-- Exact closed form for `r = 4, p = 3, k = 1, d = 2`: `Δ_ℤ(N, 4, 1, 2) = 10 * N - 15`. -/
theorem deltaZ_r4_k1_d2 (N : ℕ) : deltaZ N 4 1 2 = 10 * (N : ℤ) - 15 := by
  simp only [deltaZ, one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  norm_num [Nat.choose]

/-- Exact closed form for `r = 4, p = 3, k = 1, d = 3`: `Δ_ℤ(N, 4, 1, 3) = 20 * N - 35`. -/
theorem deltaZ_r4_k1_d3 (N : ℕ) : deltaZ N 4 1 3 = 20 * (N : ℤ) - 35 := by
  simp only [deltaZ, one_ne_zero, ↓reduceIte, Nat.choose_one_right, Nat.sub_self,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  norm_num [Nat.choose]

/-- Exact closed form for `r = 5, p = 3, k = 2, d = 1`: `Δ_ℤ(N, 5, 2, 1) = 4 * C(N, 2) - 5 * N`. -/
theorem deltaZ_r5_k2_d1 (N : ℕ) :
    deltaZ N 5 2 1 = 4 * (Nat.choose N 2 : ℤ) - 5 * (N : ℤ) := by
  simp only [deltaZ, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.choose_one_right]
  norm_num [Nat.choose]

/-- Exact closed form for `r = 5, p = 3, k = 2, d = 2`: `Δ_ℤ(N, 5, 2, 2) = 10 * C(N, 2) - 15 * N`. -/
theorem deltaZ_r5_k2_d2 (N : ℕ) :
    deltaZ N 5 2 2 = 10 * (Nat.choose N 2 : ℤ) - 15 * (N : ℤ) := by
  simp only [deltaZ, OfNat.ofNat_ne_zero, ↓reduceIte]
  norm_num [Nat.choose]

/-- Sniper-hit arithmetic witness at `(N = 14, r = 4, p = 3, k = 1, d = 2)`:
    `C(14, 4) - 3 * C(14, 3) + Δ_ℤ(14, 4, 1, 2) = 34` (tame = 0, char 3 = 34). -/
theorem sniper_witness_r4_k1_d2_N14 :
    (Nat.choose 14 4 : ℤ) - 3 * (Nat.choose 14 3 : ℤ) + deltaZ 14 4 1 2 = 34 := by
  decide

/-- Sniper-hit arithmetic witness at `(N = 13, r = 5, p = 3, k = 2, d = 1)`:
    `C(13, 5) - 2 * C(13, 4) + Δ_ℤ(13, 5, 2, 1) = 104` (tame = 21, char 3 = 104). -/
theorem sniper_witness_r5_k2_d1_N13 :
    (Nat.choose 13 5 : ℤ) - 2 * (Nat.choose 13 4 : ℤ) + deltaZ 13 5 2 1 = 104 := by
  decide

end ConcreteSpecializations

end FiniteFieldFermat.Stage7
