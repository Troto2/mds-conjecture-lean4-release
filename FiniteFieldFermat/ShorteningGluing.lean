import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# `FiniteFieldFermat.ShorteningGluing`: Two-Shortening GRS Gluing & Genus-1 2-Torsion MDS Obstruction

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Establishes two complementary algebraic bridges toward Segre's general finite-field MDS conjecture:

1. **Part 1 — Finite Abelian Group 2-Torsion Subset-Sum Obstruction (Genus-1 / Elliptic AG Codes)**:
   In any finite additive abelian group `G` with `2`-torsion size `|{z ∈ G | z + z = 0}| ≤ 4`
   (in particular `E(𝔽_q)` for any elliptic curve over any finite field `𝔽_q`), any subset
   `A ⊆ G` of size `n` with `k ≥ 2` and `2 * (n - k + 2) ≥ |G| + 5` realizes **every**
   `t ∈ G` as a sum of `k` pairwise distinct elements of `A`. Consequently, no elliptic AG
   code of length `n = q + 2` over `𝔽_q` with `3 ≤ k ≤ q / 2 - √q + 1` can be MDS.

2. **Part 2 — Arbitrary-Field Two-Shortening GRS Gluing Theorem (Genus-0)**:
   Over any field `K`, let `C ≤ (ι → K)` be a `k`-dimensional code (`k ≥ 4`, `|ι| ≥ k + 2`)
   with minimum Hamming weight `≥ 3` (automatic for MDS codes with `n ≥ k + 2`). If two
   distinct 1-point shortenings `C_i = {v ∈ C | v i = 0}` and `C_j = {v ∈ C | v j = 0}`
   are GRS codes on `ι \ {i}` and `ι \ {j}` whose evaluation maps align on `S = ι \ {i, j}`
   (as guaranteed up to `PGL_2(K)` by the `(k - 2)`-dimensional intersection `C_i ∩ C_j`),
   then:
   - the missing evaluation points cannot collide (`β_i ≠ α_j`, ruled out by `d(C) ≥ 3`), and
   - `C = C_i + C_j` glues into a global GRS code on **all** of `ι` with injective evaluation
     map `α_ext : ι ↪ K`.
-/

namespace FiniteFieldFermat.ShorteningGluing

/-! ### Part 1: 2-Torsion Pigeonhole Subset-Sum Theorem (Elliptic MDS Obstruction) -/

/-- The number of solutions `x ∈ T` to `x + x = t` is at most the `2`-torsion cardinality
    `|{z ∈ G | z + z = 0}|`. -/
lemma card_double_eq_le_twoTorsion {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (t : G) :
    (T.filter fun x => x + x = t).card ≤ (Finset.univ.filter fun z : G => z + z = 0).card := by
  by_cases hne : (T.filter fun x => x + x = t).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hx₀_eq : x₀ + x₀ = t := (Finset.mem_filter.mp hx₀).2
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      have hx_eq : x + x = t := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc (x - x₀) + (x - x₀) = (x + x) - (x₀ + x₀) := by abel
        _ = t - t := by rw [hx_eq, hx₀_eq]
        _ = 0 := sub_self t
    · intro x _ y _ hxy
      exact sub_left_inj.mp hxy
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Two-Element Distinct Sum by 2-Torsion Pigeonhole**:
    In any finite abelian group `G` with `|G[2]| ≤ 4`, if `A' ⊆ G` satisfies
    `2 * |A'| ≥ |G| + 5`, then every `t ∈ G` is the sum of two **distinct** elements of `A'`. -/
theorem exists_distinct_pair_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ 4)
    (A' : Finset G) (t : G) (hcard : Fintype.card G + 5 ≤ 2 * A'.card) :
    ∃ x ∈ A', ∃ y ∈ A', x ≠ y ∧ x + y = t := by
  let B' := A'.image (fun x => t - x)
  have hB'_card : B'.card = A'.card := by
    refine Finset.card_image_of_injective A' fun a b hab => ?_
    exact sub_right_inj.mp hab
  let T := A' ∩ B'
  have hT_ge : 5 ≤ T.card := by
    have hunion : (A' ∪ B').card ≤ Fintype.card G := Finset.card_le_univ _
    have hiu := Finset.card_inter_add_card_union A' B'
    rw [hB'_card] at hiu
    change (A' ∩ B').card ≥ 5
    omega
  let Teq := T.filter fun x => x + x = t
  have hTeq_le : Teq.card ≤ 4 := le_trans (card_double_eq_le_twoTorsion T t) h2tor
  have hdiff_pos : 0 < (T \ Teq).card := by
    have hsub : Teq ⊆ T := Finset.filter_subset _ _
    have hsd : (T \ Teq).card = T.card - Teq.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hx
  have hxT : x ∈ T := hx.1
  have hx_neq : x + x ≠ t := by
    intro hxx
    exact hx.2 (Finset.mem_filter.mpr ⟨hxT, hxx⟩)
  rw [Finset.mem_inter] at hxT
  have hxA : x ∈ A' := hxT.1
  obtain ⟨y, hyA, hy_eq⟩ := Finset.mem_image.mp hxT.2
  refine ⟨x, hxA, y, hyA, ?_, ?_⟩
  · intro hxy
    subst hxy
    apply hx_neq
    have := eq_sub_iff_add_eq.mp hy_eq.symm
    exact this
  · exact eq_sub_iff_add_eq.mp hy_eq.symm

/-- **Main Theorem (Genus-1 / Elliptic 2-Torsion Subset-Sum Obstruction)**:
    In any finite additive abelian group `G` with `|G[2]| ≤ 4` (in particular `E(𝔽_q)` for any
    elliptic curve `E / 𝔽_q`), if `A ⊆ G` has size `n` and `k ≥ 2` satisfies
    `2 * (n - k + 2) ≥ |G| + 5` (and `k - 2 ≤ n`), then **every** `t ∈ G` is the sum of
    `k` pairwise distinct elements of `A` (`∃ B ⊆ A, B.card = k ∧ ∑ b ∈ B, b = t`). -/
theorem abelian_group_2torsion_subset_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ 4)
    (A : Finset G) (k : ℕ) (hk : 2 ≤ k) (hkn : k - 2 ≤ A.card)
    (hbound : Fintype.card G + 5 ≤ 2 * (A.card - (k - 2))) (t : G) :
    ∃ B ⊆ A, B.card = k ∧ (∑ b ∈ B, b) = t := by
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq hkn
  let A' := A \ B₀
  have hA'_card : A'.card = A.card - (k - 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀_sub, hB₀_card]
  have hA'_bound : Fintype.card G + 5 ≤ 2 * A'.card := by
    rw [hA'_card]; exact hbound
  let t' := t - ∑ b ∈ B₀, b
  obtain ⟨x, hxA', y, hyA', hxy, hsum_xy⟩ :=
    exists_distinct_pair_sum h2tor A' t' hA'_bound
  have hxA : x ∈ A := (Finset.mem_sdiff.mp hxA').1
  have hxB₀ : x ∉ B₀ := (Finset.mem_sdiff.mp hxA').2
  have hyA : y ∈ A := (Finset.mem_sdiff.mp hyA').1
  have hyB₀ : y ∉ B₀ := (Finset.mem_sdiff.mp hyA').2
  refine ⟨insert x (insert y B₀), ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hzB₀
    · exact hxA
    · exact hyA
    · exact hB₀_sub hzB₀
  · have hx_not : x ∉ insert y B₀ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hxy, hxB₀⟩
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hyB₀, hB₀_card]
    omega
  · have hx_not : x ∉ insert y B₀ := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hxy, hxB₀⟩
    rw [Finset.sum_insert hx_not, Finset.sum_insert hyB₀]
    calc x + (y + ∑ b ∈ B₀, b) = (x + y) + ∑ b ∈ B₀, b := by abel
      _ = t' + ∑ b ∈ B₀, b := by rw [hsum_xy]
      _ = t := sub_add_cancel t _

/-- **Explicit `n = q + 2` Hasse–Weil Corollary**:
    If `|G| ≤ q + 1 + 2 * s` (the Hasse–Weil bound `s = ⌊√q⌋`), `A.card = q + 2`,
    and `2 ≤ k` satisfies `2 * k + 2 * s ≤ q + 2` (i.e., `k ≤ q/2 - √q + 1`), then
    every `t ∈ G` is a `k`-subset sum of `A` — ruling out `[q + 2, k]_q` elliptic MDS codes. -/
theorem elliptic_mds_q_plus_2_obstruction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h2tor : (Finset.univ.filter fun z : G => z + z = 0).card ≤ 4)
    (q s k : ℕ) (hHW : Fintype.card G ≤ q + 1 + 2 * s)
    (A : Finset G) (hn : A.card = q + 2)
    (hk : 2 ≤ k) (hk_le : 2 * k + 2 * s ≤ q + 2) (t : G) :
    ∃ B ⊆ A, B.card = k ∧ (∑ b ∈ B, b) = t := by
  refine abelian_group_2torsion_subset_sum h2tor A k hk (by omega) ?_ t
  omega

/-! ### Part 2: Arbitrary-Field Two-Shortening GRS Gluing Theorem (Genus-0) -/

/-- A GRS evaluation space of dimension `d` with scaling `u : ι → K` and evaluation map
    `α : ι → K`. -/
def grsSpace {K ι : Type*} [Field K] (d : ℕ) (u α : ι → K) : Submodule K (ι → K) :=
  Submodule.span K (Set.range fun m : Fin d => fun a => u a * (α a) ^ m.1)

/-- Polynomial characterization of `grsSpace d u α`: `v ∈ grsSpace d u α` iff there exists
    `f : Polynomial K` with `f.natDegree < d` (or `f = 0`) such that `v a = u a * f.eval (α a)`. -/
lemma mem_grsSpace_iff {K ι : Type*} [Field K] (d : ℕ) (u α : ι → K) (v : ι → K) :
    v ∈ grsSpace d u α ↔
      ∃ f : Polynomial K, (f = 0 ∨ f.natDegree < d) ∧ ∀ a : ι, v a = u a * f.eval (α a) := by
  constructor
  · intro hv
    unfold grsSpace at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      refine ⟨Polynomial.X ^ m.1, Or.inr ?_, fun a => by simp⟩
      simp
    · exact ⟨0, Or.inl rfl, fun a => by simp⟩
    · rintro x y _ _ ⟨f, hf, hxf⟩ ⟨g, hg, hyg⟩
      refine ⟨f + g, ?_, fun a => by simp [hxf a, hyg a, mul_add]⟩
      by_cases hfg : f + g = 0
      · exact Or.inl hfg
      · right
        rcases hf with rfl | hfd
        · rcases hg with rfl | hgd
          · exact absurd (add_zero 0) hfg
          · simpa using hgd
        · rcases hg with rfl | hgd
          · simpa using hfd
          · exact lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (max_lt hfd hgd)
    · rintro c x _ ⟨f, hf, hxf⟩
      refine ⟨Polynomial.C c * f, ?_, fun a => by simp [hxf a]; ring⟩
      by_cases hcf : Polynomial.C c * f = 0
      · exact Or.inl hcf
      · right
        rcases hf with rfl | hfd
        · simp at hcf
        · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le c f) hfd
  · rintro ⟨f, hf, hvf⟩
    have hfun : v = fun a => u a * f.eval (α a) := funext hvf
    rw [hfun]
    rcases hf with rfl | hfd
    · have h0 : (fun a : ι => u a * (0 : Polynomial K).eval (α a)) = 0 := by ext a; simp
      rw [h0]
      exact Submodule.zero_mem _
    · have hsum : (fun a => u a * f.eval (α a)) =
          ∑ m : Fin d, f.coeff m.1 • (fun a => u a * (α a) ^ m.1) := by
        ext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Polynomial.eval_eq_sum_range' hfd, Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun j => f.coeff j * (u a * α a ^ j)) d]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨m, rfl⟩

/-- If a polynomial `f` of degree `< |S|` vanishes on an injective image `α '' S`, then `f = 0`. -/
lemma poly_eq_zero_of_eval_zero_on_finset {K ι : Type*} [Field K] [DecidableEq K]
    (S : Finset ι) (α : ι → K) (hα : Set.InjOn α (S : Set ι))
    (f : Polynomial K) (hdeg : f.natDegree < S.card)
    (heval : ∀ r ∈ S, f.eval (α r) = 0) : f = 0 := by
  by_contra hf0
  have hsub : S.image α ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
    exact heval r hrS
  have hcard_img : (S.image α).card = S.card := Finset.card_image_of_injOn hα
  have hle1 : S.card ≤ f.roots.toFinset.card := by
    rw [← hcard_img]; exact Finset.card_le_card hsub
  have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have hle3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  omega

/-- **Main Theorem (Aligned Two-Shortening GRS Gluing Theorem, Arbitrary Field `K`)**:
    Let `C ≤ (ι → K)` be a `k`-dimensional code (`k ≥ 4`, `|ι| ≥ k + 2`) with minimum
    Hamming weight `≥ 3`. Suppose `i ≠ j ∈ ι` and the 1-point shortenings
    `C_i = {v ∈ C | v i = 0}` and `C_j = {v ∈ C | v j = 0}` are GRS codes on `ι \ {i}`
    and `ι \ {j}` of dimension `k - 1` whose evaluation maps agree on `S = ι \ {i, j}`
    (i.e. `β r = α r` for all `r ∈ S`, as achieved up to `PGL_2(K)` via `C_i ∩ C_j`).
    Then:
    1. `β i ≠ α j` (collision is ruled out by `d(C) ≥ 3`), so extending `α` by `α_ext i := β i`
       gives an **injective** evaluation map `α_ext : ι ↪ K` on all of `ι`;
    2. There exists a nowhere-zero scaling `u_ext : ι → K` such that
       `C = grsSpace k u_ext α_ext` — i.e., `C` itself is a global GRS code on all of `ι`! -/
theorem two_shortening_grs_gluing_aligned {K ι : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [DecidableEq ι]
    (C : Submodule K (ι → K)) (k : ℕ) (hk : 4 ≤ k)
    (hn : k + 2 ≤ Fintype.card ι)
    (hC_dim : Module.finrank K C = k)
    (hd3 : ∀ v ∈ C, v ≠ 0 → 3 ≤ (Finset.univ.filter fun a : ι => v a ≠ 0).card)
    (i j : ι) (hij : i ≠ j)
    -- Shortening `C_i` is GRS with scaling `U` (`U i = 0`, `U r ≠ 0` for `r ≠ i`) and `α`
    (U α : ι → K)
    (hUi : U i = 0) (hUnz : ∀ r, r ≠ i → U r ≠ 0)
    (hα_inj : Set.InjOn α {r : ι | r ≠ i})
    (hCi_eq : {v ∈ C | v i = 0} = (grsSpace (k - 1) U α : Set (ι → K)))
    -- Shortening `C_j` is GRS with scaling `W` (`W j = 0`, `W r ≠ 0` for `r ≠ j`) and `β`
    (W β : ι → K)
    (hWj : W j = 0) (hWnz : ∀ r, r ≠ j → W r ≠ 0)
    (hβ_inj : Set.InjOn β {r : ι | r ≠ j})
    (hCj_eq : {v ∈ C | v j = 0} = (grsSpace (k - 1) W β : Set (ι → K)))
    -- Evaluation maps aligned on `S = ι \ {i, j}`
    (halign : ∀ r, r ≠ i → r ≠ j → β r = α r) :
    β i ≠ α j ∧
    let α_ext : ι → K := Function.update α i (β i)
    Function.Injective α_ext ∧
    ∃ u_ext : ι → K, (∀ r, u_ext r ≠ 0) ∧ C = grsSpace k u_ext α_ext := by
  let S : Finset ι := (Finset.univ.erase i).erase j
  have hS_mem : ∀ r, r ∈ S ↔ r ≠ i ∧ r ≠ j := by
    intro r; simp [S, and_comm]
  have hS_card : S.card = Fintype.card ι - 2 := by
    have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hS_ge : k ≤ S.card := by omega
  have hα_S : Set.InjOn α (S : Set ι) := fun a ha b hb hab =>
    hα_inj (hS_mem a |>.mp ha).1 (hS_mem b |>.mp hb).1 hab

  -- Helper: membership in `C_i` / `C_j`
  have mem_Ci : ∀ v, (v ∈ C ∧ v i = 0) ↔ v ∈ grsSpace (k - 1) U α := by
    intro v
    have := Set.ext_iff.mp hCi_eq v
    simpa using this
  have mem_Cj : ∀ v, (v ∈ C ∧ v j = 0) ↔ v ∈ grsSpace (k - 1) W β := by
    intro v
    have := Set.ext_iff.mp hCj_eq v
    simpa using this

  -- Step 1: Consider `v₀(r) = U r * (α r - α j)` (degree `1 < k - 1`) in `C_i ∩ C_j`!
  let v₀ : ι → K := fun r => U r * (α r - α j)
  have hv₀_Ci : v₀ ∈ grsSpace (k - 1) U α := by
    rw [mem_grsSpace_iff]
    refine ⟨Polynomial.X - Polynomial.C (α j), Or.inr ?_, fun r => by simp [v₀]⟩
    have hdeg1 : (Polynomial.X - Polynomial.C (α j)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (α j)
    omega
  have hv₀_C : v₀ ∈ C := ((mem_Ci v₀).mpr hv₀_Ci).1
  have hv₀_j : v₀ j = 0 := by simp [v₀]
  have hv₀_Cj : v₀ ∈ grsSpace (k - 1) W β := (mem_Cj v₀).mp ⟨hv₀_C, hv₀_j⟩
  obtain ⟨g₀, hg₀_deg, hv₀_g₀⟩ := (mem_grsSpace_iff (k - 1) W β v₀).mp hv₀_Cj

  let mtop : ℕ := k - 3

  -- Prove `g₀ ≠ 0` (since `v₀` is nonzero on `S`)
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    obtain ⟨r, hrS⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨hri, hrj⟩ := (hS_mem r).mp hrS
    have hvr : v₀ r = 0 := by rw [hv₀_g₀ r, h0]; simp
    have hUr : U r ≠ 0 := hUnz r hri
    have hαrj : α r - α j ≠ 0 := sub_ne_zero.mpr fun h =>
      hrj (hα_inj hri hij.symm h)
    exact mul_ne_zero hUr hαrj hvr

  -- Show `g₀.natDegree ≤ 1` via `gtop = X^mtop * g₀`!
  -- Wait: `deg(X^mtop * g₀) = mtop + deg(g₀)` might be `≥ S.card` if `deg(g₀)` is large,
  -- so prove by induction on `m ≤ mtop` that `X^m * g₀` has degree `< k - 1`!
  have hg₀_deg1 : g₀.natDegree ≤ 1 := by
    -- Induction on `m ≤ mtop`: `g₀.natDegree + m ≤ k - 2`
    suffices hstep : ∀ m ≤ mtop, g₀.natDegree + m ≤ k - 2 by
      have := hstep mtop le_rfl; omega
    intro m hm
    induction m with
    | zero =>
      rcases hg₀_deg with rfl | h
      · exact absurd rfl hg₀_ne
      · omega
    | succ m ih =>
      have ihm : g₀.natDegree + m ≤ k - 2 := ih (by omega)
      -- Consider `w(r) = U r * (α r - α j) * (α r)^(m + 1)` in `C_i ∩ C_j`
      let w : ι → K := fun r => U r * ((α r - α j) * (α r) ^ (m + 1))
      have hw_Ci : w ∈ grsSpace (k - 1) U α := by
        rw [mem_grsSpace_iff]
        refine ⟨(Polynomial.X - Polynomial.C (α j)) * Polynomial.X ^ (m + 1), Or.inr ?_, fun r => by simp [w]⟩
        calc ((Polynomial.X - Polynomial.C (α j)) * Polynomial.X ^ (m + 1)).natDegree
            ≤ (Polynomial.X - Polynomial.C (α j)).natDegree + (Polynomial.X ^ (m + 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 + (m + 1) := by rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow]
          _ < k - 1 := by omega
      have hw_Cj : w ∈ grsSpace (k - 1) W β :=
        (mem_Cj w).mp ⟨((mem_Ci w).mpr hw_Ci).1, by simp [w]⟩
      obtain ⟨gw, hgw_deg, hw_gw⟩ := (mem_grsSpace_iff (k - 1) W β w).mp hw_Cj
      -- On `S`, `(gw - X^(m+1) * g₀).eval (α r) = 0`, and its degree is `≤ k - 1 < S.card`!
      have heq_gw : gw = Polynomial.X ^ (m + 1) * g₀ := by
        have hev : ∀ r ∈ S, (gw - Polynomial.X ^ (m + 1) * g₀).eval (α r) = 0 := by
          intro r hr
          obtain ⟨hri, hrj⟩ := (hS_mem r).mp hr
          have hbr := halign r hri hrj
          have h1 : W r * gw.eval (α r) = U r * ((α r - α j) * (α r) ^ (m + 1)) := by
            have := hw_gw r; rw [hbr] at this; exact this.symm
          have h0 : W r * g₀.eval (α r) = U r * (α r - α j) := by
            have := hv₀_g₀ r; rw [hbr] at this; exact this.symm
          have hmul : W r * (gw.eval (α r) - (α r) ^ (m + 1) * g₀.eval (α r)) = 0 := by
            calc W r * (gw.eval (α r) - (α r) ^ (m + 1) * g₀.eval (α r))
                = W r * gw.eval (α r) - (α r) ^ (m + 1) * (W r * g₀.eval (α r)) := by ring
              _ = U r * ((α r - α j) * (α r) ^ (m + 1)) - (α r) ^ (m + 1) * (U r * (α r - α j)) := by rw [h1, h0]
              _ = 0 := by ring
          have := (mul_eq_zero.mp hmul).resolve_left (hWnz r hrj)
          simpa using this
        have hd_lt : (gw - Polynomial.X ^ (m + 1) * g₀).natDegree < S.card := by
          have hgw_le : gw.natDegree ≤ k - 2 := by rcases hgw_deg with rfl | h; simp; omega
          have hxm_le : (Polynomial.X ^ (m + 1) * g₀).natDegree ≤ k - 1 := by
            calc (Polynomial.X ^ (m + 1) * g₀).natDegree
                ≤ (Polynomial.X ^ (m + 1)).natDegree + g₀.natDegree := Polynomial.natDegree_mul_le
              _ = (m + 1) + g₀.natDegree := by rw [Polynomial.natDegree_X_pow]
              _ ≤ k - 1 := by omega
          calc (gw - Polynomial.X ^ (m + 1) * g₀).natDegree
              ≤ max gw.natDegree (Polynomial.X ^ (m + 1) * g₀).natDegree := Polynomial.natDegree_sub_le _ _
            _ ≤ k - 1 := max_le (by omega) hxm_le
            _ < S.card := by omega
        exact sub_eq_zero.mp (poly_eq_zero_of_eval_zero_on_finset S α hα_S _ hd_lt hev)
      have hgw_ne : gw ≠ 0 := by
        rw [heq_gw]
        exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hg₀_ne
      have hgw_lt : gw.natDegree < k - 1 := by
        rcases hgw_deg with h0 | hlt
        · exact absurd h0 hgw_ne
        · exact hlt
      rw [heq_gw, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hg₀_ne,
        Polynomial.natDegree_X_pow] at hgw_lt
      omega

  -- Since `g₀.eval (β i) = 0`, `g₀ ≠ 0`, and `g₀.natDegree ≤ 1`, we have `g₀ = C γ * (X - C (β i))`!
  have hg₀_root : g₀.eval (β i) = 0 := by
    have hvi : v₀ i = 0 := by simp [v₀, hUi]
    have := hv₀_g₀ i
    rw [hvi] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (hWnz i hij)
  have hg₀_dvd : (Polynomial.X - Polynomial.C (β i)) ∣ g₀ :=
    Polynomial.dvd_iff_isRoot.mpr hg₀_root
  rcases hg₀_dvd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hg₀_ne hq
  have hq_deg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (β i)) hq_ne
    rw [← hq, Polynomial.natDegree_X_sub_C] at hmul
    omega
  let γ : K := q.coeff 0
  have hq_eq : q = Polynomial.C γ := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hγ_ne : γ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hq_eq; exact hq_ne hq_eq
  have hscale_S : ∀ r ∈ S, U r * (α r - α j) = γ * W r * (α r - β i) := by
    intro r hr
    obtain ⟨hri, hrj⟩ := (hS_mem r).mp hr
    have h := hv₀_g₀ r
    rw [hq, hq_eq, halign r hri hrj] at h
    simp only [v₀, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    rw [h]; ring

  -- Step 2: Rule out collision `β i = α j` using `d(C) ≥ 3`!
  have hno_coll : β i ≠ α j := by
    intro hcoll
    -- If `β i = α j`, then `U r = γ * W r` on all of `S`!
    have hUW : ∀ r ∈ S, U r = γ * W r := by
      intro r hr
      obtain ⟨hri, hrj⟩ := (hS_mem r).mp hr
      have hsc := hscale_S r hr
      rw [hcoll] at hsc
      have hne : α r - α j ≠ 0 := sub_ne_zero.mpr fun h => hrj (hα_inj hri hij.symm h)
      exact mul_right_cancel₀ hne (by simpa [mul_assoc] using hsc)
    -- Then `v ∈ grsSpace (k - 1) W β` implies `∃ w ∈ grsSpace (k - 1) U α` matching `v` on `S`,
    -- wait: even simpler! Look at `v_j(r) = γ * W r` (`f = 1` in `C_j`) vs `v_i(r) = U r` (`f = 1` in `C_i`):
    -- Their difference `v_i - v_j ∈ C` vanishes on ALL of `S`, yet at `j` equals `U j ≠ 0`!
    let vi1 : ι → K := fun r => U r
    let vj1 : ι → K := fun r => γ * W r
    have hvi1_C : vi1 ∈ C := ((mem_Ci vi1).mpr ((mem_grsSpace_iff (k - 1) U α vi1).mpr
      ⟨1, Or.inr (by simp; omega), fun r => by simp [vi1]⟩)).1
    have hvj1_C : vj1 ∈ C := ((mem_Cj vj1).mpr ((mem_grsSpace_iff (k - 1) W β vj1).mpr
      ⟨Polynomial.C γ, Or.inr (by simp; omega), fun r => by simp [vj1]; ring⟩)).1
    have hdiff_C : vi1 - vj1 ∈ C := C.sub_mem hvi1_C hvj1_C
    have hdiff_ne : vi1 - vj1 ≠ 0 := by
      intro h0
      have hj0 : (vi1 - vj1) j = 0 := by rw [h0]; rfl
      simp only [Pi.sub_apply, vi1, vj1, hWj, mul_zero, sub_zero] at hj0
      exact hUnz j hij.symm hj0
    have hwt_le : (Finset.univ.filter fun a : ι => (vi1 - vj1) a ≠ 0).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun a : ι => (vi1 - vj1) a ≠ 0) ⊆ {i, j} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        have haS : a ∈ S := (hS_mem a).mpr hnot
        have : (vi1 - vj1) a = 0 := by simp [vi1, vj1, hUW a haS]
        exact ha this
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have hwt_ge := hd3 (vi1 - vj1) hdiff_C hdiff_ne
    omega

  -- Step 3: Define injective `α_ext : ι → K` and nowhere-zero `u_ext : ι → K`!
  let α_ext : ι → K := Function.update α i (β i)
  have hα_ext_inj : Function.Injective α_ext := by
    intro a b hab
    by_cases hai : a = i
    · by_cases hbi : b = i
      · exact hai.trans hbi.symm
      · subst hai
        simp only [α_ext, Function.update_self, Function.update_of_ne hbi] at hab
        by_cases hbj : b = j
        · subst hbj; exact absurd hab hno_coll
        · have hbb : β b = α b := halign b hbi hbj
          rw [← hbb] at hab
          exact absurd (hβ_inj hij hbj hab).symm hbi
    · by_cases hbi : b = i
      · subst hbi
        simp only [α_ext, Function.update_self, Function.update_of_ne hai] at hab
        by_cases haj : a = j
        · subst haj; exact absurd hab.symm hno_coll
        · have haa : β a = α a := halign a hai haj
          rw [← haa] at hab
          exact absurd (hβ_inj haj hij hab) hai
      · simp only [α_ext, Function.update_of_ne hai, Function.update_of_ne hbi] at hab
        exact hα_inj hai hbi hab

  -- Define `u_ext`:
  --   `u_ext r := U r / (α r - β i)` for `r ≠ i`
  --   `u_ext i := γ * W i / (β i - α j)`
  let u_ext : ι → K := fun r =>
    if r = i then γ * W i / (β i - α j) else U r / (α r - β i)
  have hu_ext_nz : ∀ r, u_ext r ≠ 0 := by
    intro r
    by_cases hri : r = i
    · rw [hri]
      simp only [u_ext, ↓reduceIte]
      exact div_ne_zero (mul_ne_zero hγ_ne (hWnz i hij)) (sub_ne_zero.mpr hno_coll)
    · simp only [u_ext, hri, ↓reduceIte]
      have hne : α r - β i ≠ 0 := by
        intro h0
        have heq : α_ext r = α_ext i := by
          simp only [α_ext, Function.update_of_ne hri, Function.update_self]
          exact sub_eq_zero.mp h0
        exact hri (hα_ext_inj heq)
      exact div_ne_zero (hUnz r hri) hne

  -- Step 4: Show `C_i ≤ grsSpace k u_ext α_ext` and `C_j ≤ grsSpace k u_ext α_ext`!
  let Ci_sub : Submodule K (ι → K) := grsSpace (k - 1) U α
  let Cj_sub : Submodule K (ι → K) := grsSpace (k - 1) W β
  have hCi_le_C : Ci_sub ≤ C := fun v hv => ((mem_Ci v).mpr hv).1
  have hCj_le_C : Cj_sub ≤ C := fun v hv => ((mem_Cj v).mpr hv).1

  have hCi_le_grs : Ci_sub ≤ grsSpace k u_ext α_ext := by
    intro v hv
    obtain ⟨f, hf_deg, hvf⟩ := (mem_grsSpace_iff (k - 1) U α v).mp hv
    rw [mem_grsSpace_iff]
    refine ⟨(Polynomial.X - Polynomial.C (β i)) * f, ?_, fun r => ?_⟩
    · rcases hf_deg with rfl | hfd
      · left; simp
      · by_cases h0 : (Polynomial.X - Polynomial.C (β i)) * f = 0
        · exact Or.inl h0
        · right
          calc ((Polynomial.X - Polynomial.C (β i)) * f).natDegree
              ≤ (Polynomial.X - Polynomial.C (β i)).natDegree + f.natDegree := Polynomial.natDegree_mul_le
            _ = 1 + f.natDegree := by rw [Polynomial.natDegree_X_sub_C]
            _ < k := by omega
    · by_cases hri : r = i
      · rw [hri]
        simp [hvf i, hUi, α_ext]
      · have hne : α r - β i ≠ 0 := by
          intro h0
          have heq : α_ext r = α_ext i := by
            simp only [α_ext, Function.update_of_ne hri, Function.update_self]
            exact sub_eq_zero.mp h0
          exact hri (hα_ext_inj heq)
        simp only [u_ext, hri, ↓reduceIte, α_ext, Function.update_of_ne hri,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hvf r]
        field_simp [hne]

  have hCj_le_grs : Cj_sub ≤ grsSpace k u_ext α_ext := by
    intro v hv
    obtain ⟨g, hg_deg, hvg⟩ := (mem_grsSpace_iff (k - 1) W β v).mp hv
    rw [mem_grsSpace_iff]
    refine ⟨Polynomial.C γ⁻¹ * ((Polynomial.X - Polynomial.C (α j)) * g), ?_, fun r => ?_⟩
    · rcases hg_deg with rfl | hgd
      · left; simp
      · by_cases h0 : Polynomial.C γ⁻¹ * ((Polynomial.X - Polynomial.C (α j)) * g) = 0
        · exact Or.inl h0
        · right
          calc (Polynomial.C γ⁻¹ * ((Polynomial.X - Polynomial.C (α j)) * g)).natDegree
              ≤ ((Polynomial.X - Polynomial.C (α j)) * g).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ ≤ (Polynomial.X - Polynomial.C (α j)).natDegree + g.natDegree := Polynomial.natDegree_mul_le
            _ = 1 + g.natDegree := by rw [Polynomial.natDegree_X_sub_C]
            _ < k := by omega
    · by_cases hri : r = i
      · rw [hri]
        simp only [u_ext, ↓reduceIte, α_ext, Function.update_self,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hvg i]
        have hne : β i - α j ≠ 0 := sub_ne_zero.mpr hno_coll
        field_simp [hγ_ne, hne]
      · by_cases hrj : r = j
        · rw [hrj]
          simp [hvg j, hWj, α_ext, Function.update_of_ne hij.symm]
        · have hrS : r ∈ S := (hS_mem r).mpr ⟨hri, hrj⟩
          have hsc := hscale_S r hrS
          have hbr := halign r hri hrj
          have hne : α r - β i ≠ 0 := by
            intro h0
            have heq : α_ext r = α_ext i := by
              simp only [α_ext, Function.update_of_ne hri, Function.update_self]
              exact sub_eq_zero.mp h0
            exact hri (hα_ext_inj heq)
          simp only [u_ext, hri, ↓reduceIte, α_ext, Function.update_of_ne hri,
            Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [hvg r, hbr]
          -- Need `W r * g.eval (α r) = (U r / (α r - β i)) * (γ⁻¹ * ((α r - α j) * g.eval (α r)))`
          -- Follows directly from `U r * (α r - α j) = γ * W r * (α r - β i)`!
          have hU_eq : U r / (α r - β i) * (γ⁻¹ * (α r - α j)) = W r := by
            field_simp [hγ_ne, hne]
            rw [hsc]
            ring
          calc W r * g.eval (α r)
              = (U r / (α r - β i) * (γ⁻¹ * (α r - α j))) * g.eval (α r) := by rw [hU_eq]
            _ = U r / (α r - β i) * (γ⁻¹ * ((α r - α j) * g.eval (α r))) := by ring

  -- Step 5: `Ci_sub ⊔ Cj_sub = C` by dimension count (`dim Ci_sub = k - 1`, `Ci_sub < C`, `Cj_sub ⊄ Ci_sub`)!
  have hCi_dim : Module.finrank K Ci_sub = k - 1 := by
    -- `grsSpace (k - 1) U α` has a basis of size `k - 1` (evaluation on `S` is injective!)
    have hli : LinearIndependent K (fun m : Fin (k - 1) => fun r => U r * (α r) ^ m.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let f : Polynomial K := ∑ m : Fin (k - 1), Polynomial.C (c m) * Polynomial.X ^ m.1
      have hf_deg : f.natDegree < S.card := by
        have hle : f.natDegree ≤ k - 2 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
        omega
      have hf_ev : ∀ r ∈ S, f.eval (α r) = 0 := by
        intro r hr
        have hri := (hS_mem r).mp hr |>.1
        have hcr := congr_fun hc r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcr
        have hmul : U r * f.eval (α r) = 0 := by
          have hev_f : f.eval (α r) = ∑ m : Fin (k - 1), c m * (α r) ^ m.1 := by
            rw [show f.eval (α r) = Polynomial.evalRingHom (α r) f from rfl, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp
          rw [hev_f, Finset.mul_sum]
          rw [← hcr]
          refine Finset.sum_congr rfl fun m _ => by ring
        exact (mul_eq_zero.mp hmul).resolve_left (hUnz r hri)
      have hf0 := poly_eq_zero_of_eval_zero_on_finset S α hα_S f hf_deg hf_ev
      intro m
      have hcoeff : f.coeff m.1 = 0 := by rw [hf0, Polynomial.coeff_zero]
      have hcoeff_sum : f.coeff m.1 = ∑ x : Fin (k - 1), (Polynomial.C (c x) * Polynomial.X ^ x.1).coeff m.1 := by
        change (Polynomial.lcoeff K m.1) f = _
        rw [map_sum]
        rfl
      rw [hcoeff_sum] at hcoeff
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
      have hval : (∑ x : Fin (k - 1), c x * if m.1 = x.1 then (1 : K) else 0) = c m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro x _ hxm
          have hne : m.1 ≠ x.1 := fun h => hxm (Fin.ext h).symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rwa [hval] at hcoeff
    rw [show Module.finrank K Ci_sub = Fintype.card (Fin (k - 1)) from
      finrank_span_eq_card hli, Fintype.card_fin]

  -- `Cj_sub` contains `W` (with `W i ≠ 0`), which is NOT in `Ci_sub` (every element of `Ci_sub` vanishes at `i`)!
  have hCj_not_le : ¬ (Cj_sub ≤ Ci_sub) := by
    intro hle
    have hW_Cj : W ∈ Cj_sub := (mem_grsSpace_iff (k - 1) W β W).mpr
      ⟨1, Or.inr (by simp; omega), fun r => by simp⟩
    have hW_i : W i = 0 := ((mem_Ci W).mpr (hle hW_Cj)).2
    exact hWnz i hij hW_i

  have hsup_eq_C : Ci_sub ⊔ Cj_sub = C := by
    have hle : Ci_sub ⊔ Cj_sub ≤ C := sup_le hCi_le_C hCj_le_C
    have hlt : Ci_sub < Ci_sub ⊔ Cj_sub := lt_of_le_of_ne le_sup_left fun heq =>
      hCj_not_le (heq ▸ le_sup_right)
    have hdim_gt : k - 1 < Module.finrank K ↥(Ci_sub ⊔ Cj_sub) := by
      rw [← hCi_dim]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_le : Module.finrank K ↥(Ci_sub ⊔ Cj_sub) ≤ k := by
      rw [← hC_dim]; exact Submodule.finrank_mono hle
    have hdim_eq : Module.finrank K ↥(Ci_sub ⊔ Cj_sub) = Module.finrank K C := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

  -- Step 6: `C ≤ grsSpace k u_ext α_ext` and `finrank (grsSpace k u_ext α_ext) ≤ k`, hence EQUALITY!
  have hC_le_grs : C ≤ grsSpace k u_ext α_ext := by
    rw [← hsup_eq_C]; exact sup_le hCi_le_grs hCj_le_grs
  have hgrs_dim_le : Module.finrank K (grsSpace k u_ext α_ext) ≤ k := by
    unfold grsSpace
    let b : Fin k → (ι → K) := fun m r => u_ext r * (α_ext r) ^ m.1
    have h1 : Module.finrank K (Submodule.span K (Set.range b)) ≤ (Set.range b).toFinset.card := by
      simpa using finrank_span_le_card (Set.range b)
    have h2 : (Set.range b).toFinset.card ≤ k := by
      rw [Set.toFinset_range]
      exact le_trans Finset.card_image_le (by simp)
    exact le_trans h1 h2
  have hC_eq_grs : C = grsSpace k u_ext α_ext :=
    Submodule.eq_of_le_of_finrank_eq hC_le_grs (by
      have := Submodule.finrank_mono hC_le_grs
      omega)

  exact ⟨hno_coll, hα_ext_inj, u_ext, hu_ext_nz, hC_eq_grs⟩

end FiniteFieldFermat.ShorteningGluing
