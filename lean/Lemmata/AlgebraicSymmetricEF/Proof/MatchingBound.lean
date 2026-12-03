module

public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingCertificate

@[expose] public section

/-!
# Symmetric extensions of the matching polytope

Every symmetric extension, for the alternating group, of the polytope of the matchings with `ℓ`
edges of the complete graph on `n ≥ 10` vertices has at least `C(n, k)` inequalities, where
`k = ⌊(ℓ - 1) / 2⌋` (Theorem 5.3 of the paper). If there were fewer, the stabilizer of every
inequality would contain all even permutations that fix a set of fewer than `k` vertices
pointwise. Take disjoint sets `A`, `B` of odd sizes with `2ℓ` vertices together, and an affine
combination of the perfect matchings of `A ∪ B` whose coefficients depend only on the number of
edges between `A` and `B`, such that the weighted number of these edges is zero. The sums of the
coefficients over the matchings with prescribed partners on a small set are nonnegative, so by
the certificate against symmetric extensions the combination is a point of the polytope. But
every matching with `ℓ` edges has an edge between `A` and `B` or an edge outside `A ∪ B`.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Polynomial MulAction

variable {n : ℕ}

/-- The matchings with `ℓ` edges of the complete graph on `n` vertices form a finite set. -/
noncomputable instance instFintypeMatching (ℓ : ℕ) :
    Fintype {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ} := by
  classical
  exact Subtype.fintype _

/-- The even permutations of the vertices act on the matchings with `ℓ` edges. -/
instance matchingAction (ℓ : ℕ) :
    MulAction (alternatingGroup (Fin n)) {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ} where
  smul g μ := ⟨conjMap (g : Perm (Fin n)) μ.1, isMatchingOfSize_conjMap μ.2 _⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_matching_val {ℓ : ℕ} (g : alternatingGroup (Fin n))
    (M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}) :
    (g • M).1 = conjMap (g : Perm (Fin n)) M.1 := rfl

/-- The linear functional of the valid inequality: the sum of the entries of the pairs between
`A` and `B` and of the pairs with a vertex outside `A ∪ B`. -/
noncomputable def validFun (A B : Finset (Fin n)) : (Sym2 (Fin n) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, LinearMap.proj s(a, b) + ∑ u ∈ (A ∪ B)ᶜ, ∑ v, LinearMap.proj s(u, v)

theorem validFun_apply (A B : Finset (Fin n)) (y : Sym2 (Fin n) → ℝ) :
    validFun A B y = crossSum A B y + outSum (A ∪ B) y := by
  simp [validFun, crossSum, outSum, LinearMap.sum_apply]

/-- A sum over the matchings with `ℓ` edges of a function that vanishes outside the perfect
matchings of `A ∪ B` is a sum over these perfect matchings. -/
theorem sum_matchings {α : Type*} [AddCommMonoid α] {ℓ : ℕ} {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (hcard : A.card + B.card = 2 * ℓ) (f : (Fin n → Fin n) → α)
    (hf : ∀ μ, ¬IsPerfectMatchingOn (A ∪ B) μ → f μ = 0) :
    ∑ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}, f M.1 = ∑ μ ∈ pmAll A B ∅ id, f μ := by
  classical
  have hU : (A ∪ B).card = 2 * ℓ := by rw [Finset.card_union_of_disjoint hAB, hcard]
  rw [← Finset.sum_subtype (Finset.univ.filter fun μ : Fin n → Fin n => IsMatchingOfSize ℓ μ)
    (fun μ => by simp) f]
  symm
  refine Finset.sum_subset (fun μ hμ => ?_) fun μ _ hμ => ?_
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, isMatchingOfSize_of_perfect (mem_pmAll.mp hμ).1 hU⟩
  · exact hf μ fun h => hμ (mem_pmAll.mpr ⟨h, fun w hw => absurd hw (Finset.notMem_empty w)⟩)

/-- The polytope lies in the half-space of the valid inequality. -/
theorem one_le_validFun {ℓ : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) (hA : Odd A.card)
    (hcard : A.card + B.card = 2 * ℓ) {y : Sym2 (Fin n) → ℝ} (hy : y ∈ matchingPolytope n ℓ) :
    1 ≤ validFun A B y := by
  have hconv : Convex ℝ {y : Sym2 (Fin n) → ℝ | 1 ≤ validFun A B y} :=
    convex_halfSpace_ge (validFun A B).isLinear 1
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨μ, hμ, rfl⟩
  change 1 ≤ validFun A B (matchingVector μ)
  rw [validFun_apply]
  exact one_le_crossSum_add_outSum hAB hA hcard hμ

/-- **The main case.** There is no symmetric extension of the polytope of the matchings with
`ℓ` edges with fewer than `C(n, k)` inequalities, for `1 ≤ k` and `2k + 1 ≤ ℓ ≤ 2k + 2`. -/
theorem matching_bound_aux {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] {ℓ k : ℕ} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)}
    {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)} (hn : 10 ≤ n) (hℓn : 2 * ℓ ≤ n)
    (hk : 1 ≤ k) (hkℓ : 2 * k + 1 ≤ ℓ)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (matchingPolytope n ℓ) L s π ρ
      (treeAction n))
    (hlt : Fintype.card κ < n.choose k) : False := by
  classical
  -- the two sets of vertices
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := 2 * ℓ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hℓn)
  obtain ⟨A, hAU, hAcard⟩ := Finset.exists_subset_card_eq (s := U) (n := 2 * k + 1) (by omega)
  obtain ⟨B, hBdef⟩ : ∃ B, B = U \ A := ⟨_, rfl⟩
  have hAB : Disjoint A B := by
    rw [hBdef]
    exact Finset.disjoint_sdiff
  have hABU : A ∪ B = U := by
    rw [hBdef]
    exact Finset.union_sdiff_of_subset hAU
  have hBcard : B.card = 2 * ℓ - (2 * k + 1) := by
    rw [hBdef, Finset.card_sdiff_of_subset hAU, hUcard, hAcard]
  have hcard : A.card + B.card = 2 * ℓ := by omega
  have hAodd : Odd A.card := ⟨k, hAcard⟩
  -- the stabilizers of the inequalities
  have hstab : ∀ j : κ, ∃ W : Finset (Fin n), W.card < k ∧
      ∀ g : alternatingGroup (Fin n), SmallIndex.FixesPointwise (g : Perm (Fin n)) W →
        g ∈ stabilizer (alternatingGroup (Fin n)) j := by
    intro j
    have hidx : (stabilizer (alternatingGroup (Fin n)) j).index <
        (Fintype.card (Fin n)).choose k := by
      have h1 : (stabilizer (alternatingGroup (Fin n)) j).index ≤ Fintype.card κ := by
        rw [index_stabilizer, ← Nat.card_eq_fintype_card]
        exact Set.ncard_le_card _
      rw [Fintype.card_fin]
      omega
    obtain ⟨W, hW, -, hmem⟩ := SmallIndex.small_index_alternating _ k
      (by rw [Fintype.card_fin]; exact hn) (by rw [Fintype.card_fin]; omega) hidx
    exact ⟨W, hW, hmem⟩
  choose Wj hWj hmem using hstab
  -- the coefficients
  obtain ⟨a, ha⟩ : ∃ a : Fin (k + 1) → ℝ,
      ∀ j, a j = weight k j / cnt A B (2 * (j : ℕ) + 1) := ⟨_, fun _ => rfl⟩
  have hcnt : ∀ j : Fin (k + 1), (cnt A B (2 * (j : ℕ) + 1) : ℝ) ≠ 0 := by
    intro j
    have hj := j.2
    have h1 := cnt_pos _ A B hAB rfl (2 * (j : ℕ) + 1) (by omega) (by omega)
      (by rw [hAcard]; exact ⟨k - j, by omega⟩)
      (by rw [hBcard]; exact ⟨ℓ - k - 1 - j, by omega⟩)
    exact_mod_cast h1.ne'
  obtain ⟨c, hc⟩ : ∃ c : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ} → ℝ,
      ∀ M, c M = if IsPerfectMatchingOn (A ∪ B) M.1 then cval A a M.1 else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨blocks, hblocks⟩ : ∃ blocks : κ → {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ} →
      (Fin n → Fin n) ⊕ {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ},
      ∀ j M, blocks j M = if IsPerfectMatchingOn (A ∪ B) M.1 then
        Sum.inl (fun v => if v ∈ Wj j then M.1 v else v) else Sum.inr M := ⟨_, fun _ _ => rfl⟩
  -- sums of the coefficients against functions of the number of crossing edges
  have hsumg : ∀ g : ℕ → ℝ,
      ∑ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}, c M * g (crossing M.1 A) =
        ∑ j : Fin (k + 1), weight k j * g (2 * (j : ℕ) + 1) := by
    intro g
    have h1 := sum_matchings hAB hcard
      (fun μ => (if IsPerfectMatchingOn (A ∪ B) μ then cval A a μ else 0) * g (crossing μ A))
      (fun μ hμ => by rw [ite_eq_right hμ, zero_mul])
    rw [Finset.sum_congr rfl fun M _ => by rw [hc M], h1,
      Finset.sum_congr rfl fun μ hμ => by rw [ite_eq_left (mem_pmAll.mp hμ).1], sum_cval]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ((pm A B ∅ id (2 * (j : ℕ) + 1)).card : ℝ) = cnt A B (2 * (j : ℕ) + 1) := rfl
    rw [h2, ha j]
    field_simp [hcnt j]
  have hc1 : ∑ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}, c M = 1 := by
    have h1 := hsumg fun _ => 1
    have h2 := sum_weight k 1 (by simp)
    simp only [mul_one, eval_one] at h1 h2
    rw [h1, h2]
  have hc0 : ∑ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}, c M * (crossing M.1 A : ℝ) =
      0 := by
    have h1 := hsumg fun i => (i : ℝ)
    have h2 := sum_weight k X (by rw [natDegree_X]; exact hk)
    simp only [eval_X] at h2
    rw [h1, ← h2]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  -- the blocks lie in orbits of the stabilizers
  have horbit : ∀ (j : κ) (M M' : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}),
      blocks j M = blocks j M' →
        ∃ g ∈ stabilizer (alternatingGroup (Fin n)) j, g • M = M' := by
    intro j M M' h
    rw [hblocks, hblocks] at h
    by_cases hM : IsPerfectMatchingOn (A ∪ B) M.1
    · by_cases hM' : IsPerfectMatchingOn (A ∪ B) M'.1
      · rw [ite_eq_left hM, ite_eq_left hM'] at h
        have hfun := Sum.inl.inj h
        have hagree : ∀ w ∈ Wj j, M.1 w = M'.1 w := fun w hw => by
          have := congrFun hfun w
          simpa [hw] using this
        obtain ⟨σ, hσ, hfix, hconj⟩ := exists_even_perm_of_eqOn hM hM'
          (by rw [hABU, hUcard]; have := hWj j; omega) hagree
        exact ⟨⟨σ, Perm.mem_alternatingGroup.mpr hσ⟩, hmem j _ hfix, Subtype.ext hconj⟩
      · rw [ite_eq_left hM, ite_eq_right hM'] at h
        exact absurd h (by simp)
    · by_cases hM' : IsPerfectMatchingOn (A ∪ B) M'.1
      · rw [ite_eq_right hM, ite_eq_left hM'] at h
        exact absurd h (by simp)
      · rw [ite_eq_right hM, ite_eq_right hM'] at h
        exact ⟨1, one_mem _, by rw [one_smul]; exact Sum.inr.inj h⟩
  -- the sums over the blocks are nonnegative
  have hblock : ∀ (j : κ)
      (b : (Fin n → Fin n) ⊕ {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ}),
      0 ≤ ∑ M, (blocks j ⁻¹' {b}).indicator c M := by
    intro j b
    cases b with
    | inr M₀ =>
      refine Finset.sum_nonneg fun M _ => ?_
      by_cases hmemb : M ∈ blocks j ⁻¹' {Sum.inr M₀}
      · rw [Set.indicator_of_mem hmemb, hc]
        by_cases hM : IsPerfectMatchingOn (A ∪ B) M.1
        · exfalso
          rw [Set.mem_preimage, Set.mem_singleton_iff, hblocks, ite_eq_left hM] at hmemb
          exact absurd hmemb (by simp)
        · rw [ite_eq_right hM]
      · rw [Set.indicator_of_notMem hmemb]
    | inl φ =>
      have hind : ∀ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ},
          (blocks j ⁻¹' {Sum.inl φ}).indicator c M =
            if IsPerfectMatchingOn (A ∪ B) M.1 ∧ (fun v => if v ∈ Wj j then M.1 v else v) = φ
              then cval A a M.1 else 0 := by
        intro M
        by_cases hM : IsPerfectMatchingOn (A ∪ B) M.1
        · by_cases hφ : (fun v => if v ∈ Wj j then M.1 v else v) = φ
          · rw [Set.indicator_of_mem (by
              rw [Set.mem_preimage, Set.mem_singleton_iff, hblocks, ite_eq_left hM, hφ]),
              hc, ite_eq_left hM, ite_eq_left ⟨hM, hφ⟩]
          · rw [Set.indicator_of_notMem (by
              rw [Set.mem_preimage, Set.mem_singleton_iff, hblocks, ite_eq_left hM]
              exact fun e => hφ (Sum.inl.inj e)), ite_eq_right fun h => hφ h.2]
        · rw [ite_eq_right fun h => hM h.1]
          by_cases hmemb : M ∈ blocks j ⁻¹' {Sum.inl φ}
          · rw [Set.indicator_of_mem hmemb, hc, ite_eq_right hM]
          · rw [Set.indicator_of_notMem hmemb]
      rw [Finset.sum_congr rfl fun M _ => hind M, sum_matchings hAB hcard
        (fun μ => if IsPerfectMatchingOn (A ∪ B) μ ∧
          (fun v => if v ∈ Wj j then μ v else v) = φ then cval A a μ else 0)
        (fun μ hμ => by rw [ite_eq_right fun h => hμ h.1])]
      by_cases hφ : ∀ v, v ∉ Wj j → φ v = v
      · -- the matchings in the block are those with the partners `φ` on the set
        have hset : (pmAll A B ∅ id).filter (fun μ => IsPerfectMatchingOn (A ∪ B) μ ∧
            (fun v => if v ∈ Wj j then μ v else v) = φ) = pmAll A B (Wj j) φ := by
          ext μ
          rw [Finset.mem_filter, mem_pmAll, mem_pmAll]
          constructor
          · rintro ⟨-, hM, hfun⟩
            refine ⟨hM, fun w hw => ?_⟩
            have := congrFun hfun w
            simpa [hw] using this
          · rintro ⟨hM, hW⟩
            refine ⟨⟨hM, fun w hw => absurd hw (Finset.notMem_empty w)⟩, hM, ?_⟩
            funext v
            by_cases hv : v ∈ Wj j
            · rw [ite_eq_left hv, hW v hv]
            · rw [ite_eq_right hv, hφ v hv]
        rw [← Finset.sum_filter, hset]
        have h1 := sum_cval A B (Wj j) φ a fun _ => 1
        simp only [mul_one] at h1
        rw [h1]
        obtain ⟨K, hK, P, hP, hP0, hKP⟩ := exists_poly k (Wj j) (hWj j).le φ A B hAB
        have hterm : ∀ i : Fin (k + 1),
            a i * ((pm A B (Wj j) φ (2 * (i : ℕ) + 1)).card : ℝ) =
              weight k i * P.eval (2 * (i : ℝ) + 1) / K := by
          intro i
          have h2 := hKP (2 * (i : ℕ) + 1)
          have h3 : ((2 * (i : ℕ) + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := by push_cast; ring
          rw [h3] at h2
          have h4 : ((pm A B (Wj j) φ (2 * (i : ℕ) + 1)).card : ℝ) =
              cnt A B (2 * (i : ℕ) + 1) * P.eval (2 * (i : ℝ) + 1) / K := by
            rw [← h2]
            field_simp
          rw [h4, ha i]
          have := hcnt i
          field_simp
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div, sum_weight k P hP]
        exact div_nonneg hP0 hK.le
      · -- no matching has this label
        refine le_of_eq (Finset.sum_eq_zero fun μ _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨-, hfun⟩
        apply hφ
        intro v hv
        have := congrFun hfun v
        simpa [hv] using this.symm
  -- the certificate
  have hpoint := symmetric_certificate (matchingPolytope n ℓ) L s π ρ (treeAction n)
    (fun M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ} => matchingVector M.1) c blocks hsym
    (fun M => subset_convexHull ℝ _ ⟨M.1, M.2, rfl⟩)
    (fun g M => by
      rw [smul_matching_val, matchingVector_conjMap]
      rfl) hc1 horbit hblock
  have h1 := one_le_validFun hAB hAodd hcard hpoint
  rw [map_sum] at h1
  have hterm : ∀ M : {μ : Fin n → Fin n // IsMatchingOfSize ℓ μ},
      validFun A B (c M • matchingVector M.1) = c M * (crossing M.1 A : ℝ) := by
    intro M
    rw [map_smul, smul_eq_mul, hc]
    by_cases hM : IsPerfectMatchingOn (A ∪ B) M.1
    · rw [validFun_apply, crossSum_matchingVector hAB hM, outSum_matchingVector hM, add_zero]
    · rw [ite_eq_right hM, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl fun M _ => hterm M, hc0] at h1
  linarith

/-! ### Extensions without inequalities -/

/-- The entries of the points of the matching polytope are at most one. -/
theorem le_one_of_mem_matchingPolytope {ℓ : ℕ} {y : Sym2 (Fin n) → ℝ}
    (hy : y ∈ matchingPolytope n ℓ) (e : Sym2 (Fin n)) : y e ≤ 1 := by
  have hconv : Convex ℝ {y : Sym2 (Fin n) → ℝ | y e ≤ 1} :=
    convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 (Fin n) => ℝ) e).isLinear 1
  refine convexHull_min ?_ hconv hy
  rintro _ ⟨μ, -, rfl⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    change matchingVector μ s(u, v) ≤ 1
    rw [matchingVector_mk]
    split_ifs <;> norm_num

/-- **The case without inequalities.** For `ℓ ≥ 1` the polytope of the matchings with `ℓ` edges
has no extension without inequalities: it contains two points, and the line through them leaves
the unit cube. -/
theorem matching_bound_zero {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] {ℓ : ℕ} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)}
    {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)} (hn : 10 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓn : 2 * ℓ ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (matchingPolytope n ℓ) L s π ρ
      (treeAction n))
    (hκ : Fintype.card κ = 0) : False := by
  classical
  have hκe : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := 2 * ℓ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hℓn)
  obtain ⟨μ₁, hμ₁⟩ := exists_isPerfectMatchingOn _ U rfl (by rw [hUcard]; exact even_two_mul ℓ)
  have hm₁ : IsMatchingOfSize ℓ μ₁ := isMatchingOfSize_of_perfect hμ₁ hUcard
  obtain ⟨a, ha⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = μ₁ a := ⟨_, rfl⟩
  have hab : a ≠ b := by
    rw [hb]
    exact (hμ₁.2.1 a ha).2.symm
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := fun c _ => by
      by_cases h : c = a
      · simp [h]
      · simp [hno c h]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_le_two (a := a) (b := b)
    omega
  have hm₂ : IsMatchingOfSize ℓ (conjMap (swap b c) μ₁) := isMatchingOfSize_conjMap hm₁ _
  have h1 : matchingVector μ₁ s(a, b) = 1 := by
    rw [matchingVector_mk, ite_eq_left ⟨hab, hb.symm, by rw [hb, hμ₁.1]⟩]
  have h2 : matchingVector (conjMap (swap b c) μ₁) s(a, b) = 0 := by
    rw [matchingVector_mk, ite_eq_right]
    rintro ⟨-, h, -⟩
    rw [conjMap_apply, symm_swap, swap_apply_of_ne_of_ne hab (Ne.symm hca), ← hb,
      swap_apply_left] at h
    exact hcb h
  have hP1 : matchingVector μ₁ ∈ matchingPolytope n ℓ :=
    subset_convexHull ℝ _ ⟨μ₁, hm₁, rfl⟩
  have hP2 : matchingVector (conjMap (swap b c) μ₁) ∈ matchingPolytope n ℓ :=
    subset_convexHull ℝ _ ⟨_, hm₂, rfl⟩
  have hext : π '' polyhedron L s = matchingPolytope n ℓ := hsym.1
  rw [← hext] at hP1 hP2
  obtain ⟨x₁, hx₁, e₁⟩ := hP1
  obtain ⟨x₂, hx₂, e₂⟩ := hP2
  have hx : AffineMap.lineMap x₂ x₁ (2 : ℝ) ∈ polyhedron L s :=
    ⟨AffineMap.lineMap_mem 2 hx₂.1 hx₁.1, fun k => isEmptyElim k⟩
  have hπ : π (AffineMap.lineMap x₂ x₁ (2 : ℝ)) ∈ matchingPolytope n ℓ := by
    rw [← hext]
    exact ⟨_, hx, rfl⟩
  have h3 := le_one_of_mem_matchingPolytope hπ s(a, b)
  rw [AffineMap.apply_lineMap, e₁, e₂, AffineMap.lineMap_apply] at h3
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h1, h2,
    smul_eq_mul] at h3
  norm_num at h3

/-- **Theorem 5.3.** For `n ≥ 10` and `1 ≤ ℓ ≤ n / 2`, every symmetric extension, for the
alternating group, of the polytope of the matchings with `ℓ` edges of the complete graph on `n`
vertices has at least `C(n, ⌊(ℓ - 1) / 2⌋)` inequalities. -/
theorem matching_bound {F κ : Type*} [AddCommGroup F] [Module ℝ F] [Fintype κ]
    [MulAction (alternatingGroup (Fin n)) κ] {ℓ : ℕ} {L : AffineSubspace ℝ F}
    {s : κ → F →ᵃ[ℝ] ℝ} {π : F →ᵃ[ℝ] (Sym2 (Fin n) → ℝ)}
    {ρ : alternatingGroup (Fin n) →* (F ≃ᵃ[ℝ] F)} (hn : 10 ≤ n) (hℓ : 1 ≤ ℓ)
    (hℓn : 2 * ℓ ≤ n)
    (hsym : IsSymmetricExtension (alternatingGroup (Fin n)) (matchingPolytope n ℓ) L s π ρ
      (treeAction n)) :
    n.choose ((ℓ - 1) / 2) ≤ Fintype.card κ := by
  by_contra hlt
  rw [not_le] at hlt
  rcases Nat.eq_zero_or_pos ((ℓ - 1) / 2) with hk0 | hkpos
  · rw [hk0, Nat.choose_zero_right] at hlt
    exact matching_bound_zero hn hℓ hℓn hsym (by omega)
  · exact matching_bound_aux hn hℓn hkpos (by omega) hsym hlt

/-! ### The counting lemma in terms of the numbers of matchings -/

section Card

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_pm (A B W : Finset V) (φ : V → V) (i : ℕ) :
    (pm A B W φ i).card = Nat.card {μ : V → V //
      IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i ∧ ∀ w ∈ W, μ w = φ w} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem cnt_eq_card (A B : Finset V) (i : ℕ) :
    cnt A B i = Nat.card {μ : V → V // IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i} := by
  classical
  rw [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext μ
  rw [mem_pm, Finset.mem_filter]
  simp

/-- The lemma on perfect matchings with prescribed partners, with the numbers of matchings as
cardinalities. -/
theorem prescribed_partners (A B W : Finset V) (φ : V → V) (hAB : Disjoint A B) :
    ∃ K : ℝ, 0 < K ∧ ∃ P : ℝ[X], P.natDegree ≤ W.card ∧ 0 ≤ P.eval 0 ∧ ∀ i : ℕ,
      (Nat.card {μ : V → V // IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i ∧
        ∀ w ∈ W, μ w = φ w} : ℝ) * K =
        (Nat.card {μ : V → V // IsPerfectMatchingOn (A ∪ B) μ ∧ crossing μ A = i} : ℝ) *
          P.eval (i : ℝ) := by
  obtain ⟨K, hK, P, hP, hP0, h⟩ := exists_poly W.card W le_rfl φ A B hAB
  refine ⟨K, hK, P, hP, hP0, fun i => ?_⟩
  rw [← card_pm, ← cnt_eq_card]
  exact h i

/-- The lemma on even permutations between perfect matchings of a set, pointwise. -/
theorem matching_even_permutation {U W : Finset V} {μ₁ μ₂ : V → V}
    (h₁ : IsPerfectMatchingOn U μ₁) (h₂ : IsPerfectMatchingOn U μ₂) (hW : 2 * W.card < U.card)
    (hagree : ∀ w ∈ W, μ₁ w = μ₂ w) :
    ∃ σ : Perm V, Perm.sign σ = 1 ∧ (∀ w ∈ W, σ w = w) ∧ ∀ x, σ (μ₁ (σ.symm x)) = μ₂ x := by
  obtain ⟨σ, hσ, hfix, hconj⟩ := exists_even_perm_of_eqOn h₁ h₂ hW hagree
  exact ⟨σ, hσ, hfix, fun x => congrFun hconj x⟩

end Card

end Lemmata.AlgebraicSymmetricEF.Proof
