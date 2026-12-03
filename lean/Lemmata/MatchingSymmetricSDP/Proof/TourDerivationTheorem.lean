module

public import Lemmata.MatchingSymmetricSDP.Proof.TourReduction
public import Lemmata.MatchingSymmetricSDP.Proof.TourSymmetrization

@[expose] public section

/-!
# Low-degree derivations in the ideal of the tours

A polynomial of degree `d` that vanishes on the tours of a set of vertices through a set of
positions of the same size has a derivation of degree `2 d - 1` from the tour constraints
(Theorem 4.4 of the paper). By induction on `d`: the difference of the polynomial and its image
under a transposition of two vertices is reduced to polynomials of degree `d - 1` on smaller
sets, so the polynomial is congruent to all its images under permutations of the vertices, hence
to its symmetrization, which is congruent to a constant; and the constant is zero.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial Equiv

variable {U P : Type*} [DecidableEq U] [DecidableEq P]

/-! ### Tours through two given cells -/

section TwoCells

variable {S : Finset U} {T : Finset P} {a u : U} {b v : P}

/-- A tour of the sets without `a`, `u` and without `b`, `v`, together with the cells `(a, b)`
and `(u, v)`, is a tour of `S` and `T`. -/
theorem bijOn_update₂ (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) (hb : b ∈ T)
    (hv : v ∈ T.erase b) {ν : U → P}
    (hν : Set.BijOn ν ((S.erase a).erase u : Finset U) ((T.erase b).erase v : Finset P)) :
    Set.BijOn (Function.update (Function.update ν u v) a b) S T := by
  have hu' : u ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩
  have h1 := bijOn_update hν (Finset.notMem_erase u _) (Finset.notMem_erase v _)
  rw [Finset.insert_erase hu', Finset.insert_erase hv] at h1
  have h2 := bijOn_update h1 (Finset.notMem_erase a S) (Finset.notMem_erase b T)
  rwa [Finset.insert_erase ha, Finset.insert_erase hb] at h2

omit [DecidableEq P] in
theorem card_erase₂ (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) :
    ((S.erase a).erase u).card + 2 = S.card := by
  have hu' : u ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩
  have h1 := Finset.card_erase_add_one hu'
  have h2 := Finset.card_erase_add_one ha
  omega

/-- The value of the combination at a tour through the cells `(a, b)` and `(u, v)`. -/
theorem eval_comb_update₂ (hau : a ≠ u) (hb : b ∈ T) (hv : v ∈ T.erase b) (ν : U → P)
    {R : P → P → MvPolynomial (U × P) ℝ}
    (hR : R b v ∈ supported ℝ (cellsIn ((S.erase a).erase u) ((T.erase b).erase v))) :
    eval (tourPoint (Function.update (Function.update ν u v) a b)) (comb T a u R) =
      eval (tourPoint ν) (R b v) := by
  have hxa : ∀ b', eval (tourPoint (Function.update (Function.update ν u v) a b))
      (X (a, b')) = if b = b' then 1 else 0 := fun b' => by
    rw [eval_var, Function.update_self]
  have hxu : ∀ v', eval (tourPoint (Function.update (Function.update ν u v) a b))
      (X (u, v')) = if v = v' then 1 else 0 := fun v' => by
    rw [eval_var, Function.update_of_ne (Ne.symm hau), Function.update_self]
  rw [comb, map_sum, Finset.sum_eq_single b]
  · rw [map_sum, Finset.sum_eq_single v]
    · rw [map_mul, map_mul, hxa b, hxu v, ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]
      have h1 : R b v ∈ supported ℝ (cellsIn (S.erase a) ((T.erase b).erase v)) :=
        supported_mono (cellsIn_mono (Finset.erase_subset _ _) (Finset.Subset.refl _)) hR
      rw [eval_update (Finset.notMem_erase a S) b _ h1,
        eval_update (Finset.notMem_erase u _) v _ hR]
    · intro v' _ hv'
      rw [map_mul, map_mul, hxu v', ite_eq_right (Ne.symm hv'), mul_zero, mul_zero]
    · intro h
      exact absurd hv h
  · intro b' _ hb'
    rw [map_sum]
    refine Finset.sum_eq_zero fun v' _ => ?_
    rw [map_mul, map_mul, hxa b', ite_eq_right (Ne.symm hb'), zero_mul, mul_zero]
  · intro h
    exact absurd hb h

end TwoCells

/-- **From a reduced polynomial to a derivation.** If the theorem holds in degree `d` for all
sets, a reduced polynomial that vanishes on the tours of `S` and `T` has a derivation of degree
`2 (d + 1) - 1`. -/
theorem mem_of_reduced {d : ℕ} (hd : 1 ≤ d)
    (hT : ∀ (S : Finset U) (T : Finset P), S.card = T.card →
      ∀ F ∈ supported ℝ (cellsIn S T), F.totalDegree ≤ d →
      (∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) → F ∈ tourDerivations S T (2 * d - 1))
    {S : Finset U} {T : Finset P} (hST : S.card = T.card) {a u : U} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) {G : MvPolynomial (U × P) ℝ} (hG : G ∈ reduced S T a u d)
    (hvan : ∀ π, Set.BijOn π S T → eval (tourPoint π) G = 0) :
    G ∈ tourDerivations S T (2 * (d + 1) - 1) := by
  obtain ⟨R, hR, hcong⟩ := mem_reduced.mp hG
  have hcomb0 : ∀ π, Set.BijOn π S T → eval (tourPoint π) (comb T a u R) = 0 := by
    intro π hπ
    have h1 := eval_of_mem hπ hcong
    rw [map_sub, hvan π hπ, zero_sub, neg_eq_zero] at h1
    exact h1
  have hcomb : comb T a u R ∈ tourDerivations S T (2 * (d + 1) - 1) := by
    refine Submodule.sum_mem _ fun b hb => Submodule.sum_mem _ fun v hv => ?_
    have hu' : u ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hau, hu⟩
    have hcard : ((S.erase a).erase u).card = ((T.erase b).erase v).card := by
      have h1 := card_erase₂ ha hu hau
      have h2 := Finset.card_erase_add_one hv
      have h3 := Finset.card_erase_add_one hb
      omega
    have h1 := hT _ _ hcard (R b v) (hR b v).1 (hR b v).2 fun ν hν => by
      rw [← eval_comb_update₂ hau hb hv ν (hR b v).1]
      exact hcomb0 _ (bijOn_update₂ ha hu hau hb hv hν)
    have h2 := mul_X_mem (Finset.notMem_erase u _) (Finset.notMem_erase v _) h1
    rw [Finset.insert_erase hu', Finset.insert_erase hv] at h2
    have h3 := mul_X_mem (Finset.notMem_erase a S) (Finset.notMem_erase b T) h2
    rw [Finset.insert_erase ha, Finset.insert_erase hb] at h3
    have e : R b v * (X (a, b) * X (u, v)) = R b v * X (u, v) * X (a, b) := by ring
    rw [e]
    exact derivations_mono S T (by omega) h3
  have e : G = (G - comb T a u R) + comb T a u R := by ring
  rw [e]
  exact Submodule.add_mem _ (derivations_mono S T (by omega) hcong) hcomb

/-! ### Degree one -/

/-- For a polynomial `F` of degree at most one in the variables of `S` and `T`, the difference
`F - τ F` is a combination of the differences `x_{a,j} - x_{u,j}`. -/
theorem exists_sub_swap_eq {S : Finset U} {T : Finset P} (a u : U)
    {F : MvPolynomial (U × P) ℝ} (hF : F ∈ supported ℝ (cellsIn S T))
    (hd : F.totalDegree ≤ 1) :
    ∃ δ : P → ℝ, F - vertexPerm (swap a u) F = ∑ j ∈ T, δ j • (X (a, j) - X (u, j)) := by
  let A : Submodule ℝ (MvPolynomial (U × P) ℝ) :=
    { carrier := {F | ∃ δ : P → ℝ, F - vertexPerm (swap a u) F =
        ∑ j ∈ T, δ j • (X (a, j) - X (u, j))}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro F G ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩
        refine ⟨δ₁ + δ₂, ?_⟩
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← h₁, ← h₂, map_add]
        ring
      smul_mem' := by
        rintro c F ⟨δ, h⟩
        refine ⟨c • δ, ?_⟩
        have e : ∑ j ∈ T, (c • δ) j • ((X (a, j) : MvPolynomial (U × P) ℝ) - X (u, j)) =
            c • ∑ j ∈ T, δ j • ((X (a, j) : MvPolynomial (U × P) ℝ) - X (u, j)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [e, ← h, map_smul, smul_sub] }
  refine mem_of_mono_mem A (cellsIn S T) 1 (fun m hm hS => ?_) hF hd
  have hsingle : ∀ (j : P) (c : ℝ), j ∈ T →
      ∑ w ∈ T, (Pi.single j c : P → ℝ) w • ((X (a, w) : MvPolynomial (U × P) ℝ) - X (u, w)) =
        c • (X (a, j) - X (u, j)) := by
    intro j c hj
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro w _ hw
      rw [Pi.single_eq_of_ne hw, zero_smul]
    · intro h
      exact absurd hj h
  rcases Nat.lt_or_ge (Multiset.card m) 1 with h0 | h1
  · have hm0 : m = 0 := Multiset.card_eq_zero.mp (by omega)
    refine ⟨0, ?_⟩
    rw [hm0, mono_zero, map_one]
    simp
  · obtain ⟨e, rfl⟩ := Multiset.card_eq_one.mp (le_antisymm hm h1)
    have heS := hS e (Multiset.mem_singleton_self e)
    obtain ⟨x, j⟩ := e
    have hjT : j ∈ T := heS.2
    have hmono : mono ({(x, j)} : Multiset (U × P)) = X (x, j) := by
      rw [← Multiset.cons_zero, mono_cons, mono_zero, mul_one]
    change ∃ δ : P → ℝ, _
    rw [hmono, vertexPerm_X]
    by_cases hxa : x = a
    · refine ⟨Pi.single j 1, ?_⟩
      rw [hsingle j 1 hjT, hxa, swap_apply_left, one_smul]
    · by_cases hxu : x = u
      · refine ⟨Pi.single j (-1), ?_⟩
        rw [hsingle j (-1) hjT, hxu, swap_apply_right, neg_one_smul, neg_sub]
      · refine ⟨0, ?_⟩
        rw [swap_apply_of_ne_of_ne hxa hxu]
        simp

omit [DecidableEq P] in
/-- The transposition of two vertices of `S` maps `S` bijectively to itself. -/
theorem bijOn_swap {S : Finset U} {a u : U} (ha : a ∈ S) (hu : u ∈ S) :
    Set.BijOn (swap a u) S S :=
  Equiv.bijOn' _ (fun _ hx => swap_mem ha hu hx) fun x hx => by
    rw [symm_swap]
    exact swap_mem ha hu hx

/-- The image under a transposition of two vertices of `S` of a polynomial that vanishes on the
tours of `S` and `T` vanishes on them. -/
theorem eval_vertexPerm_swap {S : Finset U} {T : Finset P} {a u : U} (ha : a ∈ S)
    (hu : u ∈ S) {F : MvPolynomial (U × P) ℝ}
    (hF : ∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) {π : U → P}
    (hπ : Set.BijOn π S T) : eval (tourPoint π) (vertexPerm (swap a u) F) = 0 := by
  rw [eval_vertexPerm]
  exact hF _ (hπ.comp (bijOn_swap ha hu))

/-- **The transposition claim in degree one.** For a polynomial `F` of degree at most one that
vanishes on the tours of `S` and `T`, the difference `F - τ F` is a multiple of the difference of
the constraints of the two vertices. -/
theorem sub_swap_mem_one [Nonempty P] {S : Finset U} {T : Finset P} (hST : S.card = T.card)
    {a u : U} (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) {F : MvPolynomial (U × P) ℝ}
    (hF : F ∈ supported ℝ (cellsIn S T)) (hd : F.totalDegree ≤ 1)
    (hvan : ∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) :
    F - vertexPerm (swap a u) F ∈ tourDerivations S T 1 := by
  obtain ⟨δ, hδ⟩ := exists_sub_swap_eq (S := S) (T := T) a u hF hd
  -- the coefficients agree
  have hkey : ∀ b ∈ T, ∀ v ∈ T, b ≠ v → δ b = δ v := by
    intro b hb v hv hne
    have hv' : v ∈ T.erase b := Finset.mem_erase.mpr ⟨Ne.symm hne, hv⟩
    have hcard : ((S.erase a).erase u).card = ((T.erase b).erase v).card := by
      have h1 := card_erase₂ ha hu hau
      have h2 := Finset.card_erase_add_one hv'
      have h3 := Finset.card_erase_add_one hb
      omega
    obtain ⟨ν, hν⟩ := exists_bijOn _ ((S.erase a).erase u) ((T.erase b).erase v) rfl hcard.symm
    have hπ := bijOn_update₂ ha hu hau hb hv' hν
    have h0 : eval (tourPoint (Function.update (Function.update ν u v) a b))
        (F - vertexPerm (swap a u) F) = 0 := by
      rw [map_sub, hvan _ hπ, eval_vertexPerm_swap ha hu hvan hπ, sub_zero]
    rw [hδ, map_sum] at h0
    have hterm : ∀ j ∈ T, eval (tourPoint (Function.update (Function.update ν u v) a b))
        (δ j • ((X (a, j) : MvPolynomial (U × P) ℝ) - X (u, j))) =
          δ j * ((if b = j then 1 else 0) - if v = j then 1 else 0) := by
      intro j _
      rw [smul_eq_C_mul, map_mul, eval_C, map_sub, eval_var, eval_var, Function.update_self,
        Function.update_of_ne (Ne.symm hau), Function.update_self]
    rw [Finset.sum_congr rfl hterm] at h0
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hb, hv, ite_true] at h0
    linarith
  by_cases hne : T.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hall : ∀ j ∈ T, δ j = δ j₀ := by
      intro j hj
      by_cases h : j = j₀
      · rw [h]
      · exact hkey j hj j₀ hj₀ h
    have e : F - vertexPerm (swap a u) F =
        δ j₀ • (1 * (∑ j ∈ T, X (a, j) - 1) - 1 * (∑ j ∈ T, X (u, j) - 1)) := by
      rw [hδ, one_mul, one_mul, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [hall j hj]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact mul_rowSum_mem ha (by rw [totalDegree_one])
    · exact mul_rowSum_mem hu (by rw [totalDegree_one])
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hδ, hne, Finset.sum_empty]
    exact Submodule.zero_mem _

/-! ### From transpositions to all permutations -/

/-- **From transpositions to a derivation.** If `F - τ F` has a derivation of degree `D ≥ d` for
all polynomials `F` of degree at most `d` that vanish on the tours of `S` and `T` and all
transpositions `τ` of vertices of `S`, then every such `F` has a derivation of degree `D`. -/
theorem mem_of_swap [Nonempty P] {S : Finset U} {T : Finset P} (hST : S.card = T.card)
    {d D : ℕ} (hdD : d ≤ D)
    (hclaim : ∀ F ∈ supported ℝ (cellsIn S T), F.totalDegree ≤ d →
      (∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) →
      ∀ a ∈ S, ∀ u ∈ S, a ≠ u → F - vertexPerm (swap a u) F ∈ tourDerivations S T D)
    {F : MvPolynomial (U × P) ℝ} (hF : F ∈ supported ℝ (cellsIn S T))
    (hdeg : F.totalDegree ≤ d) (hvan : ∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) :
    F ∈ tourDerivations S T D := by
  have hall : ∀ σ : Perm {v // v ∈ S}, ∀ F ∈ supported ℝ (cellsIn S T), F.totalDegree ≤ d →
      (∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) →
      F - vertexPerm (Perm.ofSubtype σ) F ∈ tourDerivations S T D := by
    intro σ
    induction σ using Perm.swap_induction_on with
    | one =>
      intro F _ _ _
      rw [map_one, vertexPerm_one, sub_self]
      exact Submodule.zero_mem _
    | swap_mul f x y hxy ih =>
      intro F hF hdeg hvan
      have hf := ih F hF hdeg hvan
      have hF'S : vertexPerm (Perm.ofSubtype f) F ∈ supported ℝ (cellsIn S T) :=
        vertexPerm_mem_supported (fun v hv => ofSubtype_mem f hv) hF
      have hF'd : (vertexPerm (Perm.ofSubtype f) F).totalDegree ≤ d :=
        (totalDegree_vertexPerm_le _ F).trans hdeg
      have hbij : Set.BijOn (Perm.ofSubtype f) S S :=
        Equiv.bijOn' _ (fun v hv => ofSubtype_mem f hv) fun v hv => by
          rw [← Perm.inv_def, ← map_inv]
          exact ofSubtype_mem f⁻¹ hv
      have hF'v : ∀ π, Set.BijOn π S T →
          eval (tourPoint π) (vertexPerm (Perm.ofSubtype f) F) = 0 := fun π hπ => by
        rw [eval_vertexPerm]
        exact hvan _ (hπ.comp hbij)
      have h2 := hclaim _ hF'S hF'd hF'v x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h)
      have e : F - vertexPerm (Perm.ofSubtype (swap x y * f)) F =
          (F - vertexPerm (Perm.ofSubtype f) F) + (vertexPerm (Perm.ofSubtype f) F -
            vertexPerm (swap x.1 y.1) (vertexPerm (Perm.ofSubtype f) F)) := by
        rw [map_mul, Perm.ofSubtype_swap_eq, vertexPerm_mul]
        ring
      rw [e]
      exact Submodule.add_mem _ hf h2
  have hsum : Fintype.card (Perm {v // v ∈ S}) • F - tourSymm S F ∈ tourDerivations S T D := by
    rw [tourSymm_apply, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun σ _ => hall σ F hF hdeg hvan
  obtain ⟨c, hc⟩ := tourSymm_sub_const_mem S T d hF hdeg
  have hNc : Fintype.card (Perm {v // v ∈ S}) • F - C c ∈ tourDerivations S T D := by
    have h := Submodule.add_mem _ hsum (derivations_mono S T hdD hc)
    rwa [sub_add_sub_cancel] at h
  obtain ⟨π, hπ⟩ := exists_bijOn _ S T rfl hST.symm
  have h0 := eval_of_mem hπ hNc
  rw [map_sub, map_nsmul, hvan π hπ, smul_zero, zero_sub, eval_C, neg_eq_zero] at h0
  rw [h0, map_zero, sub_zero] at hNc
  have hN : (Fintype.card (Perm {v // v ∈ S}) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have e : F = (Fintype.card (Perm {v // v ∈ S}) : ℝ)⁻¹ •
      (Fintype.card (Perm {v // v ∈ S}) • F) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ hNc

/-! ### The theorem -/

/-- **Theorem 4.4.** A polynomial of degree at most `d` in the variables of a set `S` of vertices
and a set `T` of positions of the same size that vanishes on the tours of `S` through `T` has a
derivation of degree `2 d - 1` from the tour constraints. -/
theorem mem_of_eval_eq_zero [Nonempty P] :
    ∀ (d : ℕ) (S : Finset U) (T : Finset P), S.card = T.card →
      ∀ F ∈ supported ℝ (cellsIn S T), F.totalDegree ≤ d →
      (∀ π, Set.BijOn π S T → eval (tourPoint π) F = 0) →
        F ∈ tourDerivations S T (2 * d - 1) := by
  intro d
  induction d with
  | zero =>
    intro S T hST F _ hdeg hvan
    have h0 : F.totalDegree = 0 := Nat.le_zero.mp hdeg
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    obtain ⟨π, hπ⟩ := exists_bijOn _ S T rfl hST.symm
    have h1 := hvan π hπ
    rw [h0, eval_C] at h1
    rw [h0, h1, map_zero]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro S T hST F hF hdeg hvan
    refine mem_of_swap hST (d := d + 1) (by omega)
      (fun F hF hdeg hvan a ha u hu hau => ?_) hF hdeg hvan
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact sub_swap_mem_one hST ha hu hau hF hdeg hvan
    · exact mem_of_reduced hd ih hST ha hu hau
        (sub_swap_mem_reduced ha hu hau hF hdeg) fun π hπ => by
          rw [map_sub, hvan π hπ, eval_vertexPerm_swap ha hu hvan hπ, sub_zero]

omit [DecidableEq U] [DecidableEq P] in
theorem cellsIn_univ [Fintype U] [Fintype P] :
    cellsIn (Finset.univ : Finset U) (Finset.univ : Finset P) = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

/-- **Theorem 4.4**, for all vertices and all positions: a polynomial that vanishes at the
points of all bijections from the vertices to the positions has a derivation of degree
`2 deg F - 1`. -/
theorem mem_univ_of_eval_eq_zero [Fintype U] [Fintype P]
    (hcard : Fintype.card U = Fintype.card P) (F : MvPolynomial (U × P) ℝ)
    (hvan : ∀ σ : U ≃ P, eval (tourPoint σ) F = 0) :
    F ∈ tourDerivations Finset.univ Finset.univ (2 * F.totalDegree - 1) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hU : IsEmpty U := Fintype.card_eq_zero_iff.mp (by
      rw [hcard]
      exact Fintype.card_eq_zero_iff.mpr hP)
    have h0 := hvan (Equiv.equivOfIsEmpty U P)
    rw [eq_C_of_isEmpty F, eval_C] at h0
    rw [eq_C_of_isEmpty F, h0, map_zero]
    exact Submodule.zero_mem _
  · refine mem_of_eval_eq_zero F.totalDegree Finset.univ Finset.univ
      (by rw [Finset.card_univ, Finset.card_univ, hcard]) F ?_ le_rfl fun π hπ => ?_
    · rw [cellsIn_univ, supported_univ]
      exact Algebra.mem_top
    · rw [Finset.coe_univ, Finset.coe_univ] at hπ
      have hbij : Function.Bijective π := Set.bijOn_univ.mp hπ
      exact hvan (Equiv.ofBijective π hbij)

end Lemmata.MatchingSymmetricSDP.Tour
