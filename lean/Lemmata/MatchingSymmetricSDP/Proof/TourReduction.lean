module

public import Lemmata.MatchingSymmetricSDP.Proof.TourRestriction

@[expose] public section

/-!
# Reduction to smaller sets of vertices and positions

Let `a` and `u` be two vertices. A polynomial all of whose monomials contain a cell with the
vertex `a` or the vertex `u` is congruent to a combination `∑ R_{bv} x_{a,b} x_{u,v}`: a cell
`(a, b)` is completed by a cell `(u, v)` with the constraint of the vertex `u`, and the
coefficient is contracted along the two cells. The coefficients are polynomials of smaller degree
in the variables of the sets without `a`, `u` and without `b`, `v`. The difference of a
polynomial and its image under the transposition of `a` and `u` has this form.
-/

namespace Lemmata.MatchingSymmetricSDP.Tour

open MvPolynomial Equiv

variable {U P : Type*} [DecidableEq U] [DecidableEq P]

/-- The combination `∑ R_{bv} x_{a,b} x_{u,v}`, over the pairs of different positions `b`, `v`
of `T`. -/
noncomputable def comb (T : Finset P) (a u : U) (R : P → P → MvPolynomial (U × P) ℝ) :
    MvPolynomial (U × P) ℝ :=
  ∑ b ∈ T, ∑ v ∈ T.erase b, R b v * (X (a, b) * X (u, v))

omit [DecidableEq U] in
theorem comb_add (T : Finset P) (a u : U) (R R' : P → P → MvPolynomial (U × P) ℝ) :
    comb T a u (R + R') = comb T a u R + comb T a u R' := by
  simp only [comb, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq U] in
theorem comb_smul (T : Finset P) (a u : U) (c : ℝ) (R : P → P → MvPolynomial (U × P) ℝ) :
    comb T a u (c • R) = c • comb T a u R := by
  simp only [comb, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- The polynomials that are congruent, in degree `d + 2`, to a combination
`∑ R_{bv} x_{a,b} x_{u,v}` with coefficients of degree at most `d` in the variables of the
smaller sets. -/
noncomputable def reduced (S : Finset U) (T : Finset P) (a u : U) (d : ℕ) :
    Submodule ℝ (MvPolynomial (U × P) ℝ) where
  carrier := {G | ∃ R : P → P → MvPolynomial (U × P) ℝ,
    (∀ b v, R b v ∈ supported ℝ (cellsIn ((S.erase a).erase u) ((T.erase b).erase v)) ∧
      (R b v).totalDegree ≤ d) ∧
    G - comb T a u R ∈ tourDerivations S T (d + 2)}
  zero_mem' := by
    refine ⟨0, fun b v => ⟨Subalgebra.zero_mem _, ?_⟩, ?_⟩
    · rw [Pi.zero_apply, Pi.zero_apply, totalDegree_zero]
      exact Nat.zero_le d
    · have e : comb T a u 0 = 0 := by simp [comb]
      rw [e, sub_zero]
      exact Submodule.zero_mem _
  add_mem' := by
    rintro G G' ⟨R, hR, h⟩ ⟨R', hR', h'⟩
    refine ⟨R + R', fun b v => ⟨Subalgebra.add_mem _ (hR b v).1 (hR' b v).1, ?_⟩, ?_⟩
    · exact (totalDegree_add _ _).trans (max_le (hR b v).2 (hR' b v).2)
    · have e : G + G' - comb T a u (R + R') = (G - comb T a u R) + (G' - comb T a u R') := by
        rw [comb_add]
        ring
      rw [e]
      exact Submodule.add_mem _ h h'
  smul_mem' := by
    rintro c G ⟨R, hR, h⟩
    refine ⟨c • R, fun b v => ⟨Subalgebra.smul_mem _ (hR b v).1 c, ?_⟩, ?_⟩
    · exact (totalDegree_smul_le _ _).trans (hR b v).2
    · have e : c • G - comb T a u (c • R) = c • (G - comb T a u R) := by
        rw [comb_smul, smul_sub]
      rw [e]
      exact Submodule.smul_mem _ c h

theorem mem_reduced {S : Finset U} {T : Finset P} {a u : U} {d : ℕ}
    {G : MvPolynomial (U × P) ℝ} :
    G ∈ reduced S T a u d ↔ ∃ R : P → P → MvPolynomial (U × P) ℝ,
      (∀ b v, R b v ∈ supported ℝ (cellsIn ((S.erase a).erase u) ((T.erase b).erase v)) ∧
        (R b v).totalDegree ≤ d) ∧
      G - comb T a u R ∈ tourDerivations S T (d + 2) :=
  Iff.rfl

/-- The roles of `a` and `u` can be exchanged. -/
theorem reduced_symm {S : Finset U} {T : Finset P} {a u : U} {d : ℕ}
    {G : MvPolynomial (U × P) ℝ} (h : G ∈ reduced S T u a d) : G ∈ reduced S T a u d := by
  obtain ⟨R, hR, hG⟩ := mem_reduced.mp h
  refine mem_reduced.mpr ⟨fun b v => R v b, fun b v => ⟨?_, (hR v b).2⟩, ?_⟩
  · have h1 := (hR v b).1
    rwa [Finset.erase_right_comm (a := u), Finset.erase_right_comm (a := v)] at h1
  · have e : comb T a u (fun b v => R v b) = comb T u a R := by
      simp only [comb]
      rw [Finset.sum_comm' (s' := fun v => T.erase v) (t' := T)]
      · exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by ring
      · intro b v
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hb, hvb, hv⟩
          exact ⟨⟨Ne.symm hvb, hb⟩, hv⟩
        · rintro ⟨⟨hbv, hb⟩, hv⟩
          exact ⟨hb, Ne.symm hbv, hv⟩
    rw [e]
    exact hG

/-- A polynomial times the variable of a cell with the vertex `a` is reduced. -/
theorem X_mul_mem_reduced {S : Finset U} {T : Finset P} {a u : U} {b : P} {d : ℕ}
    (ha : a ∈ S) (hu : u ∈ S) (hau : a ≠ u) (hb : b ∈ T) {L : MvPolynomial (U × P) ℝ}
    (hL : L ∈ supported ℝ (cellsIn S T)) (hd : L.totalDegree ≤ d) :
    X (a, b) * L ∈ reduced S T a u d := by
  let R : P → P → MvPolynomial (U × P) ℝ :=
    fun b' v => if b' = b then restr u v (restr a b L) else 0
  refine mem_reduced.mpr ⟨R, fun b' v => ?_, ?_⟩
  · change (if b' = b then restr u v (restr a b L) else 0) ∈ _ ∧
      (if b' = b then restr u v (restr a b L) else 0).totalDegree ≤ d
    split_ifs with h
    · refine ⟨?_, (totalDegree_restr_le u v _).trans ((totalDegree_restr_le a b L).trans hd)⟩
      rw [h]
      exact restr_mem_supported u v (restr_mem_supported a b hL)
    · refine ⟨Subalgebra.zero_mem _, ?_⟩
      rw [totalDegree_zero]
      exact Nat.zero_le d
  · have hcomb : comb T a u R = ∑ v ∈ T.erase b,
        restr u v (restr a b L) * (X (a, b) * X (u, v)) := by
      simp only [comb]
      rw [Finset.sum_eq_single b]
      · exact Finset.sum_congr rfl fun v _ => by simp only [R, ↓reduceIte]
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun v _ => by simp only [R, hb', ↓reduceIte, zero_mul]
      · intro h
        exact absurd hb h
    rw [hcomb]
    have hx1 : (L * X (a, b)).totalDegree ≤ d + 1 :=
      (totalDegree_mul L _).trans (by rw [totalDegree_X]; omega)
    have hα : (L * X (a, b)) * (∑ v ∈ T, X (u, v) - 1) ∈ tourDerivations S T (d + 2) :=
      mul_rowSum_mem hu (by omega)
    have hsum : ∑ v ∈ T, (X (u, v) : MvPolynomial (U × P) ℝ) =
        X (u, b) + ∑ v ∈ T.erase b, X (u, v) := (Finset.add_sum_erase _ _ hb).symm
    have hγ : L * (X (a, b) * X (u, b)) ∈ tourDerivations S T (d + 2) :=
      mul_col_mem ha hu hb hau (by omega)
    have hε : ∀ v ∈ T.erase b, L * X (a, b) * X (u, v) -
        restr u v (restr a b L) * (X (a, b) * X (u, v)) ∈ tourDerivations S T (d + 2) := by
      intro v hv
      have hvT : v ∈ T := Finset.mem_of_mem_erase hv
      have h1 := mul_mem' (mul_sub_restr_mem ha hb hL hd) (q := X (u, v)) (e := 1)
        (totalDegree_X _).le
      have h2 := mul_mem' (mul_sub_restr_mem (S := S) (T := T) hu hvT (L := restr a b L)
        (d := d) (supported_mono (cellsIn_mono (Finset.erase_subset _ _)
          (Finset.erase_subset _ _)) (restr_mem_supported a b hL))
        ((totalDegree_restr_le a b L).trans hd)) (q := X (a, b)) (e := 1) (totalDegree_X _).le
      have e : L * X (a, b) * X (u, v) -
          restr u v (restr a b L) * (X (a, b) * X (u, v)) =
          (L * X (a, b) - restr a b L * X (a, b)) * X (u, v) +
            (restr a b L * X (u, v) - restr u v (restr a b L) * X (u, v)) * X (a, b) := by ring
      rw [e]
      exact Submodule.add_mem _ h1 h2
    have e : X (a, b) * L - ∑ v ∈ T.erase b,
          restr u v (restr a b L) * (X (a, b) * X (u, v)) =
        L * (X (a, b) * X (u, b)) +
          ∑ v ∈ T.erase b, (L * X (a, b) * X (u, v) -
            restr u v (restr a b L) * (X (a, b) * X (u, v))) -
          (L * X (a, b)) * (∑ v ∈ T, X (u, v) - 1) := by
      rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hγ (Submodule.sum_mem _ hε)) hα

/-- A product of at most `d + 1` variables of cells of `S` and `T`, one of them with the vertex
`a` or the vertex `u`, is reduced. -/
theorem mono_mem_reduced {S : Finset U} {T : Finset P} {a u : U} {d : ℕ} (ha : a ∈ S)
    (hu : u ∈ S) (hau : a ≠ u) {m : Multiset (U × P)} (hm : Multiset.card m ≤ d + 1)
    (hS : ∀ e ∈ m, e ∈ cellsIn S T) (htouch : ∃ e ∈ m, e.1 = a ∨ e.1 = u) :
    mono m ∈ reduced S T a u d := by
  obtain ⟨e, he, hor⟩ := htouch
  obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.card_cons] at hm
  have hL : mono m' ∈ supported ℝ (cellsIn S T) :=
    mono_mem_supported fun e' he' => hS e' (Multiset.mem_cons_of_mem he')
  have hd : (mono m').totalDegree ≤ d := (totalDegree_mono_le m').trans (by omega)
  have heS := hS e (Multiset.mem_cons_self e m')
  obtain ⟨x, b⟩ := e
  rw [mono_cons]
  rcases hor with h | h
  · have hx : x = a := h
    rw [hx]
    exact X_mul_mem_reduced ha hu hau heS.2 hL hd
  · have hx : x = u := h
    rw [hx]
    exact reduced_symm (X_mul_mem_reduced hu ha (Ne.symm hau) heS.2 hL hd)

/-- For a polynomial `F` of degree at most `d + 1` in the variables of `S` and `T`, the
difference `F - τ F` for the transposition `τ` of the vertices `a` and `u` is reduced. -/
theorem sub_swap_mem_reduced {S : Finset U} {T : Finset P} {a u : U} {d : ℕ} (ha : a ∈ S)
    (hu : u ∈ S) (hau : a ≠ u) {F : MvPolynomial (U × P) ℝ}
    (hF : F ∈ supported ℝ (cellsIn S T)) (hd : F.totalDegree ≤ d + 1) :
    F - vertexPerm (swap a u) F ∈ reduced S T a u d := by
  obtain ⟨Φ, happ⟩ : ∃ Φ : MvPolynomial (U × P) ℝ →ₗ[ℝ] MvPolynomial (U × P) ℝ,
      ∀ G, Φ G = G - vertexPerm (swap a u) G :=
    ⟨LinearMap.id - (vertexPerm (swap a u)).toLinearMap, fun G => by
      rw [LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]⟩
  have h := mem_of_mono_mem ((reduced S T a u d).comap Φ) (cellsIn S T) (d + 1)
    (fun m hm hS => ?_) hF hd
  · rwa [Submodule.mem_comap, happ] at h
  rw [Submodule.mem_comap, happ]
  by_cases htouch : ∃ e ∈ m, e.1 = a ∨ e.1 = u
  · refine Submodule.sub_mem _ (mono_mem_reduced ha hu hau hm hS htouch) ?_
    rw [vertexPerm_mono]
    refine mono_mem_reduced ha hu hau (by rwa [Multiset.card_map]) (fun e' he' => ?_) ?_
    · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      exact ⟨swap_mem ha hu (hS e he).1, (hS e he).2⟩
    · obtain ⟨e, he, hor⟩ := htouch
      refine ⟨Prod.map (swap a u) id e, Multiset.mem_map_of_mem _ he, ?_⟩
      rcases hor with h | h
      · refine Or.inr ?_
        change swap a u e.1 = u
        rw [h, swap_apply_left]
      · refine Or.inl ?_
        change swap a u e.1 = a
        rw [h, swap_apply_right]
  · push Not at htouch
    rw [vertexPerm_mono_of_fixed, sub_self]
    · exact Submodule.zero_mem _
    · intro e he
      exact swap_apply_of_ne_of_ne (htouch e he).1 (htouch e he).2

end Lemmata.MatchingSymmetricSDP.Tour
