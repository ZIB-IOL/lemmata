module

public import Lemmata.AlgebraicSymmetricEF.Proof.MatchingRecurrence
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-!
# The matchings with prescribed partners, as a polynomial in the number of crossing edges

Let `A`, `B` be disjoint, and prescribe the partners of the vertices of a set `W`. The number of
perfect matchings of `A ∪ B` with `i` crossing edges and the prescribed partners is, up to a
positive constant, the number of all perfect matchings with `i` crossing edges times the value at
`i` of a polynomial of degree at most `|W|` with a nonnegative value at zero. The numbers of
matchings are positive whenever the parities allow it. For the nodes `1, 3, …, 2k + 1` there are
weights with which the weighted sum of the values of every polynomial of degree at most `k` is
its value at zero.
-/

namespace Lemmata.AlgebraicSymmetricEF.Proof

open Lemmata.ExtendedFormulations Equiv Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem disjoint_erase₂ {A B : Finset V} (h : Disjoint A B) (w b : V) :
    Disjoint ((A.erase w).erase b) ((B.erase w).erase b) :=
  h.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))

/-! ### The two steps of the induction -/

/-- The step for a pair with one vertex on each side. -/
theorem poly_step_cross {f f' g g' : ℕ → ℝ} {K' c : ℝ} {P' : ℝ[X]} {m : ℕ} (hK' : 0 < K')
    (hc : 0 < c) (hP' : P'.natDegree ≤ m) (h' : ∀ i, f' i * K' = g' i * P'.eval (i : ℝ))
    (hrec : ∀ i : ℕ, c * g' i = ((i : ℝ) + 1) * g (i + 1)) (hf0 : f 0 = 0)
    (hf : ∀ i, f (i + 1) = f' i) :
    ∃ K : ℝ, 0 < K ∧ ∃ P : ℝ[X], P.natDegree ≤ m + 1 ∧ 0 ≤ P.eval 0 ∧
      ∀ i : ℕ, f i * K = g i * P.eval (i : ℝ) := by
  refine ⟨K' * c, mul_pos hK' hc, X * P'.comp (X - C 1), ?_, by simp, fun i => ?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X, natDegree_comp, natDegree_X_sub_C, mul_one]
    omega
  · cases i with
    | zero => simp [hf0]
    | succ i =>
      rw [hf i, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_C]
      have e : ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) := by push_cast; ring
      rw [e]
      calc f' i * (K' * c) = (f' i * K') * c := by ring
        _ = g' i * P'.eval (i : ℝ) * c := by rw [h' i]
        _ = (c * g' i) * P'.eval (i : ℝ) := by ring
        _ = g (i + 1) * (((i + 1 : ℕ) : ℝ) * P'.eval (i : ℝ)) := by
          rw [hrec i]
          push_cast
          ring

/-- The step for a pair on one side. -/
theorem poly_step_inside {f g g' : ℕ → ℝ} {K' c N : ℝ} {P' : ℝ[X]} {m : ℕ} (hK' : 0 < K')
    (hc : 0 < c) (hN : 0 ≤ N) (hP' : P'.natDegree ≤ m) (hP'0 : 0 ≤ P'.eval 0)
    (h' : ∀ i : ℕ, f i * K' = g' i * P'.eval (i : ℝ))
    (hrec : ∀ i : ℕ, c * g' i = (N - i) * g i) :
    ∃ K : ℝ, 0 < K ∧ ∃ P : ℝ[X], P.natDegree ≤ m + 1 ∧ 0 ≤ P.eval 0 ∧
      ∀ i : ℕ, f i * K = g i * P.eval (i : ℝ) := by
  refine ⟨K' * c, mul_pos hK' hc, (C N - X) * P', ?_, ?_, fun i => ?_⟩
  · refine natDegree_mul_le.trans ?_
    have h1 : (C N - X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_C, natDegree_X]
      exact max_le (Nat.zero_le 1) le_rfl
    omega
  · rw [eval_mul, eval_sub, eval_C, eval_X, sub_zero]
    exact mul_nonneg hN hP'0
  · rw [eval_mul, eval_sub, eval_C, eval_X]
    calc f i * (K' * c) = (f i * K') * c := by ring
      _ = g' i * P'.eval (i : ℝ) * c := by rw [h' i]
      _ = (c * g' i) * P'.eval (i : ℝ) := by ring
      _ = g i * ((N - i) * P'.eval (i : ℝ)) := by
        rw [hrec i]
        ring

/-- The recurrence for edges inside `A`, over the reals. -/
theorem cnt_inside_real {A B : Finset V} (hAB : Disjoint A B) {w b : V} (hw : w ∈ A)
    (hb : b ∈ A) (hne : w ≠ b) (i : ℕ) :
    ((A.card : ℝ) * ((A.card : ℝ) - 1)) *
        (cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℝ) =
      ((A.card : ℝ) - i) * (cnt A B i : ℝ) := by
  have h := cnt_inside hAB hw hb hne i
  have h1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨w, hw⟩
  rcases Nat.lt_or_ge A.card i with hlt | hle
  · rw [cnt_eq_zero_of_lt hlt, mul_zero] at h
    rw [cnt_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    have h2 : ((A.card * (A.card - 1) * cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℕ) :
        ℝ) = 0 := by rw [h, Nat.cast_zero]
    rw [← h2]
    push_cast [Nat.cast_sub h1]
    ring
  · have h2 := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast [Nat.cast_sub h1, Nat.cast_sub hle] at h2
    linarith

/-! ### The polynomial -/

/-- **Prescribed partners.** The number of perfect matchings with `i` crossing edges in which the
vertices of `W` have prescribed partners is a positive multiple of the number of all perfect
matchings with `i` crossing edges times the value at `i` of a polynomial of degree at most `|W|`
whose value at zero is nonnegative. -/
theorem exists_poly : ∀ (m : ℕ) (W : Finset V), W.card ≤ m → ∀ (φ : V → V) (A B : Finset V),
    Disjoint A B →
    ∃ K : ℝ, 0 < K ∧ ∃ P : ℝ[X], P.natDegree ≤ m ∧ 0 ≤ P.eval 0 ∧
      ∀ i : ℕ, ((pm A B W φ i).card : ℝ) * K = (cnt A B i : ℝ) * P.eval (i : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro W hW φ A B _
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hW)
    refine ⟨1, one_pos, 1, by simp, by simp, fun i => ?_⟩
    rw [hW0, pm_empty A B φ id, eval_one, mul_one, mul_one]
    rfl
  | succ m ih =>
    intro W hW φ A B hAB
    have hzero : (∀ i, pm A B W φ i = ∅) →
        ∃ K : ℝ, 0 < K ∧ ∃ P : ℝ[X], P.natDegree ≤ m + 1 ∧ 0 ≤ P.eval 0 ∧
          ∀ i : ℕ, ((pm A B W φ i).card : ℝ) * K = (cnt A B i : ℝ) * P.eval (i : ℝ) := by
      intro h
      refine ⟨1, one_pos, 0, by simp, by simp, fun i => ?_⟩
      rw [h i]
      simp
    by_cases hW0 : W = ∅
    · refine ⟨1, one_pos, 1, by simp, by simp, fun i => ?_⟩
      rw [hW0, pm_empty A B φ id, eval_one, mul_one, mul_one]
      rfl
    obtain ⟨w, hwW⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
    have hcard : (W.erase w).card ≤ m := by
      rw [Finset.card_erase_of_mem hwW]
      omega
    by_cases hwU : w ∈ A ∪ B
    swap
    · -- `w` is not a vertex of the matchings
      by_cases hφ : φ w = w
      · obtain ⟨K, hK, P, hP, hP0, h⟩ := ih (W.erase w) hcard φ A B hAB
        refine ⟨K, hK, P, hP.trans (Nat.le_succ m), hP0, fun i => ?_⟩
        have e : pm A B W φ i = pm A B (W.erase w) φ i := by
          ext μ
          rw [mem_pm, mem_pm]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, fun x hx => h3 x (Finset.mem_of_mem_erase hx)⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, h2, fun x hx => ?_⟩
            by_cases hxw : x = w
            · rw [hxw, hφ]
              exact h1.2.2 w hwU
            · exact h3 x (Finset.mem_erase.mpr ⟨hxw, hx⟩)
        rw [e]
        exact h i
      · refine hzero fun i => ?_
        rw [Finset.eq_empty_iff_forall_notMem]
        intro μ hμ
        obtain ⟨h1, -, h3⟩ := mem_pm.mp hμ
        exact hφ (by rw [← h3 w hwW]; exact h1.2.2 w hwU)
    · -- `w` is a vertex of the matchings, with the prescribed partner `b`
      obtain ⟨b, hb⟩ : ∃ b, b = φ w := ⟨_, rfl⟩
      by_cases hbU : b ∈ A ∪ B ∧ b ≠ w
      swap
      · refine hzero fun i => ?_
        rw [Finset.eq_empty_iff_forall_notMem]
        intro μ hμ
        obtain ⟨h1, -, h3⟩ := mem_pm.mp hμ
        have h4 := h1.2.1 w hwU
        rw [h3 w hwW, ← hb] at h4
        exact hbU h4
      obtain ⟨hbU, hbw⟩ := hbU
      by_cases hcons : b ∈ W → φ b = w
      swap
      · refine hzero fun i => ?_
        rw [Finset.eq_empty_iff_forall_notMem]
        intro μ hμ
        obtain ⟨h1, -, h3⟩ := mem_pm.mp hμ
        refine hcons fun hbW => ?_
        rw [← h3 b hbW, hb, ← h3 w hwW, h1.1]
      -- the matchings with the partners prescribed on `W` contain the pair `w`, `b`
      obtain ⟨W', hW'def⟩ : ∃ W' : Finset V, W' = (W.erase w).erase b := ⟨_, rfl⟩
      have hW' : W'.card ≤ m := by
        rw [hW'def]
        exact (Finset.card_erase_le).trans hcard
      have hwW' : w ∉ W' := by
        rw [hW'def]
        simp
      have hbW' : b ∉ W' := by
        rw [hW'def]
        simp
      have hset : ∀ i, pm A B W φ i = (pm A B W' φ i).filter fun μ => μ w = b := by
        intro i
        ext μ
        rw [Finset.mem_filter, mem_pm, mem_pm]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨⟨h1, h2, fun x hx => h3 x ?_⟩, by rw [hb]; exact h3 w hwW⟩
          rw [hW'def] at hx
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩
          refine ⟨h1, h2, fun x hx => ?_⟩
          by_cases hxw : x = w
          · rw [hxw, ← hb]
            exact h4
          · by_cases hxb : x = b
            · rw [hxb, hcons (hxb ▸ hx), ← h4, h1.1]
            · refine h3 x ?_
              rw [hW'def]
              exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxw, hx⟩⟩
      have hcardi : ∀ i, (pm A B W φ i).card =
          if delta A w b ≤ i then
            (pm ((A.erase w).erase b) ((B.erase w).erase b) W' φ (i - delta A w b)).card
          else 0 := by
        intro i
        rw [hset i]
        exact card_filter_pair (Ne.symm hbw) hwU hbU hwW' hbW' φ i
      obtain ⟨K', hK', P', hP', hP'0, h'⟩ :=
        ih W' hW' φ _ _ (disjoint_erase₂ hAB w b)
      have hnotA : ∀ {x}, x ∈ B → x ∉ A := fun hx hx' => Finset.disjoint_left.mp hAB hx' hx
      have hnotB : ∀ {x}, x ∈ A → x ∉ B := fun hx hx' => Finset.disjoint_left.mp hAB hx hx'
      rcases Finset.mem_union.mp hwU with hwA | hwB <;>
        rcases Finset.mem_union.mp hbU with hbA | hbB
      · -- both vertices in `A`
        have hδ : delta A w b = 0 := by simp [delta, hwA, hbA]
        have hA2 : (1 : ℝ) < A.card := by
          exact_mod_cast Finset.one_lt_card.mpr ⟨w, hwA, b, hbA, Ne.symm hbw⟩
        refine poly_step_inside (f := fun i => ((pm A B W φ i).card : ℝ))
          (g := fun i => (cnt A B i : ℝ))
          (g' := fun i => (cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℝ))
          (N := A.card) (c := (A.card : ℝ) * ((A.card : ℝ) - 1)) hK'
          (mul_pos (by linarith) (by linarith)) (Nat.cast_nonneg _) hP' hP'0 (fun i => ?_)
          fun i => cnt_inside_real hAB hwA hbA (Ne.symm hbw) i
        rw [hcardi i, hδ, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
        exact h' i
      · -- `w` in `A`, `b` in `B`
        have hδ : delta A w b = 1 := by simp [delta, hwA, hnotA hbB]
        have hc : (0 : ℝ) < (A.card : ℝ) * B.card :=
          mul_pos (by exact_mod_cast Finset.card_pos.mpr ⟨w, hwA⟩)
            (by exact_mod_cast Finset.card_pos.mpr ⟨b, hbB⟩)
        refine poly_step_cross (f := fun i => ((pm A B W φ i).card : ℝ))
          (f' := fun i => ((pm ((A.erase w).erase b) ((B.erase w).erase b) W' φ i).card : ℝ))
          (g := fun i => (cnt A B i : ℝ))
          (g' := fun i => (cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℝ))
          hK' hc hP' h' (fun i => ?_) ?_ fun i => ?_
        · have := congrArg (Nat.cast : ℕ → ℝ) (cnt_cross hAB hwA hbB i)
          push_cast at this
          exact this
        · rw [hcardi 0, hδ, ite_eq_right (by omega), Nat.cast_zero]
        · rw [hcardi (i + 1), hδ, ite_eq_left (by omega), Nat.add_sub_cancel]
      · -- `w` in `B`, `b` in `A`
        have hδ : delta A w b = 1 := by simp [delta, hbA, hnotA hwB]
        have hc : (0 : ℝ) < (A.card : ℝ) * B.card :=
          mul_pos (by exact_mod_cast Finset.card_pos.mpr ⟨b, hbA⟩)
            (by exact_mod_cast Finset.card_pos.mpr ⟨w, hwB⟩)
        refine poly_step_cross (f := fun i => ((pm A B W φ i).card : ℝ))
          (f' := fun i => ((pm ((A.erase w).erase b) ((B.erase w).erase b) W' φ i).card : ℝ))
          (g := fun i => (cnt A B i : ℝ))
          (g' := fun i => (cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℝ))
          hK' hc hP' h' (fun i => ?_) ?_ fun i => ?_
        · have := congrArg (Nat.cast : ℕ → ℝ) (cnt_cross hAB hbA hwB i)
          rw [Finset.erase_right_comm (a := b), Finset.erase_right_comm (a := b)] at this
          push_cast at this
          exact this
        · rw [hcardi 0, hδ, ite_eq_right (by omega), Nat.cast_zero]
        · rw [hcardi (i + 1), hδ, ite_eq_left (by omega), Nat.add_sub_cancel]
      · -- both vertices in `B`
        have hδ : delta A w b = 0 := by simp [delta, hnotA hwB, hnotA hbB]
        have hB2 : (1 : ℝ) < B.card := by
          exact_mod_cast Finset.one_lt_card.mpr ⟨w, hwB, b, hbB, Ne.symm hbw⟩
        refine poly_step_inside (f := fun i => ((pm A B W φ i).card : ℝ))
          (g := fun i => (cnt A B i : ℝ))
          (g' := fun i => (cnt ((A.erase w).erase b) ((B.erase w).erase b) i : ℝ))
          (N := B.card) (c := (B.card : ℝ) * ((B.card : ℝ) - 1)) hK'
          (mul_pos (by linarith) (by linarith)) (Nat.cast_nonneg _) hP' hP'0 (fun i => ?_)
          fun i => ?_
        · rw [hcardi i, hδ, ite_eq_left (Nat.zero_le i), Nat.sub_zero]
          exact h' i
        · have := cnt_inside_real hAB.symm hwB hbB (Ne.symm hbw) i
          rwa [cnt_comm hAB, cnt_comm (disjoint_erase₂ hAB w b)] at this

/-! ### The numbers of matchings are positive -/

/-- There are perfect matchings of `A ∪ B` with `i` crossing edges whenever `i ≤ |A|`,
`i ≤ |B|`, and `|A| - i` and `|B| - i` are even. -/
theorem cnt_pos : ∀ (m : ℕ) (A B : Finset V), Disjoint A B → A.card + B.card = m → ∀ i : ℕ,
    i ≤ A.card → i ≤ B.card → Even (A.card - i) → Even (B.card - i) → 0 < cnt A B i := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A B hAB hm i hiA hiB heA heB
    have hnotA : ∀ {x}, x ∈ B → x ∉ A := fun hx hx' => Finset.disjoint_left.mp hAB hx' hx
    have hnotB : ∀ {x}, x ∈ A → x ∉ B := fun hx hx' => Finset.disjoint_left.mp hAB hx hx'
    cases i with
    | succ i =>
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have hA' : ((A.erase w).erase b).card = A.card - 1 := by
        rw [Finset.erase_eq_of_notMem (fun h => hnotA hb (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hw]
      have hB' : ((B.erase w).erase b).card = B.card - 1 := by
        rw [Finset.erase_eq_of_notMem (hnotB hw), Finset.card_erase_of_mem hb]
      have h1 := ih (A.card - 1 + (B.card - 1)) (by omega) _ _ (disjoint_erase₂ hAB w b)
        (by rw [hA', hB']) i (by rw [hA']; omega) (by rw [hB']; omega)
        (by rw [hA']; convert heA using 1; omega) (by rw [hB']; convert heB using 1; omega)
      have h2 := cnt_cross hAB hw hb i
      have h3 : 0 < A.card * B.card * cnt ((A.erase w).erase b) ((B.erase w).erase b) i :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h1
      rw [h2] at h3
      exact Nat.pos_of_ne_zero fun h0 => Nat.lt_irrefl 0 (by rwa [h0, Nat.mul_zero] at h3)
    | zero =>
      rw [Nat.sub_zero] at heA heB
      rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
      · rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
        · -- no vertices: the identity
          rw [Finset.card_eq_zero] at hA0 hB0
          rw [hA0, hB0, cnt]
          refine Finset.card_pos.mpr ⟨id, mem_pm.mpr ⟨?_, ?_, fun w hw => ?_⟩⟩
          · exact ⟨fun _ => rfl, fun v hv => by simp at hv, fun _ _ => rfl⟩
          · simp [crossing]
          · exact absurd hw (Finset.notMem_empty w)
        · -- a pair inside `B`
          have hB2 : 1 < B.card := by
            obtain ⟨r, hr⟩ := heB
            omega
          obtain ⟨w, hw, b, hb, hne⟩ := Finset.one_lt_card.mp hB2
          have hA' : ((A.erase w).erase b).card = A.card := by
            rw [Finset.erase_eq_of_notMem (fun h => hnotA hb (Finset.mem_of_mem_erase h)),
              Finset.erase_eq_of_notMem (hnotA hw)]
          have hB' : ((B.erase w).erase b).card = B.card - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩),
              Finset.card_erase_of_mem hw]
            omega
          have h1 := ih (A.card + (B.card - 2)) (by omega) _ _ (disjoint_erase₂ hAB w b)
            (by rw [hA', hB']) 0 (Nat.zero_le _) (Nat.zero_le _)
            (by rw [hA', Nat.sub_zero]; exact heA)
            (by
              rw [hB', Nat.sub_zero]
              obtain ⟨r, hr⟩ := heB
              exact ⟨r - 1, by omega⟩)
          have h2 := cnt_inside hAB.symm hw hb hne 0
          rw [cnt_comm hAB, cnt_comm (disjoint_erase₂ hAB w b), Nat.sub_zero] at h2
          have h3 : 0 < B.card * (B.card - 1) *
              cnt ((A.erase w).erase b) ((B.erase w).erase b) 0 :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h1
          rw [h2] at h3
          exact Nat.pos_of_ne_zero fun h0 => Nat.lt_irrefl 0 (by rwa [h0, Nat.mul_zero] at h3)
      · -- a pair inside `A`
        have hA2 : 1 < A.card := by
          obtain ⟨r, hr⟩ := heA
          omega
        obtain ⟨w, hw, b, hb, hne⟩ := Finset.one_lt_card.mp hA2
        have hA' : ((A.erase w).erase b).card = A.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩),
            Finset.card_erase_of_mem hw]
          omega
        have hB' : ((B.erase w).erase b).card = B.card := by
          rw [Finset.erase_eq_of_notMem (fun h => hnotB hb (Finset.mem_of_mem_erase h)),
            Finset.erase_eq_of_notMem (hnotB hw)]
        have h1 := ih (A.card - 2 + B.card) (by omega) _ _ (disjoint_erase₂ hAB w b)
          (by rw [hA', hB']) 0 (Nat.zero_le _) (Nat.zero_le _)
          (by
            rw [hA', Nat.sub_zero]
            obtain ⟨r, hr⟩ := heA
            exact ⟨r - 1, by omega⟩)
          (by rw [hB', Nat.sub_zero]; exact heB)
        have h2 := cnt_inside hAB hw hb hne 0
        rw [Nat.sub_zero] at h2
        have h3 : 0 < A.card * (A.card - 1) *
            cnt ((A.erase w).erase b) ((B.erase w).erase b) 0 :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h1
        rw [h2] at h3
        exact Nat.pos_of_ne_zero fun h0 => Nat.lt_irrefl 0 (by rwa [h0, Nat.mul_zero] at h3)

/-! ### Interpolation at the odd numbers -/

/-- The weights of the nodes `1, 3, …, 2k + 1`: the values at zero of the Lagrange basis
polynomials. -/
noncomputable def weight (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  (Lagrange.basis Finset.univ (fun j : Fin (k + 1) => 2 * (j : ℝ) + 1) j).eval 0

/-- **Extrapolation to zero.** For every polynomial of degree at most `k`, the weighted sum of
its values at `1, 3, …, 2k + 1` is its value at zero. -/
theorem sum_weight (k : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ k) :
    ∑ j : Fin (k + 1), weight k j * P.eval (2 * (j : ℝ) + 1) = P.eval 0 := by
  have hinj : Set.InjOn (fun j : Fin (k + 1) => 2 * (j : ℝ) + 1)
      (Finset.univ : Finset (Fin (k + 1))) := by
    intro a _ b _ h
    have h1 : ((a : ℕ) : ℝ) = (b : ℕ) := by
      have h2 : 2 * ((a : ℕ) : ℝ) + 1 = 2 * ((b : ℕ) : ℝ) + 1 := h
      linarith
    exact Fin.ext (by exact_mod_cast h1)
  have hdeg : P.degree < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
  have h := Lagrange.eq_interpolate hinj hdeg
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, weight, mul_comm]

end Lemmata.AlgebraicSymmetricEF.Proof
