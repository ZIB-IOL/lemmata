module

public import Lemmata.PolyhedralPPAD.Field.CalcField
public import Lemmata.PolyhedralPPAD.Field.Main
public import Lemmata.PolyhedralPPAD.Logical.Multi

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The logical comparison lemma

Manuscript: `lem:logical` (Section 8).

The field calculation `fieldOut σ τ h` is compiled at a resolution `N` into one clip program
`progF N` (`prog3`). A *logical point* consists of a box state `X`, two lookup outputs with
decoded labels, and free values `U ∈ [-1,1]` for the clips. The state direction is the
program output at `U` (`stateDir`); its `t`-component is the average of the third output.

`lem_logical`: for rationals `σ, τ, h` satisfying `Params` with `τ ≥ 10⁻¹²`, there are a
resolution `N` and `ε₀ > 0` that depend **only on `σ, τ, h`**. Then at every array length `m`,
for every code and every logical point with lookup guarantees, the following holds: if every
comparison of the three kinds (lookup, free block, state) has gain at most `ε₀`, then the
first decoded label is an endpoint other than `v_*`. There is no search and no choice: the
label is the decoded output `d1` of the first lookup.
-/

open scoped RealInnerProductSpace
open Finset

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical

variable {m : ℕ}

/-! ### Normalized norms -/

lemma rms_eq_l2 (hm : 0 < m) (f : Fin m → ℝ) : rms f = l2 f / Real.sqrt m := by
  unfold rms l2 ndot
  rw [Fintype.card_fin, Real.sqrt_div' _ (Nat.cast_nonneg m)]

lemma rms_add_le' (hm : 0 < m) (f g : Fin m → ℝ) : rms (f + g) ≤ rms f + rms g := by
  rw [rms_eq_l2 hm, rms_eq_l2 hm, rms_eq_l2 hm, ← add_div]
  exact div_le_div_of_nonneg_right (l2_add_le f g) (Real.sqrt_nonneg _)

lemma abs_avg_le_rms (hm : 0 < m) (f : Fin m → ℝ) : |Logical.avg f| ≤ rms f := by
  have h := l2_const_avg f
  have hm' : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hc : l2 (fun _ : Fin m => Logical.avg f) = |Logical.avg f| * Real.sqrt m := by
    unfold l2 dot
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (m : ℝ) * (Logical.avg f * Logical.avg f) = Logical.avg f ^ 2 * m by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [rms_eq_l2 hm, le_div_iff₀ hm', ← hc]
  exact h

lemma norm_le_parts (V : St m) : ‖V‖ ≤ rms V.x + rms V.y + |V.t| := by
  have h1 := rms_nonneg' V.x; have h2 := rms_nonneg' V.y
  have hx : ndot V.x V.x = rms V.x ^ 2 := by unfold rms; rw [Real.sq_sqrt (ndot_self_nonneg _)]
  have hy : ndot V.y V.y = rms V.y ^ 2 := by unfold rms; rw [Real.sq_sqrt (ndot_self_nonneg _)]
  have h := norm_sq_eq V
  rw [hx, hy] at h
  have ht : V.t ^ 2 = |V.t| ^ 2 := (sq_abs _).symm
  rw [ht] at h
  nlinarith [norm_nonneg V, abs_nonneg V.t, sq_nonneg (‖V‖ - (rms V.x + rms V.y + |V.t|))]

lemma rms_le_of_abs {f : Fin m → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |f i| ≤ b) : rms f ≤ b :=
  rms_le hb h

/-! ### The program of the field -/

/-- The clip program of the field at resolution `N`. -/
noncomputable def progF (sg τ h : ℚ) (N : ℕ) : Prog m NIN NSC 3 := prog3 N (fieldOut sg τ h)

/-- The state direction of a logical point. -/
noncomputable def stateDir (P : Prog m NIN NSC 3) (u : Fin NIN → Fin m → ℝ)
    (σ : Fin NSC → ℝ) (U : Fin P.nF → Fin m → ℝ) : St m :=
  mk (P.output u σ U 0) (P.output u σ U 1) (Logical.avg (P.output u σ U 2))

/-- The output error in normalized norm: `rms(out_k(U) − sem_k) ≤ K √ε + η`. -/
lemma out_err (hm : 0 < m) (P : Prog m NIN NSC 3) {N : ℕ} {e : Fin 3 → Calc NIN NSC}
    (u : Fin NIN → Fin m → ℝ) (σ : Fin NSC → ℝ)
    (hex : ∀ k, P.output u σ (P.exact u σ) k = (e k).asem N u σ) (U : Fin P.nF → Fin m → ℝ)
    (hU : ∀ j i, -1 ≤ U j i ∧ U j i ≤ 1) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hg : ∀ j, ndot ((fun i => clip (P.L u σ U j i)) - U j) (P.L u σ U j - U j) ≤ ε)
    (ha : ∀ k i, |(e k).asem N u σ i - (e k).sem u σ i| ≤ η) (k : Fin 3) :
    rms (P.output u σ U k - (e k).sem u σ) ≤ P.K k * Real.sqrt ε + η := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hg' : ∀ j, dot ((fun i => clip (P.L u σ U j i)) - U j) (P.L u σ U j - U j) ≤ m * ε := by
    intro j
    have := hg j
    unfold ndot at this
    rw [Fintype.card_fin, div_le_iff₀ hm'] at this
    linarith
  have h1 := P.err u σ U hU (by positivity) hg' k
  rw [hex] at h1
  have hsplit : P.output u σ U k - (e k).sem u σ =
      (P.output u σ U k - (e k).asem N u σ) + ((e k).asem N u σ - (e k).sem u σ) := by abel
  rw [hsplit]
  refine (rms_add_le' hm _ _).trans (add_le_add ?_ (rms_le_of_abs hη fun i => ha k i))
  rw [rms_eq_l2 hm, div_le_iff₀ (Real.sqrt_pos.2 hm')]
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_mul hm'.le]; ring

/-! ### `lem:logical` -/

/-- **Logical comparisons** (`lem:logical`). The resolution `N` and the threshold `ε₀` depend
only on `σ, τ, h`; the conclusion holds at every array length, for every code. -/
theorem lem_logical {sg τ h : ℚ} (hP : Params (sg : ℝ) τ h) (hτ : (10 : ℝ)⁻¹ ^ 12 ≤ τ) :
    ∃ N : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (sg : ℝ) / 32 ∧
      ∀ {m : ℕ} {G : Graph} (C : Code G m) (X : St m) (O1 O2 : LkOut m) (d1 d2 : Option G.Lb)
        (U : Fin (progF (m := m) sg τ h N).nF → Fin m → ℝ),
        Box X → (∀ i, |O1.cb i| ≤ 2) → (∀ i, |O2.cb i| ≤ 2) →
        LookupGuar C sg O1 d1 → LookupGuar C sg O2 d2 →
        (∀ v, ndot X.x (C.c v - O1.cb) / 2 ≤ ε₀) → (∀ v, ndot X.y (C.c v - O2.cb) / 2 ≤ ε₀) →
        (∀ j i, -1 ≤ U j i ∧ U j i ≤ 1) →
        (∀ j, ndot ((fun i => clip ((progF sg τ h N).L (inU C O1 O2 X) (inS O1 O2 X) U j i)) -
            U j) ((progF sg τ h N).L (inU C O1 O2 X) (inS O1 O2 X) U j - U j) ≤ ε₀) →
        (∀ X', Box X' →
          ⟪X' - X, stateDir (progF sg τ h N) (inU C O1 O2 X) (inS O1 O2 X) U⟫ ≤ ε₀) →
        ∃ v, d1 = some v ∧ ((G.pred v = none ∧ v ≠ G.vs) ∨ G.succ v = none) := by
  have hτ0 : (0 : ℝ) < τ := hP.tau
  have hτ1 : (τ : ℝ) ≤ 1 := hP.taus.trans (by norm_num)
  set η : ℝ := (τ : ℝ) ^ 2 / 200 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := Calc.approx (fieldOut sg τ h 0) (fieldOut_WF hτ0 0) η hη0
  obtain ⟨N1, hN1⟩ := Calc.approx (fieldOut sg τ h 1) (fieldOut_WF hτ0 1) η hη0
  obtain ⟨N2, hN2⟩ := Calc.approx (fieldOut sg τ h 2) (fieldOut_WF hτ0 2) η hη0
  set N := max N0 (max N1 N2) with hN
  have hA : ∀ {m} (u : Fin NIN → Fin m → ℝ) (σ : Fin NSC → ℝ) k i,
      |(fieldOut sg τ h k).asem N u σ i - (fieldOut sg τ h k).sem u σ i| ≤ η := by
    intro m u σ k i
    fin_cases k
    · exact hN0 N (le_max_left _ _) m u σ i
    · exact hN1 N ((le_max_left _ _).trans (le_max_right _ _)) m u σ i
    · exact hN2 N ((le_max_right _ _).trans (le_max_right _ _)) m u σ i
  set K : ℝ := ∑ k, (progF (m := 1) sg τ h N).K k with hK
  have hK0 : 0 ≤ K := sum_nonneg fun k _ => Prog.K_nonneg _ k
  have hKk : ∀ {m} (k : Fin 3), (progF (m := m) sg τ h N).K k ≤ K := by
    intro m k
    rw [show (progF (m := m) sg τ h N).K k = (progF (m := 1) sg τ h N).K k from
      prog3_K_uniform N _ k]
    exact single_le_sum (f := fun k => (progF (m := 1) sg τ h N).K k)
      (fun k _ => Prog.K_nonneg _ k) (mem_univ k)
  set b : ℝ := (τ : ℝ) ^ 2 / (2400 * (K + 1)) with hb
  have hb0 : 0 < b := by positivity
  set ε₀ : ℝ := min (min ((τ : ℝ) ^ 2 / 100) ((sg : ℝ) / 32)) (b ^ 2) with hε
  have hsg : (0 : ℝ) < sg := lt_of_lt_of_le (by positivity) hP.sig
  have hε0 : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨N, ε₀, hε0, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro m G C X O1 O2 d1 d2 U hX hb1 hb2 hg1 hg2 hr1 hr2 hU hfree hstate
  have hm := C.pos
  have hεσ : ε₀ ≤ (sg : ℝ) / 32 := (min_le_left _ _).trans (min_le_right _ _)
  have hετ : ε₀ ≤ (τ : ℝ) ^ 2 / 100 := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : Real.sqrt ε₀ ≤ b := by
    rw [Real.sqrt_le_left hb0.le]; exact min_le_right _ _
  have H : LookupHyp C sg O1 O2 d1 d2 X :=
    { g1 := hg1, g2 := hg2
      r1 := fun v => by have := hr1 v; linarith
      r2 := fun v => by have := hr2 v; linarith }
  rcases lem_field hP hX H with hdone | ⟨X', hX', hgain⟩
  · exact hdone
  exfalso
  have hev := fieldSC_ev (sg := sg) (h := h) C O1 O2 hX hb1 hb2 hτ hτ1
  generalize hFdef : fieldVal C (sg : ℝ) τ h O1 O2 X = F at hev hgain
  generalize hu : inU C O1 O2 X = u at hev hfree hstate
  generalize hσ : inS O1 O2 X = σ at hev hfree hstate
  have hs0 : (fieldOut sg τ h 0).sem u σ = F.x := hev.1
  have hs1 : (fieldOut sg τ h 1).sem u σ = F.y := hev.2.1
  have hs2 : (fieldOut sg τ h 2).sem u σ = fun _ => F.t := hev.2.2
  have herr := out_err hm (progF sg τ h N) u σ (prog3_exact_out N _ u σ) U hU hε0.le hη0.le
    hfree (hA u σ)
  generalize hD : stateDir (progF sg τ h N) u σ U = D at hstate
  have hDx : D.x = (progF sg τ h N).output u σ U 0 := by rw [← hD]; rfl
  have hDy : D.y = (progF sg τ h N).output u σ U 1 := by rw [← hD]; rfl
  have hDt : D.t = Logical.avg ((progF sg τ h N).output u σ U 2) := by rw [← hD]; rfl
  have eK : ∀ k : Fin 3, (progF (m := m) sg τ h N).K k * Real.sqrt ε₀ + η ≤ b * K + η := by
    intro k
    have := hKk (m := m) k
    have hk0 := Prog.K_nonneg (progF (m := m) sg τ h N) k
    nlinarith [Real.sqrt_nonneg ε₀]
  have ex : rms (D.x - F.x) ≤ b * K + η := by
    have := herr 0; rw [hs0, ← hDx] at this; exact this.trans (eK 0)
  have ey : rms (D.y - F.y) ≤ b * K + η := by
    have := herr 1; rw [hs1, ← hDy] at this; exact this.trans (eK 1)
  have et : |D.t - F.t| ≤ b * K + η := by
    have := herr 2; rw [hs2] at this
    refine le_trans ?_ (this.trans (eK 2))
    have hav : D.t - F.t = Logical.avg ((progF sg τ h N).output u σ U 2 - fun _ => F.t) := by
      rw [hDt]
      unfold Logical.avg
      simp only [Pi.sub_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    rw [hav]; exact abs_avg_le_rms hm _
  have hDF : ‖D - F‖ ≤ 3 * (b * K + η) := by
    refine (norm_le_parts _).trans ?_
    simp only [sub_x, sub_y, sub_t]
    linarith
  have hXX : ‖X' - X‖ ≤ 8 := by
    have : SB (X' - X) 4 := by have := (show SB X' 2 from hX').sub (show SB X 2 from hX); norm_num at this; exact this
    exact (norm_le_of_SB this).trans (by norm_num)
  have hbK : b * K ≤ (τ : ℝ) ^ 2 / 2400 := by
    rw [hb, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (τ : ℝ) ^ 2 * K * 2400 ≤ (τ : ℝ) ^ 2 * (2400 * (K + 1)) := by nlinarith [sq_nonneg (τ : ℝ)]
    linarith
  have hsplit : ⟪X' - X, F⟫ = ⟪X' - X, D⟫ - ⟪X' - X, D - F⟫ := by
    rw [inner_sub_right]; ring
  have hcs : -⟪X' - X, D - F⟫ ≤ ‖X' - X‖ * ‖D - F‖ := by
    have := abs_real_inner_le_norm (X' - X) (D - F)
    linarith [neg_abs_le ⟪X' - X, D - F⟫]
  have hprod : ‖X' - X‖ * ‖D - F‖ ≤ 8 * (3 * (b * K + η)) :=
    mul_le_mul hXX hDF (norm_nonneg _) (by norm_num)
  have hst := hstate X' hX'
  have : ⟪X' - X, F⟫ ≤ ε₀ + 8 * (3 * (b * K + η)) := by linarith
  have hfin : ε₀ + 8 * (3 * (b * K + η)) < (τ : ℝ) ^ 2 / 4 := by
    rw [hη]; nlinarith [sq_pos_of_pos hτ0]
  linarith

/-! ### The constants of the manuscript

`σ = 10⁻⁶/(a_*+1)`, `h = σ/100`, `τ = h/100` (`sec:compile`, order of constants). These satisfy
`Params` for every read count `a_*`, and `τ ≥ 10⁻¹²` whenever `a_* ≤ 99`. -/

/-- `σ = 10⁻⁶/(a_*+1)`. -/
def sgOf (a : ℕ) : ℚ := (10 : ℚ)⁻¹ ^ 6 / (a + 1)
/-- `h = σ/100`. -/
def hOf (a : ℕ) : ℚ := sgOf a / 100
/-- `τ = h/100`. -/
def tauOf (a : ℕ) : ℚ := hOf a / 100

lemma params_of (a : ℕ) : Params (sgOf a : ℝ) (tauOf a) (hOf a) := by
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have h1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hs : ((sgOf a : ℚ) : ℝ) = (10 : ℝ)⁻¹ ^ 6 / ((a : ℝ) + 1) := by
    simp [sgOf]
  have hs1 : ((sgOf a : ℚ) : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6 := by
    rw [hs, div_le_iff₀ ha]; nlinarith [show (0 : ℝ) < (10 : ℝ)⁻¹ ^ 6 by positivity]
  have hs0 : (0 : ℝ) < ((sgOf a : ℚ) : ℝ) := by rw [hs]; positivity
  have hh : ((hOf a : ℚ) : ℝ) = (sgOf a : ℝ) / 100 := by simp [hOf]
  have ht : ((tauOf a : ℚ) : ℝ) = (hOf a : ℝ) / 100 := by simp [tauOf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, hh]; positivity
  · rw [ht]; ring
  · rw [hh]; nlinarith
  · rw [ht, hh]; nlinarith
  · rw [ht, hh]; nlinarith

lemma tau_ge (a : ℕ) (ha : a ≤ 99) : (10 : ℝ)⁻¹ ^ 12 ≤ ((tauOf a : ℚ) : ℝ) := by
  have ha' : (a : ℝ) ≤ 99 := by exact_mod_cast ha
  have hpos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have : ((tauOf a : ℚ) : ℝ) = (10 : ℝ)⁻¹ ^ 10 / ((a : ℝ) + 1) := by
    simp [tauOf, hOf, sgOf]; ring
  rw [this, le_div_iff₀ hpos]
  nlinarith [show (0 : ℝ) < (10 : ℝ)⁻¹ ^ 12 by positivity]

/-- **`lem:logical` at the manuscript's constants.** For every read count `a_* ≤ 99`, with
`σ = 10⁻⁶/(a_*+1)`, `h = σ/100`, `τ = h/100`, there are `N` and `ε₀ > 0` depending only on
`a_*`, with the conclusion of `lem_logical` at every `m`. No hypothesis remains. -/
theorem lem_logical_at (a : ℕ) (ha : a ≤ 99) :
    ∃ N : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ (sgOf a : ℝ) / 32 ∧
      ∀ {m : ℕ} {G : Graph} (C : Code G m) (X : St m) (O1 O2 : LkOut m) (d1 d2 : Option G.Lb)
        (U : Fin (progF (m := m) (sgOf a) (tauOf a) (hOf a) N).nF → Fin m → ℝ),
        Box X → (∀ i, |O1.cb i| ≤ 2) → (∀ i, |O2.cb i| ≤ 2) →
        LookupGuar C (sgOf a) O1 d1 → LookupGuar C (sgOf a) O2 d2 →
        (∀ v, ndot X.x (C.c v - O1.cb) / 2 ≤ ε₀) → (∀ v, ndot X.y (C.c v - O2.cb) / 2 ≤ ε₀) →
        (∀ j i, -1 ≤ U j i ∧ U j i ≤ 1) →
        (∀ j, ndot ((fun i => clip ((progF (sgOf a) (tauOf a) (hOf a) N).L
            (inU C O1 O2 X) (inS O1 O2 X) U j i)) - U j)
            ((progF (sgOf a) (tauOf a) (hOf a) N).L (inU C O1 O2 X) (inS O1 O2 X) U j - U j)
            ≤ ε₀) →
        (∀ X', Box X' →
          ⟪X' - X, stateDir (progF (sgOf a) (tauOf a) (hOf a) N) (inU C O1 O2 X)
            (inS O1 O2 X) U⟫ ≤ ε₀) →
        ∃ v, d1 = some v ∧ ((G.pred v = none ∧ v ≠ G.vs) ∨ G.succ v = none) :=
  lem_logical (params_of a) (tau_ge a ha)

end Lemmata.PolyhedralPPAD.Field
