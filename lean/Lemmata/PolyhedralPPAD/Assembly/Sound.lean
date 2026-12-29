module

public import Lemmata.PolyhedralPPAD.Assembly.Quad

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness of the assembled instance

Manuscript: proof of `thm:core`, part 1: "By `eq:gainlift`, a point with `gap ≤ ρ` has
logical gain at most `nρ/(Km) ≤ C₃ρ` for every comparison. With `ρ = ε₀/(4C₃)`,
`lem:logical` decodes an endpoint."

The constants are fixed once, in this order. `lem_logical_at 6` gives the resolution `logN`
and the threshold `eps0` (read count `a_* = 6`, so `σ = 10⁻⁶/7`). The program is
`progA m = progF σ τ h logN`. Its size weight `B0 = bnd (progA 1)` is the same at every `m`
(`prog3_bnd_uniform`). Then `C3 = 19 (23 + 18 B0)` and `rho = eps0 / (2 C3)`. None of them
depends on the local graph, the encoding or `m`.

`quad_sound`: for every local graph with reciprocity and every encoding, take a solution `p`
of the assembled row system whose bilinear gain against every solution is at most
`rho · n`. Then the decoded label of the first lookup of `p` is an endpoint other than `v_*`.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field
open Lemmata.PolyhedralPPAD (ndot dot)

/-! ### The absolute constants -/

/-- The conclusion of `lem_logical_at 6` for a resolution `N` and a threshold `ε₀`. -/
def LogSpec (N : ℕ) (ε₀ : ℝ) : Prop :=
  0 < ε₀ ∧ ε₀ ≤ (sgOf 6 : ℝ) / 32 ∧
    ∀ {m : ℕ} {G : Graph} (C : Code G m) (X : St m) (O1 O2 : LkOut m) (d1 d2 : Option G.Lb)
      (U : Fin (progF (m := m) (sgOf 6) (tauOf 6) (hOf 6) N).nF → Fin m → ℝ),
      Box X → (∀ i, |O1.cb i| ≤ 2) → (∀ i, |O2.cb i| ≤ 2) →
      LookupGuar C (sgOf 6) O1 d1 → LookupGuar C (sgOf 6) O2 d2 →
      (∀ v, ndot X.x (C.c v - O1.cb) / 2 ≤ ε₀) → (∀ v, ndot X.y (C.c v - O2.cb) / 2 ≤ ε₀) →
      (∀ j i, -1 ≤ U j i ∧ U j i ≤ 1) →
      (∀ j, ndot ((fun i => clip ((progF (sgOf 6) (tauOf 6) (hOf 6) N).L
          (inU C O1 O2 X) (inS O1 O2 X) U j i)) - U j)
          ((progF (sgOf 6) (tauOf 6) (hOf 6) N).L (inU C O1 O2 X) (inS O1 O2 X) U j - U j)
          ≤ ε₀) →
      (∀ X', Box X' →
        ⟪X' - X, stateDir (progF (sgOf 6) (tauOf 6) (hOf 6) N) (inU C O1 O2 X)
          (inS O1 O2 X) U⟫ ≤ ε₀) →
      ∃ v, d1 = some v ∧ ((G.pred v = none ∧ v ≠ G.vs) ∨ G.succ v = none)

theorem logical6 : ∃ N ε₀, LogSpec N ε₀ := lem_logical_at 6 (by norm_num)

/-- The resolution of the field calculation. -/
noncomputable def logN : ℕ := Classical.choose logical6

/-- The threshold of `lem:logical`. -/
noncomputable def eps0 : ℝ := Classical.choose (Classical.choose_spec logical6)

theorem eps0_spec : LogSpec logN eps0 := Classical.choose_spec (Classical.choose_spec logical6)

lemma eps0_pos : 0 < eps0 := eps0_spec.1

/-- The clip program at array length `m`. -/
noncomputable abbrev progA (m : ℕ) : Prog m NIN NSC 3 := progF (sgOf 6) (tauOf 6) (hOf 6) logN

/-- The size weight, at `m = 1`. -/
noncomputable def B0 : ℝ := (progA 1).bnd

/-- `C₃`. -/
noncomputable def C3 : ℝ := 19 * (23 + 18 * B0)

/-- **The absolute threshold** `ρ = ε₀ / (2 C₃)`. -/
noncomputable def rho : ℝ := eps0 / (2 * C3)

lemma Aff.nrm_nonneg {m N nSc : ℕ} (A : Aff m N nSc) : 0 ≤ A.nrm := by
  unfold Aff.nrm
  have := A.lipC_nonneg
  have : 0 ≤ ∑ k, |(A.sc k : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have : 0 ≤ (∑ i, |(A.cst i : ℝ)|) / m :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  positivity

lemma bnd_nonneg {m nIn nSc nOut : ℕ} (P : Prog m nIn nSc nOut) : 0 ≤ P.bnd := by
  unfold Prog.bnd
  have := sum_nonneg fun k (_ : k ∈ univ) => Aff.nrm_nonneg (P.out k)
  have := sum_nonneg fun j (_ : j ∈ univ) => add_nonneg (Aff.nrm_nonneg (P.inp j))
    (by norm_num : (0 : ℝ) ≤ 3)
  linarith

lemma C3_pos : 0 < C3 := by
  unfold C3; have := bnd_nonneg (progA 1); unfold B0; positivity

lemma rho_pos : 0 < rho := div_pos eps0_pos (by have := C3_pos; positivity)

lemma bnd_eq {m : ℕ} (hm : 0 < m) : (progA m).bnd = B0 :=
  prog3_bnd_uniform _ _ hm one_pos

lemma sg6 : (0 : ℝ) < (sgOf 6 : ℚ) ∧ ((sgOf 6 : ℚ) : ℝ) ≤ 1 / 1000 := by
  simp only [sgOf]; push_cast; constructor <;> norm_num

/-! ### Assignments by blocks -/

variable {Γ : LocalGraph} {𝔈 : Enc Γ}

lemma blk_mem {nF : ℕ} {s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ} {u : Fin nF × Fin 𝔈.m → ℝ}
    {l0 l1 : 𝔈.LkV → ℝ} {g : ℝ} (hs : ∀ z, 0 ≤ s z ∧ s z ≤ 1) (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 1)
    (h0 : ∀ y, 0 ≤ l0 y ∧ l0 y ≤ 1) (h1 : ∀ y, 0 ≤ l1 y ∧ l1 y ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) :
    ∀ x, 0 ≤ blk s u l0 l1 g x ∧ blk s u l0 l1 g x ≤ 1 := by
  rintro (z | z | y | y | _)
  · exact hs z
  · exact hu z
  · exact h0 y
  · exact h1 y
  · exact hg

lemma blk_holds {nF : ℕ} {s : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit → ℝ} {u : Fin nF × Fin 𝔈.m → ℝ}
    {l0 l1 : 𝔈.LkV → ℝ} (h0 : 𝔈.eqs.Holds l0) (h1 : 𝔈.eqs.Holds l1) :
    (eqsT 𝔈 nF).Holds (blk s u l0 l1 1) := by
  rw [holds_eqsT]
  obtain ⟨e0, e1⟩ := lP_blk s u l0 l1 1
  refine ⟨?_, ?_, rfl⟩
  · have : blk s u l0 l1 1 ∘ lk 𝔈 nF false = l0 := e0
    rw [this]; exact h0
  · have : blk s u l0 l1 1 ∘ lk 𝔈 nF true = l1 := e1
    rw [this]; exact h1

/-! ### Soundness -/

variable (𝔈) {vs : Γ.Label} (H : Γ.Recip vs)

/-- **Soundness of the assembled instance.** -/
theorem quad_sound {p : (quad 𝔈 (progA 𝔈.m) H).S.V → ℝ} (hp : (quad 𝔈 (progA 𝔈.m) H).S.Sol p)
    (hg : ∀ q, (quad 𝔈 (progA 𝔈.m) H).S.Sol q →
      bilinGain (quad 𝔈 (progA 𝔈.m) H).k p q ≤ rho * (quad 𝔈 (progA 𝔈.m) H).build.H.ne) :
    ∃ v, Field.dec (𝔈.toCode H) (Ob (p ∘ Sum.inl) false) = some v ∧
      (((LocalGraph.toGraph H).pred v = none ∧ v ≠ (LocalGraph.toGraph H).vs) ∨
        (LocalGraph.toGraph H).succ v = none) := by
  have hm := 𝔈.m_pos
  have hm' : (0 : ℝ) < 𝔈.m := by exact_mod_cast hm
  have hp' : (Sys 𝔈 (progA 𝔈.m)).Sol p := hp
  obtain ⟨a, ha⟩ : ∃ a : XV 𝔈 (progA 𝔈.m).nF → ℝ, a = p ∘ Sum.inl := ⟨_, rfl⟩
  rw [← ha]
  have hb : ∀ x, 0 ≤ a x ∧ a x ≤ 1 := fun x => by rw [ha]; exact hp'.1 (Sum.inl x)
  have hh : (eqsT 𝔈 (progA 𝔈.m).nF).Holds a := by rw [ha]; exact (EqFam.holds_toSys _ _).1 (EqSys.sol_holds hp')
  obtain ⟨h1, h2, hgp⟩ := (holds_eqsT a).1 hh
  -- every comparison has small logical gain
  have hcmp : ∀ a' : XV 𝔈 (progA 𝔈.m).nF → ℝ, (∀ x, 0 ≤ a' x ∧ a' x ≤ 1) → (eqsT 𝔈 (progA 𝔈.m).nF).Holds a' →
      lgain 𝔈 (progA 𝔈.m) H a a' ≤ eps0 * 𝔈.m / 4 := by
    intro a' hb' hh'
    have hq : (Sys 𝔈 (progA 𝔈.m)).Sol ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a') :=
      EqSys.ext_sol hb' ((EqFam.holds_toSys _ _).2 hh')
    have hgp' : p (Sum.inl gp) = 1 := by rw [← hgp, ha]; rfl
    have hG := gain_eq 𝔈 (progA 𝔈.m) H p ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a') hgp'
    have hqa : ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a') ∘ Sum.inl = a' := rfl
    rw [hqa] at hG
    have h := hg _ hq
    have hn := card_le 𝔈 (progA 𝔈.m) H
    rw [bnd_eq hm] at hn
    have hK : (0 : ℝ) < Kc 𝔈 (progA 𝔈.m) H := by
      have := Kc_ge 𝔈 (progA 𝔈.m) H; exact_mod_cast (by omega)
    have hC := C3_pos
    have e1 : bilinGain (quad 𝔈 (progA 𝔈.m) H).k p ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a') =
        2 * Kc 𝔈 (progA 𝔈.m) H * lgain 𝔈 (progA 𝔈.m) H a a' := by rw [ha]; exact hG
    have e2 : rho * C3 = eps0 / 2 := by unfold rho; field_simp
    have hrn : rho * ((quad 𝔈 (progA 𝔈.m) H).build.H.ne : ℝ) ≤ rho * (C3 * (Kc 𝔈 (progA 𝔈.m) H * 𝔈.m)) :=
      mul_le_mul_of_nonneg_left hn rho_pos.le
    have : 2 * Kc 𝔈 (progA 𝔈.m) H * lgain 𝔈 (progA 𝔈.m) H a a' ≤
        eps0 / 2 * (Kc 𝔈 (progA 𝔈.m) H * 𝔈.m) := by
      calc 2 * Kc 𝔈 (progA 𝔈.m) H * lgain 𝔈 (progA 𝔈.m) H a a'
          = bilinGain (quad 𝔈 (progA 𝔈.m) H).k p ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a') :=
            e1.symm
        _ ≤ _ := h
        _ ≤ _ := hrn
        _ = eps0 / 2 * (Kc 𝔈 (progA 𝔈.m) H * 𝔈.m) := by rw [← mul_assoc, e2]
    nlinarith
  obtain ⟨-, -, hlog⟩ := eps0_spec
  have hpos : ∀ b, ∀ y, 0 ≤ (a ∘ lk 𝔈 (progA 𝔈.m).nF b) y := fun b y => (hb _).1
  have hOK : ∀ b (hb : 𝔈.eqs.Holds (a ∘ lk 𝔈 (progA 𝔈.m).nF b)), (Pb a b).OK :=
    fun b hb' => Enc.toPt_OK (hpos b) hb'
  refine hlog (𝔈.toCode H) (Xst a) (Ob a false) (Ob a true) (Field.dec (𝔈.toCode H) (Ob a false))
    (Field.dec (𝔈.toCode H) (Ob a true)) (Uv a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the box
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩ <;>
      simp only [Xst, mk_x, mk_y, mk_t] <;> rw [abs_le]
    · constructor <;> linarith [(hb (xv i)).1, (hb (xv i)).2]
    · constructor <;> linarith [(hb (yv i)).1, (hb (yv i)).2]
    · constructor <;> linarith [hb tv]
  · exact fun i => (Enc.abs_cb (hOK false h1) i).trans (by norm_num)
  · exact fun i => (Enc.abs_cb (hOK true h2) i).trans (by norm_num)
  · exact Enc.lem_lookup (hOK false h1) sg6.1 sg6.2 H
  · exact Enc.lem_lookup (hOK true h2) sg6.1 sg6.2 H
  · -- responsiveness of the first lookup
    intro v
    have hl := hcmp (blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (lP true a) (a gp))
      (blk_mem (fun z => hb _) (fun z => hb _) (fun y => ind_mem _)
      (fun y => hb _) (hb gp))
      (by rw [hgp]; exact blk_holds (Enc.lift_holds v.2) h2)
    rw [lgain_lk0 𝔈 (progA 𝔈.m) H h1 v.1] at hl
    have hc : (𝔈.toCode H).c v = 𝔈.sgn (Enc.bitsOf v.1) := rfl
    have : ndot (Xst a).x ((𝔈.toCode H).c v - (Ob a false).cb) ≤ eps0 := by
      rw [hc]; nlinarith
    linarith [eps0_pos]
  · -- responsiveness of the second lookup
    intro v
    have hl := hcmp (blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (a gp))
      (blk_mem (fun z => hb _) (fun z => hb _) (fun y => hb _)
      (fun y => ind_mem _) (hb gp))
      (by rw [hgp]; exact blk_holds h1 (Enc.lift_holds v.2))
    rw [lgain_lk1 𝔈 (progA 𝔈.m) H h2 v.1] at hl
    have hc : (𝔈.toCode H).c v = 𝔈.sgn (Enc.bitsOf v.1) := rfl
    have : ndot (Xst a).y ((𝔈.toCode H).c v - (Ob a true).cb) ≤ eps0 := by
      rw [hc]; nlinarith
    linarith [eps0_pos]
  · intro j i
    simp only [Uv]; constructor <;> linarith [(hb (uv j i)).1, (hb (uv j i)).2]
  · -- free blocks
    intro j
    have hmem : ∀ z : Fin (progA 𝔈.m).nF × Fin 𝔈.m, 0 ≤ (if z.1 = j then
        (clip (Lj 𝔈 (progA 𝔈.m) H a j z.2) + 1) / 2 else a (uv z.1 z.2)) ∧
        (if z.1 = j then (clip (Lj 𝔈 (progA 𝔈.m) H a j z.2) + 1) / 2 else a (uv z.1 z.2)) ≤ 1 := by
      intro z
      split_ifs
      · have := clip_mem (Lj 𝔈 (progA 𝔈.m) H a j z.2); constructor <;> linarith
      · exact hb _
    have hl := hcmp (blk (sP a) (fun z => if z.1 = j then (clip (Lj 𝔈 (progA 𝔈.m) H a j z.2) + 1) / 2
        else a (uv z.1 z.2)) (lP false a) (lP true a) (a gp))
      (blk_mem (fun z => hb _) hmem (fun y => hb _) (fun y => hb _)
      (hb gp)) (by rw [hgp]; exact blk_holds h1 h2)
    rw [lgain_free 𝔈 (progA 𝔈.m) H h1 h2 j] at hl
    have : ndot ((fun i => clip (Lj 𝔈 (progA 𝔈.m) H a j i)) - Uv a j) (Lj 𝔈 (progA 𝔈.m) H a j - Uv a j) ≤ eps0 := by
      nlinarith [eps0_pos]
    exact this
  · -- the state
    intro X' hX'
    obtain ⟨hx, hy, ht⟩ := hX'
    have hs : ∀ z : Fin 𝔈.m ⊕ Fin 𝔈.m ⊕ Unit, 0 ≤ Sum.elim (fun i => X'.x i / 4 + 1 / 2)
        (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2) z ∧
        Sum.elim (fun i => X'.x i / 4 + 1 / 2)
          (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2) z ≤ 1 := by
      rintro (i | i | _)
      · have := abs_le.1 (hx i); simp only [Sum.elim_inl]; constructor <;> linarith
      · have := abs_le.1 (hy i); simp only [Sum.elim_inr, Sum.elim_inl]; constructor <;> linarith
      · have := abs_le.1 ht; simp only [Sum.elim_inr]; constructor <;> linarith
    have hl := hcmp (blk (Sum.elim (fun i => X'.x i / 4 + 1 / 2)
        (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2)) (uP a) (lP false a)
        (lP true a) (a gp))
      (blk_mem hs (fun z => hb _) (fun y => hb _) (fun y => hb _)
      (hb gp)) (by rw [hgp]; exact blk_holds h1 h2)
    rw [lgain_state 𝔈 (progA 𝔈.m) H h1 h2 X'] at hl
    nlinarith

end Lemmata.PolyhedralPPAD.Asm
