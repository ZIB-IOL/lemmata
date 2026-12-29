module

public import Lemmata.PolyhedralPPAD.Assembly.GainR
public import Lemmata.PolyhedralPPAD.Assembly.Sound
public import Lemmata.PolyhedralPPAD.Assembly.EqnR
public import Lemmata.PolyhedralPPAD.Compiler.Full

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Soundness of the full-dimensional instance

Manuscript: proof of `thm:core`, part 2: "the representatives satisfy every scalar constraint
of the lookups within `ω` … For a comparison replace exactly the components that change by
exact solutions and leave all other coordinates as they are … The gain of the replacement
differs from the gain of the logical comparison by at most `C n ζ` … so `lem:logical` applies
with `ε₀/2` in place of `ε₀`."

Components of the assembled row system (`own`): each lookup with its auxiliary variables,
the pin with its auxiliary variables, and every state and free variable on its own. Every
row lies in one component (`owned`).

`quad_soundR`: let `δ₂ = 2(|X| + 1)·(1 + 36N)ζ` (the error of the equations at the decoded
point). If `20·B0·δ₂ ≤ ε₀` and `(200κ + 200)·|B|·|F|·δ₂ ≤ σ`, then at every point of the
polytope with normalized gap at most `rhoF = ε₀/(4C₃)` the label decoded from the output
variables of the first lookup is an endpoint other than `v_*`.
-/

open Finset Function
open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Asm

open Lookup Coding LG Logical Compiler
open _root_.Lemmata.PolyhedralPPAD.Field
open Lemmata.PolyhedralPPAD (ndot dot)

variable {Γ : LocalGraph} {𝔈 : Enc Γ} {nF : ℕ}

/-! ### Components -/

/-- Components: the two lookups and the pin (`inl`), every other primary variable (`inr`). -/
abbrev Cmp (𝔈 : Enc Γ) (nF : ℕ) : Type := Fin 3 ⊕ XV 𝔈 nF

/-- The component of a primary variable. -/
def ownX : XV 𝔈 nF → Cmp 𝔈 nF
  | Sum.inr (Sum.inr (Sum.inl _)) => .inl 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => .inl 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => .inl 2
  | r => .inr r

/-- The component of an equation. -/
def ownE : (eqsT 𝔈 nF).E → Cmp 𝔈 nF
  | Sum.inl (Sum.inl _) => .inl 0
  | Sum.inl (Sum.inr _) => .inl 1
  | Sum.inr _ => .inl 2

/-- The component of a variable of the row system. -/
def own : (eqsT 𝔈 nF).toSys.V → Cmp 𝔈 nF := Sum.elim ownX fun a => ownE a.1

lemma own_lhs (e : (eqsT 𝔈 nF).E) (x : XV 𝔈 nF) (hx : x ∈ (eqsT 𝔈 nF).lhs e) :
    ownX x = ownE e := by
  rcases e with (e | e) | e
  · change x ∈ (𝔈.eqs.lhs e).map (lk 𝔈 nF false) at hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    rw [lk_false]; rfl
  · change x ∈ (𝔈.eqs.lhs e).map (lk 𝔈 nF true) at hx
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    rw [lk_true]; rfl
  · change x ∈ ({gp} : Finset (XV 𝔈 nF)) at hx
    rw [mem_singleton.1 hx]; rfl

lemma own_rhs (e : (eqsT 𝔈 nF).E) (x : XV 𝔈 nF) (hx : (eqsT 𝔈 nF).rhs e = some x) :
    ownX x = ownE e := by
  rcases e with (e | e) | e
  · change (𝔈.eqs.rhs e).map (lk 𝔈 nF false) = some x at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [lk_false]; rfl
  · change (𝔈.eqs.rhs e).map (lk 𝔈 nF true) = some x at hx
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    rw [lk_true]; rfl
  · change (none : Option (XV 𝔈 nF)) = some x at hx
    exact absurd hx (by simp)

lemma own_row (r : (eqsT 𝔈 nF).toSys.R) :
    ∀ v ∈ (eqsT 𝔈 nF).toSys.rowList r, own v = ownE r.1 := by
  obtain ⟨e, opt⟩ := r
  have ht : ∀ k, own (Sum.inl ((eqsT 𝔈 nF).toSys.term e k)) = ownE e := fun k =>
    own_lhs e _ (EqFam.term_toSys_mem _ e k)
  intro v hv
  rcases opt with _ | ⟨k, _ | _⟩
  · simp only [EqSys.rowList] at hv
    split at hv
    · simp only [List.mem_singleton] at hv; subst hv; rfl
    · rename_i x hx
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rfl
      · exact own_rhs e x hx
  · simp only [EqSys.rowList, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  · simp only [EqSys.rowList] at hv
    split_ifs at hv
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ht k
      · rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · rfl
      · exact ht k
      · rfl

variable (𝔈 nF) in
/-- **Every row lies in one component.** -/
theorem owned : (eqsT 𝔈 nF).toSys.sys.Owned own := by
  intro o o' hr
  have h1 := own_row o.1 _ (List.get_mem _ o.2)
  have h2 := own_row o'.1 _ (List.get_mem _ o'.2)
  show own ((eqsT 𝔈 nF).toSys.rowList o.1 |>.get o.2) =
    own ((eqsT 𝔈 nF).toSys.rowList o'.1 |>.get o'.2)
  rw [h1, h2]
  have : o.1 = o'.1 := hr
  rw [this]

/-! ### The threshold -/

/-- **The threshold of class (2)**: `ρ = ε₀ / (4 C₃)`. -/
noncomputable def rhoF : ℝ := eps0 / (4 * C3)

lemma rhoF_pos : 0 < rhoF := div_pos eps0_pos (by have := C3_pos; positivity)

lemma B0_nonneg : 0 ≤ B0 := bnd_nonneg _

/-! ### Soundness -/

lemma div_quarter {m e : ℝ} (hm : 0 < m) : e * m / 4 / (m / 4) = e := by
  field_simp

lemma div_half {m e : ℝ} (hm : 0 < m) : e * m / 4 / (m / 2) = e / 2 := by
  field_simp; ring

variable (𝔈) {vs : Γ.Label} (H : Γ.Recip vs)

/-- The assembled input. -/
noncomputable abbrev QA : QuadInput := quad 𝔈 (progA 𝔈.m) H

/-- The error of the equations at the decoded point. -/
noncomputable def dEq (ζ : ℚ) : ℝ :=
  2 * (Fintype.card (XV 𝔈 (progA 𝔈.m).nF) + 1) * (QA 𝔈 H).dW ζ

lemma dW_nonneg (ζ : ℚ) (hζ : 0 < ζ) : 0 ≤ (QA 𝔈 H).dW ζ := by
  unfold QuadInput.dW
  have : (0 : ℝ) ≤ ζ := by exact_mod_cast hζ.le
  positivity

lemma dW_le (ζ : ℚ) (hζ : 0 < ζ) : (QA 𝔈 H).dW ζ ≤ dEq 𝔈 H ζ := by
  unfold dEq
  have := dW_nonneg 𝔈 H ζ hζ
  have : (1 : ℝ) ≤ 2 * (Fintype.card (XV 𝔈 (progA 𝔈.m).nF) + 1) := by
    have : (0 : ℝ) ≤ Fintype.card (XV 𝔈 (progA 𝔈.m).nF) := Nat.cast_nonneg _
    linarith
  nlinarith

/-- The size of the class (2) instance: `n ≤ C₃ · K · m`. -/
theorem full_card_le (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) :
    (((QA 𝔈 H).full ζ hζ).n : ℝ) ≤ C3 * (Kc 𝔈 (progA 𝔈.m) H * 𝔈.m) := by
  have h := QuadInput.full_card (I := QA 𝔈 H) ζ hζ
  have hu : (Ports.units (QA 𝔈 H).k : ℝ) ≤ Kc 𝔈 (progA 𝔈.m) H * (𝔈.m * B0) := by
    have := units_le 𝔈 (progA 𝔈.m) H
    rw [bnd_eq 𝔈.m_pos] at this
    exact this
  have hK : Fintype.card (QA 𝔈 H).S.O + Fintype.card (QA 𝔈 H).S.V + 1 ≤
      Kc 𝔈 (progA 𝔈.m) H := Kc_ge 𝔈 (progA 𝔈.m) H
  have hm : (1 : ℝ) ≤ 𝔈.m := by exact_mod_cast 𝔈.m_pos
  have hO : (Fintype.card (QA 𝔈 H).S.O : ℝ) + Fintype.card (QA 𝔈 H).S.V + 1 ≤
      Kc 𝔈 (progA 𝔈.m) H := by exact_mod_cast hK
  have hB := B0_nonneg
  have h' : (((QA 𝔈 H).full ζ hζ).n : ℝ) = 19 * ((Fintype.card (QA 𝔈 H).S.O : ℝ) +
      2 * Fintype.card (QA 𝔈 H).S.V + 4 * Ports.units (QA 𝔈 H).k) := by
    rw [h]; push_cast; ring
  rw [h']
  clear h h' hK
  have hK0 : (0 : ℝ) ≤ Kc 𝔈 (progA 𝔈.m) H := Nat.cast_nonneg _
  have hKm : (Kc 𝔈 (progA 𝔈.m) H : ℝ) ≤ Kc 𝔈 (progA 𝔈.m) H * 𝔈.m :=
    le_mul_of_one_le_right hK0 hm
  unfold C3
  have : (0 : ℝ) ≤ Fintype.card (QA 𝔈 H).S.O := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ Fintype.card (QA 𝔈 H).S.V := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ Kc 𝔈 (progA 𝔈.m) H * 𝔈.m * B0 := by positivity
  generalize (Fintype.card (QA 𝔈 H).S.O : ℝ) = a at *
  generalize (Fintype.card (QA 𝔈 H).S.V : ℝ) = b at *
  generalize (Ports.units (QA 𝔈 H).k : ℝ) = u at *
  generalize (Kc 𝔈 (progA 𝔈.m) H : ℝ) = K at *
  generalize (𝔈.m : ℝ) = m at *
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Soundness of the full-dimensional instance.** -/
theorem quad_soundR {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin ((QA 𝔈 H).full ζ hζ).n → ℝ}
    (hx : x ∈ ((QA 𝔈 H).full ζ hζ).polytope)
    (hgap : GapLE ((QA 𝔈 H).full ζ hζ).polytope ((QA 𝔈 H).full ζ hζ).M x rhoF)
    (h1 : 20 * B0 * dEq 𝔈 H ζ ≤ eps0)
    (h2 : (200 * 𝔈.κ + 200) * (𝔈.Dlk * dEq 𝔈 H ζ) ≤ ((sgOf 6 : ℚ) : ℝ)) :
    ∃ v, Field.dec (𝔈.toCode H) (Ov ((QA 𝔈 H).decodeZ x ∘ Sum.inl) false) = some v ∧
      (((LocalGraph.toGraph H).pred v = none ∧ v ≠ (LocalGraph.toGraph H).vs) ∨
        (LocalGraph.toGraph H).succ v = none) := by
  have hm := 𝔈.m_pos
  have hm' : (0 : ℝ) < 𝔈.m := by exact_mod_cast hm
  set p : (eqsT 𝔈 (progA 𝔈.m).nF).toSys.V → ℝ := (QA 𝔈 H).decodeZ x with hpdef
  obtain ⟨a, ha⟩ : ∃ a : XV 𝔈 (progA 𝔈.m).nF → ℝ, a = p ∘ Sum.inl := ⟨_, rfl⟩
  suffices hsuff : ∃ v, Field.dec (𝔈.toCode H) (Ov a false) = some v ∧
      (((LocalGraph.toGraph H).pred v = none ∧ v ≠ (LocalGraph.toGraph H).vs) ∨
        (LocalGraph.toGraph H).succ v = none) by
    rw [ha] at hsuff; exact hsuff
  have hSW := QuadInput.decodeZ_solW hx
  have hb : ∀ r, 0 ≤ a r ∧ a r ≤ 1 := fun r => by rw [ha]; exact hSW.1 (Sum.inl r)
  have hζ0 : (0 : ℝ) ≤ (QA 𝔈 H).dW ζ := dW_nonneg 𝔈 H ζ hζ.1
  have hdle := dW_le 𝔈 H ζ hζ.1
  have hδ2 : 0 ≤ dEq 𝔈 H ζ := hζ0.trans hdle
  -- the equations hold within `δ₂`
  have hW : (eqsT 𝔈 (progA 𝔈.m).nF).HoldsW a (dEq 𝔈 H ζ) := by
    have hr : ∀ r : (eqsT 𝔈 (progA 𝔈.m).nF).toSys.R,
        |(((eqsT 𝔈 (progA 𝔈.m).nF).toSys.rowList r).map p).sum - 1| ≤ (QA 𝔈 H).dW ζ := by
      intro r
      have h := hSW.2 r
      have e := EqSys.rowsum (eqsT 𝔈 (progA 𝔈.m).nF).toSys p r
      refine le_of_eq_of_le ?_ h
      rw [← e]; rfl
    rw [ha]; exact EqFam.holdsW_of_rows _ hζ0 hr
  have hW' := hW
  unfold eqsT at hW'
  rw [EqFam.holdsW_add, EqFam.holdsW_add, EqFam.holdsW_map, EqFam.holdsW_map] at hW'
  obtain ⟨⟨hW0, hW1⟩, hWp⟩ := hW'
  have hgp : |a gp - 1| ≤ dEq 𝔈 H ζ := by
    have := hWp ()
    simpa [pinF, EqFam.val] using this
  -- every comparison has small logical gain
  have hcmp : ∀ (ch : Cmp 𝔈 (progA 𝔈.m).nF → Prop) (a' : XV 𝔈 (progA 𝔈.m).nF → ℝ),
      (∀ r, 0 ≤ a' r ∧ a' r ≤ 1) → (∀ r, ¬ ch (ownX r) → a' r = a r) →
      (∀ e, ch (ownE e) → ∑ y ∈ (eqsT 𝔈 (progA 𝔈.m).nF).lhs e, a' y =
        (eqsT 𝔈 (progA 𝔈.m).nF).val a' e) →
      lgain 𝔈 (progA 𝔈.m) H a a' ≤ eps0 * 𝔈.m / 4 := by
    intro ch a' hb' hag he
    classical
    set q := (eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext a' with hq
    have he' : ∀ e, ch (ownE e) → ∑ k, a' ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.term e k) =
        (eqsT 𝔈 (progA 𝔈.m).nF).toSys.val a' e := fun e hc => by
      rw [EqFam.sum_toSys]; exact he e hc
    have hqb : ∀ v, ch (own v) → 0 ≤ q v ∧ q v ≤ 1 := by
      rintro (r | ⟨e, k, b⟩) hc
      · exact hb' r
      · exact ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext_rows hb' (he' e hc)).2 k b
    have hrow : ∀ o, ch (own ((QA 𝔈 H).S.var o)) →
        ∑ o' ∈ univ.filter (fun o' => (QA 𝔈 H).S.row o' = (QA 𝔈 H).S.row o),
          q ((QA 𝔈 H).S.var o') = 1 := by
      intro o hc
      have e := EqSys.rowsum (eqsT 𝔈 (progA 𝔈.m).nF).toSys q o.1
      have hown := own_row o.1 _ (List.get_mem _ o.2)
      have hc' : ch (ownE o.1.1) := by
        have : own ((QA 𝔈 H).S.var o) = ownE o.1.1 := hown
        rw [← this]; exact hc
      refine e.trans ?_
      exact ((eqsT 𝔈 (progA 𝔈.m).nF).toSys.ext_rows hb' (he' _ hc')).1 o.1.2
    have hS := QuadInput.soundZ hx hgap (owned 𝔈 _) ch hqb hrow
    have hpr : ∀ r, pw ch own q p (Sum.inl r) = a' r := by
      intro r
      by_cases h : ch (ownX r)
      · have : ch (own (Sum.inl r : (eqsT 𝔈 (progA 𝔈.m).nF).toSys.V)) := h
        simp only [pw, this, if_true]; rfl
      · have : ¬ ch (own (Sum.inl r : (eqsT 𝔈 (progA 𝔈.m).nF).toSys.V)) := h
        simp only [pw, this, if_false]
        rw [hag r h, ha]; rfl
    have har : ∀ r, p (Sum.inl r) = a r := fun r => by rw [ha]; rfl
    have hpw : (pw ch own q p) ∘ Sum.inl = a' := funext hpr
    have hG := gain_eqV 𝔈 H (progA 𝔈.m) p (pw ch own q p)
    rw [hpw, ← ha] at hG
    simp only [hpr, har] at hG
    have hpe := pin_err 𝔈 H (progA 𝔈.m) hb hb'
    rw [bnd_eq hm] at hpe
    have hn := full_card_le 𝔈 H ζ hζ
    have hu : (Ports.units (QA 𝔈 H).k : ℝ) ≤ Kc 𝔈 (progA 𝔈.m) H * (𝔈.m * B0) := by
      have := units_le 𝔈 (progA 𝔈.m) H
      rw [bnd_eq 𝔈.m_pos] at this
      exact this
    have hK : (0 : ℝ) < Kc 𝔈 (progA 𝔈.m) H := by
      have := Kc_ge 𝔈 (progA 𝔈.m) H; exact_mod_cast (by omega)
    have hB := B0_nonneg
    have hC := C3_pos
    -- the pieces
    set T := ∑ r, (wt r : ℝ) * (a' r - a r) * ((D 𝔈 (progA 𝔈.m) H r).2 : ℝ) with hT
    set L := lgain 𝔈 (progA 𝔈.m) H a a' with hL
    set K : ℝ := ((Kc 𝔈 (progA 𝔈.m) H : ℕ) : ℝ) with hKdef
    set n : ℝ := (((QA 𝔈 H).full ζ hζ).n : ℝ) with hndef
    set u : ℝ := (Ports.units (QA 𝔈 H).k : ℝ) with hudef
    set m : ℝ := (𝔈.m : ℝ) with hmdef
    set d := dEq 𝔈 H ζ with hd
    set w := (QA 𝔈 H).dW ζ with hw
    have hbil : bilinGain (QA 𝔈 H).k p (pw ch own q p) = 2 * K * (L + (a gp - 1) * T) := hG
    rw [hbil] at hS
    have e1 : |(a gp - 1) * T| ≤ d * (m * B0 / 2) := by
      rw [abs_mul]; exact mul_le_mul hgp hpe (abs_nonneg _) hδ2
    have e2 : rhoF * n ≤ rhoF * (C3 * (K * m)) := mul_le_mul_of_nonneg_left hn rhoF_pos.le
    have e3 : rhoF * C3 = eps0 / 4 := by unfold rhoF; field_simp
    have e4 : 4 * w * u ≤ 4 * d * (K * (m * B0)) := by
      have hu0 : 0 ≤ u := Nat.cast_nonneg _
      have := mul_le_mul hdle hu hu0 hδ2
      linarith
    have e5 : -(d * (m * B0 / 2)) ≤ (a gp - 1) * T := (abs_le.1 e1).1
    have e6 : 2 * K * L ≤ rhoF * (C3 * (K * m)) + 4 * d * (K * (m * B0)) +
        2 * K * (d * (m * B0 / 2)) := by nlinarith
    have e7 : rhoF * (C3 * (K * m)) = K * m * (eps0 / 4) := by rw [← e3]; ring
    rw [e7] at e6
    have e8 : 2 * K * L ≤ K * m * (eps0 / 4 + 5 * B0 * d) := by nlinarith
    have e9 : 5 * B0 * d ≤ eps0 / 4 := by linarith
    have e10 : 2 * K * L ≤ K * m * (eps0 / 2) := by
      have := mul_le_mul_of_nonneg_left (by linarith : eps0 / 4 + 5 * B0 * d ≤ eps0 / 2)
        (by positivity : (0 : ℝ) ≤ K * m)
      linarith
    have : L ≤ m * eps0 / 4 := by
      by_contra hc
      push Not at hc
      have : K * m * (eps0 / 2) < 2 * K * L := by nlinarith
      linarith
    linarith
  obtain ⟨-, -, hlog⟩ := eps0_spec
  have hG0 := Enc.lem_lookup_rows (fun y => hb _) hW0 hδ2 sg6.1 sg6.2 h2 H
  have hG1 := Enc.lem_lookup_rows (fun y => hb _) hW1 hδ2 sg6.1 sg6.2 h2 H
  clear hx hgap hSW hW hW0 hW1 hWp hgp hdle hζ0 h1 h2
  have hdiv : ∀ (c t : ℝ), 0 < c → c * t ≤ eps0 * 𝔈.m / 4 → t ≤ eps0 * 𝔈.m / 4 / c :=
    fun c t hc h => by rw [le_div_iff₀ hc]; linarith
  refine hlog (𝔈.toCode H) (Xst a) (Ov a false) (Ov a true)
    (Field.dec (𝔈.toCode H) (Ov a false)) (Field.dec (𝔈.toCode H) (Ov a true)) (Uv a)
    ?_ ?_ ?_ hG0 hG1 ?_ ?_ ?_ ?_ ?_
  · -- the box
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩ <;>
      simp only [Xst, mk_x, mk_y, mk_t] <;> rw [abs_le]
    · constructor <;> linarith [(hb (xv i)).1, (hb (xv i)).2]
    · constructor <;> linarith [(hb (yv i)).1, (hb (yv i)).2]
    · constructor <;> linarith [hb tv]
  · exact fun i => (Enc.outV_cb (fun y => hb _) i).trans (by norm_num)
  · exact fun i => (Enc.outV_cb (fun y => hb _) i).trans (by norm_num)
  · -- responsiveness of the first lookup
    intro v
    have hl := hcmp (fun c => c = .inl 0)
      (blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (lP true a) (a gp))
      (blk_mem (fun z => hb _) (fun z => hb _) (fun y => ind_mem _) (fun y => hb _) (hb gp))
      (by
        rintro (z | z | y | y | ⟨⟩) hc
        · rfl
        · rfl
        · exact absurd rfl hc
        · simp [blk, lP, lk_true]
        · rfl)
      (by
        rintro ((e | e) | e) hc
        · have hl : (𝔈.eqs.map (lk 𝔈 (progA 𝔈.m).nF false)).Holds
              (blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (lP true a) (a gp)) := by
            rw [EqFam.holds_map]
            have := (lP_blk (sP a) (uP a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (lP true a)
              (a gp)).1
            change 𝔈.eqs.Holds (lP false (blk (sP a) (uP a)
              (fun y => EqSys.ind (𝔈.liftB v.1 y)) (lP true a) (a gp)))
            rw [this]; exact Enc.lift_holds v.2
          exact hl e
        · exact absurd hc (by simp [ownE])
        · exact absurd hc (by simp [ownE]))
    rw [lgain_lk0V 𝔈 H (progA 𝔈.m) v.1] at hl
    have hc : (𝔈.toCode H).c v = 𝔈.sgn (Enc.bitsOf v.1) := rfl
    have : ndot (Xst a).x ((𝔈.toCode H).c v - (Ov a false).cb) ≤ eps0 := by
      rw [hc]
      have h' := hdiv _ _ (by positivity) hl
      rwa [div_quarter hm'] at h'
    linarith [eps0_pos]
  · -- responsiveness of the second lookup
    intro v
    have hl := hcmp (fun c => c = .inl 1)
      (blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (a gp))
      (blk_mem (fun z => hb _) (fun z => hb _) (fun y => hb _) (fun y => ind_mem _) (hb gp))
      (by
        rintro (z | z | y | y | ⟨⟩) hc
        · rfl
        · rfl
        · show lP false a y = a (Sum.inr (Sum.inr (Sum.inl y)))
          simp only [lP, Function.comp, lk_false]
        · exact absurd (rfl : ownX (Sum.inr (Sum.inr (Sum.inr (Sum.inl y))) :
            XV 𝔈 (progA 𝔈.m).nF) = .inl 1) hc
        · rfl)
      (by
        rintro ((e | e) | e) hc
        · exact absurd hc (by simp [ownE])
        · have hl : (𝔈.eqs.map (lk 𝔈 (progA 𝔈.m).nF true)).Holds
              (blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v.1 y)) (a gp)) := by
            rw [EqFam.holds_map]
            have := (lP_blk (sP a) (uP a) (lP false a) (fun y => EqSys.ind (𝔈.liftB v.1 y))
              (a gp)).2
            change 𝔈.eqs.Holds (lP true (blk (sP a) (uP a) (lP false a)
              (fun y => EqSys.ind (𝔈.liftB v.1 y)) (a gp)))
            rw [this]; exact Enc.lift_holds v.2
          exact hl e
        · exact absurd hc (by simp [ownE]))
    rw [lgain_lk1V 𝔈 H (progA 𝔈.m) v.1] at hl
    have hc : (𝔈.toCode H).c v = 𝔈.sgn (Enc.bitsOf v.1) := rfl
    have : ndot (Xst a).y ((𝔈.toCode H).c v - (Ov a true).cb) ≤ eps0 := by
      rw [hc]
      have h' := hdiv _ _ (by positivity) hl
      rwa [div_quarter hm'] at h'
    linarith [eps0_pos]
  · intro j i
    simp only [Uv]; constructor <;> linarith [(hb (uv j i)).1, (hb (uv j i)).2]
  · -- free blocks
    intro j
    have hmem : ∀ z : Fin (progA 𝔈.m).nF × Fin 𝔈.m, 0 ≤ (if z.1 = j then
        (clip (LjV 𝔈 H (progA 𝔈.m) a j z.2) + 1) / 2 else a (uv z.1 z.2)) ∧
        (if z.1 = j then (clip (LjV 𝔈 H (progA 𝔈.m) a j z.2) + 1) / 2 else a (uv z.1 z.2)) ≤ 1 := by
      intro z
      split_ifs
      · have := clip_mem (LjV 𝔈 H (progA 𝔈.m) a j z.2); constructor <;> linarith
      · exact hb _
    have hl := hcmp (fun c => ∃ i, c = .inr (uv j i))
      (blk (sP a) (fun z => if z.1 = j then (clip (LjV 𝔈 H (progA 𝔈.m) a j z.2) + 1) / 2
        else a (uv z.1 z.2)) (lP false a) (lP true a) (a gp))
      (blk_mem (fun z => hb _) hmem (fun y => hb _) (fun y => hb _) (hb gp))
      (by
        rintro (z | ⟨j', i⟩ | y | y | ⟨⟩) hc
        · rfl
        · have hj : j' ≠ j := by
            rintro rfl; exact hc ⟨i, rfl⟩
          simp [blk, hj, uv]
        · simp [blk, lP, lk_false]
        · simp [blk, lP, lk_true]
        · rfl)
      (by
        rintro ((e | e) | e) ⟨i, hi⟩ <;> simp [ownE] at hi)
    rw [lgain_freeV 𝔈 H (progA 𝔈.m) j] at hl
    have : ndot ((fun i => clip (LjV 𝔈 H (progA 𝔈.m) a j i)) - Uv a j)
        (LjV 𝔈 H (progA 𝔈.m) a j - Uv a j) ≤ eps0 := by
      have h' := hdiv _ _ (by positivity) hl
      rw [div_half hm'] at h'
      linarith [eps0_pos]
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
    have hl := hcmp (fun c => ∃ z, c = .inr (Sum.inl z))
      (blk (Sum.elim (fun i => X'.x i / 4 + 1 / 2)
        (Sum.elim (fun i => X'.y i / 4 + 1 / 2) fun _ => X'.t / 4 + 1 / 2)) (uP a) (lP false a)
        (lP true a) (a gp))
      (blk_mem hs (fun z => hb _) (fun y => hb _) (fun y => hb _) (hb gp))
      (by
        rintro (z | z | y | y | ⟨⟩) hc
        · exact absurd ⟨z, rfl⟩ hc
        · rfl
        · simp [blk, lP, lk_false]
        · simp [blk, lP, lk_true]
        · rfl)
      (by
        rintro ((e | e) | e) ⟨z, hz⟩ <;> simp [ownE] at hz)
    rw [lgain_stateV 𝔈 H (progA 𝔈.m) X'] at hl
    have h' := hdiv _ _ (by positivity) hl
    rwa [div_quarter hm'] at h'

end Lemmata.PolyhedralPPAD.Asm
