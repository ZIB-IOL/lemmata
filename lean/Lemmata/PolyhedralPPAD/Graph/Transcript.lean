module

public import Lemmata.PolyhedralPPAD.Graph.Glue

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The local graph of an End-of-Line instance (`lem:graph`)

Manuscript: `lem:graph` and its proof (Section 5).

For an `EndOfLine` instance `E` the data positions are a register `R` of `n` bits and the
cell arrays `A_S`, `A_P` of the two circuits (`TPos E`). The forward half evaluates `S` on
`R` and then `P`; the backward half (`bwd`) evaluates `P` and then `S`. `graph E` glues them
into a local graph with `2T` stages.

* `vs E`: the explicit source. On the backward half started at `R = 0` the first failing
  comparison is at the first index `j₀` with `S(0)_{j₀} = 1`; `vs E` is the label just before
  it.
* `recip E`: reciprocity on valid labels, `vs E` is a valid source with a successor.
* `extract`: every valid endpoint other than `vs E` has a register `x` that is a solution of
  `E` (`decode`).
* `lem_graph`: the same statement for the abstract graph `toGraph (recip E)` used by the
  field.
-/

open Function

namespace Lemmata.PolyhedralPPAD.LG

variable (E : EndOfLine)


/-- Data positions: the register, the cells of `S`, the cells of `P`. -/
abbrev TPos : Type := Fin E.n ⊕ (Fin (cc E.S) ⊕ Fin (cc E.P))

/-- The forward half: `S` then `P`. -/
abbrev fwd : Half E.n (TPos E) where
  C1 := E.S
  C2 := E.P
  R := Sum.inl
  e1 := fun c => Sum.inr (Sum.inl c)
  e2 := fun c => Sum.inr (Sum.inr c)
  R_inj := Sum.inl_injective
  e1_inj := fun a b h => by simpa using h
  e2_inj := fun a b h => by simpa using h
  R_e1 := fun _ _ => by simp
  R_e2 := fun _ _ => by simp
  e1_e2 := fun _ _ => by simp
  hn := E.n_pos

/-- The backward half: `P` then `S`. -/
abbrev bwd : Half E.n (TPos E) := (fwd E).swap

/-- The local graph of `lem:graph`. -/
abbrev graph : LocalGraph := (fwd E).glue

/-- The register of a label. -/
def decode (v : (graph E).Label) : Fin E.n → Bool := fun j => v.2 (Sum.inl j)

/-- The zero string. -/
def zero : Fin E.n → Bool := fun _ => false

lemma P_zero : E.P.eval (zero E) = zero E := E.pred_zero
lemma PS_zero : E.P.eval (E.S.eval (zero E)) = zero E := E.pred_succ_zero

lemma exists_one : ∃ j : ℕ, ∃ h : j < E.n, E.S.eval (zero E) ⟨j, h⟩ = true := by
  by_contra hc
  push Not at hc
  apply E.succ_zero
  funext j
  exact Bool.eq_false_iff.2 (hc j.val j.isLt)

/-- The first index with `S(0)_j = 1`. -/
def j0 : Fin E.n := ⟨Nat.find (exists_one E), (Nat.find_spec (exists_one E)).1⟩

lemma j0_spec : E.S.eval (zero E) (j0 E) = true := (Nat.find_spec (exists_one E)).2

lemma j0_min (j : Fin E.n) (h : j.val < (j0 E).val) : E.S.eval (zero E) j = false := by
  have := Nat.find_min (exists_one E) h
  cases hb : E.S.eval (zero E) j
  · rfl
  · exact absurd ⟨j.isLt, hb⟩ this

lemma j0_le (j : Fin E.n) (h : E.S.eval (zero E) j = true) : (j0 E).val ≤ j.val :=
  Nat.find_min' (exists_one E) ⟨j.isLt, h⟩

/-- The step of the backward half at which the comparison of `j₀` fails. -/
def k0 : ℕ := cc E.P + (ocC E.S (j0 E)).val

lemma T_eq : (fwd E).T = cc E.S + cc E.P + E.n := rfl

lemma k0_lt : k0 E < (fwd E).T := by
  have := (ocC E.S (j0 E)).isLt; have := E.n_pos; unfold k0; rw [T_eq]; omega

lemma k0_pos : 0 < k0 E := by
  have := Half.cc_ge E.P; have := E.n_pos; unfold k0; omega

/-- The data of the source. -/
def dv : TPos E → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl c) =>
      if c.val < (ocC E.S (j0 E)).val then tv E.S (E.P.eval (zero E)) c else false
  | Sum.inr (Sum.inr c) => tv E.P (zero E) c

/-- The stage of the source. -/
def s0 : Fin (graph E).L :=
  ⟨2 * (fwd E).T - k0 E, by
    have := k0_pos E; have := k0_lt E; show _ < 2 * (fwd E).T; omega⟩

/-- **The source `v_*`.** -/
def vs : (graph E).Label := (s0 E, dv E)

lemma cc_bwd1 : cc (bwd E).C1 = cc E.P := rfl
lemma cc_bwd2 : cc (bwd E).C2 = cc E.S := rfl
lemma g_bwd2 : (bwd E).C2.gateCount = E.S.gateCount := rfl

lemma k0_le : k0 E ≤ cc (bwd E).C1 + cc (bwd E).C2 := by
  have := (ocC E.S (j0 E)).isLt; rw [cc_bwd1, cc_bwd2]; unfold k0; omega

lemma dv_fill : (bwd E).FillOK (k0 E) (dv E) := by
  have hcP : cc E.P ≤ k0 E := by unfold k0; omega
  have hc1 := cc_bwd1 E; have hc2 := cc_bwd2 E; have hg := g_bwd2 E
  have hout : (bwd E).out1 (dv E) = E.P.eval (zero E) := funext fun j => tv_out E.P _ j
  refine ⟨fun c => ?_, fun (c : Fin (cc E.S)) => ?_, fun (c : Fin (cc E.S)) hc hoc => ?_⟩
  · show tv E.P (zero E) c = if c.val < k0 E then cv E.P (zero E) (tv E.P (zero E)) c else false
    rw [if_pos (by have := c.isLt; omega)]
    exact tv_fix _ _ _
  · show dv E (Sum.inr (Sum.inl c)) =
      if cc E.P + c.val < k0 E then cv E.S ((bwd E).out1 (dv E))
        (fun c' : Fin (cc E.S) => dv E (Sum.inr (Sum.inl c'))) c else false
    simp only [dv]
    by_cases h : c.val < (ocC E.S (j0 E)).val
    · rw [if_pos h, if_pos (by unfold k0; omega), hout, tv_fix]
      refine cv_congr _ c fun c' hc' => ?_
      show tv E.S (E.P.eval (zero E)) c' = dv E (Sum.inr (Sum.inl c'))
      simp only [dv]; rw [if_pos (by omega)]
    · rw [if_neg h, if_neg (by unfold k0; omega)]
  · have hc' : c.val < (ocC E.S (j0 E)).val := by unfold k0 at hc; omega
    show dv E (Sum.inr (Sum.inl c)) = false
    simp only [dv]
    rw [if_pos hc']
    have hj : ocC E.S ((bwd E).oj c hoc) = c := (bwd E).ocC_oj c hoc
    have hlt : ((bwd E).oj c hoc).val < (j0 E).val := by
      have := Half.oj_val (bwd E) c hoc; simp only [ocC] at hc'
      omega
    rw [← hj]
    rw [tv_out, P_zero]
    exact j0_min E _ hlt

lemma vs_valid : (graph E).Valid (vs E) := by
  refine ((fwd E).glue_valid (vs E)).2 ?_
  show (fwd E).GV (2 * (fwd E).T - k0 E) (dv E)
  unfold Half.GV
  have := k0_pos E; have := k0_lt E
  rw [if_neg (show ¬ (2 * (fwd E).T - k0 E ≤ (fwd E).T) by omega)]
  show (bwd E).HV (2 * (fwd E).T - (2 * (fwd E).T - k0 E)) (dv E)
  rw [show 2 * (fwd E).T - (2 * (fwd E).T - k0 E) = k0 E by omega, Half.HV_fill (bwd E) (k0_le E)]
  exact dv_fill E

lemma vs_pred : (graph E).pred (vs E) = none := by
  unfold LocalGraph.pred
  apply Option.map_eq_none_iff.2
  have := k0_pos E; have := k0_lt E; have hc1 := cc_bwd1 E
  change ((if (s0 E).val = 0 then (bwd E).advRule 0 else if (s0 E).val ≤ (fwd E).T then
    (fwd E).retRule (s0 E).val else (bwd E).advRule (2 * (fwd E).T - (s0 E).val)).apply
    (dv E)) = none
  have hs : (s0 E).val = 2 * (fwd E).T - k0 E := rfl
  rw [hs, if_neg (by omega), if_neg (by omega),
    show 2 * (fwd E).T - (2 * (fwd E).T - k0 E) = k0 E by omega]
  show ((bwd E).advRule (cc (bwd E).C1 + (ocC (bwd E).C2 (j0 E)).val)).apply (dv E) = none
  rw [Half.advRule_c2, Half.c2Rule_apply, if_neg]
  intro h
  have h1 := h ((bwd E).oc_ge (j0 E))
  rw [Half.v2_oc _ _ _ ((bwd E).oc_ge (j0 E)), Half.oj_ocC] at h1
  have hw : (wC E.S (E.S.output (j0 E))).val < (ocC E.S (j0 E)).val := by
    have := (E.S.output (j0 E)).isLt; simp only [wC, ocC]; omega
  change dv E (Sum.inr (Sum.inl (wC E.S (E.S.output (j0 E))))) = false at h1
  simp only [dv] at h1
  rw [if_pos hw, tv_wire, P_zero] at h1
  have := j0_spec E
  unfold BooleanCircuit.eval at this
  rw [this] at h1
  exact Bool.noConfusion h1

lemma vs_succ : ((graph E).succ (vs E)).isSome := by
  unfold LocalGraph.succ
  rw [Option.isSome_map]
  have := k0_pos E; have := k0_lt E
  change ((if (s0 E).val < (fwd E).T then (fwd E).advRule (s0 E).val else
    (bwd E).retRule (2 * (fwd E).T - (s0 E).val)).apply (dv E)).isSome
  have hs : (s0 E).val = 2 * (fwd E).T - k0 E := rfl
  rw [hs, if_neg (by omega)]
  exact (bwd E).ret_some (by omega) (by rw [bwd, Half.swap_T]; omega) _

/-- Reciprocity and the explicit source (`lem:graph`). -/
theorem recip : (graph E).Recip (vs E) where
  succ_valid := (fwd E).glue_succ_valid
  pred_valid := (fwd E).glue_pred_valid
  vs_valid := vs_valid E
  vs_src := vs_pred E
  vs_succ := vs_succ E

/-- **Extraction** (`lem:graph`). The register of every valid endpoint other than `v_*` is a
solution of the End-of-Line instance. -/
theorem extract (s : Fin (graph E).L) (d : TPos E → Bool) (hv : (graph E).Valid (s, d))
    (he : (graph E).succ (s, d) = none ∨ ((graph E).pred (s, d) = none ∧ (s, d) ≠ vs E)) :
    E.IsSolution (decode E (s, d)) := by
  have hv := ((fwd E).glue_valid _).1 hv
  simp only at hv
  unfold Half.GV at hv
  have hsl : s.val < 2 * (fwd E).T := s.isLt
  have hTg := (fwd E).T_ge
  rcases he with hs | ⟨hp, hne⟩
  · unfold LocalGraph.succ at hs
    have hs' := Option.map_eq_none_iff.1 hs
    change ((if s.val < (fwd E).T then (fwd E).advRule s.val else
      (bwd E).retRule (2 * (fwd E).T - s.val)).apply d) = none at hs'
    by_cases h1 : s.val < (fwd E).T
    · rw [if_pos h1] at hs'
      rw [if_pos h1.le] at hv
      obtain ⟨c, -, hoc, hne, -⟩ := (fwd E).adv_none h1 hv hs'
      have hPS : E.P.eval (E.S.eval (decode E (s, d))) ≠ decode E (s, d) :=
        fun h => hne (congrFun h _)
      refine ⟨fun hz => hPS ?_, Or.inl hPS⟩
      rw [show decode E (s, d) = zero E from hz]; exact PS_zero E
    · rw [if_neg h1] at hs'
      have := (bwd E).ret_some (k := 2 * (fwd E).T - s.val) (by omega)
        (by rw [bwd, Half.swap_T]; omega) d
      rw [hs'] at this; exact absurd this (by simp)
  · unfold LocalGraph.pred at hp
    have hp' := Option.map_eq_none_iff.1 hp
    change ((if s.val = 0 then (bwd E).advRule 0 else if s.val ≤ (fwd E).T then
      (fwd E).retRule s.val else (bwd E).advRule (2 * (fwd E).T - s.val)).apply d) = none at hp'
    by_cases h0 : s.val = 0
    · rw [if_pos h0] at hp'
      have hP : 0 < cc (bwd E).C1 := by have := Half.cc_ge (bwd E).C1; have := E.n_pos; omega
      rw [Half.advRule_c1 (bwd E) hP, Half.c1Rule_apply] at hp'
      cases hp'
    rw [if_neg h0] at hp'
    by_cases h1 : s.val ≤ (fwd E).T
    · rw [if_pos h1] at hp'
      have := (fwd E).ret_some (k := s.val) (by omega) h1 d
      rw [hp'] at this; exact absurd this (by simp)
    rw [if_neg h1] at hp' hv
    have hk : 2 * (fwd E).T - s.val < (bwd E).T := by rw [bwd, Half.swap_T]; omega
    obtain ⟨c, hkc, hoc, hne', hmin⟩ := (bwd E).adv_none hk hv hp'
    by_cases hz : decode E (s, d) = zero E
    · exfalso
      apply hne
      have hR : (bwd E).src1 d = zero E := hz
      rw [hR] at hne' hmin
      change E.S.eval (E.P.eval (zero E)) _ ≠ zero E _ at hne'
      change ∀ j : Fin E.n, j.val < _ → E.S.eval (E.P.eval (zero E)) j = zero E j at hmin
      rw [P_zero] at hne' hmin
      have h1' : E.S.eval (zero E) ((bwd E).oj c hoc) = true := by
        cases hb : E.S.eval (zero E) ((bwd E).oj c hoc)
        · exact absurd hb hne'
        · rfl
      have hj : (bwd E).oj c hoc = j0 E := by
        apply Fin.ext
        apply le_antisymm _ (j0_le E _ h1')
        by_contra hlt
        push Not at hlt
        have := hmin (j0 E) hlt
        rw [j0_spec E] at this
        exact Bool.noConfusion this
      have hc : c = ocC (bwd E).C2 (j0 E) := by rw [← hj, Half.ocC_oj]
      have hk0 : 2 * (fwd E).T - s.val = k0 E := by rw [hkc, hc]; rfl
      have hsv : s = s0 E := by
        apply Fin.ext; show s.val = 2 * (fwd E).T - k0 E; omega
      subst hsv
      rw [hk0, Half.HV_fill (bwd E) (k0_le E)] at hv
      obtain ⟨hu1, hu2⟩ := (bwd E).fill_unique hv (dv_fill E) (fun j => congrFun hR j)
      refine Prod.ext rfl (funext fun p => ?_)
      rcases p with j | c' | c'
      · exact congrFun hR j
      · exact hu2 c'
      · exact hu1 c'
    · exact ⟨hz, Or.inr fun h => hne' (congrFun h _)⟩

/-- **`lem:graph`.** In the abstract graph of the local graph of `E`, every endpoint other than
the source `v_*` decodes to a solution of `E`. -/
theorem lem_graph (v : (LocalGraph.toGraph (recip E)).Lb)
    (hv : ((LocalGraph.toGraph (recip E)).pred v = none ∧ v ≠ (LocalGraph.toGraph (recip E)).vs)
      ∨ (LocalGraph.toGraph (recip E)).succ v = none) :
    E.IsSolution (decode E v.1) := by
  refine extract E v.1.1 v.1.2 v.2 ?_
  rcases hv with ⟨hp, hne⟩ | hs
  · exact Or.inr ⟨(LocalGraph.toGraph_pred_none _ v).1 hp, fun h => hne (Subtype.ext h)⟩
  · exact Or.inl ((LocalGraph.toGraph_succ_none _ v).1 hs)

/-! ### Sizes -/

lemma card_pos : Fintype.card (TPos E) = E.n + (cc E.S + cc E.P) := by
  simp [TPos]

lemma graph_L : (graph E).L = 2 * (cc E.S + cc E.P + E.n) := rfl

end Lemmata.PolyhedralPPAD.LG
