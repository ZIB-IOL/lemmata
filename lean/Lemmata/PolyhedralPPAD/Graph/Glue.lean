module

public import Lemmata.PolyhedralPPAD.Graph.Half

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Gluing two halves into a local graph

Manuscript: proof of `lem:graph` ("Number the stages cyclically: the forward half in
increasing order, followed by the backward half traversed in reverse, returning to stage
zero").

* `Half.preds k`: validity at step `k` as a list of predicates on three data bits
  (`preds_ok`).
* `Half.swap`: the backward half, the same positions with the roles of the two circuits
  interchanged. `HV_zero_swap`, `HV_T_swap`: the two halves agree at step `0` and at the
  common final step `T`.
* `Half.glue`: the local graph with `2T` stages. Stage `s ≤ T` is step `s` of the forward
  half, stage `s ≥ T` is step `2T − s` of the backward half. `glue_succ_valid` and
  `glue_pred_valid` are the reciprocity properties of `LocalGraph.Recip`.
-/

open Function

namespace Lemmata.PolyhedralPPAD.LG

variable {n : ℕ} {Pos : Type} [DecidableEq Pos]

/-! ### Predicates on three bits -/

/-- `d p = false`. -/
def blankP (p : Pos) : Pred3 Pos := ⟨fun _ => p, fun t => !t 0⟩
/-- `d p = d q`. -/
def eqP (p q : Pos) : Pred3 Pos := ⟨![p, q, q], fun t => t 0 == t 1⟩
/-- `d p` equals a function of two further bits, given as a local evaluation `loc` whose third
address repeats the first. -/
def cellP (p : Pos) (loc : (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool)) : Pred3 Pos :=
  ⟨![p, loc.1 0, loc.1 1], fun t => t 0 == loc.2 ![t 1, t 2, t 1]⟩
/-- The true predicate. -/
def trueP (p : Pos) : Pred3 Pos := ⟨fun _ => p, fun _ => true⟩

lemma blankP_ok (p : Pos) (d : Pos → Bool) :
    (blankP p).ok (d ∘ (blankP p).p) = true ↔ d p = false := by
  simp [blankP]

lemma eqP_ok (p q : Pos) (d : Pos → Bool) :
    (eqP p q).ok (d ∘ (eqP p q).p) = true ↔ d p = d q := by
  simp [eqP]

lemma trueP_ok (p : Pos) (d : Pos → Bool) : (trueP p).ok (d ∘ (trueP p).p) = true := rfl

lemma cellP_ok (p : Pos) (loc : (Fin 3 → Pos) × ((Fin 3 → Bool) → Bool))
    (h2 : loc.1 2 = loc.1 0) (d : Pos → Bool) :
    (cellP p loc).ok (d ∘ (cellP p loc).p) = true ↔ d p = loc.2 (d ∘ loc.1) := by
  have : (![d (loc.1 0), d (loc.1 1), d (loc.1 0)] : Fin 3 → Bool) = d ∘ loc.1 := by
    funext i; fin_cases i <;> simp [h2]
  simp [cellP, this]

lemma gateLoc_two {V : Type} (g : BooleanGate V) (emb : V → Pos) :
    (gateLoc g emb).1 2 = (gateLoc g emb).1 0 := by
  cases g <;> rfl

lemma cvLoc_two (C : BooleanCircuit n) (srcPos : Fin n → Pos) (e : Fin (cc C) → Pos)
    (k : Fin (cc C)) : (cvLoc C srcPos e k).1 2 = (cvLoc C srcPos e k).1 0 := by
  unfold cvLoc
  split_ifs
  · rfl
  · exact gateLoc_two _ _
  · rfl

lemma forall_mem_map_finRange {α : Type} {m : ℕ} (f : Fin m → α) (P : α → Prop) :
    (∀ q ∈ (List.finRange m).map f, P q) ↔ ∀ i, P (f i) := by
  simp

namespace Half

variable (H : Half n Pos)

/-- The predicates of filling at step `k`. -/
def fillPreds (k : ℕ) : List (Pred3 Pos) :=
  (List.finRange (cc H.C1)).map (fun c =>
    if c.val < k then cellP (H.e1 c) (cvLoc H.C1 H.R H.e1 c) else blankP (H.e1 c)) ++
  (List.finRange (cc H.C2)).map (fun c =>
    if cc H.C1 + c.val < k then cellP (H.e2 c) (cvLoc H.C2 (fun j => H.e1 (ocC H.C1 j)) H.e2 c)
    else blankP (H.e2 c)) ++
  (List.finRange (cc H.C2)).map (fun c =>
    if h : cc H.C1 + c.val < k ∧ n + H.C2.gateCount ≤ c.val then eqP (H.e2 c) (H.R (H.oj c h.2))
    else trueP (H.e2 c))

/-- The predicates of erasure with `e` bits erased. -/
def erasePreds (e : ℕ) : List (Pred3 Pos) :=
  (List.finRange (cc H.C1)).map (fun c =>
    cellP (H.e1 c) (cvLoc H.C1 (fun j => H.e2 (ocC H.C2 j)) H.e1 c)) ++
  (List.finRange (cc H.C2)).map (fun c =>
    cellP (H.e2 c) (cvLoc H.C2 (fun j => H.e1 (ocC H.C1 j)) H.e2 c)) ++
  (List.finRange n).map (fun j =>
    if j.val < e then blankP (H.R j) else eqP (H.R j) (H.e1 (inC H.C1 j)))

/-- The predicates of validity at step `k`. -/
def preds (k : ℕ) : List (Pred3 Pos) :=
  if k ≤ cc H.C1 + cc H.C2 then H.fillPreds k else H.erasePreds (k - (cc H.C1 + cc H.C2))

lemma fillPreds_ok (k : ℕ) (d : Pos → Bool) :
    (∀ q ∈ H.fillPreds k, q.ok (d ∘ q.p) = true) ↔ H.FillOK k d := by
  simp only [fillPreds, List.forall_mem_append, forall_mem_map_finRange, and_assoc]
  unfold FillOK
  refine and_congr (forall_congr' fun c => ?_) (and_congr (forall_congr' fun c => ?_)
    (forall_congr' fun c => ?_))
  · split_ifs with h
    · rw [cellP_ok _ _ (cvLoc_two ..), cvLoc_eval]; rfl
    · exact blankP_ok _ _
  · split_ifs with h
    · rw [cellP_ok _ _ (cvLoc_two ..), cvLoc_eval]; rfl
    · exact blankP_ok _ _
  · unfold Cmp
    split_ifs with h
    · rw [eqP_ok]
      exact ⟨fun h' _ _ => h', fun h' => h' h.1 h.2⟩
    · simp only [trueP_ok, true_iff]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h

lemma erasePreds_ok (e : ℕ) (d : Pos → Bool) :
    (∀ q ∈ H.erasePreds e, q.ok (d ∘ q.p) = true) ↔ H.EraseOK e d := by
  simp only [erasePreds, List.forall_mem_append, forall_mem_map_finRange, and_assoc]
  unfold EraseOK
  refine and_congr (forall_congr' fun c => ?_) (and_congr (forall_congr' fun c => ?_)
    (forall_congr' fun j => ?_))
  · rw [cellP_ok _ _ (cvLoc_two ..), cvLoc_eval]; rfl
  · rw [cellP_ok _ _ (cvLoc_two ..), cvLoc_eval]; rfl
  · split_ifs with h
    · exact blankP_ok _ _
    · exact eqP_ok _ _ _

/-- Validity at step `k` is the conjunction of the predicates `preds k`. -/
theorem preds_ok (k : ℕ) (d : Pos → Bool) :
    (∀ q ∈ H.preds k, q.ok (d ∘ q.p) = true) ↔ H.HV k d := by
  unfold preds HV
  split_ifs
  · exact H.fillPreds_ok k d
  · exact H.erasePreds_ok _ d

/-! ### The backward half -/

/-- The backward half: the roles of the two circuits interchanged. -/
def swap : Half n Pos where
  C1 := H.C2
  C2 := H.C1
  R := H.R
  e1 := H.e2
  e2 := H.e1
  R_inj := H.R_inj
  e1_inj := H.e2_inj
  e2_inj := H.e1_inj
  R_e1 := H.R_e2
  R_e2 := H.R_e1
  e1_e2 := fun c c' => (H.e1_e2 c' c).symm
  hn := H.hn

lemma swap_T : H.swap.T = H.T := by
  unfold T swap; simp only; omega

lemma cc_ge (C : BooleanCircuit n) : 2 * n ≤ cc C := by unfold cc; omega

lemma T_ge : 2 ≤ H.T := by
  have := cc_ge H.C1; have := H.hn; unfold T; omega

lemma fill_zero (d : Pos → Bool) :
    H.FillOK 0 d ↔ (∀ c, d (H.e1 c) = false) ∧ (∀ c, d (H.e2 c) = false) := by
  unfold FillOK
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨fun c => by simpa using h1 c, fun c => by simpa using h2 c⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun c => by simp [h1 c], fun c => by simp [h2 c], fun c hc => by omega⟩

lemma HV_zero_swap (d : Pos → Bool) : H.HV 0 d ↔ H.swap.HV 0 d := by
  rw [H.HV_fill (by omega), H.swap.HV_fill (by omega), fill_zero, fill_zero]
  exact and_comm

lemma HV_T_swap (d : Pos → Bool) : H.HV H.T d ↔ H.swap.HV H.T d := by
  have e1 : H.T = cc H.C1 + cc H.C2 + n := rfl
  have e2 : H.T = cc H.swap.C1 + cc H.swap.C2 + n := by rw [← H.swap_T]; rfl
  conv_lhs => rw [e1, H.HV_erase]
  conv_rhs => rw [e2, H.swap.HV_erase]
  unfold EraseOK
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨b, a, fun j => by have := c j; rw [if_pos j.isLt] at this ⊢; exact this⟩
  · rintro ⟨a, b, c⟩
    exact ⟨b, a, fun j => by have := c j; rw [if_pos j.isLt] at this ⊢; exact this⟩

/-! ### The glued local graph -/

variable [Fintype Pos]

/-- The local graph with `2T` stages glued from the forward and the backward half. -/
def glue : LocalGraph where
  Pos := Pos
  L := 2 * H.T
  hL := by have := H.T_ge; omega
  preds s := if s.val ≤ H.T then H.preds s.val else H.swap.preds (2 * H.T - s.val)
  rs s := if s.val < H.T then H.advRule s.val else H.swap.retRule (2 * H.T - s.val)
  rp s := if s.val = 0 then H.swap.advRule 0
    else if s.val ≤ H.T then H.retRule s.val else H.swap.advRule (2 * H.T - s.val)

/-- Validity in the glued graph. -/
def GV (s : ℕ) (d : Pos → Bool) : Prop :=
  if s ≤ H.T then H.HV s d else H.swap.HV (2 * H.T - s) d

lemma glue_valid (v : H.glue.Label) : H.glue.Valid v ↔ H.GV v.1.val v.2 := by
  unfold LocalGraph.Valid GV
  change (∀ q ∈ (if v.1.val ≤ H.T then H.preds v.1.val else H.swap.preds (2 * H.T - v.1.val)),
    q.ok (v.2 ∘ q.p) = true) ↔ _
  split_ifs
  · exact H.preds_ok _ _
  · exact H.swap.preds_ok _ _

lemma stage_add_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (s : Fin L) :
    (s + 1).val = if s.val + 1 = L then 0 else s.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := s.isLt; omega)

lemma stage_sub_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (s : Fin L) :
    (s - 1).val = if s.val = 0 then L - 1 else s.val - 1 := by
  set t : Fin L := ⟨if s.val = 0 then L - 1 else s.val - 1, by split_ifs <;> omega⟩
  have ht : t + 1 = s := by
    apply Fin.ext
    rw [stage_add_one hL]
    simp only [t]
    split_ifs <;> omega
  rw [show s - 1 = t from sub_eq_iff_eq_add.2 ht.symm]

lemma glue_hL : 2 ≤ H.glue.L := H.glue.hL

theorem glue_succ_valid (v w : H.glue.Label) (hv : H.glue.Valid v)
    (hs : H.glue.succ v = some w) : H.glue.Valid w ∧ H.glue.pred w = some v := by
  obtain ⟨s, d⟩ := v
  unfold LocalGraph.succ at hs
  obtain ⟨d', ha, rfl⟩ := Option.map_eq_some_iff.1 hs
  rw [glue_valid] at hv ⊢
  simp only at hv ha ⊢
  have hTg := H.T_ge
  have hsl : s.val < 2 * H.T := s.isLt
  have hsv : (s + 1).val = if s.val + 1 = 2 * H.T then 0 else s.val + 1 :=
    stage_add_one H.glue_hL s
  unfold LocalGraph.pred
  simp only [add_sub_cancel_right]
  change ((if s.val < H.T then H.advRule s.val else H.swap.retRule (2 * H.T - s.val)).apply d)
    = some d' at ha
  change H.GV (s + 1).val d' ∧ Option.map (fun d => (s, d))
    ((if (s + 1).val = 0 then H.swap.advRule 0 else if (s + 1).val ≤ H.T then
      H.retRule (s + 1).val else H.swap.advRule (2 * H.T - (s + 1).val)).apply d') = some (s, d)
  unfold GV at hv ⊢
  by_cases h1 : s.val < H.T
  · rw [if_pos h1] at ha
    rw [if_pos h1.le] at hv
    obtain ⟨a, b⟩ := H.adv_ok h1 hv ha
    rw [if_neg (show ¬ (s.val + 1 = 2 * H.T) by omega)] at hsv
    rw [hsv, if_pos (show s.val + 1 ≤ H.T by omega), if_neg (show ¬ (s.val + 1 = 0) by omega),
      if_pos (show s.val + 1 ≤ H.T by omega), b]
    exact ⟨a, rfl⟩
  · rw [if_neg h1] at ha
    have hk0 : 0 < 2 * H.T - s.val := by omega
    have hkT : 2 * H.T - s.val ≤ H.swap.T := by rw [swap_T]; omega
    have hv' : H.swap.HV (2 * H.T - s.val) d := by
      by_cases hsT : s.val ≤ H.T
      · rw [if_pos hsT] at hv
        have : s.val = H.T := by omega
        rw [this] at hv ⊢
        rw [show 2 * H.T - H.T = H.T by omega]
        exact (H.HV_T_swap d).1 hv
      · rwa [if_neg hsT] at hv
    obtain ⟨a, b⟩ := H.swap.ret_ok hk0 hkT hv' ha
    by_cases hw : s.val + 1 = 2 * H.T
    · rw [if_pos hw] at hsv
      rw [hsv, if_pos (show (0 : ℕ) ≤ H.T by omega), if_pos rfl]
      rw [show 2 * H.T - s.val - 1 = 0 by omega] at a b
      exact ⟨(H.HV_zero_swap d').2 a, by rw [b]; rfl⟩
    · rw [if_neg hw] at hsv
      rw [hsv, if_neg (show ¬ (s.val + 1 ≤ H.T) by omega),
        if_neg (show ¬ (s.val + 1 = 0) by omega), if_neg (show ¬ (s.val + 1 ≤ H.T) by omega),
        show 2 * H.T - (s.val + 1) = 2 * H.T - s.val - 1 by omega, b]
      exact ⟨a, rfl⟩

theorem glue_pred_valid (v w : H.glue.Label) (hv : H.glue.Valid v)
    (hp : H.glue.pred v = some w) : H.glue.Valid w ∧ H.glue.succ w = some v := by
  obtain ⟨s, d⟩ := v
  unfold LocalGraph.pred at hp
  obtain ⟨d', ha, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [glue_valid] at hv ⊢
  simp only at hv ha ⊢
  have hTg := H.T_ge
  have hsl : s.val < 2 * H.T := s.isLt
  have hsv : (s - 1).val = if s.val = 0 then 2 * H.T - 1 else s.val - 1 :=
    stage_sub_one H.glue_hL s
  change ((if s.val = 0 then H.swap.advRule 0 else if s.val ≤ H.T then H.retRule s.val
    else H.swap.advRule (2 * H.T - s.val)).apply d) = some d' at ha
  unfold LocalGraph.succ
  simp only [sub_add_cancel]
  change H.GV (s - 1).val d' ∧ Option.map (fun d => (s, d))
    ((if (s - 1).val < H.T then H.advRule (s - 1).val
      else H.swap.retRule (2 * H.T - (s - 1).val)).apply d') = some (s, d)
  unfold GV at hv ⊢
  by_cases h0 : s.val = 0
  · rw [if_pos h0] at ha
    rw [if_pos (show s.val ≤ H.T by omega), h0] at hv
    rw [if_pos h0] at hsv
    obtain ⟨a, b⟩ := H.swap.adv_ok (by rw [swap_T]; omega) ((H.HV_zero_swap d).1 hv) ha
    rw [hsv, if_neg (show ¬ (2 * H.T - 1 ≤ H.T) by omega),
      if_neg (show ¬ (2 * H.T - 1 < H.T) by omega),
      show 2 * H.T - (2 * H.T - 1) = 0 + 1 by omega, b]
    exact ⟨a, rfl⟩
  rw [if_neg h0] at ha hsv
  by_cases h1 : s.val ≤ H.T
  · rw [if_pos h1] at ha hv
    obtain ⟨a, b⟩ := H.ret_ok (by omega) h1 hv ha
    rw [hsv, if_pos (show s.val - 1 ≤ H.T by omega), if_pos (show s.val - 1 < H.T by omega), b]
    exact ⟨a, rfl⟩
  · rw [if_neg h1] at ha hv
    have hk : 2 * H.T - s.val < H.swap.T := by rw [swap_T]; omega
    obtain ⟨a, b⟩ := H.swap.adv_ok hk hv ha
    rw [hsv, if_neg (show ¬ (s.val - 1 < H.T) by omega),
      show 2 * H.T - (s.val - 1) = 2 * H.T - s.val + 1 by omega, b]
    refine ⟨?_, rfl⟩
    by_cases hT : s.val - 1 ≤ H.T
    · rw [if_pos hT, show s.val - 1 = H.T by omega]
      rw [show 2 * H.T - s.val + 1 = H.T by omega] at a
      exact (H.HV_T_swap d').2 a
    · rwa [if_neg hT]

end Half

end Lemmata.PolyhedralPPAD.LG
