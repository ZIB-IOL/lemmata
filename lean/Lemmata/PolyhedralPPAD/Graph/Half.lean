module

public import Lemmata.PolyhedralPPAD.Graph.Cells

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A half path of the transcript graph

Manuscript: proof of `lem:graph` ("From stage zero we describe two half paths…").

A `Half` evaluates a circuit `C1` on a register `R` and then a circuit `C2` on the output
copies of `C1`, one cell per step. The comparisons are: the output copies of `C2` must equal
`R`. Then it erases `R`, one bit per step. There are `T = c1 + c2 + n` steps.

* `FillOK k`: the first `k` cells are filled correctly, including the comparisons reached,
  and all other cells are blank. `EraseOK e`: both transcripts are correct, the inputs of
  each circuit equal the output copies of the other, the first `e` register bits are zero,
  and every remaining bit equals the corresponding input of `C1`. `HV k` is validity at step
  `k` (`FillOK` up to `c1 + c2`, then `EraseOK`).
* `advRule k`, `retRule k` are the local rules of the step forward from `k` and back from
  `k`. Each reads at most three bits and changes one bit.
* `adv_ok`, `ret_ok`: the two steps are reciprocal on valid labels.
* `ret_some`: a step back from `0 < k ≤ T` always exists; `adv_some`: a step forward exists
  except at a failed comparison, and `adv_none` extracts `C2 (C1 R) ≠ R` from a failure.
-/

open Function

namespace Lemmata.PolyhedralPPAD.LG

variable {n : ℕ} {Pos : Type} [DecidableEq Pos]

/-- A half path: two circuits placed at disjoint positions. -/
structure Half (n : ℕ) (Pos : Type) where
  C1 : BooleanCircuit n
  C2 : BooleanCircuit n
  R : Fin n → Pos
  e1 : Fin (cc C1) → Pos
  e2 : Fin (cc C2) → Pos
  R_inj : Injective R
  e1_inj : Injective e1
  e2_inj : Injective e2
  R_e1 : ∀ j c, R j ≠ e1 c
  R_e2 : ∀ j c, R j ≠ e2 c
  e1_e2 : ∀ c c', e1 c ≠ e2 c'
  hn : 0 < n

/-- The rule clearing a bit. -/
def clearRule (p : Pos) : Rule Pos := ⟨fun _ => p, p, fun t => t 0, fun _ => true⟩

lemma Rule.apply_of_ex (r : Rule Pos) (d : Pos → Bool) (h : r.ex (d ∘ r.a) = true) :
    r.apply d = some (update d r.pos (xor (d r.pos) (r.val (d ∘ r.a)))) := by
  unfold Rule.apply; rw [if_pos h]

lemma Rule.apply_of_not_ex (r : Rule Pos) (d : Pos → Bool) (h : r.ex (d ∘ r.a) = false) :
    r.apply d = none := by
  unfold Rule.apply; rw [if_neg (by simp [h])]

lemma clearRule_apply (p : Pos) (d : Pos → Bool) :
    (clearRule p).apply d = some (update d p false) := by
  rw [Rule.apply_of_ex _ _ rfl]
  simp [clearRule]

lemma update_false_eq {d : Pos → Bool} {p : Pos} (h : d p = false) : update d p false = d := by
  rw [← h]; exact update_eq_self p d

namespace Half

variable (H : Half n Pos)

/-- Number of steps of a half. -/
def T : ℕ := cc H.C1 + cc H.C2 + n

def src1 (d : Pos → Bool) : Fin n → Bool := fun j => d (H.R j)
def out1 (d : Pos → Bool) : Fin n → Bool := fun j => d (H.e1 (ocC H.C1 j))
def out2 (d : Pos → Bool) : Fin n → Bool := fun j => d (H.e2 (ocC H.C2 j))
def v1 (d : Pos → Bool) (c : Fin (cc H.C1)) : Bool := cv H.C1 (H.src1 d) (d ∘ H.e1) c
def w1 (d : Pos → Bool) (c : Fin (cc H.C1)) : Bool := cv H.C1 (H.out2 d) (d ∘ H.e1) c
def v2 (d : Pos → Bool) (c : Fin (cc H.C2)) : Bool := cv H.C2 (H.out1 d) (d ∘ H.e2) c

/-- The register index compared at the output copy `c` of `C2`. -/
def oj (c : Fin (cc H.C2)) (h : n + H.C2.gateCount ≤ c.val) : Fin n :=
  ⟨c.val - n - H.C2.gateCount, by have := c.isLt; unfold cc at this; omega⟩

/-- The comparison attached to cell `c` of `C2` holds (vacuous unless `c` is an output copy). -/
def Cmp (d : Pos → Bool) (c : Fin (cc H.C2)) : Prop :=
  ∀ h : n + H.C2.gateCount ≤ c.val, d (H.e2 c) = d (H.R (H.oj c h))

/-- Filling: the first `k` cells correct, comparisons reached hold, the rest blank. -/
def FillOK (k : ℕ) (d : Pos → Bool) : Prop :=
  (∀ c : Fin (cc H.C1), d (H.e1 c) = if c.val < k then H.v1 d c else false) ∧
  (∀ c : Fin (cc H.C2), d (H.e2 c) = if cc H.C1 + c.val < k then H.v2 d c else false) ∧
  (∀ c : Fin (cc H.C2), cc H.C1 + c.val < k → H.Cmp d c)

/-- Erasure: both transcripts correct and mutually inverse, `e` register bits erased. -/
def EraseOK (e : ℕ) (d : Pos → Bool) : Prop :=
  (∀ c : Fin (cc H.C1), d (H.e1 c) = H.w1 d c) ∧
  (∀ c : Fin (cc H.C2), d (H.e2 c) = H.v2 d c) ∧
  (∀ j : Fin n, d (H.R j) = if j.val < e then false else d (H.e1 (inC H.C1 j)))

/-- Validity at step `k`. -/
def HV (k : ℕ) (d : Pos → Bool) : Prop :=
  if k ≤ cc H.C1 + cc H.C2 then H.FillOK k d else H.EraseOK (k - (cc H.C1 + cc H.C2)) d

/-- A rule that never applies. -/
def dummy : Rule Pos := ⟨fun _ => H.R ⟨0, H.hn⟩, H.R ⟨0, H.hn⟩, fun _ => false, fun _ => false⟩

/-- Writing cell `c` of `C1`. -/
def c1Rule (c : Fin (cc H.C1)) : Rule Pos :=
  ⟨(cvLoc H.C1 H.R H.e1 c).1, H.e1 c, (cvLoc H.C1 H.R H.e1 c).2, fun _ => true⟩

/-- Writing cell `c` of `C2`; an output copy is compared with the register. -/
def c2Rule (c : Fin (cc H.C2)) : Rule Pos :=
  if hoc : n + H.C2.gateCount ≤ c.val then
    ⟨![H.e2 (wC H.C2 (H.C2.output (H.oj c hoc))), H.R (H.oj c hoc), H.R (H.oj c hoc)],
     H.e2 c, fun t => t 0, fun t => t 0 == t 1⟩
  else ⟨(cvLoc H.C2 (fun j => H.e1 (ocC H.C1 j)) H.e2 c).1, H.e2 c,
    (cvLoc H.C2 (fun j => H.e1 (ocC H.C1 j)) H.e2 c).2, fun _ => true⟩

/-- Restoring register bit `j` from the input cell of `C1`. -/
def restoreRule (j : Fin n) : Rule Pos :=
  ⟨fun _ => H.e1 (inC H.C1 j), H.R j, fun t => t 0, fun _ => true⟩

/-- The step forward from `k`. -/
def advRule (k : ℕ) : Rule Pos :=
  if h : k < cc H.C1 then H.c1Rule ⟨k, h⟩
  else if h' : k < cc H.C1 + cc H.C2 then H.c2Rule ⟨k - cc H.C1, by omega⟩
  else if h'' : k - (cc H.C1 + cc H.C2) < n then clearRule (H.R ⟨k - (cc H.C1 + cc H.C2), h''⟩)
  else H.dummy

/-- The step back from `k`. -/
def retRule (k : ℕ) : Rule Pos :=
  if h0 : k = 0 then H.dummy
  else if h : k ≤ cc H.C1 then clearRule (H.e1 ⟨k - 1, by omega⟩)
  else if h' : k ≤ cc H.C1 + cc H.C2 then clearRule (H.e2 ⟨k - 1 - cc H.C1, by omega⟩)
  else if h'' : k - (cc H.C1 + cc H.C2) ≤ n then
    H.restoreRule ⟨k - (cc H.C1 + cc H.C2) - 1, by omega⟩
  else H.dummy

/-! ### Identification of the rules -/

lemma advRule_c1 {k : ℕ} (h : k < cc H.C1) : H.advRule k = H.c1Rule ⟨k, h⟩ := by
  unfold advRule; rw [dif_pos h]

lemma advRule_c2 (c : Fin (cc H.C2)) : H.advRule (cc H.C1 + c.val) = H.c2Rule c := by
  unfold advRule; rw [dif_neg (by omega), dif_pos (by omega)]
  congr; omega

lemma advRule_er (e : Fin n) : H.advRule (cc H.C1 + cc H.C2 + e.val) = clearRule (H.R e) := by
  unfold advRule
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr; omega

lemma retRule_c1 (c : Fin (cc H.C1)) : H.retRule (c.val + 1) = clearRule (H.e1 c) := by
  unfold retRule
  rw [dif_neg (by omega), dif_pos (by omega)]
  congr

lemma retRule_c2 (c : Fin (cc H.C2)) :
    H.retRule (cc H.C1 + c.val + 1) = clearRule (H.e2 c) := by
  unfold retRule
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr; omega

lemma retRule_er (e : Fin n) : H.retRule (cc H.C1 + cc H.C2 + e.val + 1) = H.restoreRule e := by
  unfold retRule
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  congr; omega

/-! ### Effect of the rules -/

lemma c1Rule_apply (c : Fin (cc H.C1)) (d : Pos → Bool) :
    (H.c1Rule c).apply d = some (update d (H.e1 c) (xor (d (H.e1 c)) (H.v1 d c))) := by
  rw [Rule.apply_of_ex _ _ rfl]
  simp only [c1Rule, cvLoc_eval]
  rfl

lemma v2_oc (d : Pos → Bool) (c : Fin (cc H.C2)) (h : n + H.C2.gateCount ≤ c.val) :
    H.v2 d c = d (H.e2 (wC H.C2 (H.C2.output (H.oj c h)))) := by
  unfold v2 cv
  rw [dif_neg (by omega), dif_neg (by omega)]
  rfl

lemma c2Rule_apply (c : Fin (cc H.C2)) (d : Pos → Bool) :
    (H.c2Rule c).apply d =
      if ∀ h : n + H.C2.gateCount ≤ c.val, H.v2 d c = d (H.R (H.oj c h)) then
        some (update d (H.e2 c) (xor (d (H.e2 c)) (H.v2 d c))) else none := by
  unfold c2Rule
  by_cases hoc : n + H.C2.gateCount ≤ c.val
  · rw [dif_pos hoc]
    by_cases hc : H.v2 d c = d (H.R (H.oj c hoc))
    · rw [if_pos (fun _ => hc), Rule.apply_of_ex]
      · simp only [comp, Matrix.cons_val_zero]
        rw [← H.v2_oc d c hoc]
      · simp only [comp, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← H.v2_oc d c hoc, hc]; simp
    · rw [if_neg (fun h => hc (h hoc)), Rule.apply_of_not_ex]
      simp only [comp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← H.v2_oc d c hoc]; simpa using hc
  · rw [dif_neg hoc, if_pos (fun h => absurd h hoc), Rule.apply_of_ex _ _ rfl]
    simp only [cvLoc_eval]
    rfl

lemma restoreRule_apply (j : Fin n) (d : Pos → Bool) :
    (H.restoreRule j).apply d =
      some (update d (H.R j) (xor (d (H.R j)) (d (H.e1 (inC H.C1 j))))) := by
  rw [Rule.apply_of_ex _ _ rfl]; rfl

/-! ### Frame lemmas -/

lemma v1_congr {d d' : Pos → Bool} {c : Fin (cc H.C1)} (hR : ∀ j, d' (H.R j) = d (H.R j))
    (h : ∀ c' : Fin (cc H.C1), c'.val < c.val → d' (H.e1 c') = d (H.e1 c')) :
    H.v1 d' c = H.v1 d c := by
  unfold v1
  rw [show H.src1 d' = H.src1 d from funext hR]
  exact cv_congr _ c h

lemma w1_congr {d d' : Pos → Bool} {c : Fin (cc H.C1)}
    (hR : ∀ j, d' (H.e2 (ocC H.C2 j)) = d (H.e2 (ocC H.C2 j)))
    (h : ∀ c' : Fin (cc H.C1), c'.val < c.val → d' (H.e1 c') = d (H.e1 c')) :
    H.w1 d' c = H.w1 d c := by
  unfold w1
  rw [show H.out2 d' = H.out2 d from funext hR]
  exact cv_congr _ c h

lemma v2_congr {d d' : Pos → Bool} {c : Fin (cc H.C2)}
    (hR : ∀ j, d' (H.e1 (ocC H.C1 j)) = d (H.e1 (ocC H.C1 j)))
    (h : ∀ c' : Fin (cc H.C2), c'.val < c.val → d' (H.e2 c') = d (H.e2 c')) :
    H.v2 d' c = H.v2 d c := by
  unfold v2
  rw [show H.out1 d' = H.out1 d from funext hR]
  exact cv_congr _ c h

lemma oj_val (c : Fin (cc H.C2)) (h : n + H.C2.gateCount ≤ c.val) :
    (H.oj c h).val = c.val - n - H.C2.gateCount := rfl

lemma ocC_oj (c : Fin (cc H.C2)) (h : n + H.C2.gateCount ≤ c.val) :
    ocC H.C2 (H.oj c h) = c := by
  ext; simp only [ocC, oj_val]; omega

lemma oc_ge (j : Fin n) : n + H.C2.gateCount ≤ (ocC H.C2 j).val := by
  simp only [ocC]; omega

lemma oj_ocC (j : Fin n) : H.oj (ocC H.C2 j) (H.oc_ge j) = j := by
  ext; simp only [oj_val, ocC]; omega

/-! ### Boundary between filling and erasure -/

lemma fill_erase {d : Pos → Bool} (h : H.FillOK (cc H.C1 + cc H.C2) d) : H.EraseOK 0 d := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsrc : H.out2 d = H.src1 d := by
    funext j
    have := h3 (ocC H.C2 j) (by have := (ocC H.C2 j).isLt; omega) (H.oc_ge j)
    rw [H.oj_ocC] at this
    exact this
  refine ⟨fun c => ?_, fun c => ?_, fun j => ?_⟩
  · rw [h1 c, if_pos (by omega)]; unfold v1 w1; rw [hsrc]
  · rw [h2 c, if_pos (by omega)]
  · rw [if_neg (by omega), h1 (inC H.C1 j), if_pos (by simp [inC, cc]; omega)]
    unfold v1; rw [cv_in]; rfl

lemma erase_fill {d : Pos → Bool} (h : H.EraseOK 0 d) : H.FillOK (cc H.C1 + cc H.C2) d := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsrc : H.out2 d = H.src1 d := by
    funext j
    have := h3 j; rw [if_neg (by omega), h1, w1, cv_in] at this
    exact this.symm
  refine ⟨fun c => ?_, fun c => ?_, fun c _ hoc => ?_⟩
  · rw [h1 c, if_pos (by omega)]; unfold v1 w1; rw [hsrc]
  · rw [h2 c, if_pos (by omega)]
  · have := congrFun hsrc (H.oj c hoc)
    simp only [out2, src1, H.ocC_oj] at this
    exact this

lemma HV_fill {k : ℕ} (hk : k ≤ cc H.C1 + cc H.C2) (d : Pos → Bool) :
    H.HV k d ↔ H.FillOK k d := by
  unfold HV; rw [if_pos hk]

lemma HV_erase (e : ℕ) (d : Pos → Bool) :
    H.HV (cc H.C1 + cc H.C2 + e) d ↔ H.EraseOK e d := by
  unfold HV
  by_cases he : e = 0
  · subst he; rw [if_pos (by omega)]; simp only [add_zero]
    exact ⟨H.fill_erase, H.erase_fill⟩
  · rw [if_neg (by omega)]; simp

/-! ### The step forward and the step back are reciprocal -/

lemma adv_c1 {k : ℕ} (hk : k < cc H.C1) {d d' : Pos → Bool} (hv : H.FillOK k d)
    (ha : (H.advRule k).apply d = some d') :
    H.FillOK (k + 1) d' ∧ (H.retRule (k + 1)).apply d' = some d := by
  set kk : Fin (cc H.C1) := ⟨k, hk⟩
  rw [H.advRule_c1 hk, H.c1Rule_apply] at ha
  have h0 : d (H.e1 kk) = false := by have := hv.1 kk; simpa [kk] using this
  rw [h0, Bool.false_xor] at ha
  cases ha
  have hR : ∀ j, update d (H.e1 kk) (H.v1 d kk) (H.R j) = d (H.R j) :=
    fun j => update_of_ne (H.R_e1 j kk) _ _
  have hE2 : ∀ c, update d (H.e1 kk) (H.v1 d kk) (H.e2 c) = d (H.e2 c) :=
    fun c => update_of_ne (H.e1_e2 kk c).symm _ _
  have hE1 : ∀ c : Fin (cc H.C1), c ≠ kk →
      update d (H.e1 kk) (H.v1 d kk) (H.e1 c) = d (H.e1 c) :=
    fun c hc => update_of_ne (H.e1_inj.ne hc) _ _
  have hcg : ∀ c : Fin (cc H.C1), c.val ≤ k →
      H.v1 (update d (H.e1 kk) (H.v1 d kk)) c = H.v1 d c := fun c hc =>
    H.v1_congr hR fun c' hc' => hE1 c' (fun h => by rw [h] at hc'; simp [kk] at hc'; omega)
  refine ⟨⟨fun c => ?_, fun c => ?_, fun c hc => ?_⟩, ?_⟩
  · by_cases hc : c = kk
    · rw [hc, update_self, if_pos (by simp [kk]), hcg kk le_rfl]
    · rw [hE1 c hc, hv.1 c]
      have hck : c.val ≠ k := fun h => hc (Fin.ext h)
      by_cases hlt : c.val < k
      · rw [if_pos hlt, if_pos (by omega), hcg c hlt.le]
      · rw [if_neg hlt, if_neg (by omega)]
  · rw [hE2, hv.2.1 c, if_neg (by omega), if_neg (by omega)]
  · omega
  · rw [show k + 1 = kk.val + 1 from rfl, H.retRule_c1, clearRule_apply, update_idem]
    exact congrArg some (update_false_eq h0)

lemma adv_c2 (c : Fin (cc H.C2)) {d d' : Pos → Bool} (hv : H.FillOK (cc H.C1 + c.val) d)
    (ha : (H.advRule (cc H.C1 + c.val)).apply d = some d') :
    H.FillOK (cc H.C1 + c.val + 1) d' ∧
      (H.retRule (cc H.C1 + c.val + 1)).apply d' = some d := by
  rw [H.advRule_c2, H.c2Rule_apply] at ha
  split_ifs at ha with hcmp
  have h0 : d (H.e2 c) = false := by have := hv.2.1 c; simpa using this
  rw [h0, Bool.false_xor] at ha
  cases ha
  set d' := update d (H.e2 c) (H.v2 d c)
  have hR : ∀ j, d' (H.R j) = d (H.R j) := fun j => update_of_ne (H.R_e2 j c) _ _
  have hE1 : ∀ c', d' (H.e1 c') = d (H.e1 c') := fun c' => update_of_ne (H.e1_e2 c' c) _ _
  have hE2 : ∀ c' : Fin (cc H.C2), c' ≠ c → d' (H.e2 c') = d (H.e2 c') :=
    fun c' hc => update_of_ne (H.e2_inj.ne hc) _ _
  have hcg : ∀ c' : Fin (cc H.C2), c'.val ≤ c.val → H.v2 d' c' = H.v2 d c' := fun c' hc =>
    H.v2_congr (fun j => hE1 _) fun c'' hc'' => hE2 c'' (fun h => by rw [h] at hc''; omega)
  refine ⟨⟨fun c' => ?_, fun c' => ?_, fun c' hc' hoc => ?_⟩, ?_⟩
  · rw [hE1, hv.1 c', if_pos (by omega), if_pos (by omega)]
    exact (H.v1_congr hR fun c'' _ => hE1 c'').symm
  · by_cases hc : c' = c
    · rw [hc]; show update d (H.e2 c) (H.v2 d c) (H.e2 c) = _
      rw [update_self, if_pos (by omega), hcg c le_rfl]
    · rw [hE2 c' hc, hv.2.1 c']
      have hck : c'.val ≠ c.val := fun h => hc (Fin.ext h)
      by_cases hlt : cc H.C1 + c'.val < cc H.C1 + c.val
      · rw [if_pos hlt, if_pos (by omega), hcg c' (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]
  · by_cases hc : c' = c
    · subst hc
      show update d (H.e2 c') (H.v2 d c') (H.e2 c') = d' (H.R (H.oj c' hoc))
      rw [update_self, hR]; exact hcmp hoc
    · have := hv.2.2 c' (by have : c'.val ≠ c.val := fun h => hc (Fin.ext h); omega) hoc
      rw [hE2 c' hc, hR]; exact this
  · rw [H.retRule_c2, clearRule_apply, update_idem]
    exact congrArg some (update_false_eq h0)

lemma erase_step {e : ℕ} (he : e < n) {d : Pos → Bool} (hv : H.EraseOK e d) :
    H.EraseOK (e + 1) (update d (H.R ⟨e, he⟩) false) := by
  set ee : Fin n := ⟨e, he⟩
  have hE1 : ∀ c, update d (H.R ee) false (H.e1 c) = d (H.e1 c) :=
    fun c => update_of_ne (H.R_e1 ee c).symm _ _
  have hE2 : ∀ c, update d (H.R ee) false (H.e2 c) = d (H.e2 c) :=
    fun c => update_of_ne (H.R_e2 ee c).symm _ _
  refine ⟨fun c => ?_, fun c => ?_, fun j => ?_⟩
  · rw [hE1, hv.1 c]; exact (H.w1_congr (fun j => hE2 _) fun c' _ => hE1 c').symm
  · rw [hE2, hv.2.1 c]; exact (H.v2_congr (fun j => hE1 _) fun c' _ => hE2 c').symm
  · by_cases hj : j = ee
    · rw [hj, update_self, if_pos (by simp [ee])]
    · rw [update_of_ne (H.R_inj.ne hj), hv.2.2 j, hE1]
      have : j.val ≠ e := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < e
      · rw [if_pos hlt, if_pos (by omega)]
      · rw [if_neg hlt, if_neg (by omega)]

lemma restore_step {e : ℕ} (he : e < n) {d : Pos → Bool} (hv : H.EraseOK (e + 1) d) :
    H.EraseOK e (update d (H.R ⟨e, he⟩) (d (H.e1 (inC H.C1 ⟨e, he⟩)))) := by
  set ee : Fin n := ⟨e, he⟩
  set b := d (H.e1 (inC H.C1 ee))
  have hE1 : ∀ c, update d (H.R ee) b (H.e1 c) = d (H.e1 c) :=
    fun c => update_of_ne (H.R_e1 ee c).symm _ _
  have hE2 : ∀ c, update d (H.R ee) b (H.e2 c) = d (H.e2 c) :=
    fun c => update_of_ne (H.R_e2 ee c).symm _ _
  refine ⟨fun c => ?_, fun c => ?_, fun j => ?_⟩
  · rw [hE1, hv.1 c]; exact (H.w1_congr (fun j => hE2 _) fun c' _ => hE1 c').symm
  · rw [hE2, hv.2.1 c]; exact (H.v2_congr (fun j => hE1 _) fun c' _ => hE2 c').symm
  · by_cases hj : j = ee
    · rw [hj, update_self, if_neg (by simp [ee]), hE1]
    · rw [update_of_ne (H.R_inj.ne hj), hv.2.2 j, hE1]
      have : j.val ≠ e := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < e
      · rw [if_pos (by omega), if_pos hlt]
      · rw [if_neg (by omega), if_neg hlt]

/-- **Reciprocity, forward.** A step forward from a valid label at `k < T` leads to a valid
label at `k + 1`, from which the step back returns. -/
theorem adv_ok {k : ℕ} (hk : k < H.T) {d d' : Pos → Bool} (hv : H.HV k d)
    (ha : (H.advRule k).apply d = some d') :
    H.HV (k + 1) d' ∧ (H.retRule (k + 1)).apply d' = some d := by
  unfold T at hk
  by_cases h1 : k < cc H.C1
  · rw [H.HV_fill (by omega)] at hv
    obtain ⟨a, b⟩ := H.adv_c1 h1 hv ha
    exact ⟨(H.HV_fill (by omega) _).2 a, b⟩
  by_cases h2 : k < cc H.C1 + cc H.C2
  · set c : Fin (cc H.C2) := ⟨k - cc H.C1, by omega⟩
    have hkc : k = cc H.C1 + c.val := by simp [c]; omega
    rw [hkc] at hv ha ⊢
    rw [H.HV_fill (by omega)] at hv
    obtain ⟨a, b⟩ := H.adv_c2 c hv ha
    exact ⟨(H.HV_fill (by omega) _).2 a, b⟩
  · set e : ℕ := k - (cc H.C1 + cc H.C2)
    have hke : k = cc H.C1 + cc H.C2 + e := by omega
    have he : e < n := by omega
    rw [hke] at hv ha ⊢
    rw [H.HV_erase] at hv
    rw [show cc H.C1 + cc H.C2 + e = cc H.C1 + cc H.C2 + (⟨e, he⟩ : Fin n).val from rfl,
      H.advRule_er, clearRule_apply] at ha
    cases ha
    refine ⟨(H.HV_erase (e + 1) _).2 (H.erase_step he hv), ?_⟩
    rw [show cc H.C1 + cc H.C2 + e + 1 = cc H.C1 + cc H.C2 + (⟨e, he⟩ : Fin n).val + 1 from rfl,
      H.retRule_er, restoreRule_apply, update_self, Bool.false_xor, update_idem,
      update_of_ne (H.R_e1 ⟨e, he⟩ (inC H.C1 ⟨e, he⟩)).symm]
    have := hv.2.2 ⟨e, he⟩
    rw [if_neg (by simp)] at this
    rw [← this]; exact congrArg some (update_eq_self _ _)

/-- **Reciprocity, backward.** A step back from a valid label at `0 < k ≤ T` leads to a valid
label at `k - 1`, from which the step forward returns. -/
theorem ret_ok {k : ℕ} (hk0 : 0 < k) (hk : k ≤ H.T) {d d' : Pos → Bool} (hv : H.HV k d)
    (ha : (H.retRule k).apply d = some d') :
    H.HV (k - 1) d' ∧ (H.advRule (k - 1)).apply d' = some d := by
  unfold T at hk
  by_cases h1 : k ≤ cc H.C1
  · set c : Fin (cc H.C1) := ⟨k - 1, by omega⟩
    have hkc : k = c.val + 1 := by simp [c]; omega
    rw [hkc] at hv ha ⊢
    rw [Nat.add_sub_cancel]
    rw [H.HV_fill (by omega)] at hv
    rw [H.retRule_c1, clearRule_apply] at ha
    cases ha
    set d' := update d (H.e1 c) false
    have hR : ∀ j, d' (H.R j) = d (H.R j) := fun j => update_of_ne (H.R_e1 j c) _ _
    have hE2 : ∀ c', d' (H.e2 c') = d (H.e2 c') := fun c' => update_of_ne (H.e1_e2 c c').symm _ _
    have hE1 : ∀ c' : Fin (cc H.C1), c' ≠ c → d' (H.e1 c') = d (H.e1 c') :=
      fun c' hc => update_of_ne (H.e1_inj.ne hc) _ _
    have hcg : ∀ c' : Fin (cc H.C1), c'.val ≤ c.val → H.v1 d' c' = H.v1 d c' := fun c' hc =>
      H.v1_congr hR fun c'' hc'' => hE1 c'' (fun h => by rw [h] at hc''; omega)
    have hdc : d (H.e1 c) = H.v1 d c := by rw [hv.1 c, if_pos (by omega)]
    refine ⟨(H.HV_fill (by omega) _).2 ⟨fun c' => ?_, fun c' => ?_, fun c' hc' => by omega⟩, ?_⟩
    · by_cases hc : c' = c
      · rw [hc]; show update d (H.e1 c) false (H.e1 c) = _
        rw [update_self, if_neg (by omega)]
      · rw [hE1 c' hc, hv.1 c']
        have : c'.val ≠ c.val := fun h => hc (Fin.ext h)
        by_cases hlt : c'.val < c.val
        · rw [if_pos (by omega), if_pos hlt, hcg c' hlt.le]
        · rw [if_neg (by omega), if_neg hlt]
    · rw [hE2, hv.2.1 c', if_neg (by omega), if_neg (by omega)]
    · rw [H.advRule_c1 c.isLt, H.c1Rule_apply]
      simp only [Fin.eta]
      rw [show d' (H.e1 c) = false from update_self _ _ _, Bool.false_xor, hcg c le_rfl,
        show d' = update d (H.e1 c) false from rfl, update_idem, ← hdc]
      exact congrArg some (update_eq_self _ _)
  by_cases h2 : k ≤ cc H.C1 + cc H.C2
  · set c : Fin (cc H.C2) := ⟨k - 1 - cc H.C1, by omega⟩
    have hkc : k = cc H.C1 + c.val + 1 := by simp [c]; omega
    rw [hkc] at hv ha ⊢
    rw [Nat.add_sub_cancel]
    rw [H.HV_fill (by omega)] at hv
    rw [H.retRule_c2, clearRule_apply] at ha
    cases ha
    set d' := update d (H.e2 c) false
    have hR : ∀ j, d' (H.R j) = d (H.R j) := fun j => update_of_ne (H.R_e2 j c) _ _
    have hE1 : ∀ c', d' (H.e1 c') = d (H.e1 c') := fun c' => update_of_ne (H.e1_e2 c' c) _ _
    have hE2 : ∀ c' : Fin (cc H.C2), c' ≠ c → d' (H.e2 c') = d (H.e2 c') :=
      fun c' hc => update_of_ne (H.e2_inj.ne hc) _ _
    have hcg : ∀ c' : Fin (cc H.C2), c'.val ≤ c.val → H.v2 d' c' = H.v2 d c' := fun c' hc =>
      H.v2_congr (fun j => hE1 _) fun c'' hc'' => hE2 c'' (fun h => by rw [h] at hc''; omega)
    have hdc : d (H.e2 c) = H.v2 d c := by rw [hv.2.1 c, if_pos (by omega)]
    refine ⟨(H.HV_fill (by omega) _).2 ⟨fun c' => ?_, fun c' => ?_, fun c' hc' hoc => ?_⟩, ?_⟩
    · rw [hE1, hv.1 c', if_pos (by omega), if_pos (by omega)]
      exact (H.v1_congr hR fun c'' _ => hE1 c'').symm
    · by_cases hc : c' = c
      · rw [hc]; show update d (H.e2 c) false (H.e2 c) = _
        rw [update_self, if_neg (by omega)]
      · rw [hE2 c' hc, hv.2.1 c']
        have : c'.val ≠ c.val := fun h => hc (Fin.ext h)
        by_cases hlt : c'.val < c.val
        · rw [if_pos (by omega), if_pos (by omega), hcg c' hlt.le]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have hne : c' ≠ c := fun h => by rw [h] at hc'; omega
      rw [hE2 c' hne, hR]; exact hv.2.2 c' (by omega) hoc
    · rw [H.advRule_c2, H.c2Rule_apply, if_pos]
      rw [show d' (H.e2 c) = false from update_self _ _ _, Bool.false_xor, hcg c le_rfl,
        show d' = update d (H.e2 c) false from rfl, update_idem, ← hdc]
      · exact congrArg some (update_eq_self _ _)
      · intro hoc
        rw [hcg c le_rfl, hR, ← hdc]; exact hv.2.2 c (by omega) hoc
  · set e : ℕ := k - (cc H.C1 + cc H.C2) - 1
    have hke : k = cc H.C1 + cc H.C2 + e + 1 := by omega
    have he : e < n := by omega
    rw [hke] at hv ha ⊢
    rw [Nat.add_sub_cancel]
    rw [show cc H.C1 + cc H.C2 + e + 1 = cc H.C1 + cc H.C2 + (e + 1) from rfl, H.HV_erase] at hv
    rw [show cc H.C1 + cc H.C2 + e + 1 = cc H.C1 + cc H.C2 + (⟨e, he⟩ : Fin n).val + 1 from rfl,
      H.retRule_er, restoreRule_apply] at ha
    cases ha
    have h0 : d (H.R ⟨e, he⟩) = false := by have := hv.2.2 ⟨e, he⟩; simpa using this
    rw [h0, Bool.false_xor]
    refine ⟨(H.HV_erase e _).2 (H.restore_step he hv), ?_⟩
    rw [show cc H.C1 + cc H.C2 + e = cc H.C1 + cc H.C2 + (⟨e, he⟩ : Fin n).val from rfl,
      H.advRule_er, clearRule_apply, update_idem]
    exact congrArg some (update_false_eq h0)

/-! ### Existence of steps -/

lemma ret_some {k : ℕ} (hk0 : 0 < k) (hk : k ≤ H.T) (d : Pos → Bool) :
    ((H.retRule k).apply d).isSome := by
  unfold T at hk
  by_cases h1 : k ≤ cc H.C1
  · have : k = (⟨k - 1, by omega⟩ : Fin (cc H.C1)).val + 1 := by simp; omega
    rw [this, H.retRule_c1, clearRule_apply]; rfl
  by_cases h2 : k ≤ cc H.C1 + cc H.C2
  · have : k = cc H.C1 + (⟨k - 1 - cc H.C1, by omega⟩ : Fin (cc H.C2)).val + 1 := by simp; omega
    rw [this, H.retRule_c2, clearRule_apply]; rfl
  · have : k = cc H.C1 + cc H.C2 + (⟨k - (cc H.C1 + cc H.C2) - 1, by omega⟩ : Fin n).val + 1 := by
      simp; omega
    rw [this, H.retRule_er, restoreRule_apply]; rfl

/-- At a failed step forward from a valid label, `C2 (C1 R) ≠ R`. -/
theorem adv_none {k : ℕ} (hk : k < H.T) {d : Pos → Bool} (hv : H.HV k d)
    (ha : (H.advRule k).apply d = none) :
    ∃ c : Fin (cc H.C2), k = cc H.C1 + c.val ∧ ∃ hoc : n + H.C2.gateCount ≤ c.val,
      H.C2.eval (H.C1.eval (H.src1 d)) (H.oj c hoc) ≠ H.src1 d (H.oj c hoc) ∧
      ∀ j : Fin n, j.val < (H.oj c hoc).val → H.C2.eval (H.C1.eval (H.src1 d)) j = H.src1 d j := by
  unfold T at hk
  by_cases h1 : k < cc H.C1
  · rw [H.advRule_c1 h1, H.c1Rule_apply] at ha; cases ha
  by_cases h2 : k < cc H.C1 + cc H.C2
  · set c : Fin (cc H.C2) := ⟨k - cc H.C1, by omega⟩
    have hkc : k = cc H.C1 + c.val := by simp [c]; omega
    rw [hkc] at hv ha
    rw [H.HV_fill (by omega)] at hv
    rw [H.advRule_c2, H.c2Rule_apply] at ha
    split_ifs at ha with hcmp
    push Not at hcmp
    obtain ⟨hoc, hne⟩ := hcmp
    -- the transcript of `C1` is complete, that of `C2` is correct below `c`
    have hT1 : ∀ c' : Fin (cc H.C1), d (H.e1 c') = tv H.C1 (H.src1 d) c' := by
      refine fun c' => cv_wire H.C1 (k0 := cc H.C1) (rd := d ∘ H.e1) (fun c'' _ => ?_) c' c'.isLt
      have := hv.1 c''; rw [if_pos (by omega)] at this; exact this
    have hout1 : H.out1 d = H.C1.eval (H.src1 d) := funext fun j => by
      simp only [out1]; rw [hT1, tv_out]
    have hT2 : ∀ c' : Fin (cc H.C2), c'.val < c.val →
        d (H.e2 c') = tv H.C2 (H.C1.eval (H.src1 d)) c' := by
      intro c' hc'
      rw [← hout1]
      refine cv_wire H.C2 (k0 := c.val) (rd := d ∘ H.e2) (fun c'' hc'' => ?_) c' hc'
      have := hv.2.1 c''; rw [if_pos (by omega)] at this; exact this
    have hw : ∀ j : Fin n, (wC H.C2 (H.C2.output j)).val < c.val := fun j => by
      have := (H.C2.output j).isLt; simp only [wC]; omega
    have hval : ∀ j : Fin n, d (H.e2 (wC H.C2 (H.C2.output j))) =
        H.C2.eval (H.C1.eval (H.src1 d)) j := fun j => by
      rw [hT2 _ (hw j), tv_wire]; rfl
    refine ⟨c, hkc, hoc, ?_, fun j hj => ?_⟩
    · rw [← hval]; rw [H.v2_oc d c hoc] at hne; exact hne
    · have hcj : cc H.C1 + (ocC H.C2 j).val < cc H.C1 + c.val := by
        simp only [ocC, oj_val] at hj ⊢; omega
      have := hv.2.2 (ocC H.C2 j) hcj (H.oc_ge j)
      rw [H.oj_ocC, hT2 _ (by omega), tv_out] at this
      exact this
  · have : k = cc H.C1 + cc H.C2 + (⟨k - (cc H.C1 + cc H.C2), by omega⟩ : Fin n).val := by
      simp; omega
    rw [this, H.advRule_er, clearRule_apply] at ha; cases ha

/-! ### Uniqueness of filled labels -/

/-- A valid filling is determined by its register. -/
theorem fill_unique {k : ℕ} {d d' : Pos → Bool} (hv : H.FillOK k d) (hv' : H.FillOK k d')
    (hR : ∀ j, d (H.R j) = d' (H.R j)) :
    (∀ c, d (H.e1 c) = d' (H.e1 c)) ∧ (∀ c, d (H.e2 c) = d' (H.e2 c)) := by
  have hs : H.src1 d = H.src1 d' := funext hR
  have hT1 : ∀ {d : Pos → Bool}, H.FillOK k d → ∀ c' : Fin (cc H.C1), c'.val < k →
      d (H.e1 c') = tv H.C1 (H.src1 d) c' := by
    intro d hv c' hc'
    refine cv_wire H.C1 (k0 := k) (rd := d ∘ H.e1) (fun c'' hc'' => ?_) c' hc'
    have := hv.1 c''; rw [if_pos hc''] at this; exact this
  have h1 : ∀ c, d (H.e1 c) = d' (H.e1 c) := by
    intro c
    by_cases hc : c.val < k
    · rw [hT1 hv c hc, hT1 hv' c hc, hs]
    · rw [hv.1 c, hv'.1 c, if_neg hc, if_neg hc]
  refine ⟨h1, fun c => ?_⟩
  by_cases hc : cc H.C1 + c.val < k
  · have ho : H.out1 d = H.out1 d' := funext fun j => h1 _
    have hT2 : ∀ {d : Pos → Bool}, H.FillOK k d → ∀ c' : Fin (cc H.C2),
        cc H.C1 + c'.val < k → d (H.e2 c') = tv H.C2 (H.out1 d) c' := by
      intro d hv c' hc'
      refine cv_wire H.C2 (k0 := k - cc H.C1) (rd := d ∘ H.e2) (fun c'' hc'' => ?_) c'
        (by omega)
      have := hv.2.1 c''; rw [if_pos (by omega)] at this; exact this
    rw [hT2 hv c hc, hT2 hv' c hc, ho]
  · rw [hv.2.1 c, hv'.2.1 c, if_neg hc, if_neg hc]

end Half

end Lemmata.PolyhedralPPAD.LG
