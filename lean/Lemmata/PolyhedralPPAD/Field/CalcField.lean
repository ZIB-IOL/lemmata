module

public import Lemmata.PolyhedralPPAD.Field.CalcSeg
public import Lemmata.PolyhedralPPAD.Field.Eval

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The evaluated field as one fixed calculation

Manuscript: Section 6 (the field is a fixed calculation of the lookup outputs, the code
words `c_{v_*}, c_{w_*}` and the state) and Section 8 (it does not depend on `m`).

`fieldSC σ τ h` is a closed state calculation with ten array inputs and five scalar inputs

  arrays  `x, y, c̄¹, c̄¹₊, c̄¹₋, c̄², c̄²₊, c̄²₋, c_{v_*}, c_{w_*}`,
  scalars `f¹₊, f¹₋, f²₊, f²₋, t`,

built only from the rationals `σ, τ, h`. `fieldSC_ev` states that at every array length `m`,
for every box state, every pair of lookup outputs with `|c̄ᵢ| ≤ 2`, and every code, it
evaluates *exactly* to `fieldVal` (the field of `lem:field`). `fieldSC_WF`: it is well formed.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical Lemmata.PolyhedralPPAD.Logical.Calc

variable {m nIn nSc : ℕ}

/-! ### Scalar helpers -/

def satC (e : Calc nIn nSc) : Calc nIn nSc := clip (smul (4 / 3) e)
def satFC (e : Calc nIn nSc) : Calc nIn nSc := clip01C (add (smul 2 e) (cst (-1 / 2)))
noncomputable def rmsC (a : Calc nIn nSc) : Calc nIn nSc := U Real.sqrt (avg (mul a a))
noncomputable def invMax (c : ℝ) (z : ℝ) : ℝ := (max c z)⁻¹
noncomputable def ndirC (a : Calc nIn nSc) : Calc nIn nSc := U (invMax 1) (rmsC a)

lemma continuous_invMax {c : ℝ} (hc : 0 < c) : Continuous (invMax c) := by
  unfold invMax
  exact (continuous_const.max continuous_id).inv₀ fun z =>
    (lt_of_lt_of_le hc (le_max_left c z)).ne'

lemma invMax_mem {c z : ℝ} (hc : 0 < c) : 0 < invMax c z ∧ invMax c z ≤ c⁻¹ := by
  unfold invMax
  have h := lt_of_lt_of_le hc (le_max_left c z)
  exact ⟨inv_pos.2 h, inv_anti₀ hc (le_max_left c z)⟩

lemma WF_satC {e : Calc nIn nSc} (he : e.WF) : (satC e).WF := he
lemma WF_satFC {e : Calc nIn nSc} (he : e.WF) : (satFC e).WF := WF_clip01C ⟨he, trivial⟩
lemma WF_rmsC {a : Calc nIn nSc} (ha : a.WF) : (rmsC a).WF :=
  WF_U Real.continuous_sqrt (WF_mul ha ha)
lemma WF_ndirC {a : Calc nIn nSc} (ha : a.WF) : (ndirC a).WF :=
  WF_U (continuous_invMax one_pos) (WF_rmsC ha)

lemma satc_abs (c : Fin m → ℝ) (i : Fin m) : |satc c i| ≤ 1 := by
  unfold satc; exact abs_le.2 (clip_mem _)

lemma satf_mem (f : ℝ) : 0 ≤ satf f ∧ satf f ≤ 1 := clip01_mem _

lemma rms_nonneg' (a : Fin m → ℝ) : 0 ≤ rms a := Real.sqrt_nonneg _

lemma rms_le {a : Fin m → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |a i| ≤ b) : rms a ≤ b := by
  unfold rms
  rw [Real.sqrt_le_left hb]
  exact (le_abs_self _).trans ((abs_ndot_le hb hb h h).trans (by nlinarith))

lemma ndir_mem (a : Fin m → ℝ) : 0 < ndir a ∧ ndir a ≤ 1 := by
  have := invMax_mem (c := 1) (z := rms a) one_pos
  unfold invMax at this; unfold ndir; simpa using this

lemma abs_ndir_le (a : Fin m → ℝ) : |ndir a| ≤ 1 := by
  rw [abs_of_pos (ndir_mem a).1]; exact (ndir_mem a).2

section Ev
variable {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}

lemma ev_satC {e : Calc nIn nSc} {f : Fin m → ℝ} (he : Calc.Ev u σ e f) :
    Calc.Ev u σ (satC e) (satc f) :=
  (ev_clip (ev_smul (4 / 3) he)).congr (by funext; unfold satc; push_cast; ring_nf)

lemma ev_satFC {e : Calc nIn nSc} {f : ℝ} (he : Calc.Ev u σ e (fun _ => f)) :
    Calc.Ev u σ (satFC e) (fun _ => satf f) :=
  (ev_clip01 (ev_add (ev_smul 2 he) (ev_cst (-1 / 2)))).congr
    (by funext; unfold satf; push_cast; ring_nf)

lemma ev_rmsC {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Calc.Ev u σ a f)
    (hf : ∀ i, |f i| ≤ 2) : Calc.Ev u σ (rmsC a) (fun _ => rms f) := by
  have h1 := ev_avg (ev_mul ha ha fun i => add_le_BIG (small_le_LIM (by linarith [hf i]))
    (small_le_LIM (by linarith [hf i])))
  have hb : |Logical.avg (fun i => f i * f i)| ≤ LIM := by
    rw [← ndot_eq_avg]; exact (abs_ndot_le (by norm_num) (by norm_num) hf hf).trans
      (small_le_LIM (by norm_num))
  exact (ev_U' (g := Real.sqrt) h1 hb).congr (by funext; unfold rms; rw [ndot_eq_avg])

lemma ev_ndirC {a : Calc nIn nSc} {f : Fin m → ℝ} (ha : Calc.Ev u σ a f)
    (hf : ∀ i, |f i| ≤ 2) : Calc.Ev u σ (ndirC a) (fun _ => ndir f) := by
  have hr := rms_le (by norm_num) hf
  exact (ev_U' (g := invMax 1) (ev_rmsC ha hf)
    (by rw [abs_of_nonneg (rms_nonneg' f)]; exact small_le_LIM (by linarith))).congr rfl

lemma ev_zero : Calc.Ev u σ (cst 0 : Calc nIn nSc) (0 : Fin m → ℝ) :=
  (ev_cst 0).congr (by funext; simp)

lemma ev_one : Calc.Ev u σ (cst 1 : Calc nIn nSc) (fun _ => (1 : ℝ)) :=
  (ev_cst 1).congr (by funext; simp)

end Ev

/-! ### Lookup outputs as calculations -/

structure LkC (nIn nSc : ℕ) where
  cb : Calc nIn nSc
  cp : Calc nIn nSc
  cm : Calc nIn nSc
  fp : Calc nIn nSc
  fm : Calc nIn nSc

namespace LkC

def WF (o : LkC nIn nSc) : Prop := o.cb.WF ∧ o.cp.WF ∧ o.cm.WF ∧ o.fp.WF ∧ o.fm.WF

def Ev (o : LkC nIn nSc) (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ) (O : LkOut m) : Prop :=
  Calc.Ev u σ o.cb O.cb ∧ Calc.Ev u σ o.cp O.cp ∧ Calc.Ev u σ o.cm O.cm ∧
    Calc.Ev u σ o.fp (fun _ => O.fp) ∧ Calc.Ev u σ o.fm (fun _ => O.fm)

end LkC

namespace SC
lemma Ev.congr {V : SC nIn nSc} {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ} {A B : St m}
    (h : V.Ev u σ A) (hAB : A = B) : V.Ev u σ B := hAB ▸ h

lemma ev_neg {V : SC nIn nSc} {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ} {A : St m}
    (h : V.Ev u σ A) : (smulQ (-1) V).Ev u σ (-A) :=
  (ev_smulQ (-1) h).congr (by simp)
end SC

/-! ### The three candidate segments -/

section Segs

variable (o : LkC nIn nSc) (cvs cws : Calc nIn nSc)

/-- `clip₀₁(2 − 4 rms(c − c_{v_*}))`. -/
noncomputable def testC : Calc nIn nSc :=
  clip01C (sub (cst 2) (smul 4 (rmsC (sub (satC o.cb) cvs))))

noncomputable def seg1C : SegC nIn nSc :=
  { P := SC.mk3 (satC o.cb) (satC o.cb) (cst 0)
    u := SC.smulS (ndirC (sub (satC o.cp) (satC o.cb)))
      (SC.mk3 (cst 0) (sub (satC o.cp) (satC o.cb)) (cst 0))
    L := rmsC (sub (satC o.cp) (satC o.cb))
    γP := add (satFC o.fm) (testC o cvs)
    aP := SC.add (SC.smulS (satFC o.fm) (SC.smulS (ndirC (sub (satC o.cb) (satC o.cm)))
        (SC.mk3 (sub (satC o.cb) (satC o.cm)) (cst 0) (cst 0))))
      (SC.smulS (testC o cvs) (SC.smulQ (-1) SC.eC))
    γQ := cst 1
    bQ := SC.smulS (ndirC (sub (satC o.cp) (satC o.cb)))
      (SC.mk3 (sub (satC o.cp) (satC o.cb)) (cst 0) (cst 0)) }

noncomputable def seg2C : SegC nIn nSc :=
  { P := SC.mk3 (satC o.cm) (satC o.cb) (cst 0)
    u := SC.smulS (ndirC (sub (satC o.cb) (satC o.cm)))
      (SC.mk3 (sub (satC o.cb) (satC o.cm)) (cst 0) (cst 0))
    L := rmsC (sub (satC o.cb) (satC o.cm))
    γP := cst 1
    aP := SC.smulS (ndirC (sub (satC o.cb) (satC o.cm)))
      (SC.mk3 (cst 0) (sub (satC o.cb) (satC o.cm)) (cst 0))
    γQ := satFC o.fp
    bQ := SC.smulS (ndirC (sub (satC o.cp) (satC o.cb)))
      (SC.mk3 (cst 0) (sub (satC o.cp) (satC o.cb)) (cst 0)) }

noncomputable def seg3C : SegC nIn nSc :=
  { P := SC.mk3 cvs cvs (cst 2)
    u := SC.smulQ (-1) SC.eC
    L := cst 2
    γP := cst 0
    aP := SC.mk3 (cst 0) (cst 0) (cst 0)
    γQ := cst 1
    bQ := SC.smulS (ndirC (sub cws cvs)) (SC.mk3 (cst 0) (sub cws cvs) (cst 0)) }

end Segs

section SegEv

variable {G : Graph} (C : Code G m) {o : LkC nIn nSc} {cvs cws : Calc nIn nSc}
  {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ} {O : LkOut m}

lemma sat_sub_abs (a b : Fin m → ℝ) (i : Fin m) : |(satc a - satc b) i| ≤ 2 := by
  have := satc_abs a i; have := satc_abs b i
  simp only [Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith)

lemma code_sub_abs' (v w : G.Lb) (i : Fin m) : |(C.c v - C.c w) i| ≤ 2 := by
  have := C.abs_le_one v i; have := C.abs_le_one w i
  simp only [Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith)

lemma SB_mk_x0 {d : Fin m → ℝ} {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i, |d i| ≤ b) :
    SB (mk d 0 0) b := SB_mk hd (fun i => by simpa using hb) (by simpa using hb)

lemma SB_mk_0y {d : Fin m → ℝ} {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i, |d i| ≤ b) :
    SB (mk 0 d 0) b := SB_mk (fun i => by simpa using hb) hd (by simpa using hb)

lemma SB_dir_x (d : Fin m → ℝ) (hd : ∀ i, |d i| ≤ 2) : SB (ndir d • mk d 0 0) 2 :=
  ((SB_mk_x0 (by norm_num) hd).smul (abs_ndir_le d)).mono (by norm_num)

lemma SB_dir_y (d : Fin m → ℝ) (hd : ∀ i, |d i| ≤ 2) : SB (ndir d • mk 0 d 0) 2 :=
  ((SB_mk_0y (by norm_num) hd).smul (abs_ndir_le d)).mono (by norm_num)

lemma test_mem (O : LkOut m) :
    0 ≤ clip01 (2 - 4 * rms (satc O.cb - C.c G.vs)) ∧
      clip01 (2 - 4 * rms (satc O.cb - C.c G.vs)) ≤ 1 := clip01_mem _

lemma seg1_bnd (O : LkOut m) : SegBnd (seg1 C O) where
  P := SB_mk (fun i => (satc_abs _ i).trans (by norm_num))
    (fun i => (satc_abs _ i).trans (by norm_num)) (by simp)
  u := SB_dir_y _ (sat_sub_abs _ _)
  L0 := rms_nonneg' _
  L2 := rms_le (by norm_num) (sat_sub_abs _ _)
  γP := by
    have := satf_mem O.fm; have := test_mem C O
    show |satf O.fm + clip01 (2 - 4 * rms (satc O.cb - C.c G.vs))| ≤ 2
    rw [abs_of_nonneg (by linarith)]; linarith
  γQ := by show |(1 : ℝ)| ≤ 2; norm_num
  aP := by
    have h1 := ((SB_dir_x _ (sat_sub_abs O.cb O.cm)).smul (k := 1)
      (by rw [abs_of_nonneg (satf_mem O.fm).1]; exact (satf_mem O.fm).2))
    have h2 := (SB_e (m := m)).neg.smul (k := 1)
      (by rw [abs_of_nonneg (test_mem C O).1]; exact (test_mem C O).2)
    exact (h1.add h2).mono (by norm_num)
  bQ := SB_dir_x _ (sat_sub_abs _ _)

lemma seg2_bnd (O : LkOut m) : SegBnd (seg2 O) where
  P := SB_mk (fun i => (satc_abs _ i).trans (by norm_num))
    (fun i => (satc_abs _ i).trans (by norm_num)) (by simp)
  u := SB_dir_x _ (sat_sub_abs _ _)
  L0 := rms_nonneg' _
  L2 := rms_le (by norm_num) (sat_sub_abs _ _)
  γP := by show |(1 : ℝ)| ≤ 2; norm_num
  γQ := by
    show |satf O.fp| ≤ 2
    rw [abs_of_nonneg (satf_mem _).1]; linarith [(satf_mem O.fp).2]
  aP := (SB_dir_y _ (sat_sub_abs _ _)).mono (by norm_num)
  bQ := SB_dir_y _ (sat_sub_abs _ _)

lemma seg3_bnd : SegBnd (seg3 C) where
  P := SB_mk (fun i => (C.abs_le_one _ i).trans (by norm_num))
    (fun i => (C.abs_le_one _ i).trans (by norm_num)) (by simp)
  u := (SB_e.neg).mono (by norm_num)
  L0 := by show (0 : ℝ) ≤ 2; norm_num
  L2 := le_rfl
  γP := by show |(0 : ℝ)| ≤ 2; norm_num
  γQ := by show |(1 : ℝ)| ≤ 2; norm_num
  aP := SB_zero.mono (by norm_num)
  bQ := SB_dir_y _ (code_sub_abs' C _ _)

variable (ho : o.Ev u σ O) (hvs : Calc.Ev u σ cvs (C.c G.vs))
  (hws : Calc.Ev u σ cws (C.c (ws G)))
include ho

lemma ev_testC (hvs : Calc.Ev u σ cvs (C.c G.vs)) :
    Calc.Ev u σ (testC o cvs) (fun _ => clip01 (2 - 4 * rms (satc O.cb - C.c G.vs))) := by
  have hd := ev_sub (ev_satC ho.1) hvs
  have hr := ev_rmsC hd fun i => by
    have := satc_abs O.cb i; have := C.abs_le_one G.vs i
    exact (abs_sub _ _).trans (by linarith)
  exact (ev_clip01 (ev_sub (ev_cst 2) (ev_smul 4 hr))).congr (by funext; push_cast; rfl)

include hvs

lemma ev_seg1C : (seg1C o cvs).Ev u σ (seg1 C O) := by
  have hcb := ev_satC ho.1; have hcp := ev_satC ho.2.1; have hcm := ev_satC ho.2.2.1
  have hd := ev_sub hcp hcb
  have hd' := ev_sub hcb hcm
  have hnd := ev_ndirC hd (sat_sub_abs O.cp O.cb)
  have hnd' := ev_ndirC hd' (sat_sub_abs O.cb O.cm)
  have hfm := ev_satFC ho.2.2.2.2
  have ht := ev_testC C ho hvs
  refine ⟨SC.ev_mk3 hcb hcb ev_zero, ?_, ev_rmsC hd (sat_sub_abs O.cp O.cb), ev_add hfm ht, ?_,
    ev_one, ?_⟩
  · exact ev_smulS' hnd (SC.ev_mk3 ev_zero hd ev_zero) (SB_mk_0y (by norm_num)
      (sat_sub_abs O.cp O.cb)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))
  · have h1 := ev_smulS' hnd' (SC.ev_mk3 hd' ev_zero ev_zero) (SB_mk_x0 (by norm_num)
      (sat_sub_abs O.cb O.cm)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))
    have h2 := ev_smulS' (k := 1) hfm h1 (SB_dir_x _ (sat_sub_abs O.cb O.cm))
      (by rw [abs_of_nonneg (satf_mem O.fm).1]; exact (satf_mem O.fm).2)
      (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num))
    have h3 := ev_smulS' (k := 1) ht (SC.ev_neg SC.ev_eC) (SB_e.neg)
      (by rw [abs_of_nonneg (test_mem C O).1]; exact (test_mem C O).2)
      (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num))
    exact SC.ev_add h2 h3
  · exact ev_smulS' hnd (SC.ev_mk3 hd ev_zero ev_zero) (SB_mk_x0 (by norm_num)
      (sat_sub_abs O.cp O.cb)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))

omit hvs in
lemma ev_seg2C : (seg2C o).Ev u σ (seg2 O) := by
  have hcb := ev_satC ho.1; have hcp := ev_satC ho.2.1; have hcm := ev_satC ho.2.2.1
  have hd := ev_sub hcp hcb
  have hd' := ev_sub hcb hcm
  have hnd := ev_ndirC hd (sat_sub_abs O.cp O.cb)
  have hnd' := ev_ndirC hd' (sat_sub_abs O.cb O.cm)
  refine ⟨SC.ev_mk3 hcm hcb ev_zero, ?_, ev_rmsC hd' (sat_sub_abs O.cb O.cm), ev_one, ?_,
    ev_satFC ho.2.2.2.1, ?_⟩
  · exact ev_smulS' hnd' (SC.ev_mk3 hd' ev_zero ev_zero) (SB_mk_x0 (by norm_num)
      (sat_sub_abs O.cb O.cm)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))
  · exact ev_smulS' hnd' (SC.ev_mk3 ev_zero hd' ev_zero) (SB_mk_0y (by norm_num)
      (sat_sub_abs O.cb O.cm)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))
  · exact ev_smulS' hnd (SC.ev_mk3 ev_zero hd ev_zero) (SB_mk_0y (by norm_num)
      (sat_sub_abs O.cp O.cb)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))

end SegEv

section Seg3Ev
variable {G : Graph} (C : Code G m) {cvs cws : Calc nIn nSc}
  {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}

lemma ev_seg3C (hvs : Calc.Ev u σ cvs (C.c G.vs)) (hws : Calc.Ev u σ cws (C.c (ws G))) :
    (seg3C cvs cws).Ev u σ (seg3 C) := by
  have hd := ev_sub hws hvs
  have hnd := ev_ndirC hd (code_sub_abs' C _ _)
  refine ⟨SC.ev_mk3 hvs hvs ((ev_cst 2).congr (by funext; simp)), SC.ev_neg SC.ev_eC,
    (ev_cst 2).congr (by funext; simp [seg3]), ev_zero, ?_, ev_one, ?_⟩
  · exact (SC.ev_mk3 ev_zero ev_zero ev_zero).congr (by apply ext' <;> simp [seg3] <;> rfl)
  · exact ev_smulS' hnd (SC.ev_mk3 ev_zero hd ev_zero) (SB_mk_0y (by norm_num)
      (code_sub_abs' C _ _)) (abs_ndir_le _) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))

end Seg3Ev

/-! ### Well-formedness of the segments -/

lemma WF_testC {o : LkC nIn nSc} {cvs : Calc nIn nSc} (ho : o.WF) (hvs : cvs.WF) :
    (testC o cvs).WF :=
  WF_clip01C (Calc.WF_sub trivial (WF_rmsC (Calc.WF_sub (WF_satC ho.1) hvs)))

lemma WF_seg1C {o : LkC nIn nSc} {cvs : Calc nIn nSc} (ho : o.WF) (hvs : cvs.WF) :
    (seg1C o cvs).WF := by
  have hd := Calc.WF_sub (WF_satC ho.2.1) (WF_satC ho.1)
  have hd' := Calc.WF_sub (WF_satC ho.1) (WF_satC ho.2.2.1)
  exact ⟨⟨WF_satC ho.1, WF_satC ho.1, trivial⟩,
    SC.WF_smulS (WF_ndirC hd) ⟨trivial, hd, trivial⟩, WF_rmsC hd,
    ⟨WF_satFC ho.2.2.2.2, WF_testC ho hvs⟩,
    SC.WF_add (SC.WF_smulS (WF_satFC ho.2.2.2.2) (SC.WF_smulS (WF_ndirC hd')
      ⟨hd', trivial, trivial⟩)) (SC.WF_smulS (WF_testC ho hvs) (SC.WF_smulQ _ SC.WF_eC)),
    trivial, SC.WF_smulS (WF_ndirC hd) ⟨hd, trivial, trivial⟩⟩

lemma WF_seg2C {o : LkC nIn nSc} (ho : o.WF) : (seg2C o).WF := by
  have hd := Calc.WF_sub (WF_satC ho.2.1) (WF_satC ho.1)
  have hd' := Calc.WF_sub (WF_satC ho.1) (WF_satC ho.2.2.1)
  exact ⟨⟨WF_satC ho.2.2.1, WF_satC ho.1, trivial⟩,
    SC.WF_smulS (WF_ndirC hd') ⟨hd', trivial, trivial⟩, WF_rmsC hd', trivial,
    SC.WF_smulS (WF_ndirC hd') ⟨trivial, hd', trivial⟩, WF_satFC ho.2.2.2.1,
    SC.WF_smulS (WF_ndirC hd) ⟨trivial, hd, trivial⟩⟩

lemma WF_seg3C {cvs cws : Calc nIn nSc} (hvs : cvs.WF) (hws : cws.WF) : (seg3C cvs cws).WF :=
  ⟨⟨hvs, hvs, trivial⟩, SC.WF_smulQ _ SC.WF_eC, trivial, trivial, ⟨trivial, trivial, trivial⟩,
    trivial, SC.WF_smulS (WF_ndirC (Calc.WF_sub hws hvs)) ⟨trivial, Calc.WF_sub hws hvs, trivial⟩⟩

/-! ### Gates, weights and the field -/

section Field

variable (sg τ h : ℚ) (o1 o2 : LkC nIn nSc) (cvs cws : Calc nIn nSc) (Xc : SC nIn nSc)

noncomputable def lamC (o : LkC nIn nSc) : Calc nIn nSc :=
  clip01C (smul (1 / sg) (sub (cst (2 * sg)) (sub (cst 1) (avg (mul o.cb o.cb)))))

noncomputable def wtC (g : Calc nIn nSc) (Sc : SegC nIn nSc) : Calc nIn nSc :=
  mul g (U posF (sub (cst (4 * τ)) (Sc.distc Xc)))

noncomputable def w1C : Calc nIn nSc := wtC τ Xc (mul (lamC sg o1) (satFC o1.fp)) (seg1C o1 cvs)
noncomputable def w2C : Calc nIn nSc := wtC τ Xc (mul (lamC sg o2) (satFC o2.fm)) (seg2C o2)
noncomputable def w3C : Calc nIn nSc := wtC τ Xc (cst 1) (seg3C cvs cws)

noncomputable def sumC : Calc nIn nSc :=
  add (add (w1C sg τ o1 cvs Xc) (w2C sg τ o2 Xc)) (w3C τ cvs cws Xc)

noncomputable def innerC : SC nIn nSc :=
  SC.add (SC.add (SC.add (SC.smulS (w1C sg τ o1 cvs Xc) ((seg1C o1 cvs).PhiC h τ Xc))
        (SC.smulS (w2C sg τ o2 Xc) ((seg2C o2).PhiC h τ Xc)))
      (SC.smulS (w3C τ cvs cws Xc) ((seg3C cvs cws).PhiC h τ Xc)))
    (SC.smulS (U posF (sub (cst τ) (sumC sg τ o1 o2 cvs cws Xc))) SC.eC)

noncomputable def corrC : SC nIn nSc :=
  SC.smulS (clip01C (add (smul 2 Xc.t) (cst (-1)))) (SC.sub (SC.mk3 cvs cvs Xc.t) Xc)

/-- The field as a state calculation of generic inputs. -/
noncomputable def fieldGen : SC nIn nSc :=
  SC.add (SC.smulS (U (invMax τ) (sumC sg τ o1 o2 cvs cws Xc)) (innerC sg τ h o1 o2 cvs cws Xc))
    (corrC cvs Xc)

end Field

/-! ### The fixed calculation -/

/-- Inputs: `x, y, c̄¹, c̄¹₊, c̄¹₋, c̄², c̄²₊, c̄²₋, c_{v_*}, c_{w_*}`. -/
abbrev NIN : ℕ := 10
/-- Scalars: `f¹₊, f¹₋, f²₊, f²₋, t`. -/
abbrev NSC : ℕ := 5

def XC : SC NIN NSC := SC.mk3 (inp 0) (inp 1) (sc 4)
def LK1 : LkC NIN NSC := ⟨inp 2, inp 3, inp 4, sc 0, sc 1⟩
def LK2 : LkC NIN NSC := ⟨inp 5, inp 6, inp 7, sc 2, sc 3⟩

/-- **The field calculation**: one closed term, fixed by `σ, τ, h` alone. -/
noncomputable def fieldSC (sg τ h : ℚ) : SC NIN NSC :=
  fieldGen sg τ h LK1 LK2 (inp 8) (inp 9) XC

/-- The array inputs at a state. -/
noncomputable def inU {G : Graph} (C : Code G m) (o1 o2 : LkOut m) (X : St m) : Fin NIN → Fin m → ℝ :=
  ![X.x, X.y, o1.cb, o1.cp, o1.cm, o2.cb, o2.cp, o2.cm, C.c G.vs, C.c (ws G)]

/-- The scalar inputs at a state. -/
def inS (o1 o2 : LkOut m) (X : St m) : Fin NSC → ℝ := ![o1.fp, o1.fm, o2.fp, o2.fm, X.t]

/-! ### Exact evaluation of the field -/

lemma lam_mem (sg : ℝ) (O : LkOut m) : 0 ≤ lam sg O ∧ lam sg O ≤ 1 := clip01_mem _

lemma abs01 {a : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : |a| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2

lemma SB_Phi {S : SegR (St m)} (hS : SegBnd S) {X : St m} (hX : SB X 2) (h : ℝ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ : τ⁻¹ ≤ 10 ^ 12) : SB (PhiVal τ X (S.Z h X) (S.T h X)) (2 * 10 ^ 15) := by
  have := (((hS.T hX h).smul (fA_abs hτ0 (norm_nonneg (X - S.Z h X)))).add
    ((hS.ZX hX h).smul ((fW_abs (r := ‖X - S.Z h X‖) hτ0).trans hτ))).add
    ((SB_e (m := m)).smul (fB_abs τ ‖X - S.Z h X‖))
  exact this.mono (by norm_num)

section FieldEv

variable {sg τ h : ℚ} {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}

lemma ev_lamC {o : LkC nIn nSc} {O : LkOut m} (ho : o.Ev u σ O) (hb : ∀ i, |O.cb i| ≤ 2) :
    Calc.Ev u σ (lamC sg o) (fun _ => lam sg O) := by
  have h1 := ev_avg (ev_mul ho.1 ho.1 fun i => add_le_BIG (small_le_LIM (by linarith [hb i]))
    (small_le_LIM (by linarith [hb i])))
  have := ev_clip01 (ev_smul (1 / sg) (ev_sub (ev_cst (2 * sg)) (ev_sub (ev_cst 1) h1)))
  refine this.congr ?_
  funext; unfold lam; rw [ndot_eq_avg]; push_cast; ring_nf

lemma ev_wtC {Xc : SC nIn nSc} {X : St m} {g : Calc nIn nSc} {γ : ℝ} {Sc : SegC nIn nSc}
    {S : SegR (St m)} (hg : Calc.Ev u σ g (fun _ => γ)) (hγ : 0 ≤ γ ∧ γ ≤ 1) (hS : SegBnd S)
    (he : Sc.Ev u σ S) (hX2 : SB X 2) (hX : Xc.Ev u σ X) (hτ0 : (0 : ℝ) ≤ τ)
    (hτ1 : (τ : ℝ) ≤ 1) :
    Calc.Ev u σ (wtC τ Xc g Sc) (fun _ => γ * max (4 * (τ : ℝ) - S.dist X) 0) := by
  have hd := SegC.ev_distc hS hX2 he hX
  have hd0 : 0 ≤ S.dist X := norm_nonneg _
  have hd1 : S.dist X ≤ 16 := (norm_le_of_SB (hS.near_pt hX2)).trans (by norm_num)
  have h4 : |(((4 * τ : ℚ)) : ℝ) - S.dist X| ≤ 20 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have hp := ev_U' (g := posF) (ev_sub (ev_cst (4 * τ)) hd) (h4.trans (small_le_LIM (by norm_num)))
  refine (ev_mul' hg hp ((abs01 hγ).trans (small_le_LIM (by norm_num)))
    (((abs_posF_le _).trans h4).trans (small_le_LIM (by norm_num)))).congr ?_
  funext; push_cast; rfl

lemma wt_mem {γ d t : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    0 ≤ γ * max (4 * t - d) 0 ∧ γ * max (4 * t - d) 0 ≤ 4 * t := by
  have h1 : 0 ≤ max (4 * t - d) 0 := le_max_right _ _
  have h2 : max (4 * t - d) 0 ≤ 4 * t := max_le (by linarith) (by linarith)
  exact ⟨mul_nonneg hγ.1 h1, by nlinarith⟩

lemma mem01_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 := ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩

lemma abs_le_of_mem {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b) : |a| ≤ b := by
  rw [abs_of_nonneg h.1]; exact h.2

theorem ev_fieldGen {G : Graph} (C : Code G m) {o1 o2 : LkC nIn nSc} {cvs cws : Calc nIn nSc}
    {Xc : SC nIn nSc} {O1 O2 : LkOut m} {X : St m}
    (ho1 : o1.Ev u σ O1) (ho2 : o2.Ev u σ O2) (hvs : Calc.Ev u σ cvs (C.c G.vs))
    (hws : Calc.Ev u σ cws (C.c (ws G))) (hX : Xc.Ev u σ X) (hXb : Box X)
    (hb1 : ∀ i, |O1.cb i| ≤ 2) (hb2 : ∀ i, |O2.cb i| ≤ 2)
    (hτ : (10 : ℝ)⁻¹ ^ 12 ≤ τ) (hτ1 : (τ : ℝ) ≤ 1) :
    (fieldGen sg τ h o1 o2 cvs cws Xc).Ev u σ (fieldVal C sg τ h O1 O2 X) := by
  have hX2 : SB X 2 := hXb
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le (by norm_num) hτ
  have hτi : (τ : ℝ)⁻¹ ≤ 10 ^ 12 := by
    rw [inv_le_comm₀ hτ0 (by norm_num)]
    calc ((10 : ℝ) ^ 12)⁻¹ = (10 : ℝ)⁻¹ ^ 12 := by norm_num
      _ ≤ τ := hτ
  have hτ24 : (10 : ℝ)⁻¹ ^ 24 ≤ τ := le_trans (by norm_num) hτ
  have e1 := ev_seg1C C ho1 hvs
  have e2 := ev_seg2C ho2
  have e3 := ev_seg3C C hvs hws
  have b1 := seg1_bnd C O1
  have b2 := seg2_bnd O2
  have b3 := seg3_bnd C
  have g1m := mem01_mul (lam_mem sg O1) (satf_mem O1.fp)
  have g2m := mem01_mul (lam_mem sg O2) (satf_mem O2.fm)
  have g1 := ev_mul' (ev_lamC (sg := sg) ho1 hb1) (ev_satFC ho1.2.2.2.1)
    ((abs01 (lam_mem _ _)).trans (small_le_LIM (by norm_num)))
    ((abs01 (satf_mem _)).trans (small_le_LIM (by norm_num)))
  have g2 := ev_mul' (ev_lamC (sg := sg) ho2 hb2) (ev_satFC ho2.2.2.2.2)
    ((abs01 (lam_mem _ _)).trans (small_le_LIM (by norm_num)))
    ((abs01 (satf_mem _)).trans (small_le_LIM (by norm_num)))
  have w1 := ev_wtC (τ := τ) (Sc := seg1C o1 cvs) g1 g1m b1 e1 hX2 hX hτ0.le hτ1
  have w2 := ev_wtC (τ := τ) (Sc := seg2C o2) g2 g2m b2 e2 hX2 hX hτ0.le hτ1
  have w3 := ev_wtC (τ := τ) (Sc := seg3C cvs cws) ev_one ⟨zero_le_one, le_rfl⟩ b3 e3 hX2 hX
    hτ0.le hτ1
  have m1 := wt_mem (d := (seg1 C O1).dist X) g1m (norm_nonneg _) hτ0.le
  have m2 := wt_mem (d := (seg2 O2).dist X) g2m (norm_nonneg _) hτ0.le
  have m3 := wt_mem (d := (seg3 C).dist X) ⟨zero_le_one, le_rfl⟩ (norm_nonneg _) hτ0.le
  have hsum := ev_add (ev_add w1 w2) w3
  have P1 := SegC.ev_PhiC b1 hX2 e1 hX h τ hτ24
  have P2 := SegC.ev_PhiC b2 hX2 e2 hX h τ hτ24
  have P3 := SegC.ev_PhiC b3 hX2 e3 hX h τ hτ24
  have B1 := SB_Phi b1 hX2 h hτ0 hτi
  have B2 := SB_Phi b2 hX2 h hτ0 hτi
  have B3 := SB_Phi b3 hX2 h hτ0 hτi
  have a1 := abs_le_of_mem (b := 4) ⟨m1.1, m1.2.trans (by linarith)⟩
  have a2 := abs_le_of_mem (b := 4) ⟨m2.1, m2.2.trans (by linarith)⟩
  have a3 := abs_le_of_mem (b := 4) ⟨m3.1, m3.2.trans (by linarith)⟩
  have i1 := ev_smulS' w1 P1 B1 a1 (small_le_LIM (by norm_num)) (le_LIM_of (by norm_num))
  have i2 := ev_smulS' w2 P2 B2 a2 (small_le_LIM (by norm_num)) (le_LIM_of (by norm_num))
  have i3 := ev_smulS' w3 P3 B3 a3 (small_le_LIM (by norm_num)) (le_LIM_of (by norm_num))
  set S := lam sg O1 * satf O1.fp * max (4 * (τ : ℝ) - (seg1 C O1).dist X) 0 +
    lam sg O2 * satf O2.fm * max (4 * (τ : ℝ) - (seg2 O2).dist X) 0 +
    1 * max (4 * (τ : ℝ) - (seg3 C).dist X) 0 with hSdef
  have hS0 : 0 ≤ S := by linarith [m1.1, m2.1, m3.1]
  have hS1 : S ≤ 12 := by linarith [m1.2, m2.2, m3.2]
  have hτS : |((τ : ℚ) : ℝ) - S| ≤ 13 := by rw [abs_le]; constructor <;> linarith
  have ip := ev_U' (g := posF) (ev_sub (ev_cst τ) hsum) (x := ((τ : ℚ) : ℝ) - S)
    (hτS.trans (small_le_LIM (by norm_num)))
  have i4 := ev_smulS' ip SC.ev_eC SB_e ((abs_posF_le _).trans hτS) (small_le_LIM (by norm_num))
    (small_le_LIM (by norm_num))
  have hin := SC.ev_add (SC.ev_add (SC.ev_add i1 i2) i3) i4
  have hinB := ((((B1.smul a1).add (B2.smul a2)).add (B3.smul a3)).add
    ((SB_e (m := m)).smul ((abs_posF_le _).trans hτS))).mono (b := 10 ^ 17) (by norm_num)
  have hinv := ev_U' (g := invMax τ) hsum (x := S)
    ((abs_le_of_mem ⟨hS0, hS1⟩).trans (small_le_LIM (by norm_num)))
  have hinvB : |invMax (τ : ℝ) S| ≤ 10 ^ 12 :=
    (abs_le_of_mem ⟨(invMax_mem hτ0).1.le, (invMax_mem hτ0).2⟩).trans hτi
  have hmain := ev_smulS' hinv hin hinB hinvB (le_LIM_of (by norm_num))
    (le_LIM_of (by norm_num))
  have hc1 := (ev_clip01 (ev_add (ev_smul 2 hX.2.2) (ev_cst (-1)))).congr
    (show _ = fun _ => clip01 (2 * X.t - 1) by funext; push_cast; ring_nf)
  have hc2 := SC.ev_sub (SC.ev_mk3 hvs hvs hX.2.2) hX
  have hcB := (SB_mk (fun i => (C.abs_le_one G.vs i).trans (by norm_num))
    (fun i => (C.abs_le_one G.vs i).trans (by norm_num)) hX2.2.2).sub hX2
  have hcorr := ev_smulS' hc1 hc2 hcB (abs01 (clip01_mem _)) (small_le_LIM (by norm_num))
    (small_le_LIM (by norm_num))
  refine (SC.ev_add hmain hcorr).congr ?_
  simp only [fieldVal, Fin.sum_univ_three, wt, gate, cand, corr, invMax, posF, hSdef]
  simp

end FieldEv

/-! ### Well-formedness of the field -/

section FieldWF
variable {sg τ h : ℚ} {o1 o2 : LkC nIn nSc} {cvs cws : Calc nIn nSc} {Xc : SC nIn nSc}

lemma WF_lamC {o : LkC nIn nSc} (ho : o.WF) : (lamC sg o).WF :=
  WF_clip01C (Calc.WF_sub trivial (Calc.WF_sub trivial (WF_mul ho.1 ho.1)))

lemma WF_wtC {g : Calc nIn nSc} {Sc : SegC nIn nSc} (hg : g.WF) (hS : Sc.WF) (hX : Xc.WF) :
    (wtC τ Xc g Sc).WF :=
  WF_mul hg (WF_U continuous_posF (Calc.WF_sub trivial (SegC.WF_distc hS hX)))

theorem WF_fieldGen (ho1 : o1.WF) (ho2 : o2.WF) (hvs : cvs.WF) (hws : cws.WF) (hX : Xc.WF)
    (hτ : (0 : ℝ) < τ) : (fieldGen sg τ h o1 o2 cvs cws Xc).WF := by
  have s1 := WF_seg1C ho1 hvs
  have s2 := WF_seg2C ho2
  have s3 := WF_seg3C hvs hws
  have w1 : (w1C sg τ o1 cvs Xc).WF := WF_wtC (WF_mul (WF_lamC ho1) (WF_satFC ho1.2.2.2.1)) s1 hX
  have w2 : (w2C sg τ o2 Xc).WF := WF_wtC (WF_mul (WF_lamC ho2) (WF_satFC ho2.2.2.2.2)) s2 hX
  have w3 : (w3C τ cvs cws Xc).WF := WF_wtC trivial s3 hX
  have hs : (sumC sg τ o1 o2 cvs cws Xc).WF := ⟨⟨w1, w2⟩, w3⟩
  refine SC.WF_add (SC.WF_smulS (WF_U (continuous_invMax hτ) hs) ?_) ?_
  · exact SC.WF_add (SC.WF_add (SC.WF_add (SC.WF_smulS w1 (SegC.WF_PhiC s1 hX h τ hτ))
      (SC.WF_smulS w2 (SegC.WF_PhiC s2 hX h τ hτ))) (SC.WF_smulS w3 (SegC.WF_PhiC s3 hX h τ hτ)))
      (SC.WF_smulS (WF_U continuous_posF (Calc.WF_sub trivial hs)) SC.WF_eC)
  · exact SC.WF_smulS (WF_clip01C ⟨hX.2.2, trivial⟩)
      (SC.WF_sub ⟨hvs, hvs, hX.2.2⟩ hX)

end FieldWF

/-! ### The fixed field calculation -/

/-- **Well-formedness** of the field calculation. -/
theorem fieldSC_WF {sg τ h : ℚ} (hτ : (0 : ℝ) < τ) : (fieldSC sg τ h).WF :=
  WF_fieldGen ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial, trivial, trivial⟩ trivial trivial ⟨trivial, trivial, trivial⟩ hτ

/-- **Exactness** of the field calculation: at every array length `m`, every code, every box
state and all lookup outputs with `|c̄ᵢ| ≤ 2`, the one fixed calculation `fieldSC σ τ h`
evaluates to the field `fieldVal` of `lem:field`. -/
theorem fieldSC_ev {sg τ h : ℚ} {G : Graph} (C : Code G m) (O1 O2 : LkOut m) {X : St m}
    (hX : Box X) (hb1 : ∀ i, |O1.cb i| ≤ 2) (hb2 : ∀ i, |O2.cb i| ≤ 2)
    (hτ : (10 : ℝ)⁻¹ ^ 12 ≤ τ) (hτ1 : (τ : ℝ) ≤ 1) :
    (fieldSC sg τ h).Ev (inU C O1 O2 X) (inS O1 O2 X) (fieldVal C sg τ h O1 O2 X) :=
  ev_fieldGen C ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl ⟨rfl, rfl, rfl⟩ hX
    hb1 hb2 hτ hτ1

/-- The three output calculations `x, y, t` of the field. -/
noncomputable def fieldOut (sg τ h : ℚ) : Fin 3 → Calc NIN NSC :=
  ![(fieldSC sg τ h).x, (fieldSC sg τ h).y, (fieldSC sg τ h).t]

lemma fieldOut_WF {sg τ h : ℚ} (hτ : (0 : ℝ) < τ) (k : Fin 3) : (fieldOut sg τ h k).WF := by
  have := fieldSC_WF (sg := sg) (h := h) hτ
  fin_cases k
  exacts [this.1, this.2.1, this.2.2]

end Lemmata.PolyhedralPPAD.Field
