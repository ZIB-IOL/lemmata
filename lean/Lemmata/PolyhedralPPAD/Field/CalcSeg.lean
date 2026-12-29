module

public import Lemmata.PolyhedralPPAD.Field.CalcSt
public import Lemmata.PolyhedralPPAD.Field.SegR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The segment formulas as calculations

For a segment whose data `(P, u, L, γ_P, a_P, γ_Q, b_Q)` are computed by calculations
(`SegC`), this file builds calculations of the corner weights, the foot `Z`, the tangent `T`,
the value `eq:Phi` and the distance to the closed segment, and proves that they evaluate
exactly to the real formulas of `SegR` and `PhiVal`, under the explicit bounds `SegBnd`
(which hold for all segments read from lookup outputs in `[-1,1]`).

The constants `τ, h` are rationals with `h = 100τ` and `10⁻²⁰ ≤ τ ≤ 1/1000`; all clamps use
the fixed radius `BIG = 10⁶⁰`. Nothing depends on `m`.
-/

open scoped RealInnerProductSpace

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical Lemmata.PolyhedralPPAD.Logical.Calc

variable {m nIn nSc : ℕ}

/-- Every intermediate quantity is bounded by `LIM`; the side conditions of the
combinators then hold with room to spare. -/
def LIM : ℝ := 10 ^ 25

lemma add_le_BIG {a b : ℝ} (ha : a ≤ LIM) (hb : b ≤ LIM) : a + b ≤ BIG := by
  unfold LIM at *; unfold BIG; push_cast; linarith

lemma mul3_le_BIG {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ LIM) (hb : b ≤ LIM) :
    3 * (a * b) ≤ BIG := by
  unfold LIM at *; unfold BIG; push_cast
  have := mul_le_mul ha hb hb0 (by norm_num)
  nlinarith

lemma le_LIM_of {a : ℝ} (h : a ≤ 10 ^ 24) : a ≤ LIM := by unfold LIM; linarith

/-- Positive and negative parts. -/
noncomputable def posF (z : ℝ) : ℝ := max z 0
noncomputable def negF (z : ℝ) : ℝ := min z 0

lemma continuous_posF : Continuous posF := continuous_id.max continuous_const
lemma continuous_negF : Continuous negF := continuous_id.min continuous_const

/-- The norm of a state calculation. -/
noncomputable def normC (V : SC nIn nSc) : Calc nIn nSc := U Real.sqrt (SC.ip V V)

lemma WF_normC {V : SC nIn nSc} (hV : V.WF) : (normC V).WF :=
  WF_U Real.continuous_sqrt (SC.WF_ip hV hV)

section Ev
variable {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}

lemma ev_normC {V : SC nIn nSc} {A : St m} {a : ℝ} (hV : V.Ev u σ A) (hA : SB A a)
    (ha : a ≤ LIM) : Calc.Ev u σ (normC V) (fun _ => ‖A‖) := by
  have ha0 := hA.nonneg
  have h := SC.ev_ip hV hV hA hA (add_le_BIG ha ha)
  refine (ev_U h fun _ => (abs_inner_le hA hA).trans (mul3_le_BIG ha0 ha0 ha ha)).congr ?_
  funext; rw [norm_eq_sqrt_real_inner]

/-- Scalar multiple of a state, with the bound conditions in terms of `LIM`. -/
lemma ev_smulS' {s : Calc nIn nSc} {c : ℝ} {V : SC nIn nSc} {A : St m} {a k : ℝ}
    (hs : Calc.Ev u σ s (fun _ => c)) (hV : V.Ev u σ A) (hA : SB A a) (hc : |c| ≤ k)
    (hk : k ≤ LIM) (ha : a ≤ LIM) : (SC.smulS s V).Ev u σ (c • A) :=
  SC.ev_smulS hs hV hA (add_le_BIG (hc.trans hk) ha)

lemma ev_ip' {V W : SC nIn nSc} {A B : St m} {a b : ℝ} (hV : V.Ev u σ A) (hW : W.Ev u σ B)
    (hA : SB A a) (hB : SB B b) (ha : a ≤ LIM) (hb : b ≤ LIM) :
    Calc.Ev u σ (SC.ip V W) (fun _ => (inner ℝ A B : ℝ)) :=
  SC.ev_ip hV hW hA hB (add_le_BIG ha hb)

lemma ev_mul' {a b : Calc nIn nSc} {x y : ℝ} (ha : Calc.Ev u σ a (fun _ => x))
    (hb : Calc.Ev u σ b (fun _ => y)) (hx : |x| ≤ LIM) (hy : |y| ≤ LIM) :
    Calc.Ev u σ (mul a b) (fun _ => x * y) :=
  ev_mul ha hb fun _ => add_le_BIG hx hy

lemma ev_U' {g : ℝ → ℝ} {a : Calc nIn nSc} {x : ℝ} (ha : Calc.Ev u σ a (fun _ => x))
    (hx : |x| ≤ LIM) : Calc.Ev u σ (U g a) (fun _ => g x) :=
  ev_U ha fun _ => hx.trans (by unfold LIM BIG; push_cast; norm_num)

end Ev

/-! ### Segments computed by calculations -/

/-- Calculations of the data of a segment. -/
structure SegC (nIn nSc : ℕ) where
  P : SC nIn nSc
  u : SC nIn nSc
  L : Calc nIn nSc
  γP : Calc nIn nSc
  aP : SC nIn nSc
  γQ : Calc nIn nSc
  bQ : SC nIn nSc

/-- Bounds satisfied by all segments read from lookup outputs. -/
structure SegBnd (S : SegR (St m)) : Prop where
  P : SB S.P 2
  u : SB S.u 2
  L0 : 0 ≤ S.L
  L2 : S.L ≤ 2
  γP : |S.γP| ≤ 2
  γQ : |S.γQ| ≤ 2
  aP : SB S.aP 3
  bQ : SB S.bQ 2

namespace SegC

variable (Sc : SegC nIn nSc)

def WF : Prop := Sc.P.WF ∧ Sc.u.WF ∧ Sc.L.WF ∧ Sc.γP.WF ∧ Sc.aP.WF ∧ Sc.γQ.WF ∧ Sc.bQ.WF

section
variable (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ)
/-- `Sc` evaluates to the segment `S`. -/
def Ev (S : SegR (St m)) : Prop :=
  Sc.P.Ev u σ S.P ∧ Sc.u.Ev u σ S.u ∧ Calc.Ev u σ Sc.L (fun _ => S.L) ∧
    Calc.Ev u σ Sc.γP (fun _ => S.γP) ∧ Sc.aP.Ev u σ S.aP ∧
    Calc.Ev u σ Sc.γQ (fun _ => S.γQ) ∧ Sc.bQ.Ev u σ S.bQ
end

variable (h τ : ℚ) (Xc : SC nIn nSc)

noncomputable def Qc : SC nIn nSc := SC.add Sc.P (SC.smulS Sc.L Sc.u)

noncomputable def wCc (Cc : SC nIn nSc) : Calc nIn nSc :=
  clip01C (sub (cst 2) (smul (1 / h) (normC (SC.sub Xc Cc))))

noncomputable def wPc : Calc nIn nSc := mul Sc.γP (wCc h Xc Sc.P)
noncomputable def wQc : Calc nIn nSc := mul Sc.γQ (wCc h Xc Sc.Qc)

noncomputable def alphac : Calc nIn nSc := SC.ip (SC.sub Xc Sc.P) Sc.u

noncomputable def Z0c : SC nIn nSc := SC.add Sc.P (SC.smulS (Sc.alphac Xc) Sc.u)

noncomputable def ZCc (Cc a b : SC nIn nSc) : SC nIn nSc :=
  SC.add (SC.add Cc (SC.smulS (U negF (SC.ip (SC.sub Xc Cc) (SC.add a b))) a))
    (SC.smulS (U posF (SC.ip (SC.sub Xc Cc) (SC.add a b))) b)

noncomputable def c0c : Calc nIn nSc := sub (sub (cst 1) (Sc.wPc h Xc)) (Sc.wQc h Xc)

noncomputable def Tc : SC nIn nSc :=
  SC.add (SC.add (SC.smulS (Sc.c0c h Xc) Sc.u) (SC.smulS (Sc.wPc h Xc) (SC.add Sc.aP Sc.u)))
    (SC.smulS (Sc.wQc h Xc) (SC.add Sc.u Sc.bQ))

noncomputable def Zc : SC nIn nSc :=
  SC.add (SC.add (SC.smulS (Sc.c0c h Xc) (Sc.Z0c Xc))
      (SC.smulS (Sc.wPc h Xc) (ZCc Xc Sc.P Sc.aP Sc.u)))
    (SC.smulS (Sc.wQc h Xc) (ZCc Xc Sc.Qc Sc.u Sc.bQ))

noncomputable def rc : Calc nIn nSc := normC (SC.sub Xc (Sc.Zc h Xc))

/-- The three unary functions of `r` in `eq:Phi`. -/
noncomputable def fA (τ : ℝ) (r : ℝ) : ℝ := coefT (r / τ)
noncomputable def fW (τ : ℝ) (r : ℝ) : ℝ := clip01 (2 - r / τ) / max τ r
noncomputable def fB (τ : ℝ) (r : ℝ) : ℝ := clip01 (r / τ - 2)

noncomputable def PhiC : SC nIn nSc :=
  SC.add (SC.add (SC.smulS (U (fA τ) (Sc.rc h Xc)) (Sc.Tc h Xc))
      (SC.smulS (U (fW τ) (Sc.rc h Xc)) (SC.sub (Sc.Zc h Xc) Xc)))
    (SC.smulS (U (fB τ) (Sc.rc h Xc)) SC.eC)

noncomputable def parc : Calc nIn nSc :=
  U posF (sub (Sc.alphac Xc) (U posF (sub (Sc.alphac Xc) Sc.L)))

noncomputable def distc : Calc nIn nSc :=
  normC (SC.sub Xc (SC.add Sc.P (SC.smulS (Sc.parc Xc) Sc.u)))

end SegC

/-! ### Real-level bounds -/

lemma abs_posF_le (z : ℝ) : |posF z| ≤ |z| := by
  unfold posF; rcases le_total z 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]

lemma abs_negF_le (z : ℝ) : |negF z| ≤ |z| := by
  unfold negF; rcases le_total z 0 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; simp

lemma par_eq {L α : ℝ} (hL : 0 ≤ L) : posF (α - posF (α - L)) = max 0 (min L α) := by
  unfold posF
  rcases le_total α L with h | h
  · rw [max_eq_right (by linarith : α - L ≤ 0), sub_zero, min_eq_right h, max_comm]
  · rw [max_eq_left (by linarith : 0 ≤ α - L), show α - (α - L) = L by ring, max_eq_left hL,
      min_eq_left h, max_eq_right hL]

/-- Bound for the corner foot `Z_C`. -/
lemma SB_ZC {X C a b : St m} {c1 c2 ca cb cC : ℝ} (h1 : SB (X - C) c1) (h2 : SB (a + b) c2)
    (ha : SB a ca) (hb : SB b cb) (hC : SB C cC) :
    SB (ZC X C a b) (cC + 3 * (c1 * c2) * ca + 3 * (c1 * c2) * cb) := by
  have hz := abs_inner_le h1 h2
  unfold ZC
  exact (hC.add (ha.smul ((abs_negF_le _).trans hz))).add (hb.smul ((abs_posF_le _).trans hz))

namespace SegBnd

variable {S : SegR (St m)} (hS : SegBnd S) {X : St m} (hX : SB X 2) (h : ℝ)
include hS

lemma absL : |S.L| ≤ 2 := by rw [abs_of_nonneg hS.L0]; exact hS.L2

lemma Q : SB S.Q 6 := by
  have := hS.P.add (hS.u.smul hS.absL); unfold SegR.Q; norm_num at this ⊢; exact this

lemma wC_abs (C : St m) : |wC h X C| ≤ 1 := by
  rw [abs_of_nonneg (wC_mem h X C).1]; exact (wC_mem h X C).2

lemma wP_abs : |S.wP h X| ≤ 2 := by
  unfold SegR.wP; rw [abs_mul]
  nlinarith [hS.γP, wC_abs hS h (X := X) S.P, abs_nonneg S.γP, abs_nonneg (wC h X S.P)]

lemma wQ_abs : |S.wQ h X| ≤ 2 := by
  unfold SegR.wQ; rw [abs_mul]
  nlinarith [hS.γQ, wC_abs hS h (X := X) S.Q, abs_nonneg S.γQ, abs_nonneg (wC h X S.Q)]

lemma c0_abs : |1 - S.wP h X - S.wQ h X| ≤ 5 := by
  have := hS.wP_abs (X := X) h; have := hS.wQ_abs (X := X) h
  calc |1 - S.wP h X - S.wQ h X| ≤ |1 - S.wP h X| + |S.wQ h X| := abs_sub _ _
    _ ≤ (|(1 : ℝ)| + |S.wP h X|) + |S.wQ h X| := by gcongr; exact abs_sub _ _
    _ ≤ 5 := by norm_num; linarith

include hX

lemma XP : SB (X - S.P) 4 := by have := hX.sub hS.P; norm_num at this; exact this
lemma XQ : SB (X - S.Q) 8 := by have := hX.sub hS.Q; norm_num at this; exact this

lemma alpha_abs : |⟪X - S.P, S.u⟫| ≤ 24 := by
  have := abs_inner_le (hS.XP hX) hS.u; norm_num at this; exact this

lemma Z0 : SB (Z0 X S.P S.u) 50 := by
  have := hS.P.add (hS.u.smul (hS.alpha_abs hX)); unfold Field.Z0; norm_num at this; exact this

lemma ZCP : SB (ZC X S.P S.aP S.u) 302 := by
  have := SB_ZC (hS.XP hX) (hS.aP.add hS.u) hS.aP hS.u hS.P
  norm_num at this; exact this

lemma ZCQ : SB (ZC X S.Q S.u S.bQ) 390 := by
  have := SB_ZC (hS.XQ hX) (hS.u.add hS.bQ) hS.u hS.bQ hS.Q
  norm_num at this; exact this

lemma T : SB (S.T h X) 28 := by
  have := ((hS.u.smul (hS.c0_abs (X := X) h)).add ((hS.aP.add hS.u).smul (hS.wP_abs (X := X) h))).add
    ((hS.u.add hS.bQ).smul (hS.wQ_abs (X := X) h))
  unfold SegR.T; norm_num only at this ⊢; exact this

lemma Z : SB (S.Z h X) 1634 := by
  have := (((hS.Z0 hX).smul (hS.c0_abs (X := X) h)).add ((hS.ZCP hX).smul (hS.wP_abs (X := X) h))).add
    ((hS.ZCQ hX).smul (hS.wQ_abs (X := X) h))
  unfold SegR.Z; norm_num at this; exact this

lemma XZ : SB (X - S.Z h X) 1636 := by have := hX.sub (hS.Z hX h); norm_num at this; exact this
lemma ZX : SB (S.Z h X - X) 1636 := by have := (hS.Z hX h).sub hX; norm_num at this; exact this

omit hX in
lemma par_mem : 0 ≤ S.par X ∧ S.par X ≤ 2 := by
  unfold SegR.par; exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans hS.L2)⟩

lemma near_pt : SB (X - (S.P + S.par X • S.u)) 8 := by
  have hp : |S.par X| ≤ 2 := by rw [abs_of_nonneg (hS.par_mem (X := X)).1]; exact (hS.par_mem (X := X)).2
  have := hX.sub (hS.P.add (hS.u.smul hp)); norm_num at this; exact this

end SegBnd

lemma fA_abs {τ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) : |SegC.fA τ r| ≤ 1 :=
  coefT_abs _ (div_nonneg hr hτ.le)

lemma fB_abs (τ r : ℝ) : |SegC.fB τ r| ≤ 1 := by
  unfold SegC.fB; rw [abs_of_nonneg (clip01_mem _).1]; exact (clip01_mem _).2

lemma fW_abs {τ r : ℝ} (hτ : 0 < τ) : |SegC.fW τ r| ≤ τ⁻¹ := by
  unfold SegC.fW
  have h1 := clip01_mem (2 - r / τ)
  have hm : τ ≤ max τ r := le_max_left _ _
  have hm0 : 0 < max τ r := lt_of_lt_of_le hτ hm
  rw [abs_of_nonneg (div_nonneg h1.1 hm0.le), div_le_iff₀ hm0]
  calc clip01 (2 - r / τ) ≤ 1 := h1.2
    _ = τ⁻¹ * τ := by field_simp
    _ ≤ τ⁻¹ * max τ r := by gcongr

lemma continuous_fA {τ : ℝ} : Continuous (SegC.fA τ) := by
  unfold SegC.fA coefT
  fun_prop

lemma continuous_clip01 : Continuous clip01 := by
  unfold clip01; fun_prop

lemma continuous_fB {τ : ℝ} : Continuous (SegC.fB τ) := by
  unfold SegC.fB; exact continuous_clip01.comp (by fun_prop)

lemma continuous_fW {τ : ℝ} (hτ : 0 < τ) : Continuous (SegC.fW τ) := by
  unfold SegC.fW
  refine (continuous_clip01.comp (by fun_prop)).div (by fun_prop) fun r => ?_
  exact (lt_of_lt_of_le hτ (le_max_left τ r)).ne'

lemma fW_le_LIM {τ r : ℝ} (hτ : (10 : ℝ)⁻¹ ^ 24 ≤ τ) : |SegC.fW τ r| ≤ LIM := by
  have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ
  refine (fW_abs hτ0).trans ?_
  unfold LIM
  rw [inv_le_comm₀ hτ0 (by norm_num)]
  calc ((10 : ℝ) ^ 25)⁻¹ ≤ (10 : ℝ)⁻¹ ^ 24 := by norm_num
    _ ≤ τ := hτ

lemma small_le_LIM {a : ℝ} (h : a ≤ 10 ^ 7) : a ≤ LIM := by unfold LIM; linarith

/-! ### Exact evaluation of the segment calculations -/

namespace SegC

variable {Sc : SegC nIn nSc} {Xc : SC nIn nSc} {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}
  {S : SegR (St m)} {X : St m}

lemma ev_wCc (h : ℚ) {Cc : SC nIn nSc} {Cv : St m} {b : ℝ} (hX : Xc.Ev u σ X)
    (hC : Cc.Ev u σ Cv) (hb : SB (X - Cv) b) (hbL : b ≤ LIM) :
    Calc.Ev u σ (wCc h Xc Cc) (fun _ => wC (h : ℝ) X Cv) := by
  have := ev_clip01 (ev_sub (ev_cst 2) (ev_smul (1 / h) (ev_normC (SC.ev_sub hX hC) hb hbL)))
  refine this.congr ?_
  funext; unfold wC; push_cast; ring_nf

section
variable (hS : SegBnd S) (hX2 : SB X 2) (he : Sc.Ev u σ S) (hX : Xc.Ev u σ X) (h τ : ℚ)
include hS he

lemma ev_Qc : Sc.Qc.Ev u σ S.Q :=
  SC.ev_add he.1 (ev_smulS' he.2.2.1 he.2.1 hS.u hS.absL (small_le_LIM (by norm_num))
    (small_le_LIM (by norm_num)))

include hX2 hX

lemma ev_wPc : Calc.Ev u σ (Sc.wPc h Xc) (fun _ => S.wP (h : ℝ) X) :=
  ev_mul' he.2.2.2.1 (ev_wCc h hX he.1 (hS.XP hX2) (small_le_LIM (by norm_num)))
    (hS.γP.trans (small_le_LIM (by norm_num)))
    ((hS.wC_abs (X := X) h S.P).trans (small_le_LIM (by norm_num)))

lemma ev_wQc : Calc.Ev u σ (Sc.wQc h Xc) (fun _ => S.wQ (h : ℝ) X) :=
  ev_mul' he.2.2.2.2.2.1 (ev_wCc h hX (ev_Qc hS he) (hS.XQ hX2) (small_le_LIM (by norm_num)))
    (hS.γQ.trans (small_le_LIM (by norm_num)))
    ((hS.wC_abs (X := X) h S.Q).trans (small_le_LIM (by norm_num)))

lemma ev_alphac : Calc.Ev u σ (Sc.alphac Xc) (fun _ => ⟪X - S.P, S.u⟫) :=
  ev_ip' (SC.ev_sub hX he.1) he.2.1 (hS.XP hX2) hS.u (small_le_LIM (by norm_num))
    (small_le_LIM (by norm_num))

lemma ev_Z0c : (Sc.Z0c Xc).Ev u σ (Z0 X S.P S.u) :=
  SC.ev_add he.1 (ev_smulS' (ev_alphac hS hX2 he hX) he.2.1 hS.u (hS.alpha_abs hX2)
    (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num)))

lemma ev_c0c : Calc.Ev u σ (Sc.c0c h Xc) (fun _ => 1 - S.wP (h : ℝ) X - S.wQ (h : ℝ) X) :=
  (ev_sub (ev_sub (ev_cst 1) (ev_wPc hS hX2 he hX h)) (ev_wQc hS hX2 he hX h)).congr
    (by funext; push_cast; ring)

lemma ev_Tc : (Sc.Tc h Xc).Ev u σ (S.T (h : ℝ) X) := by
  exact SC.ev_add (SC.ev_add
    (ev_smulS' (ev_c0c hS hX2 he hX h) he.2.1 hS.u (hS.c0_abs (X := X) h) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num)))
    (ev_smulS' (ev_wPc hS hX2 he hX h) (SC.ev_add he.2.2.2.2.1 he.2.1) (hS.aP.add hS.u)
      (hS.wP_abs (X := X) h) (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num))))
    (ev_smulS' (ev_wQc hS hX2 he hX h) (SC.ev_add he.2.1 he.2.2.2.2.2.2) (hS.u.add hS.bQ)
      (hS.wQ_abs (X := X) h) (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num)))

end

lemma ev_ZCc {Cc a b : SC nIn nSc} {Cv A B : St m} {c1 c2 ca cb : ℝ}
    (hX : Xc.Ev u σ X) (hC : Cc.Ev u σ Cv) (ha : a.Ev u σ A) (hb : b.Ev u σ B)
    (h1 : SB (X - Cv) c1) (h2 : SB (A + B) c2) (hA : SB A ca) (hB : SB B cb)
    (hc1 : c1 ≤ 100) (hc2 : c2 ≤ 100) (hca : ca ≤ 100) (hcb : cb ≤ 100) :
    (ZCc Xc Cc a b).Ev u σ (ZC X Cv A B) := by
  have c10 := h1.nonneg; have c20 := h2.nonneg
  have hz := abs_inner_le h1 h2
  have hz' : 3 * (c1 * c2) ≤ 10 ^ 5 := by nlinarith
  have hip := ev_ip' (SC.ev_sub hX hC) (SC.ev_add ha hb) h1 h2 (small_le_LIM (by linarith))
    (small_le_LIM (by linarith))
  have hn := ev_U' (g := negF) hip (small_le_LIM (by linarith))
  have hp := ev_U' (g := posF) hip (small_le_LIM (by linarith))
  exact SC.ev_add (SC.ev_add hC (ev_smulS' hn ha hA ((abs_negF_le _).trans hz)
      (small_le_LIM (by linarith)) (small_le_LIM (by linarith))))
    (ev_smulS' hp hb hB ((abs_posF_le _).trans hz) (small_le_LIM (by linarith))
      (small_le_LIM (by linarith)))

section
variable (hS : SegBnd S) (hX2 : SB X 2) (he : Sc.Ev u σ S) (hX : Xc.Ev u σ X) (h τ : ℚ)
include hS he hX2 hX

lemma ev_Zc : (Sc.Zc h Xc).Ev u σ (S.Z (h : ℝ) X) := by
  have hZP := ev_ZCc hX he.1 he.2.2.2.2.1 he.2.1 (hS.XP hX2) (hS.aP.add hS.u) hS.aP hS.u
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hZQ := ev_ZCc hX (ev_Qc hS he) he.2.1 he.2.2.2.2.2.2 (hS.XQ hX2) (hS.u.add hS.bQ) hS.u
    hS.bQ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact SC.ev_add (SC.ev_add
    (ev_smulS' (ev_c0c hS hX2 he hX h) (ev_Z0c hS hX2 he hX) (hS.Z0 hX2) (hS.c0_abs (X := X) h)
      (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num)))
    (ev_smulS' (ev_wPc hS hX2 he hX h) hZP (hS.ZCP hX2) (hS.wP_abs (X := X) h) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num))))
    (ev_smulS' (ev_wQc hS hX2 he hX h) hZQ (hS.ZCQ hX2) (hS.wQ_abs (X := X) h) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num)))

lemma ev_rc : Calc.Ev u σ (Sc.rc h Xc) (fun _ => ‖X - S.Z (h : ℝ) X‖) :=
  ev_normC (SC.ev_sub hX (ev_Zc hS hX2 he hX h)) (hS.XZ hX2 h) (small_le_LIM (by norm_num))

lemma ev_PhiC (hτ : (10 : ℝ)⁻¹ ^ 24 ≤ (τ : ℝ)) :
    (Sc.PhiC h τ Xc).Ev u σ (PhiVal (τ : ℝ) X (S.Z (h : ℝ) X) (S.T (h : ℝ) X)) := by
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le (by norm_num) hτ
  have hr := ev_rc hS hX2 he hX h
  have hr0 : 0 ≤ ‖X - S.Z (h : ℝ) X‖ := norm_nonneg _
  have hrb : |‖X - S.Z (h : ℝ) X‖| ≤ LIM := by
    rw [abs_of_nonneg hr0]
    exact (norm_le_of_SB (hS.XZ hX2 h)).trans (small_le_LIM (by norm_num))
  have hA := ev_U' (g := fA τ) hr hrb
  have hW := ev_U' (g := fW τ) hr hrb
  have hB := ev_U' (g := fB τ) hr hrb
  have := SC.ev_add (SC.ev_add
    (ev_smulS' hA (ev_Tc hS hX2 he hX h) (hS.T hX2 h) (fA_abs hτ0 hr0) (small_le_LIM (by norm_num))
      (small_le_LIM (by norm_num)))
    (ev_smulS' hW (SC.ev_sub (ev_Zc hS hX2 he hX h) hX) (hS.ZX hX2 h) (fW_le_LIM hτ) le_rfl
      (small_le_LIM (by norm_num))))
    (ev_smulS' hB SC.ev_eC SB_e (fB_abs _ _) (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num)))
  exact this

lemma ev_parc : Calc.Ev u σ (Sc.parc Xc) (fun _ => S.par X) := by
  have ha := ev_alphac hS hX2 he hX
  have hab := hS.alpha_abs hX2
  have h1 := ev_U' (g := posF) (ev_sub ha he.2.2.1) (x := ⟪X - S.P, S.u⟫ - S.L)
    (by
      refine (abs_sub _ _).trans ?_
      have := hS.absL; exact small_le_LIM (by linarith))
  have h2 := ev_U' (g := posF) (ev_sub ha h1)
    (by
      refine (abs_sub _ _).trans ?_
      have := (abs_posF_le (⟪X - S.P, S.u⟫ - S.L)).trans (abs_sub _ _)
      have := hS.absL; exact small_le_LIM (by linarith))
  refine h2.congr ?_
  funext; unfold SegR.par; rw [par_eq hS.L0]

lemma ev_distc : Calc.Ev u σ (Sc.distc Xc) (fun _ => S.dist X) :=
  ev_normC (SC.ev_sub hX (SC.ev_add he.1 (ev_smulS' (k := 2) (ev_parc hS hX2 he hX) he.2.1 hS.u
    (by rw [abs_of_nonneg (hS.par_mem (X := X)).1]; exact (hS.par_mem (X := X)).2)
    (small_le_LIM (by norm_num)) (small_le_LIM (by norm_num)))))
    (hS.near_pt hX2) (small_le_LIM (by norm_num))

end

/-! ### Well-formedness -/

section WF
variable {Sc : SegC nIn nSc} {Xc : SC nIn nSc} (hS : Sc.WF) (hX : Xc.WF) (h τ : ℚ)
include hS hX

omit hX in
lemma WF_Qc : Sc.Qc.WF := SC.WF_add hS.1 (SC.WF_smulS hS.2.2.1 hS.2.1)

omit hS in
lemma WF_wCc {Cc : SC nIn nSc} (hC : Cc.WF) : (wCc h Xc Cc).WF :=
  WF_clip01C (Calc.WF_sub trivial (WF_normC (SC.WF_sub hX hC)))

lemma WF_wPc : (Sc.wPc h Xc).WF := WF_mul hS.2.2.2.1 (WF_wCc hX h hS.1)
lemma WF_wQc : (Sc.wQc h Xc).WF := WF_mul hS.2.2.2.2.2.1 (WF_wCc hX h (WF_Qc hS))
lemma WF_alphac : (Sc.alphac Xc).WF := SC.WF_ip (SC.WF_sub hX hS.1) hS.2.1
lemma WF_Z0c : (Sc.Z0c Xc).WF := SC.WF_add hS.1 (SC.WF_smulS (WF_alphac hS hX) hS.2.1)

omit hS in
lemma WF_ZCc {Cc a b : SC nIn nSc} (hC : Cc.WF) (ha : a.WF) (hb : b.WF) :
    (ZCc Xc Cc a b).WF :=
  SC.WF_add (SC.WF_add hC (SC.WF_smulS (WF_U continuous_negF
      (SC.WF_ip (SC.WF_sub hX hC) (SC.WF_add ha hb))) ha))
    (SC.WF_smulS (WF_U continuous_posF (SC.WF_ip (SC.WF_sub hX hC) (SC.WF_add ha hb))) hb)

lemma WF_c0c : (Sc.c0c h Xc).WF :=
  Calc.WF_sub (Calc.WF_sub trivial (WF_wPc hS hX h)) (WF_wQc hS hX h)

lemma WF_Tc : (Sc.Tc h Xc).WF :=
  SC.WF_add (SC.WF_add (SC.WF_smulS (WF_c0c hS hX h) hS.2.1)
    (SC.WF_smulS (WF_wPc hS hX h) (SC.WF_add hS.2.2.2.2.1 hS.2.1)))
    (SC.WF_smulS (WF_wQc hS hX h) (SC.WF_add hS.2.1 hS.2.2.2.2.2.2))

lemma WF_Zc : (Sc.Zc h Xc).WF :=
  SC.WF_add (SC.WF_add (SC.WF_smulS (WF_c0c hS hX h) (WF_Z0c hS hX))
    (SC.WF_smulS (WF_wPc hS hX h) (WF_ZCc hX hS.1 hS.2.2.2.2.1 hS.2.1)))
    (SC.WF_smulS (WF_wQc hS hX h) (WF_ZCc hX (WF_Qc hS) hS.2.1 hS.2.2.2.2.2.2))

lemma WF_rc : (Sc.rc h Xc).WF := WF_normC (SC.WF_sub hX (WF_Zc hS hX h))

lemma WF_PhiC (hτ : (0 : ℝ) < τ) : (Sc.PhiC h τ Xc).WF :=
  SC.WF_add (SC.WF_add (SC.WF_smulS (WF_U continuous_fA (WF_rc hS hX h)) (WF_Tc hS hX h))
    (SC.WF_smulS (WF_U (continuous_fW hτ) (WF_rc hS hX h)) (SC.WF_sub (WF_Zc hS hX h) hX)))
    (SC.WF_smulS (WF_U continuous_fB (WF_rc hS hX h)) SC.WF_eC)

lemma WF_parc : (Sc.parc Xc).WF :=
  WF_U continuous_posF (Calc.WF_sub (WF_alphac hS hX)
    (WF_U continuous_posF (Calc.WF_sub (WF_alphac hS hX) hS.2.2.1)))

lemma WF_distc : (Sc.distc Xc).WF :=
  WF_normC (SC.WF_sub hX (SC.WF_add hS.1 (SC.WF_smulS (WF_parc hS hX) hS.2.1)))

end WF

end SegC

end Lemmata.PolyhedralPPAD.Field
