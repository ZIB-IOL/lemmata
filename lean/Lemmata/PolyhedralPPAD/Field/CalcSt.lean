module

public import Lemmata.PolyhedralPPAD.Logical.CalcLib
public import Lemmata.PolyhedralPPAD.Field.State

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Calculations on states

A state `(x, y, t)` is computed by three calculations: two arrays and one broadcast scalar
(`SC`). `SC.Ev V W` says that `V` evaluates to the state `W`. The operations needed for the
field (sums, rational and computed scalar multiples, the inner product, norms) come with
exact evaluation lemmas under sup-norm bounds (`SB`). Nothing here depends on `m`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Field

open Lemmata.PolyhedralPPAD.Logical Lemmata.PolyhedralPPAD.Logical.Calc

variable {m : ℕ}

/-! ### Sup-norm bounds on states -/

/-- All entries of `W` are at most `b` in absolute value. -/
def SB (W : St m) (b : ℝ) : Prop := (∀ i, |W.x i| ≤ b) ∧ (∀ i, |W.y i| ≤ b) ∧ |W.t| ≤ b

lemma SB.nonneg {W : St m} {b : ℝ} (h : SB W b) : 0 ≤ b := (abs_nonneg _).trans h.2.2

lemma SB.mono {W : St m} {a b : ℝ} (h : SB W a) (hab : a ≤ b) : SB W b :=
  ⟨fun i => (h.1 i).trans hab, fun i => (h.2.1 i).trans hab, h.2.2.trans hab⟩

lemma SB.add {V W : St m} {a b : ℝ} (hV : SB V a) (hW : SB W b) : SB (V + W) (a + b) :=
  ⟨fun i => by simp only [add_x, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hV.1 i) (hW.1 i)),
   fun i => by simp only [add_y, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add (hV.2.1 i) (hW.2.1 i)),
   by simp only [add_t]; exact (abs_add_le _ _).trans (add_le_add hV.2.2 hW.2.2)⟩

lemma SB.neg {V : St m} {a : ℝ} (hV : SB V a) : SB (-V) a :=
  ⟨fun i => by simpa using hV.1 i, fun i => by simpa using hV.2.1 i, by simpa using hV.2.2⟩

lemma SB.sub {V W : St m} {a b : ℝ} (hV : SB V a) (hW : SB W b) : SB (V - W) (a + b) := by
  rw [sub_eq_add_neg]; exact hV.add hW.neg

lemma SB.smul {V : St m} {a c k : ℝ} (hV : SB V a) (hc : |c| ≤ k) : SB (c • V) (k * a) := by
  have ha := hV.nonneg
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · simp only [smul_x, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul hc (hV.1 i) (abs_nonneg _) ((abs_nonneg _).trans hc)
  · simp only [smul_y, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul hc (hV.2.1 i) (abs_nonneg _) ((abs_nonneg _).trans hc)
  · simp only [smul_t, abs_mul]
    exact mul_le_mul hc hV.2.2 (abs_nonneg _) ((abs_nonneg _).trans hc)

lemma SB_e : SB (e : St m) 1 := ⟨fun i => by simp, fun i => by simp, by simp⟩

lemma SB_zero : SB (0 : St m) 0 := ⟨fun i => by simp, fun i => by simp, by simp⟩

lemma SB_mk {x y : Fin m → ℝ} {t b : ℝ} (hx : ∀ i, |x i| ≤ b) (hy : ∀ i, |y i| ≤ b)
    (ht : |t| ≤ b) : SB (mk x y t) b := ⟨hx, hy, ht⟩

lemma ndot_eq_avg (f g : Fin m → ℝ) : ndot f g = Logical.avg (fun i => f i * g i) := by
  unfold ndot dot Logical.avg; rw [Fintype.card_fin]

lemma abs_ndot_le {f g : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |ndot f g| ≤ a * b := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [ndot, dot]; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold ndot dot
  rw [Fintype.card_fin, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  calc |∑ i, f i * g i| ≤ ∑ i, |f i * g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, a * b := sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ha
    _ = a * b * m := by simp [mul_comm]

/-- `|⟨V, W⟩| ≤ 3ab`. -/
lemma abs_inner_le {V W : St m} {a b : ℝ} (hV : SB V a) (hW : SB W b) :
    |(inner ℝ V W : ℝ)| ≤ 3 * (a * b) := by
  have ha := hV.nonneg; have hb := hW.nonneg
  rw [inner_def]
  have h1 := abs_ndot_le ha hb hV.1 hW.1
  have h2 := abs_ndot_le ha hb hV.2.1 hW.2.1
  have h3 : |V.t * W.t| ≤ a * b := by
    rw [abs_mul]; exact mul_le_mul hV.2.2 hW.2.2 (abs_nonneg _) ha
  calc |ndot V.x W.x + ndot V.y W.y + V.t * W.t|
      ≤ |ndot V.x W.x| + |ndot V.y W.y| + |V.t * W.t| := abs_add_three _ _ _
    _ ≤ 3 * (a * b) := by linarith

lemma norm_le_of_SB {V : St m} {a : ℝ} (hV : SB V a) : ‖V‖ ≤ 2 * a := by
  have ha := hV.nonneg
  have h := abs_inner_le hV hV
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg V]

/-! ### State calculations -/

variable {nIn nSc : ℕ}

/-- A state computed by two array calculations and a broadcast scalar calculation. -/
structure SC (nIn nSc : ℕ) where
  x : Calc nIn nSc
  y : Calc nIn nSc
  t : Calc nIn nSc

namespace SC

def WF (V : SC nIn nSc) : Prop := V.x.WF ∧ V.y.WF ∧ V.t.WF

section
variable (u : Fin nIn → Fin m → ℝ) (σ : Fin nSc → ℝ)

/-- `V` evaluates to the state `W`. -/
def Ev (V : SC nIn nSc) (W : St m) : Prop :=
  Calc.Ev u σ V.x W.x ∧ Calc.Ev u σ V.y W.y ∧ Calc.Ev u σ V.t (fun _ => W.t)
end

def add (V W : SC nIn nSc) : SC nIn nSc := ⟨Calc.add V.x W.x, Calc.add V.y W.y, Calc.add V.t W.t⟩
def sub (V W : SC nIn nSc) : SC nIn nSc := ⟨Calc.sub V.x W.x, Calc.sub V.y W.y, Calc.sub V.t W.t⟩
def smulQ (q : ℚ) (V : SC nIn nSc) : SC nIn nSc := ⟨Calc.smul q V.x, Calc.smul q V.y, Calc.smul q V.t⟩
/-- Multiplication by a computed scalar. -/
def smulS (s : Calc nIn nSc) (V : SC nIn nSc) : SC nIn nSc :=
  ⟨Calc.mul s V.x, Calc.mul s V.y, Calc.mul s V.t⟩
/-- The inner product, a broadcast scalar. -/
def ip (V W : SC nIn nSc) : Calc nIn nSc :=
  Calc.add (Calc.add (Calc.avg (Calc.mul V.x W.x)) (Calc.avg (Calc.mul V.y W.y))) (Calc.mul V.t W.t)
def eC : SC nIn nSc := ⟨Calc.cst 0, Calc.cst 0, Calc.cst 1⟩
def mk3 (x y t : Calc nIn nSc) : SC nIn nSc := ⟨x, y, t⟩

lemma WF_add {V W : SC nIn nSc} (hV : V.WF) (hW : W.WF) : (add V W).WF :=
  ⟨⟨hV.1, hW.1⟩, ⟨hV.2.1, hW.2.1⟩, ⟨hV.2.2, hW.2.2⟩⟩
lemma WF_sub {V W : SC nIn nSc} (hV : V.WF) (hW : W.WF) : (sub V W).WF :=
  ⟨Calc.WF_sub hV.1 hW.1, Calc.WF_sub hV.2.1 hW.2.1, Calc.WF_sub hV.2.2 hW.2.2⟩
lemma WF_smulQ (q : ℚ) {V : SC nIn nSc} (hV : V.WF) : (smulQ q V).WF := hV
lemma WF_smulS {s : Calc nIn nSc} {V : SC nIn nSc} (hs : s.WF) (hV : V.WF) : (smulS s V).WF :=
  ⟨WF_mul hs hV.1, WF_mul hs hV.2.1, WF_mul hs hV.2.2⟩
lemma WF_ip {V W : SC nIn nSc} (hV : V.WF) (hW : W.WF) : (ip V W).WF :=
  ⟨⟨WF_mul hV.1 hW.1, WF_mul hV.2.1 hW.2.1⟩, WF_mul hV.2.2 hW.2.2⟩
lemma WF_eC : (eC : SC nIn nSc).WF := ⟨trivial, trivial, trivial⟩

variable {u : Fin nIn → Fin m → ℝ} {σ : Fin nSc → ℝ}

lemma ev_add {V W : SC nIn nSc} {A B : St m} (hV : V.Ev u σ A) (hW : W.Ev u σ B) :
    (add V W).Ev u σ (A + B) :=
  ⟨Calc.ev_add hV.1 hW.1, Calc.ev_add hV.2.1 hW.2.1, Calc.ev_add hV.2.2 hW.2.2⟩

lemma ev_sub {V W : SC nIn nSc} {A B : St m} (hV : V.Ev u σ A) (hW : W.Ev u σ B) :
    (sub V W).Ev u σ (A - B) :=
  ⟨Calc.ev_sub hV.1 hW.1, Calc.ev_sub hV.2.1 hW.2.1, Calc.ev_sub hV.2.2 hW.2.2⟩

lemma ev_smulQ (q : ℚ) {V : SC nIn nSc} {A : St m} (hV : V.Ev u σ A) :
    (smulQ q V).Ev u σ ((q : ℝ) • A) :=
  ⟨Calc.ev_smul q hV.1, Calc.ev_smul q hV.2.1, Calc.ev_smul q hV.2.2⟩

lemma ev_smulS {s : Calc nIn nSc} {c : ℝ} {V : SC nIn nSc} {A : St m} {a : ℝ}
    (hs : Calc.Ev u σ s (fun _ => c)) (hV : V.Ev u σ A) (hA : SB A a) (hb : |c| + a ≤ BIG) :
    (smulS s V).Ev u σ (c • A) :=
  ⟨(Calc.ev_mul hs hV.1 fun i => by linarith [hA.1 i]).congr rfl,
   (Calc.ev_mul hs hV.2.1 fun i => by linarith [hA.2.1 i]).congr rfl,
   (Calc.ev_mul hs hV.2.2 fun _ => by linarith [hA.2.2]).congr rfl⟩

lemma ev_ip {V W : SC nIn nSc} {A B : St m} {a b : ℝ} (hV : V.Ev u σ A) (hW : W.Ev u σ B)
    (hA : SB A a) (hB : SB B b) (hab : a + b ≤ BIG) :
    Calc.Ev u σ (ip V W) (fun _ => (inner ℝ A B : ℝ)) := by
  have h1 := Calc.ev_avg (Calc.ev_mul hV.1 hW.1 fun i => by linarith [hA.1 i, hB.1 i])
  have h2 := Calc.ev_avg (Calc.ev_mul hV.2.1 hW.2.1 fun i => by linarith [hA.2.1 i, hB.2.1 i])
  have h3 := Calc.ev_mul hV.2.2 hW.2.2 fun _ => by linarith [hA.2.2, hB.2.2]
  refine (Calc.ev_add (Calc.ev_add h1 h2) h3).congr ?_
  funext i; rw [inner_def, ndot_eq_avg, ndot_eq_avg]

lemma ev_eC : (eC : SC nIn nSc).Ev u σ e :=
  ⟨(Calc.ev_cst 0).congr (by funext; simp), (Calc.ev_cst 0).congr (by funext; simp),
   (Calc.ev_cst 1).congr (by funext; simp)⟩

lemma ev_mk3 {x y t : Calc nIn nSc} {fx fy : Fin m → ℝ} {ft : ℝ} (hx : Calc.Ev u σ x fx)
    (hy : Calc.Ev u σ y fy) (ht : Calc.Ev u σ t (fun _ => ft)) : (mk3 x y t).Ev u σ (Field.mk fx fy ft) :=
  ⟨hx, hy, ht⟩

end SC

end Lemmata.PolyhedralPPAD.Field
