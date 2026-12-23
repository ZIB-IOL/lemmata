module

public import Lemmata.TspBounds.TspKit.PrismMixture
public import Lemmata.TspBounds.TspKit.DirectedForm

@[expose] public section

namespace Lemmata.TspBounds

/-! Conservative knot costs in binary units. Both logarithm tables
and the 40 prices are checked against the exact formulas. -/
noncomputable section
namespace Prism.Chart
open TspKit.Directed TspKit.PacketLog Real
open Tensor.Pack (A C T U yy bb gamma affT affC constantTerm surcharge)
open Tensor.Pack.Quad (priceTable line due g₀ gT gC margin)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def tx : A → ℕ := ![0,653040428243,1530967947257,2411665987272,3604978592894,4834235032856,6422874531512,10991052754405]
def cx : C → ℕ := ![0,1140353491247,2948270882113,4406800533412,6272698659007]
def bill : A → C → ℤ := ![
  ![767202568387,736445306031,708634935223,699374863658,699022113848],
  ![630889833234,595280104817,561270950305,548158074687,544088422166],
  ![479268197689,437997017570,396471767287,378513634484,369635068006],
  ![358498471867,312547742670,264565846226,242281033877,228963098283],
  ![235235608309,184403535595,129435093008,102282208902,83788242219],
  ![145175316486,90765606668,30499956981,-482407576,-23192936919],
  ![67168593157,9720223744,-55171635416,-89602411561,-116225850442],
  ![-33995326867,-95112384644,-165761228895,-204632472836,-236469019103]]

def denom : ℕ := 128*4398046511104
lemma checkT : ∀ i, 0 < yy i ∧
    (100000^2 + yy i ^ 2)*base denom^128 ≤
      (2*100000*yy i)*part denom (tx i)^128 := by decide +kernel
lemma checkC : ∀ j, (100000^2)*base denom^128 ≤
      (100000^2-bb j ^ 2)*part denom (cx j)^128 := by decide +kernel
lemma checkP : ∀ i : A, ∀ j : C,
    Q * (180*((affT i:ℤ)+affC j-constantTerm)+surcharge i j) ≤
      bill i j * (180*gamma) := by decide +kernel

lemma exp_test {a b t : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ht : b * base denom^128 ≤ a * part denom t^128) :
    -(t:ℝ) ≤ Q*log ((a:ℝ)/b) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr ha
  have hq := Nat.cast_pos (α := ℝ) |>.mpr hb
  have he := exp_part denom t (by norm_num [denom])
  have hs : 0 < (base denom:ℝ) := by unfold base denom;push_cast;positivity
  have hh : (b:ℝ)/a ≤ ((part denom t:ℝ)/(base denom:ℝ))^128 := by
    rw [div_pow,div_le_div_iff₀ hp (pow_pos hs _),mul_comm _ (a:ℝ)]
    exact_mod_cast ht
  have hu : log ((b:ℝ)/a) ≤ (t:ℝ)/Q := by
    rw [log_le_iff_le_exp (by positivity)]
    refine hh.trans ((pow_le_pow_left₀ (by positivity) he 128).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num [denom,Q]
    ring
  rw [log_div hq.ne' hp.ne',le_div_iff₀ Qpos] at hu
  rw [log_div hp.ne' hq.ne']
  linarith only [hu]

def X (i : A) := TspKit.LogChord.inside (T i)
def Y (j : C) := TspKit.LogChord.outside (U j)
lemma X_pos (i) : 0 < X i := by
  have hp := (checkT i).1
  unfold X TspKit.LogChord.inside T
  positivity
lemma Y_pos (j) : 0 < Y j := by
  have h := (Nat.cast_lt (α := ℝ)).mpr (Tensor.Pack.bb_le j)
  have he : (bb j:ℝ) < 100000 := by exact_mod_cast h
  have hp := Nat.cast_nonneg (α := ℝ) (bb j)
  unfold Y TspKit.LogChord.outside U
  nlinarith only [mul_pos (sub_pos.mpr he) (by linarith : 0 < 100000+(bb j:ℝ))]

lemma tx_le (i) : -(tx i:ℝ) ≤ Q*log (2*X i) := by
  obtain ⟨hl,hu⟩ := checkT i
  have he := exp_test (by positivity) (by positivity) hu
  push_cast at he
  rw [show 2*X i = 2*100000*yy i / (100000^2+(yy i:ℝ)^2) by
    unfold X TspKit.LogChord.inside T; field_simp]
  norm_num;exact he

lemma cx_le (j) : -(cx j:ℝ) ≤ Q*log (Y j) := by
  have hu := Tensor.Pack.bb_le j
  have hh : bb j ^ 2 < 100000^2 := by gcongr
  have he := exp_test (Nat.sub_pos_of_lt hh) (by norm_num) (checkC j)
  rw [Nat.cast_sub hh.le] at he
  push_cast at he
  rw [show Y j = (100000^2-(bb j:ℝ)^2) / 100000^2 by
    unfold Y TspKit.LogChord.outside U;ring]
  norm_num;exact he

lemma bill_le (v : A × C) :
    Q * (priceTable v - Tensor.Pack.Quad.margin) ≤ bill v.1 v.2 := by
  have h := (Int.cast_le (R := ℝ)).mpr (checkP v.1 v.2)
  push_cast only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] at h
  simp only [priceTable,line,g₀,gT,gC,due,gamma,Nat.cast_ofNat] at h ⊢
  linarith only [h]

end Prism.Chart
