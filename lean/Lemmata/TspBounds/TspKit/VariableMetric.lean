module

public import Lemmata.TspBounds.TspKit.VariableCharge
public import Lemmata.TspBounds.TspKit.Bypass
public import Lemmata.TspBounds.TspKit.CleanPrice

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A bounded-price instance with variable check half-prices is an
integer metric family. The price of a fitted clean factor only uses
the sum of the two half-prices per device. -/
noncomputable section
namespace TspKit.Tariff
open Finset TspCount TspCount.Road
open Weave (End Segment Street Point tip counts bars total total_sum)
open FixedHost.Rank (Cube)
variable {I J E F : Type} {S u : ℕ}
    {G : Road (Pin J) E} {H : Road (Pin J) F}
    {P : J → Tariff} {R : J → ℕ} {t : J → Bool}

structure Bounds (S u : ℕ) (H : Road (Pin J) F) (P : J → Tariff) (R : J → ℕ) : Prop where
  pos : 0 < S*u
  arm : ∀ i, 0 < (P i).arm
  rail : ∀ i, 0 < R i
  bypass : ∀ i, R i + (S+2)*(P i).arm ≤ S*(4*u)
  exterior : ∀ e, 0 < S*edgePrice H P e ∧ S*edgePrice H P e ≤ S*(4*u)

lemma Bounds.fees (hb : Bounds S u H P R) (e : Street (S+1) J E F) :
    0 < fee S u H P R e ∧ fee S u H P R e ≤ S*(4*u) := by
  rcases e with e|e|e|e
  · have := hb.bypass e.1.1
    rw [add_mul] at this
    exact ⟨hb.arm _,show (P e.1.1).arm ≤ S*(4*u) by omega⟩
  · have := hb.bypass e.1
    exact ⟨hb.rail _,show R e.1 ≤ S*(4*u) by omega⟩
  · have := hb.pos
    change 0 < S*(2*u) ∧ S*(2*u) ≤ S*(4*u)
    rw [mul_left_comm S 2,mul_left_comm S 4]
    omega
  exact hb.exterior e

lemma behind (h : Routes ((net (S+1) G H t).links (fee S u H P R)))
    (i : J) (b d : Bool) :
    (net (S+1) G H t).distance (fee S u H P R)
      (tip (S+1) true (i,b)) (tip (S+1) true (i,d)) ≤ (((S+2)*(P i).arm:ℕ):ℝ) := by
  let g (j : Fin (S+1+2)) : Point (S+1) J := ((i,true),j)
  let M := (net (S+1) G H t).distance (fee S u H P R)
  have he (j : Fin (S+1+1)) : M (g j.castSucc) (g j.succ) ≤ (P i).arm :=
    Road.direct h (.inl ((i,true),j))
  have hm : Metric M := h.metric
  have ha (j : Fin (S+1+2)) : M (g 0) (g j) ≤ (j.val:ℝ)*(P i).arm := by
    induction j using Fin.induction with
    | zero => rw [hm.self]; simp
    | succ j ih =>
      refine le_trans (hm.triangle _ (g j.castSucc) _) ?_
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc,add_mul,one_mul]
        using add_le_add ih (he j)
  have hh : M (tip (S+1) true (i,false)) (tip (S+1) true (i,true)) ≤
      (((S+2)*(P i).arm:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact ha (Fin.last (S+1+1))
  change M _ _ ≤ _
  cases b <;> cases d
  · rw [hm.self]; positivity
  · exact hh
  · rw [hm.symm]; exact hh
  · rw [hm.self]; positivity

lemma Bounds.across (hb : Bounds S u H P R)
    (h : Routes ((net (S+1) G H t).links (fee S u H P R))) (s : J → Bool)
    (e : Street (S+1) J E F) :
    (net (S+1) G H t).distance (fee S u H P R)
      ((net (S+1) G H s).src e) ((net (S+1) G H s).dst e) ≤ ((S*(4*u):ℕ):ℝ) := by
  have hu (e) := (Road.direct h e).trans (Nat.cast_le.mpr (hb.fees e).2)
  rcases e with e|⟨i,d⟩|e|e
  · exact hu (.inl e)
  · refine le_trans (h.metric.triangle _ (tip (S+1) true (i,d ^^ t i)) _) ?_
    refine le_trans (add_le_add (Road.direct h (.inr (.inl (i,d)))) (behind h i _ (d ^^ s i))) ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (hb.bypass i)
  · exact hu (.inr (.inr (.inl e)))
  exact hu (.inr (.inr (.inr e)))

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]

def family [Nonempty J] (hb : Bounds S u H P R)
    (key : J → I) (state : Cube I → J → Bool)
    (hs : ∀ s t i, s (key i) = t (key i) → state s i = state t i)
    (hl : ∀ t, (net (S+1) G H (state t)).Linked (fun _ => 1))
    (hm : ∀ t x, (net (S+1) G H (state t)).deg (fun _ => 1) x ≤ 4) :
    Family I (Point (S+1) J) (Street (S+1) J E F) 4 (S*(4*u)) where
  graph t := net (S+1) G H (state t)
  fee := fee S u H P R
  key x := key x.1.1
  positive e := (hb.fees e).1
  linked := hl
  degree := hm
  step := fun he ht => same_step he (hs _ _ _ ht)
  across s t := hb.across (Road.routes (hl t) (fun e => (hb.fees e).1)) (state s)

variable {m : E → ℕ} {p : F → ℕ} {v : Phase J}

lemma fittings (h : Fits G H t v m p)
    (hl : ∀ e, rate P (G.src e) + rate P (G.dst e) = 2*u) :
    (∑ e, m e)*(2*u) + ∑ e, p e * edgePrice H P e =
      ∑ i, ((P i).firstHalf + (P i).secondHalf) := by
  have ht := G.deg_test m (rate P)
  simp only [hl,← sum_mul] at ht
  simp only [edgePrice]
  rw [← ht,← H.deg_test,← sum_add_distrib]
  simp only [← add_mul,h.exterior]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,rate,Bool.false_eq_true,ite_true,ite_false,live]
  cases v i false <;> cases v i true <;> simp <;> ring

def face (S : ℕ) (P : Tariff) (r : ℕ) :=
  2*(S+2)*P.arm+r+S*(P.firstHalf+P.secondHalf)

theorem clean (h : Fits G H t v m p)
    (hl : ∀ e, rate P (G.src e) + rate P (G.dst e) = 2*u)
    (S : ℕ) (R : J → ℕ) :
    prices (factor (S+1) v m p) (fee S u H P R) = ∑ i, face S (P i) (R i) := by
  have ha := steps_price (S+1) (parts P)
  simp only [parts] at ha
  have hr := rails_paid (fun i => (⟨0,R i,false⟩ : Device)) (bar v)
  simp only [bars_total,one_mul] at hr
  simp only [prices,Fintype.sum_sum_type,factor,counts,fee,Sum.elim_inl,Sum.elim_inr,one_mul,
    face,sum_add_distrib,← sum_mul,← mul_sum,
    show ∀ e, p e * (S*edgePrice H P e) = S * (p e*edgePrice H P e) from
      fun _ => Nat.mul_left_comm _ _ _]
  have hf := fittings h hl
  rw [sum_add_distrib] at hf
  rw [← hf,ha,← hr,← mul_sum]
  ring

end TspKit.Tariff
