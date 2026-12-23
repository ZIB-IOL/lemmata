module

public import Lemmata.TspBounds.TspKit.Family
public import Lemmata.TspBounds.TspKit.Charge

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Flipping a twist changes only the rail destination. One new rail
and the second arm give a uniform comparison path. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Point Segment Street tip bars)
open FixedHost.Rank (Cube)
variable {I J E F : Type} {k half : ℕ}

structure Within (k half : ℕ) (D : Device) : Prop where
  step : 0 < D.step
  rail : 0 < D.rail
  bypass : D.rail + (k+1)*D.step ≤ 4*half

lemma fare_bounds {D : J → Device} (hp : 0 < half) (hd : ∀ i, Within k half (D i))
    (e : Street k J E F) : 0 < fare half D e ∧ fare half D e ≤ 4*half := by
  rcases e with e|e|e|e
  · have hh := hd e.1.1
    have := hh.bypass
    rw [add_mul,one_mul] at this
    exact ⟨hh.step,show (D e.1.1).step ≤ 4*half by omega⟩
  · have hh := hd e.1
    have := hh.bypass
    exact ⟨hh.rail,show (D e.1).rail ≤ 4*half by omega⟩
  · change 0 < 2*half ∧ 2*half ≤ 4*half
    omega
  · exact ⟨by change 0 < 4*half; omega,le_rfl⟩

lemma same_step {G : Road (Pin J) E} {H : Road (Pin J) F} {s t : J → Bool}
    {w : Street k J E F → ℕ} {a b d} (he : (net k G H s).links w a b d)
    (ht : s a.1.1 = t a.1.1) : (net k G H t).links w a b d := by
  obtain ⟨e,he,rfl⟩ := he
  refine ⟨e,?_,rfl⟩
  rcases e with e|⟨i,d⟩|e|e
  · exact he
  · rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> change s i = t i at ht <;>
      simp only [Touches,net,join,Sum.elim_inl,Sum.elim_inr,bars,ht] <;> tauto
  · exact he
  · exact he

variable {G : Road (Pin J) E} {H : Road (Pin J) F} {D : J → Device} {t : J → Bool}

lemma along (h : Routes ((net k G H t).links (fare half D))) (i : J) (b d : Bool) :
    (net k G H t).distance (fare half D) (tip k true (i,b)) (tip k true (i,d)) ≤
      (((k+1)*(D i).step:ℕ):ℝ) := by
  let g (j : Fin (k+2)) : Point k J := ((i,true),j)
  let M := (net k G H t).distance (fare half D)
  have he (j : Fin (k+1)) : M (g j.castSucc) (g j.succ) ≤ (D i).step :=
    Road.direct h (.inl ((i,true),j))
  have hm : Metric M := h.metric
  have ha (j : Fin (k+2)) : M (g 0) (g j) ≤ (j.val:ℝ)*(D i).step := by
    induction j using Fin.induction with
    | zero => rw [hm.self]; simp
    | succ j ih =>
      refine le_trans (hm.triangle _ (g j.castSucc) _) ?_
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc,add_mul,one_mul]
        using add_le_add ih (he j)
  have hh : M (tip k true (i,false)) (tip k true (i,true)) ≤
      (((k+1)*(D i).step:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact ha (Fin.last (k+1))
  change M _ _ ≤ _
  cases b <;> cases d
  · rw [hm.self]; positivity
  · exact hh
  · rw [hm.symm]; exact hh
  · rw [hm.self]; positivity

lemma across (hp : 0 < half) (hd : ∀ i, Within k half (D i))
    (h : Routes ((net k G H t).links (fare half D))) (s : J → Bool)
    (e : Street k J E F) :
    (net k G H t).distance (fare half D) ((net k G H s).src e) ((net k G H s).dst e)
      ≤ ((4*half:ℕ):ℝ) := by
  have hu (e) := (Road.direct h e).trans (Nat.cast_le.mpr (fare_bounds hp hd e).2)
  rcases e with e|⟨i,d⟩|e|e
  · exact hu (.inl e)
  · refine le_trans (h.metric.triangle _ (tip k true (i,d ^^ t i)) _) ?_
    refine le_trans (add_le_add (Road.direct h (.inr (.inl (i,d)))) (along h i _ (d ^^ s i))) ?_
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (hd i).bypass
  · exact hu (.inr (.inr (.inl e)))
  · exact hu (.inr (.inr (.inr e)))

def from_network [DecidableEq J] [Fintype J] [Nonempty J] [Fintype E] [Fintype F]
    (G : Road (Pin J) E) (H : Road (Pin J) F) (D : J → Device)
    (hp : 0 < half) (hd : ∀ i, Within k half (D i))
    (key : J → I) (state : Cube I → J → Bool)
    (hs : ∀ s t i, s (key i) = t (key i) → state s i = state t i)
    (hl : ∀ t, (net k G H (state t)).Linked (fun _ => 1))
    (hm : ∀ t x, (net k G H (state t)).deg (fun _ => 1) x ≤ 4) :
    Family I (Point k J) (Street k J E F) 4 (4*half) where
  graph t := net k G H (state t)
  fee := fare half D
  key x := key x.1.1
  positive e := (fare_bounds hp hd e).1
  linked := hl
  degree := hm
  step := fun he ht => same_step he (hs _ _ _ ht)
  across s t := across hp hd (Road.routes (hl t) (fun e => (fare_bounds hp hd e).1)) (state s)

end TspKit
