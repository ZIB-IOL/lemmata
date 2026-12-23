module

public import Lemmata.TspBounds.TspKit.Locality
public import Lemmata.TspBounds.TspKit.Exit
public import Lemmata.TspBounds.Common.Project

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Add any permitted number of unit leaves. A walk bound survives
projection of arbitrary cyclic listings. A two-factor supplies one
listing with a bounded additive cost on the entire metric cube. -/
noncomputable section
namespace TspKit.Family
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube UniformTo)
open FixedHost.Rank.Local (Budget)

variable {I V E : Type} [DecidableEq V] [Fintype E] {Δ B q : ℕ} (R : Family I V E Δ B)

def padded (q : ℕ) (v : V) (t : Cube I) := Pad.extend (q := q) v (R.dist t)

variable [Nonempty V]

lemma padded_metric (v : V) (t : Cube I) : TspCount.Metric (R.padded q v t) :=
  Pad.metric _ (R.metric t)

lemma padded_integer (v : V) (t : Cube I) (x y : Pad.More V q) :
    ∃ a : ℕ, R.padded q v t x y = a := by
  obtain ⟨a,ha⟩ := Road.integral (Road.attained (R.routes t) (Pad.project v x) (Pad.project v y))
  have fee (z : Pad.More V q) : ∃ b : ℕ, Pad.fee z = b := by
    cases z
    · exact ⟨0,by simp [Pad.fee]⟩
    · exact ⟨1,by simp [Pad.fee]⟩
  obtain ⟨b,hb⟩ := fee x
  obtain ⟨j,hj⟩ := fee y
  unfold padded Pad.extend dist
  rw [ha,hb,hj]
  split
  · exact ⟨a,by simp⟩
  · exact ⟨a+(b+j),by push_cast; rfl⟩

variable [Fintype V] {A H L : ℝ}

theorem hard (v : V) {t : Cube I}
    (h : ∀ m, (R.graph t).Spanning m → H ≤ prices m R.fee)
    (C : Tour (Pad.More V q)) : H ≤ C.cost (R.padded q v t) := by
  let : DecidableEq E := Classical.typeDecidableEq _
  obtain ⟨m,hm,hu⟩ := project_padding (R.routes t) v C
  exact (h m hm).trans hu

variable [DecidableEq I] [Fintype I] [Nontrivial V]

theorem clean (v : V) (t : Cube I)
    (ha : Fintype.card V * (radius Δ B:ℝ) + 2*q ≤ A)
    (m : E → ℕ) (hd : ∀ x, (R.graph t).deg m x = 2)
    (hl : (prices m R.fee:ℝ) + 2*B*#(pieces (R.graph t) m) + 2*q ≤ L) :
    ∃ T : Tour (Pad.More V q),
      Budget (arity Δ B) A (fun s => T.cost (R.padded q v s)) ∧
      (∀ s, T.cost (R.padded q v s) ≤ A) ∧ T.cost (R.padded q v t) ≤ L := by
  obtain ⟨C,hc,hs⟩ := R.select t m hd
  obtain ⟨T,ht⟩ := Pad.order q v C
  have hp (s) : T.cost (R.padded q v s) = C.cost (R.dist s) + 2*q := ht _ (R.metric s)
  refine ⟨T,?_,?_,?_⟩
  · have hb := (R.tour_budget C _ hs).unit (a := 1) (b := -(2*(q:ℝ))) (by norm_num)
    simp only [one_mul,sub_neg_eq_add] at hb
    simp only [hp]
    exact hb.mono (by linarith [Nat.cast_nonneg (α := ℝ) q]) le_rfl (by positivity)
  · intro s
    rw [hp]
    refine le_trans (add_le_add_left ?_ _) ha
    refine (sum_le_sum (s := univ) (fun x _ => hs s x)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  · rw [hp]
    exact (add_le_add_left hc _).trans hl

theorem sample {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {φ : X → Cube I} {ψ : Y → Cube I} {N d : ℕ} {g β γ : ℝ}
    (hs : Fintype.card V + q = N) (ha : 0 < A) (hb : 0 ≤ β)
    (hm : Fintype.card V * (radius Δ B:ℝ) + 2*q ≤ A)
    (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d))
    (hno : ∀ x m, (R.graph (φ x)).Spanning m → g * (A*β) ≤ prices m R.fee)
    (hyes : ∀ y, ∃ m, (∀ x, (R.graph (ψ y)).deg m x = 2) ∧
      (prices m R.fee:ℝ) + 2*B*#(pieces (R.graph (ψ y)) m) + 2*q ≤ A*γ) :
    Sample N d (arity Δ B) g β γ := by
  let v : V := Classical.arbitrary _
  choose m hd hc using hyes
  choose T hB hM hy using fun y => R.clean v (ψ y) hm (m y) (hd y) (hc y)
  refine ⟨I,Pad.More V q,X,Y,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,R.padded q v,T,φ,ψ,A,?_,
    R.padded_metric v,R.padded_integer v,hφ,hψ,ha,hb,hB,hM,fun x => R.hard v (hno x),hy⟩
  rw [Fintype.card_sum,Fintype.card_fin,hs]

end TspKit.Family
