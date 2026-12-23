module

public import Lemmata.TspBounds.TspKit.Family
public import Lemmata.TspBounds.Common.Ball

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Any family step is present in one of the two constant graphs.
The key set in the corresponding ball controls the true shortest path
cost of a short leg, including any tie between cheapest paths. -/
noncomputable section
namespace TspKit.Family
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube)
open FixedHost.Rank.Local (Reads Budget)
variable {I V E : Type} [DecidableEq V] [Fintype E] {Δ B : ℕ} (R : Family I V E Δ B)

def unionRoad := (R.graph (fun _ => false)).join (R.graph (fun _ => true))

lemma union_degree (x) : R.unionRoad.deg (fun _ => 1) x ≤ Δ+Δ := by
  rw [unionRoad,deg_join]
  exact Nat.add_le_add (R.degree _ x) (R.degree _ x)

lemma contained (t : Cube I) :
    ∀ a b d, (R.graph t).links R.fee a b d → b ∈ R.unionRoad.near a := by
  intro a b d h
  obtain ⟨e,he,_⟩ := R.step (t := fun _ => t (R.key a)) h rfl
  cases ht : t (R.key a)
  · rw [ht] at he
    exact near_of_touches (e := .inl e) he
  · rw [ht] at he
    exact near_of_touches (e := .inr e) he

variable [DecidableEq I]

def keys (x : V) (r : ℕ) := (R.unionRoad.ball x r).image R.key

lemma lookup_card (x r) : #(R.keys x r) ≤ cap Δ r :=
  card_image_le.trans (ball_bound R.union_degree x r)

variable [Nonempty V]

lemma leg_local (x z : V) (r : ℕ) (h : ∀ t, R.dist t x z ≤ r) :
    Reads (R.keys x r) (fun t => R.dist t x z) := by
  have cmp (s t : Cube I) (he : ∀ i ∈ R.keys x r, s i = t i) :
      R.dist t x z ≤ R.dist s x z := by
    refine nearby_distance (r := r) (H := R.unionRoad) (x := x) (y := z)
      (R.routes s) (R.routes t) (R.contained s) ?_ (h s)
    intro a ha _ _ hh
    exact R.step hh (he _ (mem_image.mpr ⟨a,ha,rfl⟩))
  exact fun s t he => le_antisymm (cmp t s (fun i hi => (he i hi).symm)) (cmp s t he)

variable [Fintype V] [Fintype I]

lemma tour_budget (C : Tour V) (r : ℕ) (h : ∀ t x, R.dist t x (C.visit x) ≤ r) :
    Budget (cap Δ r) (Fintype.card V * (r:ℝ)) (fun t => C.cost (R.dist t)) := by
  have he (x) : Budget (cap Δ r) (r:ℝ) (fun t => R.dist t x (C.visit x)) := by
    refine Budget.one (R.leg_local _ _ r (fun t => h t x)) (R.lookup_card x r) (by positivity) ?_
    intro s t
    exact (h t x).trans (le_add_of_nonneg_left ((R.routes s).bounds
      (attained (R.routes s) x (C.visit x))).1)
  have := Budget.add univ (fun x t => R.dist t x (C.visit x)) (fun _ => (r:ℝ))
    (fun x _ => he x)
  simpa only [Tour.cost,sum_const,card_univ,nsmul_eq_mul] using this

end TspKit.Family
