module

public import Lemmata.TspBounds.TspKit.Pieces
public import Lemmata.TspBounds.Common.Weighted
public import Lemmata.TspBounds.Common.Merge
public import Lemmata.BoundedIndependence.FixedHost.Local.Additive

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A bounded-degree family of integer-weighted roads on a cube.
The same tour is evaluated under every metric. The comparison bound
across inputs is required only on single edges of each road. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road TspCount.Merge
open FixedHost.Rank (Cube)

def radius (Δ B : ℕ) := (2*Δ+2)*B
def cap (Δ r : ℕ) := (2*(Δ+Δ)+1)^r
def arity (Δ B : ℕ) := cap Δ (radius Δ B)

structure Family (I V E : Type) [DecidableEq V] [Fintype E] (Δ B : ℕ) where
  graph : Cube I → Road V E
  fee : E → ℕ
  key : V → I
  positive : ∀ e, 0 < fee e
  linked : ∀ t, (graph t).Linked (fun _ => 1)
  degree : ∀ t x, (graph t).deg (fun _ => 1) x ≤ Δ
  step : ∀ {s t a b d}, (graph s).links fee a b d →
    s (key a) = t (key a) → (graph t).links fee a b d
  across : ∀ s t e, (graph t).distance fee ((graph s).src e) ((graph s).dst e) ≤ B

namespace Family
variable {I V E : Type} [DecidableEq V] [Fintype E] {Δ B : ℕ} (R : Family I V E Δ B)

def dist (t : Cube I) := (R.graph t).distance R.fee

variable [Nonempty V]

lemma routes (t : Cube I) : Routes ((R.graph t).links R.fee) :=
  Road.routes (R.linked t) R.positive

lemma metric (t : Cube I) : TspCount.Metric (R.dist t) := (R.routes t).metric

lemma direct (t : Cube I) (e : E) :
    R.dist t ((R.graph t).src e) ((R.graph t).dst e) ≤ R.fee e :=
  Road.direct (R.routes t) e

variable [Fintype V]

theorem select (t : Cube I) (q : E → ℕ) (h : ∀ x, (R.graph t).deg q x = 2) :
    ∃ C : Tour V, C.cost (R.dist t) ≤ (prices q R.fee:ℝ) + 2 * B * #(pieces (R.graph t) q) ∧
      ∀ s x, R.dist s x (C.visit x) ≤ radius Δ B := by
  obtain ⟨p⟩ := orient h
  obtain ⟨C,hc,hs⟩ := merge (R.metric t) (Nat.cast_nonneg B) (R.across t t)
    (R.linked t) (R.degree t) (orientation_short p)
  refine ⟨C,hc.trans ?_,?_⟩
  · have hb := orientation_value p (R.metric t) (R.direct t)
    have hn : number p.visit = #(pieces (R.graph t) q) := by
      rw [number,orientation_cells,pieces]
    rw [potential,hn]
    exact add_le_add_left hb _
  · intro s x
    have hh := hs (R.dist s) B (R.metric s) (Nat.cast_nonneg B) (R.across t s) x
    refine hh.trans_eq ?_
    unfold radius
    rw [Nat.cast_mul,mul_comm]

end Family
end TspKit
