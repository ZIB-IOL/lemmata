module

public import Lemmata.TspBounds.TspKit.PrismRebate

@[expose] public section

namespace Lemmata.TspBounds

/-! A pair of coordinate bounds for the distinguished negative column.
One finite test covers every real slope. -/
namespace Prism.Tensor.Pack.Quad.Rebate
open TspKit Finset FiniteCheck Bernstein
set_option maxHeartbeats 1300000

def bottom : ℕ := 0x93c308109cc9bc70a560b6b0b273d800bbfcda00a6b51240af58cd60b7e424e0c44dfb60cdd6fd60b5828c60bed356a0c72865c0d3923c40dc83de80c6f725c0d047f000d92cd1e0e53123b0edc66a70dea21ce0e7d129a0f0da4000fcd4b5d10569fc90f4feda90fde34f9105e4908111b666511ae07b710faacb1116e1b3511e49eb012a1a8b013344a02124d6cc312c3cafa133a4e7513f758751489f9c7
def top : ℕ := 0xa5dcc710ad0be4d0b4741c80c044bc80c96ed1a0b4053900bb3456c0c29c8e70ce6d2e70d7974390c054bde0c783dba0ceec1350dabcb350e3e6c870cf14ed80d6440b40de5fba80eb8627d0f54cd870e405e460ed44aa10f64c59710372c6c10d0a70b0fac2f44102c272c10bca222118f08f7122971de116738ad11d3928312514ae81323421113c6903512e74f9e135627a713d42e6c149acbd4153cbb52

def atPair (z i j : ℕ) :=
  Nat.add (coord z 0 i) (coord z 0 (Nat.add 8 j))
def betweenPair (z i j : ℕ) :=
  Nat.ble (entry 5 i j bottom) (atPair z i j) &&
    Nat.ble (atPair z i j) (entry 5 i j top)
def negative (z : ℕ) :=
  (!positive z 0) && (every 8 fun i => every 5 fun j => betweenPair z i j)
def direction (D : Data) (x : ℕ) := every 15 fun y => negative (D.v x y)
def Confirmed (D : Data) := Holds 0 792 (direction D)

noncomputable section
def ordinate (n : ℕ) := ((n:ℝ)-2*center)/S
def edge (z : ℕ) (v : A × C) := ordinate (entry 5 v.1 v.2 z)
def offset (t : ℝ) (v : A × C) :=
  t^2/2 + (-t)*edge (if 0 ≤ t then bottom else top) v

lemma ordinate_mono {i j : ℕ} (h : i ≤ j) : ordinate i ≤ ordinate j :=
  div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr h) le_rfl) (by positivity)

lemma exact_column (z : ℕ) (v : A × C) :
    coupled z 0 v = ordinate (atPair z v.1 v.2) := by
  simp only [coupled,leftV,rightV,component,ordinate,atPair,Nat.add_eq,Nat.cast_add,
    Fin.val_zero]
  ring

theorem supports {D} (ok : Confirmed D) (t : ℝ) : Supports D (offset t) := by
  intro x y
  have hn : negative (D.v x y) = true := atFin (TspKit.FiniteCheck.finish ok x) y
  rw [negative,Bool.and_eq_true,Bool.not_eq_true'] at hn
  refine ⟨0,hn.1,t,fun v => ?_⟩
  have hy : betweenPair (D.v x y) v.1 v.2 = true := atFin (atFin hn.2 v.1) v.2
  rw [betweenPair,Bool.and_eq_true] at hy
  rw [offset,exact_column]
  apply add_le_add le_rfl
  by_cases ht : 0 ≤ t
  · simp only [ht,ite_true]
    exact mul_le_mul_of_nonpos_left (ordinate_mono (Nat.ble_eq.mp hy.1)) (neg_nonpos.mpr ht)
  simp only [ht,ite_false]
  exact mul_le_mul_of_nonneg_left (ordinate_mono (Nat.ble_eq.mp hy.2))
    (neg_nonneg.mpr (le_of_not_ge ht))

end
end Prism.Tensor.Pack.Quad.Rebate
