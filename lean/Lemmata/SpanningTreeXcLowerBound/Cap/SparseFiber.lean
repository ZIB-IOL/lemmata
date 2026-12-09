module

public import Lemmata.SpanningTreeXcLowerBound.Cap.ConditionalMask
public import Lemmata.SpanningTreeXcLowerBound.Cap.DenseLink
-- As in `SpanningTreeSymmetricEF.GraphBridge`: supplemental import that permits kernel-checked
-- unfolding of `subtourSlack`/`edgeValue`; the public dependencies are the modules above.
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeMinSplit Lemmata.SpanningTreeXcLowerBound Finset
open Lemmata.ExtendedFormulations (NonnegativeFactorization nonnegativeRank nonnegativeRank_le le_nonnegativeRank)
open scoped Classical
noncomputable section

variable {n : ℕ}
def groundG (o : Fin n → GX) := onSet fun i => (o i).1
def groundX (o : Fin n → GX) := onSet fun i => (o i).2

theorem enabled_eq (s : Spine n) (o : Fin n → GX) : enabled s o = (groundG o ∩ groundX o) \ tags s := by
  ext; simp [enabled,groundG,groundX,onSet,Prod.ext_iff]; tauto

/-- The numerically crucial sparse-link identity, before averaging over the observed
small ground. The forbidden middle tag is not charged a (1-q) factor. -/
theorem sparse_fiber {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n)
    (o : Fin n → GX) (hf : fits s o) (ht : s.t ∈ forbidden A (groundX o) s.b) :
    let G := groundG o; let X := groundX o; let E := forbidden A X s.b
    (∑ z : Fin n → Fin 5, (if ∀ i, view s i (z i) = o i then ∏ i, weight p (z i) else 0) *
      (if Disjoint (markSet s z) E ∧ goodPetal A s.a G X (insert s.b (markSet s z)) then 1 else 0)) =
      viewMass p s o * ((1-q p)^(E ∩ enabled s o).card * delta (q p) A s.a s.b G X) := by
  dsimp only
  let E := forbidden A (groundX o) s.b
  let K := enabled s o
  let N := allowed A s.b (groundG o) (groundX o)
  let D := E ∩ K
  have ha : s.a ∉ groundG o := by have H := hf s.a (by simp [tags]); simp [groundG,onSet,H,pinned]
  have split : N = K \ E := by
    ext i; simp [N,K,allowed,enabled_eq,tags,E] at *; grind
  have hd : Disjoint D N := by rw [split]; apply disjoint_left.mpr; intro i hi h; exact (mem_sdiff.mp h).2 (mem_inter.mp hi).1
  let f (Y : Finset (Fin n)) : ℝ := if Disjoint Y E ∧ goodPetal A s.a (groundG o) (groundX o) (insert s.b Y) then 1 else 0
  let test (Y : Finset (Fin n)) : ℝ := if goodPetal A s.a (groundG o) (groundX o) (insert s.b Y) then 1 else 0
  have H := conditional_mask hp h1 s o hf f
  refine H.trans ?_; congr 1
  change (∑ R, bias (q p) R * f (R ∩ K)) = _
  calc
    _ = ∑ R, (if Disjoint R D then bias (q p) R else 0) * test (R ∩ N) := by
      apply sum_congr rfl; intro R _
      have eq : Disjoint (R ∩ K) E ↔ Disjoint R D := by simp [disjoint_left,D]; grind
      by_cases h : Disjoint R D
      · have key : R ∩ N = R ∩ K := by rw [split]; ext i; simp; have hh := disjoint_left.mp (eq.mpr h); grind
        simp [f,test,eq,h,key]
      · simp [f,eq,h]
    _ = _ := by
      rw [avoid_project _ D N hd]; congr 1; unfold delta
      apply sum_congr rfl; intro R _; simp [test,linkPass,N,mul_ite]; congr 2

end
end Lemmata.SpanningTreeXcLowerBound.Cap
