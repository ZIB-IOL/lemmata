module

public import Lemmata.SpanningTreeXcLowerBound.Cap.SparseAverage
public import Lemmata.SpanningTreeXcLowerBound.Cap.OneGround
public import Lemmata.SpanningTreeXcLowerBound.Cap.RequiredBits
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

def largeMass (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :=
  ∑ z : Fin n → Fin 5, if (∀ i, (view s i (z i)).2 = x i) ∧ pass s A (reconstruct z) then ∏ i, weight p (z i) else 0

theorem sum_small (p : ℝ) (A : Set (Subtour n)) (s : Spine n) (x : Fin n → Bool) :
    (∑ g : Fin n → Bool, capturedMass p A s (fun i => (g i,x i))) = largeMass p A s x := by
  unfold capturedMass largeMass; rw [sum_comm]; apply sum_congr rfl; intro z _
  let g₀ := fun i => (view s i (z i)).1
  have eq (g : Fin n → Bool) : (∀ i, view s i (z i) = (g i,x i)) ↔ g₀ = g ∧ ∀ i, (view s i (z i)).2 = x i := by
    change (∀ i, view s i (z i) = (g i,x i)) ↔ (fun i => (view s i (z i)).1) = g ∧ _
    simp [funext_iff,Prod.ext_iff,forall_and]
  simp only [eq,and_assoc,ite_and]; split_ifs <;> simp_all

theorem x_of_obs (s : Spine n) (z : Fin n → Fin 5) (x : Fin n → Bool) (hx : ∀ i, (view s i (z i)).2 = x i) :
    xGround s (reconstruct z).1 (reconstruct z).2.2 = onSet x := by
  have e := grounds_of_view s z (fun i => ((view s i (z i)).1,x i)) (fun i => Prod.ext rfl (hx i))
  exact congrArg Prod.snd e

theorem many_bound {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1/16) (A : Set (Subtour n)) (s : Spine n)
    (x : Fin n → Bool) (hx : ∀ i ∈ tags s, x i = true) :
    let X := onSet x; let D := demands A X s.b \ tags s; let E := forbidden A X s.b \ tags s
    largeMass p A s x ≤ (1/2 : ℝ)^(n-3) * ((2*p)^D.card * (1-2*p)^E.card) := by
  dsimp only
  let D := demands A (onSet x) s.b \ tags s
  let E := forbidden A (onSet x) s.b \ tags s
  let K := onSet x \ tags s
  have dis : Disjoint D E := (demands_disjoint A (onSet x) s.b).mono sdiff_subset sdiff_subset
  have ds : D ⊆ K := by intro i hi; obtain ⟨h,h'⟩ := mem_sdiff.mp hi; exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,h'⟩
  have es : E ⊆ K := by intro i hi; obtain ⟨h,h'⟩ := mem_sdiff.mp hi; exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,h'⟩
  let f (Y : Finset (Fin n)) : ℝ := if D ⊆ Y ∧ Disjoint Y E then 1 else 0
  calc
    _ ≤ ∑ z : Fin n → Fin 5, (if ∀ i, (view s i (z i)).2 = x i then ∏ i, weight p (z i) else 0) * f (markSet s z) := by
      apply sum_le_sum; intro z _; have pos := prod_nonneg (s := univ) (fun i _ => mass_nonneg hp h1 (z i))
      by_cases hit : (∀ i, (view s i (z i)).2 = x i) ∧ pass s A (reconstruct z)
      · have L := large_facts A s (reconstruct z).1 (reconstruct z).2.2 hit.2.1 hit.2.2.2
        simp only [x_of_obs s z x hit.1] at L
        have di : D ⊆ markSet s z := by
          intro i hi; obtain ⟨h,h'⟩ := mem_sdiff.mp hi; have h'' := L.2.1 h
          simp [markSet,marks,tags] at *; grind
        have ei : Disjoint (markSet s z) E := L.2.2.2.1.mono subset_union_right sdiff_subset
        simp [hit,f,di,ei]
      · simp only [hit,ite_false]; unfold f; split_ifs <;> simp [pos]
    _ = _ := by
      rw [one_ground_mask hp h1 s x hx]; congr 1
      rw [← bias_require_avoid (2*p) D E dis]; apply sum_congr rfl; intro R _
      have eq : (D ⊆ R ∩ K ∧ Disjoint (R ∩ K) E) ↔ D ⊆ R ∧ Disjoint R E := by
        simp only [subset_inter_iff, ds, and_true, disjoint_left, mem_inter]; grind
      change bias _ R * f (R ∩ K) = _
      simp [f,eq,mul_ite]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
