module

public import Lemmata.SpanningTreeXcLowerBound.Cap.TagPosterior

@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Cap
open Lemmata.SpanningTreeXcLowerBound
open scoped Classical
noncomputable section

/-- Small ground contains b,t, all ordinary marks and the ordinary first-side labels. -/
def smallGround {n : ℕ} (s : Spine n) (M R : Finset (Fin n)) :=
  {s.b,s.t} ∪ ((M ∪ R) \ tags s)

def grounds {n : ℕ} (s : Spine n) (z : Fin n → Fin 5) : Finset (Fin n) × Finset (Fin n) :=
  let u := reconstruct z
  (smallGround s u.1 u.2.1, xGround s u.1 u.2.2)

theorem actual_view {n : ℕ} (s : Spine n) (z : Fin n → Fin 5) (i : Fin n) :
    (decide (i ∈ (grounds s z).1), decide (i ∈ (grounds s z).2)) = view s i (z i) := by
  have ha := s.ab; have hb := s.bt; have ht := s.at'
  by_cases hh : i ∈ tags s
  · simp only [tags,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> simp [grounds,xGround,side,smallGround,tags,view,pinned,ha,ha.symm,hb,hb.symm,ht,ht.symm]
  · have H := hh; simp only [tags, Finset.mem_insert, Finset.mem_singleton, not_or] at H
    simp only [view,ite_false,grounds,xGround,side,smallGround,reconstruct,onSet,Finset.mem_compl,
      Finset.mem_sdiff,Finset.mem_union, Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq,
      Finset.mem_insert,Finset.mem_singleton,hh,not_false_eq_true,and_true,H.2.1,H.2.2,false_or]
    generalize z i = l; fin_cases l <;> decide

theorem joint_spine_mark {n : ℕ} {p : ℝ} (hp : 0 < p) (hb : p ≤ 1/16) (s : Spine n)
    (o : Fin n → GX) (h : fits s o) (m : Fin n → Bool) :
    (∑ z : Fin n → Fin 5, if ∀ i, view s i (z i) = o i ∧ (i ∉ tags s → marked (z i) = m i)
      then ∏ i, weight p (z i) else 0) = viewMass p s o *
      ∏ i ∈ (tags s)ᶜ, markGiven p (o i).1 (o i).2 (m i) := by
  classical
  let P (i : Fin n) (l : Fin 5) := view s i l = o i ∧ (i ∉ tags s → marked l = m i)
  have law (i : Fin n) : (∑ l, if P i l then weight p l else 0) =
      if i ∈ (tags s)ᶜ then obsMass p (o i).1 (o i).2 * markGiven p (o i).1 (o i).2 (m i) else 1 := by
    by_cases ht : i ∈ tags s
    · simp [P,view,ht,h i ht,weight_sum]
    · have eq : ∀ l, (gx l = o i ∧ marked l = m i) ↔ (obsG l, obsX l, marked l) = ((o i).1,(o i).2,m i) := by
        intro l; simp [gx,Prod.ext_iff,and_assoc]
      simpa [P,ht,view,eq] using joint_atom hp hb ((o i).1,(o i).2,m i)
  calc
    _ = ∏ i, ∑ l, if P i l then weight p l else 0 := by
      convert cylinder (fun _ => weight p) P using 1
      · apply Finset.sum_congr (Finset.ext fun i => by simp); intro z _; split_ifs <;> simp_all [P]
      · apply Finset.prod_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; split_ifs <;> rfl
    _ = _ := by simp_rw [law]; rw [Fintype.prod_ite_mem, Finset.prod_mul_distrib, viewMass_eq p s o h]

end
end Lemmata.SpanningTreeXcLowerBound.Cap
