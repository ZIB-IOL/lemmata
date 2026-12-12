module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Gap

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Orient a crossing edge towards its one vertex in the chosen set.
A factor can use the edge at most once, even at a branching center.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} [NeZero k] {F : Finset V} {w : Draw (Role k) F}
  {L M : Family V} {p q : Pos k} {P θ : ℝ}
variable {D X : Finset V} {g : Finset (Pos k) → ℝ} {τ : ℝ}

def crossing (w : Draw (Role k) F) (D : Finset V) (p : Pos k) :=
  (inc p).filter (fun q => ¬ lab w (ends q) ⊆ D)

def spend (w : Draw (Role k) F) (D : Finset V) (g : Finset (Pos k) → ℝ) (p : Pos k) :=
  if label w p ∈ D then ∑ q ∈ crossing w D p, g (ends q) else 0

lemma spend_nn (w : Draw (Role k) F) (D : Finset V) (hg : ∀ J, 0 ≤ g J) (p : Pos k) :
    0 ≤ spend w D g p := by
  unfold spend
  split
  · exact sum_nonneg fun _ _ => hg _
  · exact le_rfl

lemma spend_sum (w : Draw (Role k) F) (D : Finset V) (hg : ∀ J, 0 ≤ g J) :
    (∑ p, spend w D g p) ≤ ∑ q ∈ edges k, g (ends q) := by
  let f := fun p q => if label w p ∈ D ∧ ¬lab w (ends q) ⊆ D then g (ends q) else 0
  have he (p : Pos k) : spend w D g p = ∑ q ∈ inc p, f p q := by
    by_cases h : label w p ∈ D <;> simp [spend,crossing,h,f,sum_filter]
  simp_rw [he]
  rw [inc_sum f]
  apply sum_le_sum
  intro q _
  have hi : lab w (ends q) ⊆ D ↔ label w q ∈ D ∧ label w (parent q) ∈ D := by
    simp [lab,ends,insert_subset_iff]
  by_cases hp : label w q ∈ D <;> by_cases hp' : label w (parent q) ∈ D <;>
    simp [f,hi,hp,hp',hg]

lemma cross_bit (hp : label w p ∈ D) (hq : q ∈ crossing w D p) :
    ∃ t, label w t ∉ D ∧ ends q = insert t {p} := by
  obtain ⟨hh,ho⟩ := mem_filter.mp hq
  obtain ⟨_,hm⟩ := mem_filter.mp hh
  rcases mem_insert.mp hm with rfl | he
  · exact ⟨parent p,fun h => ho (by simp [lab,ends,insert_subset_iff,hp,h]),by rw [ends,pair_comm]⟩
  · rw [mem_singleton] at he
    subst p
    exact ⟨q,fun h => ho (by simp [lab,ends,insert_subset_iff,hp,h]),rfl⟩

lemma full_crossing (h : ¬∃ q ∈ inc p, lab w (ends q) ⊆ D) : crossing w D p = inc p :=
  filter_true_of_mem (fun q hq hh => h ⟨q,hq,hh⟩)

lemma cut_crossing (hw : Function.Injective (value w)) (hq : q ∈ inc p)
    (hd : D = lab w (ends q)) : crossing w D p = (inc p).erase q := by
  subst D
  ext u
  rw [crossing,mem_filter,mem_erase]
  constructor
  · exact fun ⟨hm,hn⟩ => ⟨fun h => hn (by rw [h]),hm⟩
  · rintro ⟨hne,hm⟩
    refine ⟨hm,fun hh => hne (ends_inj (mem_filter.mp hm).1 (mem_filter.mp hq).1 ?_)⟩
    exact fun i hi => (lab_mem hw _ _).mp (hh ((lab_mem hw _ _).mpr hi))

lemma clear_edge (h : Regular L M w) (hq : q ∈ edges k) (hd : D = lab w (ends q))
    {z : V} (hz : z ∉ D) : Clear (core w) D z L := by
  intro E he hs hde haz
  have hh := h.edge_eq hq he hs (hd ▸ hde)
  exact hz ((hh.trans hd.symm) ▸ haz)

lemma clear_tip (h : Regular L M w) (hd : D ∈ L) (hs : D ⊆ core w) {i : Fin k}
    (hp : label w (x i) ∈ D) (he : ¬special L i w) :
    label w (y i) ∉ D ∧ Clear (core w) D (label w (y i)) L := by
  have ha : x i ∈ edges k := by simp [x,center,c]
  have hb : lab w (ends (x i)) = block (pair i) w := by
    simp [lab,ends,block,pair,label,x,parent]
  have hh : Clear (core w) D (label w (y i)) L := by
    intro E hE hsub hde hy
    have hm : lab w (ends (x i)) ⊆ E := by
      have hx := hde hp
      simp [lab,ends,show parent (x i) = y i from rfl,insert_subset_iff,hx,hy]
    have heq := h.edge_eq ha hE hsub hm
    apply he
    refine ⟨E,hE,?_,?_⟩
    · rw [heq,lab_size h.inj,ends_card ha]
    · rw [heq,hb]
  exact ⟨hh D hd hs (Subset.refl _),hh⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
