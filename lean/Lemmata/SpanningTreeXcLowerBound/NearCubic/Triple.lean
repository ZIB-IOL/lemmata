module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Roles

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Exclude triples through edges of the interior tree. The third
position can be any core label, including a marked endpoint.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} {F : Finset V} {w : Draw (Role k) F}
  {L M : Family V} {p q : Pos k} {P θ : ℝ}

def core (w : Draw (Role k) F) := block univ w
def label (w : Draw (Role k) F) (p : Pos k) := value w (mid p)
def lab (w : Draw (Role k) F) (J : Finset (Pos k)) := J.image (label w)
def positions3 (q : Pos k) (z : Role k) := insert z ((ends q).image mid)
def blocked [NeZero k] (L : Family V) (w : Draw (Role k) F) :=
  ∃ q ∈ edges k, ∃ z, Hit L 3 (positions3 q z) w

lemma block_positions3 (q : Pos k) (z : Role k) (w : Draw (Role k) F) :
    block (positions3 q z) w = insert (value w z) (lab w (ends q)) := by
  simp [block,positions3,lab,image_image,Function.comp_def]
  rfl

lemma positions3_small (q : Pos k) (z : Role k) : (positions3 q z).card ≤ 3 := by
  refine (card_insert_le _ _).trans ?_
  have hh := card_image_le (s := ends q) (f := mid)
  have hq : (ends q).card ≤ 2 := by
    refine (card_insert_le _ _).trans ?_
    simp
  omega

lemma positions3_prob (k : ℕ) [NeZero k] (F : Finset V) [Nonempty ↥F]
    (hθ : 0 < θ) (hl : BranchingLists.bill L θ ≤ P) (hs : 3 ≤ F.card*θ) :
    avg (fun w : Draw (Role k) F => test (blocked L w)) ≤
      (3*k:ℝ)*((4*k:ℝ)*cost P θ F.card 3 3) := by
  let f := fun q (w : Draw (Role k) F) => test (∃ z, Hit L 3 (positions3 q z) w)
  have hu (q : Pos k) : avg (f q) ≤ (4*k:ℝ)*cost P θ F.card 3 3 := by
    refine (avg_union (S := univ) (U := fun z w => test (Hit L 3 (positions3 q z) w))
      (fun _ _ _ => test_nn _) (fun w ⟨z,hz⟩ => ⟨z,mem_univ _,(yes hz).ge⟩)).trans ?_
    refine (sum_le_sum (fun z _ => hit_prob F hθ hl 3 _ (positions3_small q z)
      (by simpa using hs))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,card_role,Nat.cast_mul,Nat.cast_ofNat]
  refine (avg_union (S := (univ : Finset (Pos k))) (U := f)
    (fun _ _ _ => test_nn _) (fun w ⟨q,_,hq⟩ => ⟨q,mem_univ _,(yes hq).ge⟩)).trans ?_
  refine (sum_le_sum (fun q _ => hu q)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,card_interior,Nat.cast_mul,Nat.cast_ofNat]

omit [DecidableEq V] in
lemma lab_inj (hw : Function.Injective (value w)) : Function.Injective (label w) :=
  hw.comp Sum.inl_injective

lemma lab_size (hw : Function.Injective (value w)) (J : Finset (Pos k)) :
    (lab w J).card = J.card := card_image_of_injective _ (lab_inj hw)

lemma lab_mem (hw : Function.Injective (value w)) (J : Finset (Pos k)) (q : Pos k) :
    label w q ∈ lab w J ↔ q ∈ J := by
  simp [lab, (lab_inj hw).eq_iff]

lemma lab_sub (w : Draw (Role k) F) (J : Finset (Pos k)) : lab w J ⊆ core w := by
  intro z hz
  obtain ⟨p,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (mem_univ (mid p))

variable [NeZero k]

structure Regular (L M : Family V) (w : Draw (Role k) F) : Prop where
  inj : Function.Injective (value w)
  limited : ∃ X, Covers (core w) X M
  short : L ⊆ M
  safe : ¬ blocked L w

lemma Regular.edge_eq (h : Regular L M w) (hq : q ∈ edges k) {D : Finset V}
    (hd : D ∈ L) (hs : D ⊆ core w) (he : lab w (ends q) ⊆ D) : D = lab w (ends q) := by
  obtain ⟨X,hx,hl⟩ := h.limited
  have h3 := (card_le_card (hl _ (h.short hd) hs)).trans hx
  have h2 : (lab w (ends q)).card = 2 := by rw [lab_size h.inj,ends_card hq]
  by_contra hn
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,Ne.symm hn⟩)
  have hne : ¬ D ⊆ lab w (ends q) := fun hh => hn (Subset.antisymm hh he)
  obtain ⟨z,hz,hout⟩ := not_subset.mp hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp (hs hz)
  have heq : insert (value w u) (lab w (ends q)) = D := by
    refine eq_of_subset_of_card_le (insert_subset hz he) ?_
    rw [card_insert_of_notMem hout,h2]
    exact h3
  apply h.safe
  refine ⟨q,hq,u,D,hd,by omega,?_⟩
  rw [block_positions3,heq]

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
