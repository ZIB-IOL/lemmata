module

public import Lemmata.MatmulRank23.Binary.Fibers

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [DecidableEq I]

theorem width_split (C : Code F₂ I) {s t : Finset I} (hd : Disjoint s t)
    (hs : ∀ w ∈ C, mask s w ∈ C) :
    width C s + width C t = width C (s ∪ t) := by
  let Z (v : Finset I) := C ⊓ LinearMap.ker (restrict F₂ v)
  have hz (v : Finset I) (x : I → F₂) :
      x ∈ Z v ↔ x ∈ C ∧ ∀ i ∈ v, x i = 0 := by
    rw [show Z v = _ from rfl,Submodule.mem_inf, LinearMap.mem_ker]
    exact and_congr_right fun _ =>
      ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
  have he : Z s ⊓ Z t = Z (s ∪ t) := by
    ext x
    simp only [Submodule.mem_inf,hz,mem_union,or_imp,forall_and]
    tauto
  have hl : C ≤ Z s ⊔ Z t := by
    intro w hw
    refine Submodule.mem_sup.mpr ⟨w - mask s w, (hz _ _).mpr ⟨C.sub_mem hw (hs w hw),?_⟩,
      mask s w,(hz _ _).mpr ⟨hs w hw,?_⟩,sub_add_cancel _ _⟩
    · intro i hi
      simp [mask,hi]
    · intro i hi
      simp [mask,disjoint_left.mp hd.symm hi]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (Z s) (Z t)
  rw [he] at hh
  have := Submodule.finrank_mono hl
  have hm (v : Finset I) : width C v + finrank F₂ (Z v) = finrank F₂ C :=
    map_dim C (restrict F₂ v)
  have := hm s
  have := hm t
  have := hm (s ∪ t)
  exact le_antisymm (by omega) (width_union C s t)

namespace Binary

variable [Fintype A] {a b : PlaneRows F₂ I} {n : Axis × Axis → I → F₂} {q : A → I → F₂}
    (h : Binary a b n q) (he : Fintype.card I = 15 + finrank F₂ (rows q))

def region (a : PlaneRows F₂ I) (s : Finset Label) : Finset I :=
  univ.filter (fun j => label a j ∈ s)

omit [DecidableEq I] in
@[simp] theorem mem_region {j : I} {s : Finset Label} :
    j ∈ region a s ↔ label a j ∈ s := by simp [region]

include h he

theorem region_width (s : Finset Label) :
    width (rows q) (region a s) = ∑ x ∈ s, width (rows q) (fiber a x) ∧
    width (rows n) (region a s) ≤ ∑ x ∈ s, width (rows n) (fiber a x) := by
  induction s using Finset.induction_on with
  | empty =>
    have hh (C : Code F₂ I) : width C (region a ∅) = 0 := Nat.eq_zero_of_le_zero
      ((width_le_card _ _).trans (by simp [region]))
    simp [hh]
  | @insert x s hx ih =>
    have hd : Disjoint (fiber a x) (region a s) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact hx (mem_fiber.mp hi ▸ mem_region.mp hi')
    have hu : region a (insert x s) = fiber a x ∪ region a s := by ext; simp
    rw [hu, ← width_split (rows q) hd (fun _ hw => h.fiber_stable he x hw), ih.1, sum_insert hx, sum_insert hx]
    exact ⟨rfl,(width_union _ _ _).trans (Nat.add_le_add_left ih.2 _)⟩

theorem width_sum (s : Finset Label) :
    width (rows n) (region a s) + width (rows q) (region a s) ≤ (region a s).card := by
  have hw (x : Label) :
      width (rows n) (fiber a x) + width (rows q) (fiber a x) ≤ (fiber a x).card := by
    have hh := Submodule.finrank_mono (h.fiber_orth he x)
    have hc := perp_dim (puncture (rows n) (fiber a x))
    rw [Fintype.card_coe] at hc
    unfold width
    omega
  obtain ⟨h1,h2⟩ := h.region_width he s
  rw [h1]
  refine (Nat.add_le_add_right h2 _).trans ?_
  rw [← sum_add_distrib]
  exact (sum_le_sum (s := s) (fun x _ => hw x)).trans_eq
    (sum_card_fiberwise_eq_card_filter univ s (label a))

end Binary
end Lemmata.MatmulRank23.Binary.Code
