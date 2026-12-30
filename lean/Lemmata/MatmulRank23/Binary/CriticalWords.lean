module

public import Lemmata.MatmulRank23.Binary.ParityFloor

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {m : ℕ}

structure ExactBlock (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (T : Space)
    (s : Positions) (m : ℕ) : Prop where
  scheme : Oriented d a b c
  pivot : u p = 1
  bound : Globally (fun a => BlockFloor a 4 m)
  inside : T ≤ block d (lineMap d u u)
  many : 4 ≤ dim T
  used : s = (silent a T)ᶜ
  size : s.card = m

def forms (a : Labels) (T : Space) (s : Positions) (x : T) : s → F₂ :=
  testing a s x

namespace ExactBlock
variable (h : ExactBlock d a b c u p T s m)
include h

theorem unit : u ≠ 0 := fun e => one_ne_zero (h.pivot.symm.trans (congrFun e p))

theorem cover : Covers (forms a T s) := by
  intro i
  have hh : i.val ∈ (silent a T)ᶜ := h.used ▸ i.property
  have hn := mem_compl.mp hh
  rw [mem_silent] at hn
  push Not at hn
  obtain ⟨x,hx,he⟩ := hn
  exact ⟨⟨x,hx⟩,he⟩

theorem different {i j : s} (hg : ∀ x, forms a T s x i = forms a T s x j)
    (hn : ∀ k, onSet (table d c) s k i = onSet (table d c) s k j) : i = j := by
  by_contra he
  have H := h.scheme.flip (mt Subtype.ext he) (table_eq d hn)
  have hc := H.global h.bound d _ (line_rank d h.unit h.unit) T h.inside h.many
  have hs : insert i.val (silent a T) ⊆ silent (addAt a i.val j.val) T := by
    intro k hk
    apply mem_silent.mpr
    intro x hx
    by_cases hi : k = i.val
    · subst k
      have hh : eval (a i.val) x = eval (a j.val) x := hg ⟨x,hx⟩
      rw [addAt_self]
      simp only [eval,Pi.add_apply,add_mul,sum_add_distrib] at *
      rw [hh,ZModModule.add_self]
    rw [addAt_other hi]
    exact mem_silent.mp ((mem_insert.mp hk).resolve_left hi) x hx
  have hi : i.val ∉ silent a T := mem_compl.mp (h.used ▸ i.property)
  have hl := card_le_card hs
  rw [card_insert_of_notMem hi] at hl
  have he := h.size
  rw [h.used] at he
  have := card_compl_add_card (silent a T)
  rw [Fintype.card_fin] at this
  omega

end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {m : ℕ}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s m)
include h

theorem relations {w} (hw : w ∈ rows (onSet (lost d b u) s)) :
    w ∈ perp (rows (forms a T s) * rows (onSet (table d c) s)) := by
  rw [rows_onSet] at hw
  obtain ⟨z,hz,rfl⟩ := hw
  rw [vanishes_rows]
  intro x k
  have H := h.scheme.slice h.pivot
  have hx : encode a x ∈ plane (projected d a u p) := by
    rw [← h.scheme.plane_code h.pivot h.unit]
    exact ⟨x,h.inside x.property,rfl⟩
  have he := mem_perp.mp (H.orthogonal (Submodule.mul_mem_mul hx hz)) _ (row_mem _ k)
  change Code.restrict F₂ s (encode a x * table d c k) ⬝ᵥ Code.restrict F₂ s z = 0
  rw [restricted_dot,sum_subset (subset_univ s) (by
    intro j _ hj
    rw [h.used,notMem_compl] at hj
    have hh : encode a x j = 0 := mem_silent.mp hj _ x.property
    simp [hh])]
  simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using he


theorem min_word {w} (hw : w ∈ rows (onSet (lost d b u) s)) (hne : w ≠ 0) :
    3 ≤ (support w).card := by
  classical
  by_contra! hh
  let z := fun k : T × Coord => forms a T s k.1 * onSet (table d c) s k.2
  have hc : Covers z := by
    intro i
    obtain ⟨x,hx⟩ := h.cover i
    obtain ⟨l,hl⟩ := h.scheme.table_cover s i
    exact ⟨(x,l),mul_ne_zero hx hl⟩
  have hd : DistinctOn z univ := by
    intro i _ j _ he
    obtain ⟨x,hx⟩ := h.cover i
    obtain ⟨k,hk⟩ := h.scheme.table_cover s i
    have hu := (he (x,k)).symm.trans_ne (mul_ne_zero hx hk)
    have hx' : forms a T s x j ≠ 0 := left_ne_zero_of_mul hu
    have hk' : onSet (table d c) s k j ≠ 0 := right_ne_zero_of_mul hu
    apply h.different
    · intro y
      simpa only [z,Pi.mul_apply,(bits _).resolve_left hk,(bits _).resolve_left hk',mul_one]
        using he (y,k)
    intro l
    simpa only [z,Pi.mul_apply,(bits _).resolve_left hx,(bits _).resolve_left hx',one_mul]
      using he (x,l)
  have ho : w ∈ perp (rows z) := by
    have ht := h.relations hw
    rw [rows_product] at ht
    exact ht
  exact hne (no_tiny hc hd ho (subset_univ _) (by omega))

end ExactBlock
end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {m : ℕ}
namespace ExactBlock
variable (h : ExactBlock d a b c u p T s m)
include h

theorem flip {i j : s} (hij : i ≠ j) (he : c i = c j) :
    ExactBlock d (addAt a i j) (addAt b j i) c u p T s m := by
  have H := h.scheme.flip (mt Subtype.ext hij) he
  refine ⟨H,h.pivot,h.bound,h.inside,h.many,?_,h.size⟩
  have he := H.global h.bound d _ (line_rank d h.unit h.unit) T h.inside h.many
  symm
  apply eq_of_subset_of_card_le
  · intro l hl
    by_contra ht
    have hh : l ≠ i.val := fun e => ht (e.symm ▸ i.property)
    rw [h.used] at ht
    exact mem_compl.mp hl (mem_silent.mpr fun x hx => by
      rw [addAt_other hh];exact mem_silent.mp (not_not.mp (mt mem_compl.mpr ht)) _ hx)
  rw [h.size]
  have := card_compl_add_card (silent (addAt a i j) T)
  rw [Fintype.card_fin] at this
  omega

theorem unique_on_three {w} (hw : w ∈ rows (onSet (lost d b u) s)) (hc : (support w).card = 3)
    {i j : s} (hi : i ∈ support w) (hj : j ∈ support w) (he : c i = c j) : i = j := by
  by_contra hij
  have H := h.flip hij he
  let L : (s → F₂) →ₗ[F₂] (s → F₂) :=
    LinearMap.id + (LinearMap.single F₂ (fun _ : s => F₂) j).comp (LinearMap.proj i)
  have heq (v : s → F₂) (l : s) : L v l = v l + if l = j then v i else 0 := by
    simp [L,Pi.single_apply]
  have hm : L w ∈ rows (onSet (lost d (addAt b j i) u) s) := by
    suffices (rows (onSet (lost d b u) s)).map L ≤ rows (onSet (lost d (addAt b j i) u) s) from this ⟨_,hw,rfl⟩
    unfold rows
    rw [Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine Submodule.subset_span (Set.mem_range.mpr ⟨k,Eq.symm ?_⟩)
    funext l
    rw [Function.comp_apply,heq]
    by_cases hl : l = j
    · subst l; rw [ite_eq_left rfl]
      exact (congrFun (lost_add d b u j i) k).symm
    rw [ite_eq_right hl,add_zero]
    exact (congrFun (lost_other (d := d) (b := b) (u := u) (mt Subtype.ext hl) i) k).symm
  have hn : L w ≠ 0 := by
    intro hz
    have := congrFun hz i
    exact mem_support.mp hi (by simpa [heq,hij] using this)
  have hs : support (L w) ⊆ (support w).erase j := by
    intro l hl
    have hh := mem_support.mp hl
    by_cases hlj : l = j
    · subst l
      simp [heq,(bits _).resolve_left (mem_support.mp hi),(bits _).resolve_left (mem_support.mp hj),
        CharTwo.add_self_eq_zero] at hh
    exact mem_erase.mpr ⟨hlj,mem_support.mpr (by simpa [heq,hlj] using hh)⟩
  have hh := (H.min_word hm hn).trans (card_le_card hs)
  rw [card_erase_of_mem hj,hc] at hh
  omega
end ExactBlock

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {m : ℕ}

theorem ExactBlock.triple (h : ExactBlock d a b c u p T s m)
    {w} (hw : w ∈ rows (onSet (lost d b u) s)) (hc : (support w).card = 3) :
    (∀ i ∈ support w, ∀ j ∈ support w, ∀ x, forms a T s x i = forms a T s x j) ∧
      w ∈ perp (rows (onSet (table d c) s)) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (support w).card by omega)
  have hn := h.scheme.table_cover s
  have hh := support_width (h.relations hw)
  have h2 : 2 ≤ width (rows (onSet (table d c) s)) (support w) := by
    by_contra! hlt
    have hu : (support w).card ≤ 1 := card_le_one.mpr (fun j hj k hk =>
      h.unique_on_three hw hc hj hk (table_eq d (narrow_constant hn (Nat.le_of_lt_succ hlt) hj hk)))
    omega
  have he (j) (hj : j ∈ support w) (k) (hk : k ∈ support w) :=
    narrow_constant h.cover (by omega) hj hk
  refine ⟨he,?_⟩
  obtain ⟨x,hx⟩ := h.cover i
  rw [mem_perp]
  intro y hy
  have ht := mem_perp.mp (h.relations hw) _ (Submodule.mul_mem_mul (row_mem _ x) hy)
  rw [support_dot] at ht ⊢
  refine Eq.trans (sum_congr rfl fun j hj => ?_) ht
  rw [Pi.mul_apply,he j hj i hi x,(bits _).resolve_left hx,one_mul]

theorem ExactBlock.small (h : ExactBlock d a b c u p T s m) {t : Positions} (ht : t ⊆ s)
    (hc : m ≤ t.card + 3) (hw : width (rows (lost d b u)) t < width (rows (lost d b u)) s) :
    m = t.card + 3 ∧ ∃ w ∈ rows (onSet (lost d b u) s), (support w).card = 3 ∧
      ∀ j : s, j ∈ support w ↔ j.val ∉ t := by
  let v := t.preimage (Subtype.val : s → Fin 22) Subtype.val_injective.injOn
  have he : v.image Subtype.val = t := by
    ext j
    exact ⟨fun hj => by obtain ⟨l,hl,rfl⟩ := mem_image.mp hj; exact mem_preimage.mp hl,
      fun hj => mem_image.mpr ⟨⟨j,ht hj⟩,mem_preimage.mpr hj,rfl⟩⟩
  have hv : v.card = t.card := by rw [← he,card_image_of_injective _ Subtype.val_injective]
  have hl : width (rows (onSet (lost d b u) s)) v < finrank F₂ (rows (onSet (lost d b u) s)) := by
    rw [rows_onSet]
    let L : (t → F₂) →ₗ[F₂] (v → F₂) := LinearMap.funLeft _ _ (fun j : v => (⟨j.val.val,mem_preimage.mp j.property⟩ : t))
    have he : puncture (puncture (rows (lost d b u)) s) v ≤ (puncture (rows (lost d b u)) t).map L := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hx,rfl⟩,rfl⟩
    exact ((Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)).trans_lt hw
  obtain ⟨w,hw',hne,hz⟩ := lost_word hl
  have hs : support w ⊆ vᶜ := fun i hi => mem_compl.mpr (fun hj => mem_support.mp hi (hz i hj))
  have hh := card_compl_add_card v
  rw [Fintype.card_coe,h.size] at hh
  have := h.min_word hw' hne
  have := card_le_card hs
  have he' := eq_of_subset_of_card_le hs (by omega)
  refine ⟨by omega,w,hw',by omega,fun j => ?_⟩
  rw [he',mem_compl]
  exact not_congr mem_preimage

end Lemmata.MatmulRank23.Binary
