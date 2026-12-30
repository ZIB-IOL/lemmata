module

public import Lemmata.MatmulRank23.Binary.RulingCap
public import Lemmata.MatmulRank23.Binary.TightTriple

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

theorem Sharp.spread {w v : I → F₂} (h : Sharp a b n q t) (hw : w ∈ rows q) (hv : v ∈ rows q)
    (r : RowGroup a n t w)
    (hd : Disjoint (privateRows a n t (support w)) (privateRows a n t (support v))) (i : Axis) :
    ∃ j ∈ (zeroAt a i)ᶜ, w j ≠ 0 ∧ v j = 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (privateRows a n t (support w)).card by
    have := r.precise;have := r.low;omega)
  obtain ⟨j,hj,hj'⟩ := h.mark_hit hw hx i
  obtain ⟨hn,k,hk,hk',hr⟩ := mem_privateRows.mp hx
  refine ⟨j,mem_compl.mpr (fun he => hn (hj'.symm.trans (mem_group.mp he))),
    mem_support.mp ((h.triple hw hx).2 hj),?_⟩
  have he : v k = 0 := by
    by_contra ht
    exact disjoint_left.mp hd hx (mem_privateRows.mpr ⟨hn,k,mem_support.mpr ht,hk',hr⟩)
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
  have hh := h.good.row_eq a ((bits _).resolve_left hp)
  rw [hh] at hr hj
  by_contra ht
  have hu := h.full_row hk' hr (extend_mem (show w+v ∈ rows q from Submodule.add_mem _ hw hv))
    (by simp [extend,he,mem_support.mp hk])
  have := (hu.2 _ hj).1
  simp [extend,(bits _).resolve_left (mem_support.mp ((h.triple hw hx).2 (hh.symm ▸ hj))),
    (bits _).resolve_left ht,CharTwo.add_self_eq_zero] at this

theorem Neat.argument_rank (h : Neat a b n q) (ha : Plenty a q) (i : Axis) :
    width (rows q) (zeroAt a i)ᶜ = 2 := by
  obtain ⟨t,ht⟩ := regular_exists
  obtain ⟨w,v,hd,hr,hs,he⟩ := h.paired ht ha
  obtain ⟨j,hj,hw,hv⟩ := (h.sharp ht).spread hd.left hd.right hr he i
  obtain ⟨k,hk,hv',hw'⟩ := (h.sharp ht).spread hd.right hd.left hs he.symm i
  rw [width_exact,h.two]
  intro z hz h0
  rcases hd.all h.two hz with h|rfl|rfl|rfl
  · exact h
  · exact absurd (h0 j hj) hw
  · exact absurd (h0 k hk) hv'
  exact absurd (by simpa [hv] using h0 j hj) hw

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem product_gap (z : Axis → I → F₂) {Q D : Code F₂ I} (h : Q ≤ D) :
    finrank F₂ (rows z * D) + 3 * finrank F₂ Q ≤
    finrank F₂ (rows z * Q) + 3 * finrank F₂ D := by
  have he : copies Axis Q ≤ copies Axis D :=
    fun _ hx => mem_copies.mpr fun i => h (mem_copies.mp hx i)
  have hl := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker (assemble z)) he)
  rw [inf_comm,inf_comm (LinearMap.ker _)] at hl
  have h1 := map_dim (copies Axis Q) (assemble z)
  have h2 := map_dim (copies Axis D) (assemble z)
  rw [image_assemble,copies_dim,Fintype.card_fin] at h1 h2
  omega

theorem Pivot.projection_cost {z m q : Axis → I → F₂} {n : Axis × Axis → I → F₂}
    (h : Pivot z m n) (ho : rows z * rows q ≤ perp (rows n)) (s : Finset I)
    (D : Code F₂ s) (hm : puncture (rows m) s ≤ D) (hq : puncture (rows q) s ≤ D) :
    9 + 3 * width (rows q) s ≤ sᶜ.card + 3 * finrank F₂ D := by
  let L := rows z * rows m
  let B := rows z * rows q
  have hd (i j : Axis × Axis) : n i ⬝ᵥ (z j.1 * m j.2) = if i = j then 1 else 0 := by
    rw [dotProduct_comm,h];simp [eq_comm]
  have hl : finrank F₂ L = 9 := by
    unfold L; rw [rows_product,dual_dim hd,Fintype.card_prod,Fintype.card_fin]
  have hi : L ⊓ B = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro x hx hy
    unfold L at hx
    rw [rows_product] at hx
    exact dual_zero hd hx fun i => ho hy _ (row_mem n i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq L B
  rw [hi,finrank_bot,hl] at he
  have ht := width_union (L ⊔ B) sᶜ s
  rw [show sᶜ ∪ s = univ by ext; simp; tauto,width_univ] at ht
  have hu := width_le_card (L ⊔ B) sᶜ
  have hb := width_le B s
  have hp := product_gap (onSet z s) hq
  have hf (w : Axis → I → F₂) : puncture (rows z * rows w) s =
      rows (onSet z s) * puncture (rows w) s := by
    rw [← rows_onSet,rows_product,rows_product,puncture_rows]
    rfl
  have hh : puncture (L ⊔ B) s ≤ rows (onSet z s) * D := by
    unfold puncture L B
    rw [Submodule.map_sup]
    exact sup_le ((hf m).le.trans (mul_le_mul_right hm _)) ((hf q).le.trans (mul_le_mul_right hq _))
  rw [← hf] at hp
  have := Submodule.finrank_mono hh
  unfold width B at *
  omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
namespace FourRuling
variable (h : FourRuling d a b c u p o)
include h

/-- Read the other independent direction modulo the deleted ruling.
Only positions in the quotient are needed. -/
theorem argument_cost (i : Axis) {r : Axis} (hr : liftPair u p (dir i) r = 1) (s : Finset o) :
    9 + 3 * width (rows (onSet (lost d b u) o)) s ≤ sᶜ.card +
      3 * width (puncture (plane (projected (!d) b (liftPair u p (dir i)) r)) o) s := by
  obtain ⟨y,k,hy,hk⟩ := (show ∀ i : Axis, ∃ y : Pair, ∃ k, dir i ⬝ᵥ y = 0 ∧ y k = 1 by decide) i
  let v := liftPair u p (dir i)
  let w := Fin.insertNth (α := fun _ => F₂) p 0 y
  have hw : v ⬝ᵥ w = 0 := by
    rw [dotProduct,Fin.sum_univ_succAbove _ p]
    simpa [v,w,liftPair] using (show (∑ j, dir i j * y j) = 0 from hy)
  let z := projected d a u p k
  have hp : Pivot (onSet z o) (onSet (lost d b w) o) (onSet (table d c) o) := by
    intro l j t
    rw [onSet,onSet,onSet,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      restricted_triple (fun i hi => h.off i hi k l)]
    simp [projected,add_mul,add_dotProduct,smul_dotProduct,h.scheme.lost_pair,w,hk]
  have ho : rows (onSet z o) * rows (onSet (lost d b u) o) ≤ perp (rows (onSet (table d c) o)) := by
    rw [rows_product]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,j⟩,rfl⟩ t ht
    change t ⬝ᵥ (onSet z o l * onSet (lost d b u) o j) = 0
    rw [dotProduct_comm]
    apply dot_zero_rows _ ht
    intro m
    rw [onSet,onSet,onSet,Function.comp_apply,Function.comp_apply,Function.comp_apply,
      restricted_triple (fun i hi => h.off i hi k l)]
    exact (h.scheme.slice h.pivot).rel k l j m
  apply hp.projection_cost ho
  · rw [rows_onSet]
    exact Submodule.map_mono (Submodule.map_mono (h.scheme.inside_plane hr hw))
  rw [rows_onSet]
  exact Submodule.map_mono (Submodule.map_mono
    (h.scheme.inside_plane hr (lift_pair_zero h.pivot _)))

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
namespace FourRuling
variable (h : FourRuling d a b c u p o)
include h

theorem exposure_two (hs : Stage 2) (Hn : Neat (planeOn (projected d a u p) o) (planeOn (shortSide d b p) o)
      (onSet (table d c) o) (onSet (lost d b u) o)) (i : Axis) :
    Exposure (planeOn (projected d a u p) o) (onSet (table d c) o) (onSet (lost d b u) o) i := by
  let v := liftPair u p (dir i)
  have hv : v ≠ 0 := liftPair_ne _ _ (dir_ne i)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  have hr := (bits _).resolve_left hr
  let m := lost (!d) a v
  let N := rows (table d c)
  let s := (zeroAt (planeOn (projected d a u p) o) i)ᶜ
  let M := onSet m o
  have he : arg (planeOn (projected d a u p) o) i = M := arg_lost _ _ _ _ _ _
  have h0 (j) (hj : j ∉ o) (l) : m l j = 0 := by
    unfold m v
    rw [lost_project]
    simp [h.off j hj]
  have h1 (j : o) (hj : j ∉ s) (l) : M l j = 0 := by
    have hu : j ∈ zeroAt (planeOn (projected d a u p) o) i := not_not.mp (mt mem_compl.mpr hj)
    unfold zeroAt at hu
    rw [he] at hu
    exact congrFun (mem_group.mp hu) l
  let D := plane (projected (!d) b v r)
  have hm : movingSet (!d) a v ⊆ s.image Subtype.val := by
    intro j hj
    have hn := mem_movingSet.mp hj
    have hj' : j ∈ o := not_not.mp fun ht => hn (funext (h0 _ ht))
    exact mem_image.mpr ⟨⟨j,hj'⟩,not_not.mp (fun hn' => hn (funext (h1 ⟨j,hj'⟩ hn'))),rfl⟩
  have hh : 13 ≤ (s.image Subtype.val).card := by
    have hl := h.scheme.global hs.physical _ (show Ruling (rulingSpace (!d) v) from ⟨_,_,hv,rfl⟩)
    have := card_le_card hm
    rw [moving_eq,card_compl,Fintype.card_fin] at this
    omega
  have hw : 4 ≤ width (puncture D o) s := by
    have hrank := Hn.argument_rank (h.plenty hs (h.many Hn)) i
    change width _ s = 2 at hrank
    have hu := h.argument_cost i hr s
    rw [hrank,card_compl,Fintype.card_coe,h.card] at hu
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    unfold D v
    omega
  have H := h.scheme.exchange
  have hp := ((H.pivot hr).restrict_to h0).restrict_to h1
  have hn := hp.dim
  rw [rows_onSet,rows_onSet,turn_table] at hn
  have ho : rows (onSet M s) * puncture (puncture D o) s ≤ perp (puncture (puncture N o) s) := by
    apply mul_rows_le
    rintro j _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change Code.restrict F₂ s (Code.restrict F₂ o y) ⬝ᵥ
      (Code.restrict F₂ s (M j) * Code.restrict F₂ s (Code.restrict F₂ o x)) = 0
    rw [dotProduct_comm,restricted_triple (fun k hk => h1 k hk j)]
    change (Code.restrict F₂ o (m j) * Code.restrict F₂ o x) ⬝ᵥ Code.restrict F₂ o y = 0
    rw [restricted_triple (fun k hk => h0 k hk j),mul_comm,dotProduct_comm]
    have hu := (H.slice hr).orthogonal
    rw [turn_table] at hu
    exact hu (Submodule.mul_mem_mul hx (row_mem m j)) _ hy
  refine ⟨puncture (puncture D o) s,?_,hw,?_,?_⟩
  · rw [rows_onSet]
    exact Submodule.map_mono (Submodule.map_mono (h.scheme.inside_plane hr (lift_pair_zero h.pivot _)))
  · change finrank F₂ (rows (onSet (arg (planeOn (projected d a u p) o) i) s) * puncture (puncture D o) s) + 9 ≤ s.card
    rw [he]
    have hdim := perp_dim (puncture (puncture N o) s)
    rw [Fintype.card_coe] at hdim
    exact (Nat.add_le_add (Submodule.finrank_mono ho) hn.ge).trans_eq hdim
  change rows (onSet _ s) * _ ≤ _
  rw [he,rows_onSet (table d c)]
  exact ho

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary
open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}

/-- With four labels in the ruling, optimize by flips. Three binary
arguments then require incompatible numbers of vanishing evaluations. -/
theorem FourRuling.no_four (h : FourRuling d a b c u p o)
    (hs : Stage 2) : False := by
  obtain ⟨_,_,_,h,hm⟩ := h.optimize
  have H := h.neat hs hm
  exact H.impossible (h.plenty hs (h.many H)) (calm_of_exposure H.size (h.exposure_two hs H))

theorem Oriented.ruling_three (h : Oriented d a b c)
    (hs : Stage 2)
    {x : Test} (hx : rk x = 1) : (silent a (block d x)).card ≤ 3 := by
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he]
  have hl : silent a (block d (lineMap d u v)) ⊆ (exterior d a u p)ᶜ := by
    intro l hl
    apply mem_compl.mpr
    intro ho
    obtain ⟨r,i,hi⟩ := (mem_filter.mp ho).2
    rw [← plane_eval] at hi
    exact hi (mem_silent.mp hl _ (plane_mem hv hp _ _))
  have hu := (h.delete hp).2
  have hh := card_compl_add_card (exterior d a u p)
  rw [Fintype.card_fin] at hh
  have := card_le_card hl
  by_contra! hh'
  exact FourRuling.no_four (o := exterior d a u p)
    ⟨h,hp,fun _ hj => projected_zero hj,by omega⟩ hs

theorem Stage.to_middle (hs : Stage 2) :
    Globally Middle := by
  intro a b c h
  refine ⟨?_,hs.capacity h,(hs.floor h).capacity (by decide) (by decide)⟩
  intro d x hx s hs' hr
  have he : K a s = block d x := by
    apply Submodule.eq_of_le_of_finrank_le hs'
    change dim _ ≤ dim _
    have := block_dim d x
    have := K_dim a s
    omega
  have hh := card_le_card (subset_silent a s)
  rw [he] at hh
  cases d
  · exact hh.trans (h.backward.ruling_three hs hx)
  · exact hh.trans (h.orient.ruling_three hs hx)

end Lemmata.MatmulRank23.Binary
