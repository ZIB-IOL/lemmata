module

public import Lemmata.MatmulRank23.Binary.FourTriangles
public import Lemmata.MatmulRank23.Binary.CleanStart

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


structure Cluster (d : Bool) (a b : Labels) (u : Vec) (W : Positions) : Prop where
  size : W.card = 3
  same : ∀ i ∈ W, ∀ j ∈ W, point (lost d b u) i = point (lost d b u) j
  visible : ∃ y ∈ block d (lineMap d u u), active a y ∩ movingSet d b u = W

theorem Cluster.sub (h : Cluster d a b u W) : W ⊆ movingSet d b u := by
  obtain ⟨_,_,he⟩ := h.visible
  rw [← he]; exact inter_subset_right

variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem left_cluster : Cluster d a b u (active b r ∩ s) := by
  refine ⟨h.left,fun _ hi _ hj => h.same hx he hi hj,?_⟩
  let W := active b r ∩ s
  let V := sᶜ ∪ (active b t ∩ s)
  let D := plane (projected d a u p)
  have heq : movingSet d b u = W ∪ V := by
    rw [h.support_exact hx he]; unfold W V; ext; simp;tauto
  have hh : width D W + width D V ≤ width D (W ∪ V) := by
    rw [← heq]
    have := width_union D sᶜ (active b t ∩ s)
    have := h.swap.rank_one hx he
    have := h.rank_one hx he
    have := h.basic.plane.1
    have := h.wide hx he
    unfold D W V at *;omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by rw [show W.card = 3 from h.left];decide)
  have hc (j) (hj : j ∈ W) : ∃ w ∈ D, w j ≠ 0 := by
    obtain ⟨y,hy⟩ := h.basic.cover ⟨j,(mem_inter.mp hj).2⟩
    exact ⟨encode a y,by unfold D; rw [← h.basic.scheme.plane_code h.basic.pivot h.basic.unit]
                         exact ⟨_,h.basic.inside y.property,rfl⟩,hy⟩
  obtain ⟨w,hw,hwi⟩ := hc i hi
  obtain ⟨z,hz,hz1,hz2⟩ := Code.mask_of_width hh hw
  unfold D at hz
  rw [← h.basic.scheme.plane_code h.basic.pivot h.basic.unit] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  refine ⟨y,hy,?_⟩
  rw [heq]
  apply Subset.antisymm
  · intro j hj
    exact (mem_union.mp (mem_inter.mp hj).2).resolve_right (fun hj' =>
      (mem_filter.mp (mem_inter.mp hj).1).2 (hz2 j hj'))
  intro j hj
  obtain ⟨v,hv,hvj⟩ := hc j hj
  have hvw := unique_word (C := puncture D W) (h.rank_one hx he)
    (show Code.restrict F₂ W w ∈ puncture D W from ⟨_,hw,rfl⟩)
    (show Code.restrict F₂ W v ∈ puncture D W from ⟨_,hv,rfl⟩)
    (fun e => hwi (congrFun e ⟨i,hi⟩)) (fun e => hvj (congrFun e ⟨j,hj⟩))
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,((hz1 j hj).trans (congrFun hvw ⟨j,hj⟩)).trans_ne hvj⟩,
    mem_union_left _ hj⟩

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {r t : Test}

namespace CleanPair
variable (h : CleanPair d a b c u p T s r t)
include h
variable {x : Test} (hx : x ∈ rulingSpace d u) (he : active b x = sᶜ)
include hx he

theorem outer_cluster {i : ↥(sᶜ)}
    (hi : i ∈ occupied (puncture (plane (projected d a u p)) sᶜ)) :
    let q := onSet (lost d b u) sᶜ
    Cluster d a b u ((group q (point q i)).image Subtype.val) := by
  intro q
  let G := group q (point q i)
  let W := G.image Subtype.val
  let D := plane (projected d a u p)
  let V := (active b r ∩ s) ∪ (active b t ∩ s)
  have heq : movingSet d b u = sᶜ ∪ V := by rw [h.support_exact hx he,union_assoc]
  have H := h.triples hx he
  refine ⟨by rw [card_image_of_injective _ Subtype.val_injective];exact H.size i hi,?_,?_⟩
  · intro j hj k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    exact (mem_group.mp hl).trans (mem_group.mp hm).symm
  obtain ⟨w,hw,hwi⟩ := mem_occupied.mp hi
  obtain ⟨z,hz,hz'⟩ := (h.stable_outer hx he).localize (point q i) hw
  have hh : width D sᶜ + width D V ≤ width D (sᶜ ∪ V) := by
    rw [← heq]
    have := width_union D (active b r ∩ s) (active b t ∩ s)
    have := h.swap.rank_one hx he
    have := h.rank_one hx he
    have := h.basic.plane.1
    have := h.wide hx he
    unfold D V at *;omega
  obtain ⟨f,hf,hf1,hf2⟩ := Code.mask_of_width hh hz
  unfold D at hf
  rw [← h.basic.scheme.plane_code h.basic.pivot h.basic.unit] at hf
  obtain ⟨y,hy,rfl⟩ := hf
  have hval (j : ↥(sᶜ)) : eval (a j.val) y ≠ 0 ↔ j ∈ G := by
    have hv : z j.val = mask G w j := congrFun hz' j
    rw [show eval (a j.val) y = z j.val from hf1 _ j.property,hv]
    by_cases hj : j ∈ G
    · have h1 := H.const _ hw j i (mem_group.mp hj)
      simp [mask,hj,h1,hwi]
    simp [mask,hj]
  refine ⟨y,hy,?_⟩
  rw [heq]
  apply Subset.antisymm
  · intro j hj
    have ha := (mem_filter.mp (mem_inter.mp hj).1).2
    have hu := (mem_union.mp (mem_inter.mp hj).2).resolve_right (fun hj' => ha (hf2 j hj'))
    exact mem_image.mpr ⟨⟨j,hu⟩,(hval _).mp ha,rfl⟩
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hval _).mpr hl⟩,mem_union_left _ l.property⟩

end CleanPair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space} {v W : Positions}


structure Four (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (z : Test)
    (g : Fin 4 → Positions) : Prop where
  scheme : Oriented d a b c
  pivot : u p = 1
  bound : Globally (fun a => BlockFloor a 4 14)
  size : (movingSet d b u).card = 14
  double : rk z = 2
  six : weight a z = 6
  inside : z ∈ block d (lineMap d u u)
  clusters : ∀ i, Cluster d a b u (g i)
  apart : ∀ i j, i ≠ j → Disjoint (g i) (g j)

theorem HasPair.four (hp : HasPair) :
    ∃ d a b c u p z g, Four d a b c u p z g := by
  obtain ⟨d,a,b,c,u,p,T,s,r,t,x,h,hx,he⟩ := hp
  let q := onSet (lost d b u) sᶜ
  obtain ⟨hl,ho,hd,hs⟩ := h.outer_data hx he
  obtain ⟨i,hi,j,hj,hij⟩ := (h.stable_outer hx he).two_points hl ho (h.basic.scheme.table_cover _) hd hs
  let G (i : ↥(sᶜ)) := (group q (point q i)).image Subtype.val
  have sub (i) : G i ⊆ sᶜ := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact l.property
  have hap : Disjoint (G i) (G j) := by
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    obtain ⟨m,hm,he⟩ := mem_image.mp hk'
    have hml : m = l := Subtype.ext he
    subst m
    exact hij ((mem_group.mp hl).symm.trans (mem_group.mp hm))
  have dh (t : Test) (i) : Disjoint (active b t ∩ s) (G i) :=
    disjoint_left.mpr fun k hk hk' => mem_compl.mp (sub _ hk') (mem_inter.mp hk).2
  let g : Fin 4 → Positions := ![active b r ∩ s,active b t ∩ s,G i,G j]
  obtain ⟨z,hz,_,_,rz,wz,_⟩ := h.basic.has_pair
  refine ⟨_,_,_,_,_,_,_,g,h.basic.scheme,h.basic.pivot,h.basic.bound,h.size_moving hx he,rz,wz,
    h.basic.inside hz,?_,?_⟩
  · intro l
    fin_cases l
    · exact h.left_cluster hx he
    · exact h.swap.left_cluster hx he
    · exact h.outer_cluster hx he hi
    exact h.outer_cluster hx he hj
  intro l m hlm
  have ha := h.apart
  fin_cases l <;> fin_cases m
  · exact False.elim (hlm rfl)
  · exact ha
  · exact dh r i
  · exact dh r j
  · exact ha.symm
  · exact False.elim (hlm rfl)
  · exact dh t i
  · exact dh t j
  · exact (dh r i).symm
  · exact (dh t i).symm
  · exact False.elim (hlm rfl)
  · exact hap
  · exact (dh r j).symm
  · exact (dh t j).symm
  · exact hap.symm
  · exact False.elim (hlm rfl)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open TensorRank

theorem rank_iff_four :
    23 ≤ Tensor.rank (matmulTensor 3) ↔ Globally (fun a => BlockFloor a 4 14) ∧
      ¬∃ d a b c u p z g, Four d a b c u p z g := by
  constructor
  · intro h
    have hh := rank_iff_pencil_physical.mp h
    refine ⟨pencil_iff_fourteen.mp hh.1,?_⟩
    rintro ⟨d,a,b,c,u,p,z,g,H⟩
    have hu : u ≠ 0 := fun e => one_ne_zero (H.pivot.symm.trans (congrFun e p))
    have := H.scheme.cycle.cycle.global hh.2 _ ⟨d,u,hu,rfl⟩
    have hc := H.size
    rw [moving_eq,Finset.card_compl,Fintype.card_fin] at hc
    unfold rulingSpace at hc;omega
  rintro ⟨hf,hn⟩
  apply rank_iff_pencil_physical.mpr
  refine ⟨pencil_iff_fourteen.mpr hf,?_⟩
  intro a b c h R hr
  have he : EvenDyads a 10 := by
    intro x hx hw
    have hm : Globally Middle := middle_of_fourteen hf
    have hl := (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1 x hx hw
    by_contra! hlt
    have h8 : weight a x = 8 := by omega
    have hh := h.selected_rank x
    change _ + _ ≤ rk x * 3 + weight a x at hh
    apply hn
    apply HasPair.four
    by_cases h5 : (rowsOn b (active a x)).rank ≤ 5
    · exact h.rotate.orient.start_pair hf hx h8 h5
    exact h.rotate.rotate.backward.start_pair hf hx h8 (by omega)
  have := physical_bound he hr
  omega

end Lemmata.MatmulRank23.Binary
