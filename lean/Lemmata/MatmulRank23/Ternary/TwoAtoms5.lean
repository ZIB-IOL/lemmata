module

public import Lemmata.MatmulRank23.Ternary.TwoAtoms4

/-!
# Disjoint atoms in different slots (5 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Ds

open Matrix Module Submodule Finset Splice
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

section

open High

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem free_local (hr : r ⊆ commonCore a Q d) (u : Set r) :
    u.ncard ≤ cost (crossed (cRead a r P) (rRead c r Q)) u := by
  have hs := hr.trans h.core_subset
  have hh := h.bands.free (patch s r)
  rw [patch_ncard hs,clip_cost hs,clip_cross,clip_cols,clip_rows] at hh
  have hm := cost_drop (crossed (cRead a r P) (rRead c r Q)) u
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hm
  omega

theorem joint_local (hr : r ⊆ commonCore a Q d) (hu : finrank F₃ (cRead a r (normal Q)) ≤ 1) :
    finrank F₃ (crossCode a c P Q r) ≤ finrank F₃ (rRead c r Q) + 1 := by
  have hs := hr.trans h.core_subset
  have he : cost (cRead a s (normal Q)) (patch s r) ≤ 1 := by rwa [clip_cost hs,clip_cols]
  have hh := h.bands.joint_cost he
  rw [clip_cost hs,joint,Submodule.map_sup,clip_cross,clip_cross,clip_cols,clip_cols,
    clip_rows,clip_rows,clip_cost hs,clip_rows] at hh
  exact hh

theorem trimmed (hr : r ⊆ commonCore a Q d) :
    ∃ A ≤ cRead a r P, finrank F₃ (cRead a r P) ≤ finrank F₃ A + 1 ∧
      crossed A (rRead c r (normal P)) ≤ halfCode a c Q r := by
  have hs := hr.trans h.core_subset
  let A := blade (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P)
  have he : A ≤ cRead a s P := inf_le_left
  refine ⟨A.map (clip F₃ hs),?_,?_,?_⟩
  · rw [← clip_cols hs]
    exact Submodule.map_mono he
  · have hh := cost_gap he (patch s r)
    rw [clip_cost hs,clip_cols,h.frame.five,clip_cost hs] at hh
    have hm : finrank F₃ A = 4 := h.bands.high
    omega
  have hh := Submodule.map_mono (f := clip F₃ hs) h.bands.cross
  rw [clip_cross,clip_rows,clip_cross,clip_cols,clip_rows] at hh
  exact hh

theorem five_place (hr : r ⊆ commonCore a Q d) (hn : r.ncard = 5)
    (hu : finrank F₃ (cRead a r (normal Q)) ≤ 1) (hf : finrank F₃ (rRead c r Q) = 3) :
    FivePlace (cRead a r (normal Q)) (rRead c r (normal P)) (cRead a r P) (rRead c r Q) := by
  refine ⟨by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hn],live_first hr,h.live_local hr,
    ?_,hf,(h.joint_local hr hu).trans (by omega),h.free_local hr,h.trimmed hr⟩
  have hs := hr.trans h.core_subset
  have hh := h.bands.large_cost h.three (t := patch s r) (by rwa [clip_cost hs,clip_cols])
    (h.on_patch hr) (by rwa [patch_ncard hs]) (by rw [clip_cost hs,clip_rows,hf])
  rwa [clip_cost hs,clip_cols] at hh

end OneExtra

end

structure Cluster (a c : I → M F₃) (P Q L : Lines F₃) (d r : Set I) : Prop where
  inside : r ⊆ commonCore a Q d
  span_eq : normal P ⊔ normal L = Q
  first : finrank F₃ (cRead a r (normal Q)) ≤ 1
  side : finrank F₃ (rRead c r (normal P)) ≤ 1
  other : finrank F₃ (rRead c r (normal L)) ≤ 1
  loss : finrank F₃ (rRead c r Q) + 2 ≤ r.ncard
  small : r.ncard ≤ 4

namespace Cluster

variable (h : Cluster a c P Q L d r)
include h

omit [Fintype I] in
theorem swap : Cluster a c L Q P d r := ⟨h.inside,(sup_comm _ _).trans h.span_eq,
  h.first,h.other,h.side,h.loss,h.small⟩

end Cluster

omit [Fintype I] in
theorem rows_split (h : normal P ⊔ normal L = Q) (c : I → M F₃) (r : Set I) :
    rRead c r Q = rRead c r (normal P) ⊔ rRead c r (normal L) := by
  rw [← h,rRead,rRead,rRead,rows_sup,Submodule.map_sup]

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem thin (hr : r ⊆ commonCore a Q d) (hn : 4 ≤ r.ncard)
    (hu : finrank F₃ (cRead a r (normal Q)) ≤ 1) (hf : finrank F₃ (rRead c r Q) ≤ 2) :
    finrank F₃ (rRead c r (normal P)) ≤ 1 := by
  by_contra! hh
  have he := Submodule.eq_of_le_of_finrank_le
    (show rRead c r (normal P) ≤ rRead c r Q from Submodule.map_mono (rows_sub h.align))
    (hf.trans hh)
  have hc := h.free_local hr Set.univ
  rw [Set.ncard_coe,cost_clear_on (Set.subset_univ _),← he] at hc
  have hk := finrank_mono (show crossed (cRead a r P) (rRead c r (normal P)) ≤
    crossCode a c P Q r from le_sup_right)
  have := h.joint_local hr hu
  omega

theorem cluster (g : OneExtra a b c L Q t d (shade a Q s)) (he : normal P ⊔ normal L = Q) :
    ∃ r : Set I, Cluster a c P Q L d r := by
  obtain ⟨R,hR,hn,hu,hf,hb,_⟩ := h.choose_group
  by_cases h₃ : 3 ≤ finrank F₃ (rRead c R Q)
  · have hh := h.five_place hR (hb h₃) hu (le_antisymm hf h₃)
    have hg := g.five_place hR (hb h₃) hu (le_antisymm hf h₃)
    obtain ⟨r,hr,hv,hw,hl⟩ := hh.packed hg (rows_split he _ _)
    have hs : Subtype.val '' r ⊆ R := by rintro _ ⟨i,_,rfl⟩;exact i.property
    rw [rRead,cost_read] at hv hw hl
    have hc : finrank F₃ (cRead a (Subtype.val '' r) (normal Q)) ≤ 1 := by
      rw [← clip_cols hs]
      exact (Submodule.finrank_map_le _ _).trans hu
    rw [← Set.ncard_image_of_injective r Subtype.val_injective] at hr hl
    exact ⟨_,hs.trans hR,he,hc,hv,hw,hl,hr⟩
  have hl : finrank F₃ (rRead c R Q) ≤ 2 := by omega
  have hr := h.thin hR hn hu hl
  have ht := g.thin hR hn hu hl
  obtain ⟨r,hsub,hcard⟩ := Set.exists_subset_card_eq (s := R) (n := 4) hn
  refine ⟨r,hsub.trans hR,he,?_,?_,?_,?_,hcard.le⟩
  · rw [← clip_cols hsub]; exact (Submodule.finrank_map_le _ _).trans hu
  · rw [← clip_rows hsub]; exact (Submodule.finrank_map_le _ _).trans hr
  · rw [← clip_rows hsub]; exact (Submodule.finrank_map_le _ _).trans ht
  rw [← clip_rows hsub,hcard]
  exact Nat.add_le_add_right ((Submodule.finrank_map_le _ _).trans hl) _

end OneExtra

end

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem linked_cost (ha : crossed A V ≤ crossed U F)
    (hu : cost U t ≤ 1) (hv : V ≤ F) (hl : t ⊆ spots V) (hf : cost F t ≤ 1) :
    cost (crossed A F) t ≤ cost F t := by
  rcases t.eq_empty_or_nonempty with ht|⟨i,hi⟩
  · have := cost_le (crossed A F) t
    rw [ht,Set.ncard_empty] at *
    omega
  rw [cost_replaced A hv (hf.trans (cost_pos hi (hl hi)))]
  exact (cost_mono ha _).trans (cost_compressed hu _)

theorem signed_cost (ha : crossed A V ≤ crossed U F) (hu : cost U t ≤ 1)
    (hf : F = V ⊔ D) (hv : cost V t ≤ 1) (hd : cost D t ≤ 1)
    (hl : t ⊆ spots V) (hl' : t ⊆ spots D) :
    cost (crossed A F) t ≤ cost F t := by
  have hm : V ≤ F := hf.ge.trans' le_sup_left
  by_cases hh : cost F t ≤ 1
  · exact linked_cost ha hu hm hl hh
  obtain ⟨x,_,y,_,he,_,hx,hy⟩ := signs hf hv hd hl hl'
  have hc := (linked_cost ha ((subcost U (Set.inter_subset_left (s := t) (t := supp x))).trans hu)
    hm (Set.inter_subset_left.trans hl) hx).trans hx
  have hd := (linked_cost ha ((subcost U (Set.inter_subset_left (s := t) (t := supp y))).trans hu)
    hm (Set.inter_subset_left.trans hl) hy).trans hy
  have := cost_split (crossed A F) (t ∩ supp x) (t ∩ supp y)
  rw [he] at this
  omega

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

open High

abbrev sliceRead (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :=
  blade (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P)

abbrev shieldCode (a c : I → M F₃) (P Q : Lines F₃) (s : Set I) :=
  shield (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q)

theorem Stage.shield_ann (h : Stage a b c P Q s d e)
    (hs : SixBand (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q)) :
    ∃ L : Lines F₃, finrank F₃ L = 1 ∧ cRead b s L = ann (shieldCode a c P Q s) := by
  obtain ⟨L,hL,hL'⟩ := h.hyperplane inf_le_left hs.low hs.high
  exact ⟨_,normal_line hL,h.line_ann hL hs.shield_dim hL'⟩

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem cluster_price (g : OneExtra a b c L Q t d (shade a Q s))
    (hr : Cluster a c P Q L d r) :
    cost (shieldCode a c P Q s) (patch s r ∪ holes a c P Q s) ≤
      finrank F₃ (rRead c r Q) + 1 := by
  have hs := hr.inside.trans h.core_subset
  have hu : cost (cRead a s (normal Q)) (patch s r) ≤ 1 := by
    rw [clip_cost hs,clip_cols]
    exact hr.first
  have hv : cost (rRead c s (normal P)) (patch s r) ≤ 1 := by
    rw [clip_cost hs,clip_rows]
    exact hr.side
  have hw : cost (rRead c s (normal L)) (patch s r) ≤ 1 := by
    rw [clip_cost hs,clip_rows]
    exact hr.other
  have hl := (h.on_patch hr.inside).trans h.live
  have hl' : patch s r ⊆ spots (rRead c s (normal L)) := by
    intro i hi
    let j : r := ⟨i.val,hi⟩
    exact (hit_read _ _ i).mpr ((hit_read _ _ j).mp (g.live_local hr.inside j))
  have hh := signed_cost h.bands.cross hu (rows_split hr.span_eq c s) hv hw hl hl'
  rw [clip_cost hs (rRead c s Q),clip_rows] at hh
  exact (h.bands.shield_gap _).trans (Nat.add_le_add_right hh _)

end OneExtra

structure Selected (a b c : I → M F₃) (P Q L : Lines F₃) (s r : Set I) (H : Family F₃) :
    Prop where
  line : finrank F₃ L = 1
  axis : H ≤ byCols L
  shielded : cRead b s L = ann (shieldCode a c P Q s)
  volume : r.ncard ≤ finrank F₃ H + finrank F₃ (rRead c r Q)
  scope : ∀ Y ∈ H, supp (words b s Y) ⊆ patch s r ∪ holes a c P Q s

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem selected (g : OneExtra a b c L Q t d (shade a Q s))
    (hr : Cluster a c P Q L d r) :
    ∃ (J : Lines F₃) (H : Family F₃), Selected a b c P Q J s r H := by
  obtain ⟨J,hj,he⟩ := h.shield_ann h.bands
  let T := patch s r ∪ holes a c P Q s
  let B := mute (ann (shieldCode a c P Q s)) Tᶜ
  let H := B.comap (words b s)
  have he' : B ≤ (byCols J).map (words b s) := he.ge.trans' inf_le_left
  have hh : H.map (words b s) = B :=
    Submodule.map_comap_eq_of_le (by intro x hx; obtain ⟨Y,_,rfl⟩ := he' hx; exact ⟨_,rfl⟩)
  have hl : H ≤ byCols J := by
    intro Y hy
    obtain ⟨Z,hz,hh'⟩ := he' (hh.le ⟨Y,hy,rfl⟩)
    exact h.injective hh' ▸ hz
  refine ⟨J,H,hj,hl,he,?_,fun Y hy i hi => by_contra fun ht => hi (muted
    (show words b s Y ∈ B from hy) ht)⟩
  have hd : Disjoint (patch s r) (holes a c P Q s) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.1 (h.on_patch hr.inside hi)
  have hm := local_ann (shieldCode a c P Q s) T
  have ht : T.ncard = r.ncard + 1 := by
    rw [Set.ncard_union_eq hd,patch_ncard (hr.inside.trans h.core_subset),h.gap_size]
  have hc : cost (shieldCode a c P Q s) T ≤ finrank F₃ (rRead c r Q) + 1 := h.cluster_price g hr
  have ha := Submodule.finrank_map_le (words b s) H
  rw [hh] at ha
  change _ + finrank F₃ B = T.ncard at hm
  omega

end OneExtra

namespace Selected

variable (hh : Selected a b c P Q L s r H) (h : OneExtra a b c P Q s d e)
include hh h

theorem on_common {Y : M F₃} (hy : Y ∈ H) (hi : i ∈ commonCore a Q d) (hb : i ∈ seen b Y) :
    i ∈ r := by
  let j : s := ⟨i,h.core_subset hi⟩
  have hm := hh.scope _ hy (show j ∈ supp (words b s Y) from hb)
  exact hm.resolve_right fun hn => hn.1 ((h.core_mem _).mp hi)

omit h in
theorem at_patch {Y : M F₃} (hy : Y ∈ H) (hi : i ∈ s) (hb : i ∈ seen b Y) :
    i ∈ r ∪ Subtype.val '' holes a c P Q s := by
  have hm := hh.scope _ hy (show (⟨i,hi⟩ : s) ∈ supp (words b s Y) from hb)
  exact hm.elim Or.inl (fun hp => Or.inr ⟨_,hp,rfl⟩)

theorem common_zero : H ≤ perp (hull b (commonCore a Q d \ r)) :=
  fun _ hy => mem_perp_hull.mpr fun _ hi => by_contra fun hp => hi.2 (hh.on_common h hy hi.1 hp)

end Selected

theorem Stage.local_pairs (h : Stage a b c P Q s d e) (hr : H ≤ perp (hull b (commonCore a Q d \ r))) :
    H.map (words b r) ≤ ann (halfCode a c Q r) := by
  refine ann_le.mpr (cross_le.mpr ?_)
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Z,hz,rfl⟩
  apply mem_ann.mpr
  rintro _ ⟨Y,hy,rfl⟩
  have hs : seen a X ∩ seen b Y ∩ seen c Z ⊆ r := by
    rintro i ⟨⟨ha,hb⟩,hc⟩
    have hi := h.scope ⟨⟨_,cols_sub h.dual.align hx,ha⟩,_,hz,hc⟩
    have hp : i ∈ commonCore a Q d := ⟨Set.disjoint_left.mp h.s_left hi,_,hx,ha⟩
    exact by_contra fun hn => hb (mem_perp_hull.mp (hr hy) _ ⟨hp,hn⟩)
  have he := h.formula.projected_trace hs
  have h₀ : Z * X = 0 := normal_product hx (by rwa [normal_normal])
  rw [trace_mul_cycle,h₀,zero_mul,trace_zero] at he
  rw [he]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply];ring

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem region_below (hr : r ⊆ commonCore a Q d)
    (hc : H ≤ perp (hull b (commonCore a Q d \ r)))
    (hd : r.ncard + 2 ≤ finrank F₃ H + finrank F₃ (rRead c r Q)) : region a b Q s ≤ H := by
  let B := H ⊓ (words b r).ker
  have he : B ≤ region a b Q s := by
    rw [h.region_fix]
    rintro Y ⟨hy,hk⟩
    refine mem_perp_hull.mpr ?_
    intro i hi
    by_cases hi' : i ∈ r
    · exact congrFun (LinearMap.mem_ker.mp hk) ⟨i,hi'⟩
    exact mem_perp_hull.mp (hc hy) _ ⟨hi,hi'⟩
  suffices hh : 2 ≤ finrank F₃ B by
    exact (Submodule.eq_of_le_of_finrank_le he (by rw [h.region_dim];exact hh)).ge.trans inf_le_left
  have hl := finrank_mono (h.local_pairs hc)
  have hn := High.ann_dim (halfCode a c Q r)
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at hn
  have hm := cost_increase (rRead c r Q)
    (show Set.univ ⊆ spots (cRead a r (normal Q)) from fun i _ => live_first hr i)
  rw [cross_comm,cost_clear_on (Set.subset_univ _),cost_clear_on (Set.subset_univ _)] at hm
  have hi := dim_map (words b r) H
  unfold halfCode B at *
  omega

theorem dimension_bound (hr : r.ncard ≤ 4)
    (hc : H ≤ perp (hull b (commonCore a Q d \ r)))
    (hl : finrank F₃ L = 1) (ha : H ≤ byCols L) : finrank F₃ H ≤ 2 := by
  by_contra! hh
  have he := Submodule.eq_of_le_of_finrank_le ha (by rw [cols_dim,hl];exact hh)
  have hm := h.swap.line_cost hl
  rw [← turn_cols,flip_active,← he] at hm
  have hs : active b H ⊆ (commonCore a Q d)ᶜ ∪ r := by
    rintro i ⟨X,hx,hi⟩
    by_cases hi' : i ∈ r
    · exact Or.inr hi'
    exact Or.inl (fun hp => hi (mem_perp_hull.mp (hc hx) _ ⟨hp,hi'⟩))
  have := hm.trans ((Set.ncard_mono hs).trans (Set.ncard_union_le _ _))
  have := h.span_size
  have := ncard_parts (commonCore a Q d)
  have := h.length
  omega

theorem distinct {J : Lines F₃}
    (g : OneExtra a b c L Q t d (shade a Q s)) (hr : Cluster a c P Q L d r)
    (hh : Selected a b c P Q J s r H) (hg : Selected a b c L Q J t r G) : False := by
  have hc := sup_le (hh.common_zero h) (hg.common_zero g)
  have hc' := h.dimension_bound hr.small hc hh.line (sup_le hh.axis hg.axis)
  have hm := hh.volume
  have hn := hg.volume
  have := hr.loss
  have he : H = G := (Submodule.eq_of_le_of_finrank_le
    (le_sup_left : H ≤ H ⊔ G) (by omega)).trans
      (Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)).symm
  let W := (Subtype.val '' holes a c P Q s : Set I)
  let W' := (Subtype.val '' holes a c L Q t : Set I)
  have hs : active b H ⊆ d ∪ r ∪ (W ∪ W') := by
    rintro i ⟨Y,hy,hi⟩
    rcases h.casing i with hs|hd|ht
    · exact (hh.at_patch hy hs hi).elim (fun ha => Or.inl (Or.inr ha))
        (fun ha => Or.inr (Or.inl ha))
    · exact Or.inl (Or.inl hd)
    have ht' := shade_le ((h.exchange_shade g).ge ht)
    exact (hg.at_patch (he.le hy) ht' hi).elim (fun ha => Or.inl (Or.inr ha))
        (fun ha => Or.inr (Or.inr ha))
  have hb := (h.caps.pencil h.formula.cycle hh.line hh.axis (by omega) rfl).1
  have := hb.trans ((Set.ncard_mono hs).trans (Set.ncard_union_le _ _))
  have hu := Set.ncard_union_le W W'
  unfold W W' at hu
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_image_of_injective _
    Subtype.val_injective,h.gap_size,g.gap_size] at hu
  have := Set.ncard_union_le d r
  have := h.left
  have := hr.small
  unfold W W' at *
  omega

end OneExtra

def vanishPlane (Q : Lines F₃) (X : M F₃) :=
  (normal Q).comap X.mulVecLin

omit [Fintype I] in
theorem vanish_iff : Y ∈ byCols (vanishPlane Q X) ↔ X * Y ∈ byCols (normal Q) := by
  rw [mem_cols,mem_cols]
  rfl

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem vanish_word (hx : X ∈ byCols P) :
    Y ∈ byCols (vanishPlane Q X) ↔
      ∀ z ∈ rRead c s Q, (z * words a s X) ⬝ᵥ words b s Y = 0 := by
  rw [vanish_iff,← perp_rows,mem_perp']
  constructor
  · rintro hh _ ⟨Z,hz,rfl⟩
    rw [← h.recovery hx hz,Matrix.mul_assoc,hh _ hz]
  intro hh Z hz
  rw [← Matrix.mul_assoc,h.recovery hx hz]
  exact hh _ ⟨_,hz,rfl⟩

theorem spot_vanish (hx : X ∈ byCols P) (hy : Spot a b c P Q s o Y) :
    Y ∈ byCols (vanishPlane Q X) ↔ words a s X o = 0 := by
  rw [h.vanish_word hx]
  constructor
  · intro hh
    obtain ⟨z,hz,hz'⟩ := h.frame.back.full o
    have hm := hh z hz
    rw [hy.point,dotProduct_single_one,Pi.mul_apply] at hm
    exact (mul_eq_zero.mp hm).resolve_left hz'
  intro hh z _
  rw [hy.point,dotProduct_single_one,Pi.mul_apply,hh,mul_zero]

theorem selected_vanish (he : cRead b s L = ann (shieldCode a c P Q s))
    (hx : X ∈ byCols P) (hw : words a s X ∈ sliceRead a c P Q s) :
    byCols L ≤ byCols (vanishPlane Q X) := by
  intro Y hy
  rw [h.vanish_word hx]
  intro z hz
  rw [dotProduct_comm,mul_comm]
  exact mem_ann.mp (he.le ⟨_,hy,rfl⟩) _ (mem_sup_left (crossing hw hz))

end Stage

namespace OneExtra

variable (h : OneExtra a b c P Q s d e)
include h

theorem distinguish (ho : o ∈ both a c P Q s) :
    ∃ X ∈ byCols P, words a s X ∈ sliceRead a c P Q s ∧
      words a s X o = 1 ∧ ∀ j ∈ both a c P Q s, j ≠ o → words a s X j = 0 := by
  let T := absent (cRead a s (normal Q))
  have he : T.ncard ≤ finrank F₃ (localWords (cRead a s P) T) :=
    h.three.le.trans h.cost_three.ge
  obtain ⟨x,⟨X,hx,rfl⟩,hh⟩ := single_space (retain_spots _ T) he ho.1
  have hm (i) (hi : i ∈ T) : words a s X i = (Pi.single o 1 : s → F₃) i := by
    have := congrFun hh i
    rwa [hold,ite_eq_left hi] at this
  refine ⟨X,hx,⟨⟨_,hx,rfl⟩,Splice.discard.mpr ?_⟩,?_,?_⟩
  · intro j hj
    exact (hm _ hj.1).trans (Pi.single_eq_of_ne (by rintro rfl;exact ho.2 hj.2) _)
  · exact (hm _ ho.1).trans (Pi.single_eq_same _ _)
  exact fun j hj hj' => (hm _ hj.1).trans (Pi.single_eq_of_ne hj' _)

theorem spot_out (he : cRead b s L = ann (shieldCode a c P Q s))
    (hy : Spot a b c P Q s o Y) : Y ∉ byCols L := by
  obtain ⟨X,hx,hw,hv,_⟩ := h.distinguish hy.place
  intro hn
  exact one_ne_zero (hv.symm.trans ((h.spot_vanish hx hy).mp (h.selected_vanish he hx hw hn)))

theorem outside_plane {J : Lines F₃} (hl : finrank F₃ L = 1) (hj : finrank F₃ J = 1)
    (he : cRead b s L = ann (shieldCode a c P Q s)) :
    ¬ region a b Q s ≤ byCols L ⊔ byCols J := by
  intro hm
  obtain ⟨i,hi,j,hj',hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  obtain ⟨Y,hy⟩ := h.spot hi
  obtain ⟨Z,hz⟩ := h.spot hj'
  obtain ⟨X,hx,hw,hi',hj''⟩ := h.distinguish hi
  have h₁ := (h.spot_vanish hx hz).mpr (hj'' _ hj' hij.symm)
  have h₂ : cPart Z ≠ L := fun hh => h.spot_out he hz (hh ▸ columns Z)
  have hr := (cPart_dim Z).trans (h.spot_rank hz)
  have hh := finrank_sup_add_finrank_inf_eq L (cPart Z)
  rw [disjoint_iff.mp (apart_lines hl hr h₂.symm),finrank_bot,add_zero,hl,hr] at hh
  rw [← cols_sup] at hm
  have hq : L ⊔ cPart Z = L ⊔ J := Submodule.eq_of_le_of_finrank_le
    (sup_le le_sup_left (cPart_le.mpr (hm (region_mem.mpr hz.confined)))) (by
      have := dim_join L J
      omega)
  have hp := hm (region_mem.mpr hy.confined)
  rw [← hq,cols_sup] at hp
  have hz' := sup_le (h.selected_vanish he hx hw) (cols_sub (cPart_le.mpr h₁))
  exact one_ne_zero (hi'.symm.trans ((h.spot_vanish hx hy).mp (hz' hp)))

theorem impossible : False := by
  obtain ⟨L,t,g,he⟩ := h.exchange
  obtain ⟨r,hr⟩ := h.cluster g he
  obtain ⟨J,H,hH⟩ := h.selected g hr
  have hh : OneExtra a b c P Q s d (shade a Q t) := by rw [h.exchange_shade g];exact h
  obtain ⟨J',G,hG⟩ := g.selected hh hr.swap
  by_cases hn : J = J'
  · subst J'
    exact h.distinct g hr hH hG
  have hd := apart_columns (apart_lines hH.line hG.line hn)
  have hc := sup_le (hH.common_zero h) (hG.common_zero g)
  have hl := finrank_sup_add_finrank_inf_eq H G
  rw [disjoint_iff.mp (Disjoint.mono hH.axis hG.axis hd),finrank_bot,add_zero] at hl
  have := hr.loss
  have := hH.volume
  have := hG.volume
  have hp := h.region_below hr.inside hc (by omega)
  exact h.outside_plane hH.line hG.line hH.shielded (hp.trans (sup_le_sup hH.axis hG.axis))

omit h in
theorem two_extra (hm : Stage a b c P Q s d e)
    (ht : (both a c P Q s).ncard = 2)
    (hg : (holes a c P Q s).Nonempty) :
    (absent (cRead a s (normal Q))).ncard = 4 := by
  have hn : (absent (cRead a s (normal Q))).ncard ≠ 3 :=
    fun h₃ => OneExtra.impossible ⟨hm,ht,h₃⟩
  have := hm.frame.face.few
  have := (hm.frame.alt_private (hm.private_gap ht hg).le).2
  omega

end OneExtra

end

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

structure FiveGap (U V E F : Space F₃ I) : Prop extends Locked U V E F where
  far : (absent U).ncard = 4
  double : (same U V).ncard = 2
  live : spots U ⊆ spots V
  broad : Broad U V E F

namespace FiveGap

variable (h : FiveGap U V E F)
include h

theorem exact : finrank F₃ (joint U V E F) = 7 := h.seven_eq h.double.ge

theorem free (t : Set I) : t.ncard ≤ cost (crossed E F) t := by
  have := h.lower t
  have := h.exact
  omega

theorem gap_size : (gap U V).ncard = 2 := by
  have := gap_card U V
  have := h.double
  have := h.far
  omega

theorem opposite : (absent V).ncard = 2 := by
  have he : same U V = absent V := Set.inter_eq_self_of_subset_right
    (Set.compl_subset_compl.mpr h.live)
  rw [← he,h.double]

theorem reverse : 5 ≤ cost E (spots V) := by
  by_contra! hh
  have := (h.swap.alt_private (by omega)).2
  have := h.opposite
  omega

theorem capacity (hv : v ∈ V) (hn : v ≠ 0) : (band V v).ncard ≤ 5 := by
  have := (h.swap.group_rank hv hn h.reverse).2
  have := h.opposite
  omega

theorem reverse_cost (ht : t ⊆ spots V) (hh : cost V t ≤ 1) : cost E t ≤ 3 :=
  h.swap.line_limit ht hh (by rw [same,Set.inter_comm,← same,h.double])

theorem four (hx : x ∈ U) (hn : x ≠ 0) (hh : (band U x).ncard = 4) :
    cost F (band U x) = 2 ∧ cost F (supp x) = 3 ∧ 3 ≤ cost E (band U x) := by
  have he := h.many hx hn (by omega)
  have := h.private_rank hx hn (by omega)
  have := h.far
  exact ⟨he.1,he.2.1,by omega⟩

theorem span : (spots U).ncard = 12 := h.length_X h.far

end FiveGap

structure Mark (U V E F : Space F₃ I) (t : Set I) : Prop where
  live : t ⊆ spots V
  one : cost V t ≤ 1
  more : cost (crossed U F) t < cost (crossed E V) t

structure Hot (U V E F : Space F₃ I) (v : I → F₃) : Prop where
  mem : v ∈ V
  ne : v ≠ 0
  missed : ∃ t, Mark U V E F t ∧ t ⊆ zeros v

theorem Mark.hot (h : FiveGap U V E F) (hm : Mark U V E F t) :
    ∃ v, Hot U V E F v ∧ t ⊆ band V v := by
  obtain ⟨v,hv,hn,ht⟩ := annihilating_word h.two' hm.one
  exact ⟨v,⟨hv,hn,t,hm,ht⟩,fun _ hi => ⟨hm.live hi,ht hi⟩⟩

namespace FiveGap

variable (h : FiveGap U V E F)
include h

theorem mark_gap (hi : i ∈ gap U V) : Mark U V E F {i} := by
  have hh : {i} ⊆ gap U V := Set.singleton_subset_iff.mpr hi
  refine ⟨hh.trans Set.inter_subset_right,(cost_le _ _).trans (Set.ncard_singleton _).le,?_⟩
  rw [cost_void _ _ (hh.trans Set.inter_subset_left)]
  obtain ⟨x,hx,hx'⟩ := h.face.full i
  obtain ⟨y,hy,hy'⟩ := hi.2
  exact cost_pos (Set.mem_singleton i) ⟨_,crossing hx hy,mul_ne_zero hx' hy'⟩

theorem mark_pair (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hd : Duo F t) :
    Mark U V E F t := by
  obtain ⟨i,hi⟩ := hd.some
  have he := h.free t
  rw [cost_replaced E h.right (hd.cost.trans (cost_pos hi (h.live (ht hi)))),hd.size] at he
  exact ⟨ht.trans h.live,(cost_mono h.right _).trans hd.cost,
    lt_of_le_of_lt (cost_compressed hu _) (lt_of_le_of_lt hd.cost he)⟩

theorem mark_lane (hx : Lane U x) :
    ∃ t ⊆ band U x, Duo F t ∧ Mark U V E F t := by
  obtain ⟨t,ht,hd⟩ := hx.duo h.toLocked h.far
  have hu := (subcost U ht).trans (one_band h.two hx.mem hx.ne)
  exact ⟨t,ht,hd,h.mark_pair (ht.trans Set.sdiff_subset) hu hd⟩

end FiveGap

end

abbrev held (E S : Space K I) (v : I → K) := E ⊓ S.comap (scale v)

theorem held_dim (E S : Space K I) (v : I → K) :
    finrank K (held E S v) + finrank K (S ⊔ action E v : Space K I) =
      finrank K E + finrank K S := by
  have he : (held E S v).map (scale v) = S ⊓ action E v := by
    refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.mpr inf_le_right)
      (Submodule.map_mono inf_le_left)) ?_
    rintro _ ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  have hh := dim_map (scale v) (held E S v)
  rw [he,held,inf_assoc,inf_eq_right.mpr (scale v).ker_le_comap] at hh
  have := finrank_sup_add_finrank_inf_eq S (action E v)
  have := dim_map (scale v) E
  unfold held action at *
  omega

omit [Fintype I] in
theorem held_word (hx : x ∈ held E S v) : x*v ∈ S := by rw [mul_comm];exact hx.2

omit [Fintype I] in
theorem held_action : action (held E S v) v ≤ S :=
  Submodule.map_le_iff_le_comap.mpr inf_le_right

theorem action_void (ht : t ⊆ zeros v) :
    cost (S ⊔ action E v) t ≤ cost S t := by
  rw [cost,cost,Submodule.map_sup]
  apply finrank_mono
  refine sup_le le_rfl ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨0,zero_mem _,retained fun i hi => by
    change (0 : I → K) i = (v*x) i
    rw [Pi.mul_apply,miss_zero.mp (ht hi),zero_mul,Pi.zero_apply]⟩

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

abbrev reserve (U E F : Space F₃ I) (v : I → F₃) :=
  held E (crossed U F) v

abbrev extensionSpace (U E F : Space F₃ I) (v : I → F₃) :=
  crossed U F ⊔ action E v

namespace Hot

variable (hv : Hot U V E F v) (h : FiveGap U V E F)
include hv h

theorem upper : finrank F₃ (extensionSpace U E F v) ≤ 6 := by
  obtain ⟨t,ht,ht'⟩ := hv.missed
  have he : extensionSpace U E F v ≤ joint U V E F :=
    sup_le le_sup_left (by rw [joint,cross_comm E V];exact (acted hv.mem).trans le_sup_right)
  have := cost_gap he t
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) t
  have hh : cost (extensionSpace U E F v) t ≤ cost (crossed U F) t := action_void ht'
  have := h.exact
  have := ht.more
  omega

theorem wide : 4 ≤ finrank F₃ (reserve U E F v) := by
  have he := held_dim E (crossed U F) v
  have hm := hv.upper h
  rw [h.five,h.short] at he
  unfold reserve extensionSpace at *
  omega

theorem lower : U ≤ reserve U E F v := by
  intro x hx
  refine ⟨h.left hx,?_⟩
  change v*x ∈ crossed U F
  rw [mul_comm]
  exact crossing hx (h.right hv.mem)

omit h in
theorem property (ht : t ⊆ supp v) (hh : cost V t ≤ 1) :
    localWords (crossed (reserve U E F v) V) t ≤ localWords (crossed U F) t :=
  line_cover hv.mem hh ht (fun _ hx => held_word hx)

end Hot

namespace FiveGap

variable (h : FiveGap U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem three_marks :
    ∃ r s t : Set I, Duo F r ∧ Duo F s ∧ Duo F t ∧
      Mark U V E F r ∧ Mark U V E F s ∧ Mark U V E F t ∧
      cost U r ≤ 1 ∧ cost U s ≤ 1 ∧ cost U t ≤ 1 ∧
      Disjoint r s ∧ Disjoint r t ∧ Disjoint s t ∧ r ∪ s ∪ t ⊆ spots U := by
  obtain ⟨x,y,z,ht⟩ := h.trio h.far
  obtain ⟨r,hr,hd,hm⟩ := h.mark_lane ht.fst
  obtain ⟨s,hs,hd',hm'⟩ := h.mark_lane ht.snd
  obtain ⟨t,hu,hd'',hm''⟩ := h.mark_lane ht.last
  exact ⟨r,s,t,hd,hd',hd'',hm,hm',hm'',
    (subcost _ hr).trans (one_band h.two ht.fst.mem ht.fst.ne),
    (subcost _ hs).trans (one_band h.two ht.snd.mem ht.snd.ne),
    (subcost _ hu).trans (one_band h.two ht.last.mem ht.last.ne),
    Disjoint.mono hr hs (band_disjoint h.two ht.fst.mem ht.snd.mem ht.left),
    Disjoint.mono hr hu (band_disjoint h.two ht.fst.mem ht.last.mem ht.right),
    Disjoint.mono hs hu (band_disjoint h.two ht.snd.mem ht.last.mem ht.tail),
    Set.union_subset (Set.union_subset (hr.trans Set.sdiff_subset) (hs.trans Set.sdiff_subset))
      (hu.trans Set.sdiff_subset)⟩

theorem no_cover (hv : v ∈ V) (hn : v ≠ 0)
    (hh : ∀ t, Mark U V E F t → t ⊆ band V v) : False := by
  obtain ⟨r,s,t,hd,hd',hd'',hm,hm',hm'',_,_,_,ha,hb,hc,_⟩ := h.three_marks
  have he := triple_ncard (hh _ hm) (hh _ hm') (hh _ hm'') ha hb hc
  rw [hd.size,hd'.size,hd''.size] at he
  have := h.capacity hv hn
  omega

theorem two_hot : ∃ v w, Hot U V E F v ∧ Hot U V E F w ∧ Apart F₃ v w := by
  obtain ⟨r,_,_,_,_,_,hm,_⟩ := h.three_marks
  obtain ⟨v,hv,_⟩ := hm.hot h
  obtain ⟨s,hs,hs'⟩ : ∃ s, Mark U V E F s ∧ ¬ s ⊆ band V v :=
    by_contra fun hn => h.no_cover hv.mem hv.ne (fun s hs => by_contra fun hp => hn ⟨s,hs,hp⟩)
  obtain ⟨w,hw,hh⟩ := hs.hot h
  refine ⟨v,w,hv,hw,Apart.symm ⟨hw.ne,?_⟩⟩
  intro hn
  obtain ⟨p,rfl⟩ := mem_span_singleton.mp hn
  exact hs' (fun i hi => ⟨hs.live hi,not_not.mpr (by rw [Pi.smul_apply,not_not.mp (hh hi).2,
    smul_zero])⟩)

theorem compressed (ht : t ⊆ spots V) (hu : cost U t ≤ 1) (hf : cost F t ≤ 1)
    (hc : crossed A V ≤ crossed U F) : cost (crossed A F) t ≤ 1 :=
  (linked_cost hc hu h.right ht hf).trans hf

omit h in
theorem vanished (hc : crossed A V ≤ crossed U F) :
    cost (crossed A F) (gap U V) = 0 := by
  refine cost_void _ _ ?_
  rintro i hi ⟨x,hx,hx'⟩
  obtain ⟨y,hy,hy'⟩ := hi.2
  exact hi.1 (hit_cross ⟨_,hc (crossing hx hy),mul_ne_zero hx' hy'⟩)

theorem no_hold (ha : A ≤ E) (hu : U ≤ A) (hd : 4 ≤ finrank F₃ A)
    (hc : crossed A V ≤ crossed U F) : False := by
  have he : finrank F₃ A = 4 := by
    by_contra hn
    have hh := Submodule.eq_of_le_of_finrank_le ha (by rw [h.five];omega)
    rw [hh] at hc
    have hm := h.exact
    rw [joint,sup_eq_left.mpr hc,h.short] at hm
    contradiction
  obtain ⟨r,s,t,h₁,h₂,h₃,m₁,m₂,m₃,u₁,u₂,u₃,d₁,d₂,d₃,hs⟩ := h.three_marks
  have hdis : Disjoint (r ∪ s ∪ t) (gap U V) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.1 (hs hi)
  have hn : (r ∪ s ∪ t ∪ gap U V).ncard = 8 := by
    rw [Set.ncard_union_eq hdis,Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨d₂,d₃⟩),
      Set.ncard_union_eq d₁,h₁.size,h₂.size,h₃.size,h.gap_size]
  let R := crossed A F
  let T := r ∪ s ∪ t ∪ gap U V
  have hcost : cost R T ≤ 3 := by
    have := h.compressed m₁.live u₁ h₁.cost hc
    have := h.compressed m₂.live u₂ h₂.cost hc
    have := h.compressed m₃.live u₃ h₃.cost hc
    have := vanished hc
    have := cost_split R r s
    have := cost_split R (r ∪ s) t
    have := cost_split R (r ∪ s ∪ t) (gap U V)
    unfold R T at *
    omega
  have hh : finrank F₃ (crossed U F) ≤ finrank F₃ (R ⊓ joint U V E F : Space F₃ I) :=
    finrank_mono (le_inf (cross_mono hu le_rfl) le_sup_left)
  have := finrank_sup_add_finrank_inf_eq R (joint U V E F)
  have := cost_gap (show R ≤ R ⊔ joint U V E F from le_sup_left) T
  have := h.short
  have := h.exact
  have := h.broad A ha hu he T hn.le
  unfold T R at *
  omega

theorem span_hot (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w) :
    reserve U E F v ⊔ reserve U E F w = E := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  by_contra! hh
  have he := Submodule.eq_of_le_of_finrank_le
    (le_sup_right : reserve U E F w ≤ reserve U E F v ⊔ reserve U E F w)
    (by have := hw.wide h; have := h.five;omega)
  apply h.no_hold inf_le_left (hv.lower h) (hv.wide h)
  rw [cross_two _ h.two' hv.mem hw.mem ha]
  exact sup_le held_action ((act_mono w (le_sup_left.trans he.ge)).trans held_action)

theorem covered (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (ht : Mark U V E F t) :
    t ⊆ band V v ∨ t ⊆ band V w := by
  rcases one_split ht.one hv.mem ht.live with hv'|hv'
  · rcases one_split ht.one hw.mem ht.live with hw'|hw'
    · exfalso
      apply not_le.mpr ht.more
      apply finrank_mono
      refine Submodule.map_le_iff_le_comap.mpr (cross_le.mpr ?_)
      intro x hx y hy
      obtain ⟨a,ha',b,hb',rfl⟩ := mem_sup.mp ((h.span_hot hv hw ha).ge hx)
      rw [add_mul]
      exact add_mem (Submodule.map_le_iff_le_comap.mp (hv.property hv' ht.one) (crossing ha' hy))
        (Submodule.map_le_iff_le_comap.mp (hw.property hw' ht.one) (crossing hb' hy))
    exact Or.inr fun _ hi => ⟨ht.live hi,hw' hi⟩
  exact Or.inl fun _ hi => ⟨ht.live hi,hv' hi⟩

theorem over_gap (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w) :
    gap U V ⊆ band V v ∪ band V w := by
  intro i hi
  exact (h.covered hv hw ha (h.mark_gap hi)).elim
    (fun hs => Or.inl (hs (Set.mem_singleton _))) (fun hs => Or.inr (hs (Set.mem_singleton _)))

theorem over_lane (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (hx : Lane U x) :
    2 ≤ (band U x ∩ (band V v ∪ band V w)).ncard := by
  obtain ⟨t,ht,hd,hm⟩ := h.mark_lane hx
  have he : t ⊆ band V v ∪ band V w :=
    (h.covered hv hw ha hm).elim (fun hs => hs.trans Set.subset_union_left)
      (fun hs => hs.trans Set.subset_union_right)
  exact hd.size.ge.trans (Set.ncard_mono (Set.subset_inter ht he))

theorem full_hit (hv : Hot U V E F v) (ht : t ⊆ spots U) (hu : cost U t ≤ 1)
    (hf : cost F t ≤ 2) (he : 4 ≤ cost E t) :
    2 ≤ (t ∩ band V v).ncard := by
  let B := extensionSpace U E F v
  have hb : cost B t ≤ 3 := by
    have := cost_gap (show crossed U F ≤ B from le_sup_left) t
    have : finrank F₃ B ≤ 6 := hv.upper h
    have := (cost_compressed hu F).trans hf
    have := h.short
    omega
  have hc := cost_earn (show action E v ≤ B from le_sup_right)
    (show t ∩ band V v ⊆ t from Set.inter_subset_left)
  rw [show cost (action E v) (t ∩ band V v) = 0 from cost_zero
    (fun _ hi hp => hi.2.2 (hit_action hp).2)] at hc
  have hf' : cost E (t ∩ supp v) ≤ cost (action E v) t := by
    rw [← cost_faithful (x := v) E (fun _ hi => hi.2)]
    exact subcost _ Set.inter_subset_left
  have hs : t ∩ supp v ∪ t ∩ band V v = t := by
    refine le_antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left) ?_
    intro i hi
    by_cases hn : v i = 0
    · exact Or.inr ⟨hi,h.live (ht hi),not_not.mpr hn⟩
    exact Or.inl ⟨hi,hn⟩
  have hh := cost_split E (t ∩ supp v) (t ∩ band V v)
  rw [hs] at hh
  have hh' := cost_le E (t ∩ band V v)
  have hn : (t ∩ band V v).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨i,hi⟩ := hn
  obtain ⟨x,hx,hx'⟩ := ht hi.1
  obtain ⟨y,hy,hy'⟩ := h.back.full i
  have := cost_pos hi (show Hit B i from ⟨_,mem_sup_left (crossing hx hy),mul_ne_zero hx' hy'⟩)
  omega

theorem full_count (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (hx : Lane U x) (hi : (band U x).ncard = 4)
    (hh : cost V (band U x) ≤ 1 ∨ 4 ≤ cost E (band U x)) :
    band U x ⊆ band V v ∪ band V w := by
  rcases hh with hh|hh
  · have hm := h.over_lane hv hw ha hx
    obtain ⟨i,hi,hu⟩ := Set.nonempty_of_ncard_ne_zero
      (show (band U x ∩ (band V v ∪ band V w)).ncard ≠ 0 by omega)
    have hl : band U x ⊆ spots V := Set.sdiff_subset.trans h.live
    rcases hu with hu|hu
    · have he := (one_split hh hv.mem hl).resolve_left (fun hn => hu.2 (hn hi))
      exact fun _ hj => Or.inl ⟨hl hj,he hj⟩
    have he := (one_split hh hw.mem hl).resolve_left (fun hn => hu.2 (hn hi))
    exact fun _ hj => Or.inr ⟨hl hj,he hj⟩
  have h₁ := h.full_hit hv (t := band U x) Set.sdiff_subset (one_band h.two hx.mem hx.ne)
    (h.price hx.mem hx.ne) hh
  have h₂ := h.full_hit hw (t := band U x) Set.sdiff_subset (one_band h.two hx.mem hx.ne)
    (h.price hx.mem hx.ne) hh
  have hd : Disjoint (band U x ∩ band V v) (band U x ∩ band V w) :=
    Disjoint.mono Set.inter_subset_right Set.inter_subset_right (band_disjoint h.two' hv.mem hw.mem ha)
  have he : band U x ∩ (band V v ∪ band V w) = band U x := by
    refine Set.eq_of_subset_of_ncard_le Set.inter_subset_left ?_
    rw [Set.inter_union_distrib_left,Set.ncard_union_eq hd]
    omega
  exact he.ge.trans Set.inter_subset_right

end FiveGap

abbrev duoSpace (F : Space F₃ I) (x y : I → F₃) :=
  mute F (supp x) ⊔ mute F (supp y)

namespace Frame

variable (h : Frame U V E F)
include h

theorem duo_dim (hf : cost F (spots U) = 4) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart F₃ x y) (hc : cost F (supp x) = 3) (hd : cost F (supp y) = 3) :
    finrank F₃ (duoSpace F x y) = 3 := by
  have he : mute F (supp x) ⊓ mute F (supp y) = mute F (spots U) := by
    refine le_antisymm ?_ ?_
    · rintro w ⟨hw,hw'⟩
      refine ⟨hw.1,Splice.discard.mpr ?_⟩
      intro i hi
      by_cases hh : i ∈ supp x
      · exact muted hw hh
      exact muted hw' (hit_band h.two hx hy ha ⟨hi,hh⟩)
    intro w hw
    exact ⟨⟨hw.1,Splice.discard.mpr fun _ hi => muted hw (supp_sub hx hi)⟩,
      ⟨hw.1,Splice.discard.mpr fun _ hi => muted hw (supp_sub hy hi)⟩⟩
  have hh := finrank_sup_add_finrank_inf_eq (mute F (supp x)) (mute F (supp y))
  rw [he] at hh
  have := cost_pay F (supp x)
  have := cost_pay F (supp y)
  have := cost_pay F (spots U)
  have := h.five'
  unfold duoSpace mute at *
  omega

theorem duo_local (hf : cost F (spots U) = 4) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart F₃ x y) (hc : cost F (supp x) = 3) (hd : cost F (supp y) = 3) :
    cost (duoSpace F x y) (band U x) ≤ 1 := by
  have he : mute F (supp y) ≤ mute (duoSpace F x y) (band U x) := fun w hw =>
    ⟨mem_sup_right hw,Splice.discard.mpr fun _ hi => muted hw (hit_band h.two hx hy ha hi)⟩
  have := finrank_mono he
  have := cost_pay F (supp y)
  have := cost_pay (duoSpace F x y) (band U x)
  have := h.duo_dim hf hx hy ha hc hd
  have := h.five'
  unfold mute at *
  omega

omit h [Fintype I] in
theorem duo_covered (U : Space F₃ I) (F : Space F₃ I) (x y : I → F₃) :
    spots (duoSpace F x y) ⊆ absent U ∪ band U x ∪ band U y := by
  rintro i ⟨z,hz,hz'⟩
  by_cases hh : i ∈ spots U
  · by_cases hm : x i = 0
    · exact Or.inl (Or.inr ⟨hh,not_not.mpr hm⟩)
    by_cases hn : y i = 0
    · exact Or.inr ⟨hh,not_not.mpr hn⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hz
    exact (hz' (by rw [Pi.add_apply,muted ha (show i ∈ supp x from hm),
      muted hb (show i ∈ supp y from hn),add_zero])).elim
  exact Or.inl (Or.inl hh)

theorem duo_low (hf : cost F (spots U) = 4) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart F₃ x y) (hc : cost F (supp x) = 3) (hd : cost F (supp y) = 3)
    (hr : cost E (band U x) ≤ 3) (hs : cost E (band U y) ≤ 3)
    (ht : t ⊆ spots U) (hl : Disjoint t (band U x)) (hm : Disjoint t (band U y)) :
    cost V t ≤ 1 := by
  let B := duoSpace F x y
  have hb : B ≤ F := sup_le inf_le_left inf_le_left
  have he : finrank F₃ B = 3 := h.duo_dim hf hx hy ha hc hd
  have hp := duo_covered U F x y
  have hp' : spots B ⊆ tᶜ := by
    intro i hi hi'
    rcases hp hi with (h₁|h₂)|h₃
    · exact h₁ (ht hi')
    · exact Set.disjoint_left.mp hl hi' h₂
    exact Set.disjoint_left.mp hm hi' h₃
  by_contra! hh
  have hdis : Disjoint B V := by
    refine Submodule.disjoint_def.mpr fun w hw hv => ?_
    have hk : mute V t = ⊥ := Submodule.finrank_eq_zero.mp (by
      have := cost_pay V t
      have := h.two'
      unfold mute
      omega)
    exact (mem_bot _).mp (hk.le ⟨hv,Splice.discard.mpr fun _ hi =>
      by_contra fun hn => hp' ⟨_,hw,hn⟩ hi⟩)
  have hc' : 2 ≤ cost B (spots U) := by
    have := cost_gap hb (spots U)
    have := h.five'
    omega
  have hu := (cost_increase B (Set.Subset.refl (spots U))).trans (cost_bound _ _)
  rw [cross_comm B U] at hu
  have ht := h.big_plane hb hdis
  rw [cross_comm E B] at ht
  have hh := cost_clear_on (A := crossed B E) (s := absent U ∪ band U x ∪ band U y) (by
    rw [cross_sites]
    exact Set.inter_subset_left.trans hp)
  have h₁ := (cost_compressed (h.duo_local hf hx hy ha hc hd) E).trans hr
  have h₂ := (cost_compressed (h.duo_local hf hy hx ha.symm hd hc) E).trans hs
  rw [duoSpace,sup_comm,← duoSpace] at h₂
  have := cost_split (crossed B E) (absent U) (band U x)
  have := cost_split (crossed B E) (absent U ∪ band U x) (band U y)
  have := (cost_le (crossed B E) (absent U)).trans h.face.few
  unfold B at *
  omega

end Frame

abbrev counted (V : Space F₃ I) (v w : I → F₃) := band V v ∪ band V w

abbrev Quartet.marked (q : Quartet U) (V : Space F₃ I) (v w : I → F₃) (i : Fin 4) :=
  (q.set i ∩ counted V v w).ncard

namespace Quartet

variable (q : Quartet U) {i j k l : Fin 4}

theorem split_total (hh : Quad i j k l) (t : Set I) :
    (q.set i ∩ t).ncard + (q.set j ∩ t).ncard + (q.set k ∩ t).ncard +
      (q.set l ∩ t).ncard = (spots U ∩ t).ncard := by
  have he : q.set i ∪ q.set j ∪ q.set k ∪ q.set l = spots U := by
    refine le_antisymm (Set.union_subset (Set.union_subset
      (Set.union_subset (q.sub i) (q.sub j)) (q.sub k)) (q.sub l)) ?_
    intro p hp
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (q.cover.ge hp)
    rcases hh.total m with rfl|rfl|rfl|rfl
    · exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inl (Or.inl (Or.inr hm))
    · exact Or.inl (Or.inr hm)
    exact Or.inr hm
  have hd {p m} (hn : p ≠ m) : Disjoint (q.set p ∩ t) (q.set m ∩ t) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left (q.disjoint hn)
  rw [← he,Set.union_inter_distrib_right,Set.union_inter_distrib_right,
    Set.union_inter_distrib_right,Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hd hh.il,hd hh.jl⟩,hd hh.kl⟩),
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd hh.ik,hd hh.jk⟩),
    Set.ncard_union_eq (hd hh.ij)]

end Quartet

namespace FiveGap

variable (h : FiveGap U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem total (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (hh : Quad i j k l) :
    q.marked V v w i + q.marked V v w j + q.marked V v w k + q.marked V v w l ≤ 8 := by
  unfold Quartet.marked
  rw [q.split_total hh]
  have hdis : Disjoint (spots U ∩ counted V v w) (gap U V) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.1 hi.1
  have he := (pair_ncard Set.inter_subset_right (h.over_gap hv hw ha) hdis).trans
    (Set.ncard_union_le _ _)
  have := h.capacity hv.mem hv.ne
  have := h.capacity hw.mem hw.ne
  have := h.gap_size
  unfold counted at *
  omega

theorem min_count (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (hi : 2 ≤ (q.set i).ncard) : 2 ≤ q.marked V v w i :=
  h.over_lane hv hw ha ⟨q.mem i,q.nz i,hi⟩

theorem max_count (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (hi : (q.set i).ncard = 4) (hc : cost V (q.set i) ≤ 1 ∨ 4 ≤ cost E (q.set i)) :
    q.marked V v w i = 4 := by
  have he : q.set i ⊆ counted V v w :=
    h.full_count hv hw ha ⟨q.mem i,q.nz i,by exact hi.ge.trans' (by decide)⟩ hi hc
  rw [Quartet.marked,Set.inter_eq_self_of_subset_left he,hi]

theorem unrelated (hij : i ≠ j)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4)
    (hr : cost E (q.set i) ≤ 3) (hs : cost E (q.set j) ≤ 3)
    (ht : t ⊆ spots U) (hl : Disjoint t (q.set i)) (hm : Disjoint t (q.set j)) :
    cost V t ≤ 1 :=
  h.duo_low h.fee (q.mem i) (q.mem j) (q.apart _ _ hij)
    (h.four (q.mem i) (q.nz i) hi).2.1 (h.four (q.mem j) (q.nz j) hj).2.1 hr hs ht hl hm

theorem private_three (hh : Quad i j k l)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4) (hk : (q.set k).ncard = 4) :
    cost E (q.set i) ≤ 3 := by
  by_contra! hbig
  obtain ⟨v,w,hv,hw,ha⟩ := h.two_hot
  have := h.max_count q hv hw ha hi (Or.inr hbig)
  have := h.min_count q hv hw ha (i := j) (by omega)
  have := h.min_count q hv hw ha (i := k) (by omega)
  have := h.total q hv hw ha hh
  have hl : cost E (q.set j) ≤ 3 := by
    by_contra! hn
    have := h.max_count q hv hw ha hj (Or.inr hn)
    omega
  have hm : cost E (q.set k) ≤ 3 := by
    by_contra! hn
    have := h.max_count q hv hw ha hk (Or.inr hn)
    omega
  have he := h.unrelated q hh.jk hj hk hl hm (q.sub i) (q.disjoint hh.ij) (q.disjoint hh.ik)
  exact (not_le.mpr hbig) (h.reverse_cost ((q.sub i).trans h.live) he)

theorem no_three (hh : Quad i j k l)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4) (hk : (q.set k).ncard = 4) : False := by
  have h₁ := h.private_three q hh hi hj hk
  have h₂ := h.private_three q hh.swap hj hi hk
  have h₃ := h.private_three q hh.flip.swap hk hi hj
  obtain ⟨v,w,hv,hw,ha⟩ := h.two_hot
  have := h.max_count q hv hw ha hi (Or.inl (h.unrelated q hh.jk hj hk h₂ h₃ (q.sub i)
    (q.disjoint hh.ij) (q.disjoint hh.ik)))
  have := h.max_count q hv hw ha hj (Or.inl (h.unrelated q hh.ik hi hk h₁ h₃ (q.sub j)
    (q.disjoint hh.ij.symm) (q.disjoint hh.jk)))
  have := h.min_count q hv hw ha (i := k) (by omega)
  have := h.total q hv hw ha hh
  omega

theorem two_left (hh : Quad i j k l)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4)
    (hk : (q.set k).ncard = 2) (hl : (q.set l).ncard = 2) :
    2 ≤ cost V (q.set i) ∧ cost E (q.set i) ≤ 3 := by
  obtain ⟨v,w,hv,hw,ha⟩ := h.two_hot
  have := h.min_count q hv hw ha (i := j) (by omega)
  have := h.min_count q hv hw ha hk.ge
  have := h.min_count q hv hw ha hl.ge
  have := h.total q hv hw ha hh
  have hn := mt (h.max_count q hv hw ha hi) (by omega)
  omega

theorem duo (hi : (q.set i).ncard = 2) : Duo F (q.set i) :=
  ⟨hi,h.low (q.mem i) (q.nz i) hi.le⟩

theorem another (hv : Hot U V E F v) : ∃ w, Hot U V E F w ∧ Apart F₃ v w := by
  obtain ⟨s,hs,hs'⟩ : ∃ s, Mark U V E F s ∧ ¬ s ⊆ band V v :=
    by_contra fun hn => h.no_cover hv.mem hv.ne (fun s hs => by_contra fun hp => hn ⟨s,hs,hp⟩)
  obtain ⟨w,hw,hh⟩ := hs.hot h
  refine ⟨w,hw,Apart.symm ⟨hw.ne,?_⟩⟩
  intro hn
  obtain ⟨p,rfl⟩ := mem_span_singleton.mp hn
  exact hs' (fun i hi => ⟨hs.live hi,not_not.mpr (by rw [Pi.smul_apply,not_not.mp (hh hi).2,
    smul_zero])⟩)

theorem against_pair (hv : Hot U V E F v) (hw : Hot U V E F w) (ha : Apart F₃ v w)
    (ht : t ⊆ band V v) (hn : t.ncard = 4) (hd : Disjoint t (q.set i))
    (hi : (q.set i).ncard = 4) :
    ∃ r ⊆ q.set i, r.ncard = 2 ∧ r ⊆ band V w := by
  obtain ⟨r,hr,hd',hm⟩ := h.mark_lane (x := q.word i) ⟨q.mem i,q.nz i,by
    change 2 ≤ (q.set i).ncard; omega⟩
  refine ⟨r,hr,hd'.size,(h.covered hv hw ha hm).resolve_left ?_⟩
  intro hh
  have := pair_ncard ht hh (Disjoint.mono_right hr hd)
  have := h.capacity hv.mem hv.ne
  have := hd'.size
  omega

theorem marked_pair (hh : Quad i j k l)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4)
    (hk : (q.set k).ncard = 2) (hl : (q.set l).ncard = 2) :
    ∃ w, Hot U V E F w ∧ q.set k ∪ q.set l ⊆ supp w ∧
      ∃ p ∈ gap U V, w p ≠ 0 := by
  let T := q.set k ∪ q.set l
  have ht : T.ncard = 4 := by rw [Set.ncard_union_eq (q.disjoint hh.kl),hk,hl]
  have hs : T ⊆ spots U := Set.union_subset (q.sub k) (q.sub l)
  have hdi : Disjoint T (q.set i) :=
    Set.disjoint_union_left.mpr ⟨q.disjoint hh.ik.symm,q.disjoint hh.il.symm⟩
  have hdj : Disjoint T (q.set j) :=
    Set.disjoint_union_left.mpr ⟨q.disjoint hh.jk.symm,q.disjoint hh.jl.symm⟩
  have hv := h.unrelated q hh.ij hi hj (h.two_left q hh hi hj hk hl).2
    (h.two_left q hh.swap hj hi hk hl).2 hs hdi hdj
  obtain ⟨v,hv,hv',hv''⟩ := annihilating_word h.two' hv
  have hm : Hot U V E F v := ⟨hv,hv',q.set k,h.mark_pair (q.sub k) (q.one k) (h.duo q hk),
    Set.subset_union_left.trans hv''⟩
  have hu : T ⊆ band V v := fun _ h' => ⟨h.live (hs h'),hv'' h'⟩
  obtain ⟨w,hw,ha⟩ := h.another hm
  refine ⟨w,hw,(fun _ hp => hit_band h.two' hv hw.mem ha (hu hp)),?_⟩
  by_contra! hmiss
  have hg : gap U V ⊆ band V w := fun i hp => ⟨hp.2,not_not.mpr (hmiss i hp)⟩
  obtain ⟨r,hr,hr',hr''⟩ := h.against_pair q hm hw ha hu ht hdi hi
  obtain ⟨s,hs,hs',hs''⟩ := h.against_pair q hm hw ha hu ht hdj hj
  have hd : Disjoint (spots U) (gap U V) := Set.disjoint_left.mpr fun _ hi hj => hj.1 hi
  have := triple_ncard hr'' hs'' hg (Disjoint.mono hr hs (q.disjoint hh.ij))
    (Disjoint.mono_left (hr.trans (q.sub i)) hd) (Disjoint.mono_left (hs.trans (q.sub j)) hd)
  have := h.gap_size
  have := h.capacity hw.mem hw.ne
  omega

theorem gain_lower (ha : A ≤ E) (hu : U ≤ A) (hd : 4 ≤ finrank F₃ A) :
    6 ≤ finrank F₃ (crossed U F ⊔ crossed A V : Space F₃ I) := by
  by_contra! hh
  have he := Submodule.eq_of_le_of_finrank_le
    (le_sup_left : crossed U F ≤ crossed U F ⊔ crossed A V) (by rw [h.short];omega)
  exact h.no_hold ha hu hd (le_sup_right.trans he.ge)

theorem one_more (ha : A ≤ E) (hu : U ≤ A) (hd : 4 ≤ finrank F₃ A) (t : Set I) :
    cost (crossed A F ⊔ joint U V E F) t ≤ cost (crossed A F) t + 1 := by
  have hl := (h.gain_lower ha hu hd).trans
    (finrank_mono (show crossed U F ⊔ crossed A V ≤ crossed A F ⊓ joint U V E F from
      le_inf (sup_le (cross_mono hu le_rfl) (cross_mono le_rfl h.right))
        (sup_le le_sup_left ((cross_mono ha le_rfl).trans le_sup_right))))
  have := finrank_sup_add_finrank_inf_eq (crossed A F) (joint U V E F)
  have := cost_gap (show crossed A F ≤ crossed A F ⊔ joint U V E F from le_sup_left) t
  have := h.exact
  omega

omit h in
theorem reach (hw : Hot U V E F w) (ht : t ⊆ supp w) (hv : cost V t ≤ 1) :
    cost (crossed (reserve U E F w) V) t ≤ cost (crossed U F) t :=
  finrank_mono (hw.property ht hv)

theorem reserved (hw : Hot U V E F w) (ha : cost U t ≤ 1)
    (ht : t ⊆ supp w) (hf : cost F t ≤ 1) :
    cost (crossed (reserve U E F w) F) t ≤ 1 := by
  have he : cost F t ≤ cost V t := by
    rcases t.eq_empty_or_nonempty with h₁|⟨p,hp⟩
    · have := cost_le F t
      rw [h₁,Set.ncard_empty] at *
      omega
    exact hf.trans (cost_pos hp ⟨_,hw.mem,ht hp⟩)
  rw [cost_replaced _ h.right he]
  exact (reach hw ht ((cost_mono h.right _).trans hf)).trans
    ((cost_compressed ha _).trans hf)

theorem reserved_four (hw : Hot U V E F w) (hv : Hot U V E F v) (ha : Apart F₃ w v)
    (hi : 2 ≤ cost V (q.set i)) :
    cost (crossed (reserve U E F w) F) (q.set i) ≤ 3 := by
  have hh : crossed (reserve U E F w) V ≤ extensionSpace U E F v := by
    rw [cross_two _ h.two' hw.mem hv.mem ha]
    exact sup_le_sup held_action (act_mono _ inf_le_left)
  have hf : cost F (q.set i) ≤ 2 := h.price (q.mem i) (q.nz i)
  rw [cost_replaced _ h.right (hf.trans hi)]
  apply le_trans (cost_mono hh _)
  have := cost_gap (show crossed U F ≤ extensionSpace U E F v from le_sup_left) (q.set i)
  have := hv.upper h
  have := h.short
  have := cost_compressed (q.one i) F
  omega

theorem no_pair (hh : Quad i j k l)
    (hi : (q.set i).ncard = 4) (hj : (q.set j).ncard = 4)
    (hk : (q.set k).ncard = 2) (hl : (q.set l).ncard = 2) : False := by
  obtain ⟨w,hw,ht,p,hp,hp'⟩ := h.marked_pair q hh hi hj hk hl
  obtain ⟨v,hv,ha⟩ := h.another hw
  let A := reserve U E F w
  let R := crossed A F
  have hc : cost R (spots U) ≤ 8 := by
    have hs : spots U ⊆ q.set i ∪ q.set j ∪ q.set k ∪ q.set l := by
      intro p hp
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (q.cover.ge hp)
      rcases hh.total m with rfl|rfl|rfl|rfl
      · exact Or.inl (Or.inl (Or.inl hm))
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
      exact Or.inr hm
    have h₁ : cost R (q.set i) ≤ 3 :=
      h.reserved_four q hw hv ha (h.two_left q hh hi hj hk hl).1
    have h₂ : cost R (q.set j) ≤ 3 :=
      h.reserved_four q hw hv ha (h.two_left q hh.swap hj hi hk hl).1
    have h₃ : cost R (q.set k) ≤ 1 :=
      h.reserved hw (q.one k) (Set.subset_union_left.trans ht) (h.duo q hk).cost
    have h₄ : cost R (q.set l) ≤ 1 :=
      h.reserved hw (q.one l) (Set.subset_union_right.trans ht) (h.duo q hl).cost
    have := subcost R hs
    have := cost_split R (q.set i) (q.set j)
    have := cost_split R (q.set i ∪ q.set j) (q.set k)
    have := cost_split R (q.set i ∪ q.set j ∪ q.set k) (q.set l)
    omega
  have hz : cost R {p} = 0 := by
    refine cost_void _ _ ?_
    rintro i rfl ⟨x,hx,hx'⟩
    exact hp.1 (hit_cross ⟨_,held_word hx,mul_ne_zero hx' hp'⟩)
  let T := spots U ∪ {p}
  have hm : T.ncard = 13 := by
    unfold T; rw [Set.union_comm,Set.singleton_union,Set.ncard_insert_of_notMem hp.1,h.span]
  have hA : A ≤ E := inf_le_left
  have hU : U ≤ A := hw.lower h
  have hd : 4 ≤ finrank F₃ A := hw.wide h
  have hh : cost R T ≤ 8 := (cost_split _ _ _).trans (by omega)
  have := h.one_more hA hU hd T
  have := h.lower_left hU hA
  have := h.exact
  have := h.size
  have := cost_drop (R ⊔ joint U V E F) T
  unfold R at *
  omega

theorem impossible : False := by
  obtain ⟨q⟩ := quartet h.two
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => (q.set j).ncard) univ_nonempty
  obtain ⟨j,k,l,hh,h₁,h₂⟩ := sort_around i (fun j => (q.set j).ncard)
  have h₃ := hi j (mem_univ _)
  have hp (m : Fin 4) : (q.set m).ncard ≤ 2 ∨ (q.set m).ncard = 4 :=
    h.pattern h.far (q.mem m) (q.nz m)
  have := hp i
  have := hp j
  have := hp k
  have := hp l
  have := q.total.trans h.span
  have := hh.sum (fun i => (q.set i).ncard)
  by_cases hk : (q.set k).ncard = 4
  · exact h.no_three q hh (by omega) (by omega) hk
  exact h.no_pair q hh (by omega) (by omega) (by omega) (by omega)

end FiveGap

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

structure LastPair (a b c : I → M F₃) (P Q : Lines F₃) (s d e : Set I) : Prop
    extends Stage a b c P Q s d e where
  bands : SixBand (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q)
  far : (absent (cRead a s (normal Q))).ncard = 4

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem last_pair (ht : (both a c P Q s).ncard = 2)
    (hg : (holes a c P Q s).Nonempty) : LastPair a b c P Q s d e := by
  have hf := OneExtra.two_extra h ht hg
  have hl : spots (cRead a s (normal Q)) ⊆ spots (rRead c s (normal P)) :=
    fun i hi => by_contra fun hp => h.one_side ht hg ⟨i,hp,hi⟩
  have hc := h.private_gap ht hg
  have he := h.frame.seven_eq ht.ge
  refine ⟨h,⟨h.frame,ht,hc,?_,hl⟩,hf⟩
  have hm := h.frame.extra hg
  have := h.frame.five_left
  by_contra hn
  exact FiveGap.impossible ⟨⟨h.frame,hc,by omega⟩,hf,ht,hl,h.broad he⟩

end Stage

section

open High

namespace LastPair

variable (h : LastPair a b c P Q s d e)
include h

theorem gap_size : (holes a c P Q s).ncard = 2 := by
  have hh := gap_card (cRead a s (normal Q)) (rRead c s (normal P))
  rw [h.bands.double,h.far] at hh
  exact Nat.add_right_cancel hh

theorem has : (holes a c P Q s).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [h.gap_size];decide)

theorem gap_word (he : cRead b s L = ann (shieldCode a c P Q s)) :
    ∃ Y ∈ byCols L, Y ≠ 0 ∧ supp (words b s Y) ⊆ holes a c P Q s := by
  have hm := h.bands.shield_gap ∅
  rw [Set.empty_union] at hm
  have hc : cost (shieldCode a c P Q s) (holes a c P Q s) ≤ 1 :=
    hm.trans (Nat.add_le_add_right ((cost_le _ _).trans (Set.ncard_empty _).le) _)
  have hh := local_ann (shieldCode a c P Q s) (holes a c P Q s)
  rw [h.gap_size] at hh
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim
    (A := mute (ann (shieldCode a c P Q s)) (holes a c P Q s)ᶜ) (by omega)
  obtain ⟨Y,hy,rfl⟩ := he.ge hx.1
  exact ⟨_,hy,by rintro rfl;exact hx' (map_zero _),fun i hi => by_contra fun hn =>
    hi (muted hx hn)⟩

theorem gap_full (hy : Y ≠ 0) (hs : supp (words b s Y) ⊆ holes a c P Q s) :
    supp (words b s Y) = holes a c P Q s := by
  let T := supp (words b s Y)
  let C := crossCode a c P Q s
  have hw : words b s Y ≠ 0 := fun hh => hy (h.injective (hh.trans (map_zero _).symm))
  have hh := local_ann C T
  have hl : F₃ ∙ (words b s Y) ≤ mute (ann C) Tᶜ := by
    refine (span_singleton_le_iff_mem _ _).mpr ⟨h.lift_space.le ⟨_,rfl⟩,Splice.discard.mpr ?_⟩
    exact fun i hi => by_contra fun hn => hi hn
  have hd := finrank_mono hl
  rw [finrank_span_singleton hw] at hd
  obtain ⟨i,hi⟩ : T.Nonempty := by
    by_contra hn
    exact hw (funext fun i => by_contra fun hi => hn ⟨i,hi⟩)
  obtain ⟨x,hx,hx'⟩ := h.frame.face.full i
  obtain ⟨y,hy,hy'⟩ := (hs hi).2
  have hc := cost_pos hi (show Hit C i from ⟨_,mem_sup_right (crossing hx hy),mul_ne_zero hx' hy'⟩)
  exact Set.eq_of_subset_of_ncard_le hs (by rw [h.gap_size];change 2 ≤ T.ncard;omega)

omit h [Fintype I] in
theorem gap_confined (hs : supp (words b s Y) ⊆ holes a c P Q s) :
    Confined a b Q s Y :=
  fun i hi hi' hk => (hs (show (⟨i,hi⟩ : s) ∈ supp (words b s Y) from hi')).1
    ((hit_read _ _ _).mpr hk)

theorem gap_apart (hy : Y.rank = 1) (hs : supp (words b s Y) = holes a c P Q s)
    (hz : Spot a b c P Q s o Z) : cPart Z ≠ cPart Y := by
  intro he
  let T := F₃ ∙ Z ⊔ F₃ ∙ Y
  have hp : Apart F₃ Z Y := by
    refine ⟨hz.ne,?_⟩
    obtain ⟨i,hi⟩ := h.has
    have hn : i ≠ o := by rintro rfl;exact hz.place.2 hi.2
    rintro hh
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
    exact hs.ge hi (by rw [map_smul,hz.point,Pi.smul_apply,Pi.single_eq_of_ne hn,smul_zero])
  have ht : T ≤ byCols (cPart Y) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (by rw [← he];exact columns _))
      ((span_singleton_le_iff_mem _ _).mpr (columns _))
  have hm := h.caps.pencil h.formula.cycle ((cPart_dim _).trans hy) ht
    hp.dim.ge (hp.seen_union hp.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) b).symm
  have hc : seen b Z ∪ seen b Y ⊆ d ∪ e ∪ ({o.val} ∪ Subtype.val '' holes a c P Q s) := by
    apply Set.union_subset
    · exact (h.on_outside hz).trans (Set.union_subset_union_right _ Set.subset_union_left)
    exact (h.over_set hs.le).trans (Set.union_subset
      (Set.subset_union_right.trans Set.subset_union_right) Set.subset_union_left)
  have hh := hm.1.trans ((Set.ncard_mono hc).trans (Set.ncard_union_le _ _))
  rw [Set.ncard_union_eq h.turns,h.left,h.right] at hh
  have hl := Set.ncard_union_le ({o.val} : Set I) (Subtype.val '' holes a c P Q s)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,h.gap_size,Set.ncard_singleton] at hl
  omega

theorem gap_d (hy : Y.rank = 1) (hs : supp (words b s Y) = holes a c P Q s) :
    (part b Y d).ncard ≤ 1 := by
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (by toFinite_tac)).mp h.at_least_two
  obtain ⟨X,hx⟩ := h.spot hi
  obtain ⟨Z,hz⟩ := h.spot hj
  have hl := Set.disjoint_left.mpr (show ∀ ⦃k⦄, k ∈ part b X d → k ∈ part b Y d → False from
    fun _ hk hk' => h.gap_apart hy hs hx (h.shared_column hx.confined (gap_confined hs.le)
      (h.spot_rank hx) hy hk hk'))
  have hr := Set.disjoint_left.mpr (show ∀ ⦃k⦄, k ∈ part b Z d → k ∈ part b Y d → False from
    fun _ hk hk' => h.gap_apart hy hs hz (h.shared_column hz.confined (gap_confined hs.le)
      (h.spot_rank hz) hy hk hk'))
  have hh := Set.ncard_mono (show part b X d ∪ part b Z d ∪ part b Y d ⊆ d from
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      Set.inter_subset_left)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hl,hr⟩),
    Set.ncard_union_eq (h.distinct_spots hx hz hij),h.left] at hh
  have := (Set.ncard_pos (by toFinite_tac)).mpr (h.hits hx).1
  have := (Set.ncard_pos (by toFinite_tac)).mpr (h.hits hz).1
  omega

theorem gap_weight (hy : Y.rank = 1) (hn : Y ≠ 0) (hs : supp (words b s Y) = holes a c P Q s) :
    wt b Y = 3 + (part b Y e).ncard := by
  let T := Subtype.val '' holes a c P Q s
  have he : seen b Y = T ∪ (part b Y d ∪ part b Y e) := by
    refine Set.Subset.antisymm ?_ (Set.union_subset ?_
      (Set.union_subset Set.inter_subset_right Set.inter_subset_right))
    · intro i hi
      rcases h.over_set hs.le hi with hi'|hd|he
      · exact Or.inl hi'
      · exact Or.inr (Or.inl ⟨hd,hi⟩)
      exact Or.inr (Or.inr ⟨he,hi⟩)
    rintro _ ⟨i,hi,rfl⟩
    exact hs.ge hi
  have hd : Disjoint T (part b Y d ∪ part b Y e) :=
    Disjoint.mono (show T ⊆ s from by rintro _ ⟨i,_,rfl⟩;exact i.property)
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left)
      (Set.disjoint_union_right.mpr ⟨h.s_left,h.s_right⟩)
  have hc : T.ncard = 2 := (Set.ncard_image_of_injective _ Subtype.val_injective).trans h.gap_size
  rw [wt,he,Set.ncard_union_eq hd,hc,Set.ncard_union_eq (Disjoint.mono
    Set.inter_subset_left Set.inter_subset_left h.turns)]
  have hg := h.gap_d hy hs
  have := (Set.ncard_pos (by toFinite_tac)).mpr (h.shown (gap_confined hs.le) hn)
  unfold part at hg this ⊢
  omega

theorem gap_atom (hl : finrank F₃ L = 1) (ha : e ⊆ active b (byCols L))
    (hy : Y ∈ byCols L) (hn : Y ≠ 0) (hs : supp (words b s Y) = holes a c P Q s) :
    wt b Y = 3 := by
  have hr := pure_cols hl le_rfl _ hy hn
  have hw := h.gap_weight hr hn hs
  by_cases hh : (part b Y e).Nonempty
  · obtain ⟨i,hi⟩ := hh
    have hc : e ⊆ active (flipList b) (byRows L) := by
      rw [← turn_cols,flip_active]
      exact ha
    have he := h.swap.all_d hl hc (flip_rows.mpr hy)
      (show i ∈ part (flipList b) Yᵀ e by rw [part,seen_transpose];exact hi)
    rw [seen_transpose] at he
    rw [part,Set.inter_eq_left.mpr he,h.right] at hw
    have := h.caps.dyad h.formula.cycle h.length hr
    omega
  rw [Set.not_nonempty_iff_eq_empty.mp hh,Set.ncard_empty] at hw
  exact hw

omit h [Fintype I] in
theorem common_vanish (hy : Y ∈ byCols L) (hz : Z ∈ byCols L)
    (hl : finrank F₃ L = 1) (hn : Y ≠ 0) (hh : X * Y = 0) : X * Z = 0 := by
  have he : cPart Y = L := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy)
    ((cPart_dim _).trans ((pure_cols hl le_rfl _ hy hn).trans hl.symm))
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨v,hv⟩ := he.ge (cPart_le.mpr hz (show Z *ᵥ Pi.single i 1 ∈ cPart Z from ⟨_,rfl⟩))
  change Y *ᵥ v = Z *ᵥ Pi.single i 1 at hv
  rw [← mulVec_mulVec,← hv,mulVec_mulVec,hh,zero_mulVec,zero_mulVec]

theorem gap_avoid {T : Set s} (hl : finrank F₃ L = 1) (hp : H ≤ byCols L)
    (hy : Y ∈ H) (hn : Y ≠ 0)
    (hc : cost (cRead a s (normal Q)) T ≤ 1) (hs : ∀ Z ∈ H, supp (words b s Z) ⊆ T) :
    ¬ d ⊆ active b H := by
  intro hd
  obtain ⟨X,hx,hx',hz,ht⟩ := h.avoid (pure_cols hl hp _ hy hn) hc
  refine hx' (h.hidden h.far h.bands.six hx ?_)
  intro p hpd
  obtain ⟨Z,hz',hpz⟩ := hd hpd
  have he : seen a X ∩ seen b Z ⊆ d := by
    intro i hi
    refine (h.outer ⟨X,cols_sub h.dual.align hx,hi.1⟩).resolve_left ?_
    intro hp
    exact hi.1 (ht ⟨i,hp⟩ (hs Z hz' (show (⟨i,hp⟩ : s) ∈ supp (words b s Z) from hi.2)))
  have hm := mixed h.formula he
  have hh := synth_dim c d
  rw [h.d_width] at hh
  have hinj : Function.Injective (synth c d) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hz0 : words a d X * words b d Z = 0 :=
    hinj (by rw [hm,common_vanish (hp hy) (hp hz') hl hn hz,map_zero])
  exact (mul_eq_zero.mp (show trace (a p * X) * trace (b p * Z) = 0 from
    congrFun hz0 ⟨p,hpd⟩)).resolve_right hpz

theorem gap_large {T : Set s} (hl : finrank F₃ L = 1) (hp : H ≤ byCols L)
    (hy : Y ∈ H) (hn : Y ≠ 0) (hm : supp (words b s Y) = holes a c P Q s)
    (hh : 2 ≤ finrank F₃ H)
    (hc : cost (cRead a s (normal Q)) T ≤ 1) (hs : ∀ Z ∈ H, supp (words b s Z) ⊆ T) :
    6 ≤ T.ncard := by
  let D := d ∩ active b H
  let R := e ∩ active b H
  have hd : D.ncard < 3 := by
    rw [← h.left]
    exact Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun he =>
      h.gap_avoid hl hp hy hn hc hs (he.trans Set.inter_subset_right)⟩
  have hr : R.ncard ≤ 3 := (Set.ncard_mono Set.inter_subset_left).trans h.right.le
  have he : active b H ⊆ Subtype.val '' T ∪ (D ∪ R) := by
    rintro i ⟨Z,hz,hi⟩
    rcases h.over_set (hs Z hz) hi with hi'|hd|hr
    · exact Or.inl hi'
    · exact Or.inr (Or.inl ⟨hd,Z,hz,hi⟩)
    exact Or.inr (Or.inr ⟨hr,Z,hz,hi⟩)
  have hc' := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hc'
  have := Set.ncard_union_le D R
  have hm' := h.caps.pencil h.formula.cycle hl hp hh rfl
  by_contra hn'
  have hh' : e ⊆ active b H :=
    (Set.eq_of_subset_of_ncard_le (show R ⊆ e from Set.inter_subset_left)
      (by rw [h.right];have := hm'.1;omega)).ge.trans Set.inter_subset_right
  have ha := h.gap_atom hl (hh'.trans (active_mono _ hp)) (hp hy) hn hm
  have := (hm'.2.2 _ hy ha).1
  omega

theorem gap_rank {T : Set s} (ht : T ⊆ spots (cRead a s (normal Q)))
    (hc : cost (cRead a s (normal Q)) T ≤ 1) (hn : T.ncard ≤ 3) :
    T.ncard ≤ cost (crossed (sliceRead a c P Q s) (rRead c s Q)) T := by
  obtain ⟨L,hl,he⟩ := h.shield_ann h.bands
  obtain ⟨Y,hy,hy',hs⟩ := h.gap_word he
  let R := T ∪ holes a c P Q s
  let B := mute (ann (shieldCode a c P Q s)) Rᶜ
  let H := B.comap (words b s)
  have he' : B ≤ (byCols L).map (words b s) := he.ge.trans' inf_le_left
  have hh : H.map (words b s) = B :=
    Submodule.map_comap_eq_of_le (by intro x hx; obtain ⟨Y,_,rfl⟩ := he' hx; exact ⟨_,rfl⟩)
  have hp : H ≤ byCols L := by
    intro Y hy
    obtain ⟨Z,hz,hh'⟩ := he' (hh.le ⟨Y,hy,rfl⟩)
    exact h.injective hh' ▸ hz
  have hyh : Y ∈ H :=
    show words b s Y ∈ B from ⟨he.le ⟨_,hy,rfl⟩,Splice.discard.mpr fun i hi =>
      by_contra fun hn => hi (Or.inr (hs hn))⟩
  have hd : Disjoint T (holes a c P Q s) := Set.disjoint_left.mpr fun _ hi hj => hj.1 (ht hi)
  have hr : R.ncard = T.ncard + 2 := by rw [Set.ncard_union_eq hd,h.gap_size]
  have hcr : cost (cRead a s (normal Q)) R ≤ 1 := by
    have hh := cost_split (cRead a s (normal Q)) T (holes a c P Q s)
    rw [cost_zero (fun i (hi : i ∈ holes a c P Q s) => hi.1),add_zero] at hh
    exact hh.trans hc
  by_contra hm
  have hd' : 2 ≤ finrank F₃ H := by
    have hg : cost (shieldCode a c P Q s) R ≤
        cost (crossed (sliceRead a c P Q s) (rRead c s Q)) T + 1 := h.bands.shield_gap T
    have ha := Submodule.finrank_map_le (words b s) H
    rw [hh] at ha
    have hb := local_ann (shieldCode a c P Q s) R
    change _ + finrank F₃ B = R.ncard at hb
    omega
  have := h.gap_large hl hp hyh hy' (h.gap_full hy' hs) hd' hcr (fun Z hz i hi =>
    by_contra fun hn => hi (muted (show words b s Z ∈ B from hz) hn))
  omega

end LastPair

end

structure FinalFrame (U V E F : Space F₃ I) : Prop extends SixBand U V E F where
  far : (absent U).ncard = 4
  short : ∀ {t}, t ⊆ spots U → cost U t ≤ 1 → t.ncard ≤ 3 →
    t.ncard ≤ cost (crossed (blade U V E) F) t

theorem LastPair.final_frame (h : LastPair a b c P Q s d e) :
    FinalFrame (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q) := by
  exact ⟨h.bands,h.far,h.gap_rank⟩

end

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace FinalFrame

variable (h : FinalFrame U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem span : (spots U).ncard = 12 := by
  have := seats_card U
  have := h.size
  have := h.far
  omega

theorem limit (ht : t ⊆ spots U) (hu : cost U t ≤ 1) : t.ncard ≤ 4 := by
  have := h.line_size ht hu
  have := h.far
  omega

theorem count_gap : (gap U V).ncard = 2 := by
  have := gap_card U V
  have := h.double
  have := h.far
  omega

theorem opposite : (absent V).ncard = 2 := by
  have he : same U V = absent V := Set.inter_eq_self_of_subset_right
    (Set.compl_subset_compl.mpr h.live)
  rw [← he,h.double]

theorem reverse : 5 ≤ cost E (spots V) := by
  by_contra! hh
  have := (h.swap.alt_private (by omega)).2
  have := h.opposite
  omega

theorem capacity (hv : v ∈ V) (hn : v ≠ 0) : (band V v).ncard ≤ 5 := by
  have := (h.swap.group_rank hv hn h.reverse).2
  have := h.opposite
  omega

theorem reverse_cost (ht : t ⊆ spots V) (hh : cost V t ≤ 1) : cost E t ≤ 3 :=
  h.swap.line_limit ht hh (by rw [same,Set.inter_comm,← same,h.double])

theorem shield_main : 10 ≤ cost (crossed (blade U V E) F) (spots U) := by
  have hh := cost_split (shield U V E F) (spots U ∪ gap U V) (same U V)
  have he : spots U ∪ gap U V ∪ same U V = Set.univ := by
    ext i
    by_cases hu : i ∈ spots U
    · exact iff_of_true (Or.inl (Or.inl hu)) trivial
    by_cases hv : i ∈ spots V
    · exact iff_of_true (Or.inl (Or.inr ⟨hu,hv⟩)) trivial
    exact iff_of_true (Or.inr ⟨hu,hv⟩) trivial
  rw [he,cost_clear_on (Set.subset_univ _)] at hh
  have := cost_le (shield U V E F) (same U V)
  have := h.double
  have := h.shield_dim
  have := h.shield_gap (spots U)
  omega

theorem compressed (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : t.ncard ≤ 3)
    (hh : cost F t ≤ cost V t) : t.ncard ≤ cost F t := by
  have he := h.short ht hu hn
  rw [cost_replaced _ h.right hh] at he
  exact he.trans ((cost_mono h.cross t).trans (cost_compressed hu _))

theorem distinct (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : 2 ≤ t.ncard) :
    2 ≤ cost F t := by
  by_contra! hh
  have hs := h.back.small _ (by omega : cost F t ≤ 1)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have := cost_pos hi (h.live (ht hi))
  have := h.compressed ht hu (by omega) (by omega)
  omega

theorem triple (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : t.ncard = 3)
    (hv : 2 ≤ cost V t) : 3 ≤ cost F t := by
  by_contra! hh
  have := h.compressed ht hu (by omega) (by omega)
  omega

theorem four (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : t.ncard = 4) :
    cost F t = 3 := by
  refine le_antisymm (h.cheap hu ht) ?_
  by_contra! hh
  have hf := h.distinct ht hu (by omega)
  by_cases hv : 2 ≤ cost V t
  · have he := h.free t
    rw [cost_replaced _ h.right (by omega)] at he
    have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) t
    have := h.joint_cost hu
    omega
  obtain ⟨v,hv,ht'⟩ := full_line (by omega : cost V t ≤ 1) (ht.trans h.live)
  obtain ⟨r,hr,hd⟩ := four_match (by omega : cost F t = 2) hn (h.right hv) ht'
  have := h.distinct (hr.trans ht) ((subcost U hr).trans hu) hd.size.ge
  exact Nat.not_succ_le_self _ (this.trans hd.cost)

theorem triple_cost (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 3) :
    cost F (band U x) = 2 ∧ cost V (band U x) = 1 := by
  have ht : band U x ⊆ spots U := Set.sdiff_subset
  have hu := one_band h.two hx hn
  have hc : cost F (band U x) = 2 := by
    refine le_antisymm ?_ (h.distinct ht hu (by omega))
    by_contra! hh
    have := (h.expensive hx hn hh).2.2
    have := h.far
    omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (band U x).ncard ≠ 0 by omega)
  refine ⟨hc,le_antisymm ?_ (cost_pos hi (h.live (ht hi)))⟩
  by_contra! hh
  have := h.triple ht hu hg hh
  omega

theorem important (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 4) :
    cost F (supp x) = 3 ∧ (supp x).ncard = 8 := by
  have hh := h.expensive hx hn (h.four Set.sdiff_subset (one_band h.two hx hn) hg).ge
  exact ⟨hh.1,hh.2.1⟩

theorem private_word (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 4) :
    ∃ y ∈ F, supp y ⊆ zeros x ∧ band U x ⊆ supp y := by
  obtain ⟨hc,hs⟩ := h.important hx hn hg
  have h₄ := cost_pay F (spots U)
  have h₅ := cost_pay F (supp x)
  have := h.fee
  obtain ⟨y,hy,hy'⟩ := outside (A := F ⊓ (retain F₃ (supp x)).ker)
    (B := F ⊓ (retain F₃ (spots U)).ker) (by omega)
  refine ⟨y,hy.1,fun i hi hn => hi (Splice.discard.mp hy.2 i hn),fun i hi h0 => ?_⟩
  have hm := h.back.big (insert i (supp x)) (by
    by_contra! hn
    have hinc : insert i (supp x) ⊆ spots U := Set.insert_subset hi.1 (supp_sub hx)
    have hc' := subcost F hinc
    exact hy' ⟨hy.1,Splice.discard.mpr (cost_no_loss hinc (by omega) hy.1
      (Set.forall_mem_insert.mpr ⟨h0,Splice.discard.mp hy.2⟩))⟩)
  rw [Set.ncard_insert_of_notMem hi.2] at hm
  omega

theorem five_products (hb : B ≤ F) (hd : Disjoint B V) (hr : finrank F₃ B = 2)
    (hc : 1 ≤ finrank F₃ (crossed U B)) :
    5 ≤ finrank F₃ (crossed (blade U V E) B) := by
  have ha : blade U V E ≤ E := inf_le_left
  have hh := h.independent ha hb
  rw [inf_eq_right.mpr h.low,disjoint_iff.mp hd,h.high,h.two,finrank_bot,Nat.sub_zero,hr] at hh
  have := finrank_sup_add_finrank_inf_eq (crossed (blade U V E) B) (joint U V E F)
  have := finrank_mono (le_inf (cross_mono h.low (le_refl B))
    (show crossed U B ≤ joint U V E F from (cross_mono le_rfl hb).trans le_sup_left))
  omega

theorem private_plane (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 4) :
    5 ≤ finrank F₃ (crossed (blade U V E) (mute F (supp x))) := by
  let B := mute F (supp x)
  have hs : spots B ⊆ zeros x := Locked.private_support _
  have hb : finrank F₃ B = 2 := by
    have := (h.important hx hn hg).1
    have := cost_pay F (supp x)
    have := h.five'
    unfold B mute
    omega
  have hv : Disjoint B V := by
    rw [Submodule.disjoint_def]
    intro y hy hy'
    by_contra hy0
    apply h.clean _ hx hn _ hy' hy0
    funext i
    by_cases h : y i = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (miss_zero.mp (hs ⟨_,hy,h⟩)) _
  apply h.five_products inf_le_left hv hb
  have hc := mute_cost F (supp x) (spots U)
  rw [Set.union_eq_self_of_subset_left (supp_sub hx),h.fee,(h.important hx hn hg).1] at hc
  rw [cross_comm]
  exact le_trans (show 1 ≤ cost B (spots U) by unfold B;omega)
    ((cost_increase B (Set.Subset.refl _)).trans (cost_bound _ _))

theorem reaches (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 4) :
    3 ≤ cost (blade U V E) (band U x) := by
  let G := band U x
  let B := mute F (supp x)
  let A := blade U V E
  have hs : spots (crossed B A) ⊆ G ∪ same U V := by
    rw [cross_sites]
    intro i hi
    have hh := (show spots B ⊆ zeros x from Locked.private_support _) hi.1
    rw [zeros_as_union hx] at hh
    rcases hh with hu|hg
    · obtain ⟨y,hy,hy'⟩ := hi.2
      exact Or.inr ⟨hu,fun hv => hy' (muted hy ⟨hu,hv⟩)⟩
    exact Or.inl hg
  have hb : cost B G ≤ 1 := by
    have hc := mute_cost F (supp x) G
    have hh : supp x ∪ G ⊆ spots U := Set.union_subset (supp_sub hx) Set.sdiff_subset
    have := (subcost _ hh).trans h.fee.le
    rw [(h.important hx hn hg).1] at hc
    unfold B
    omega
  have hh : 5 ≤ finrank F₃ (crossed B A) := by rw [cross_comm];exact h.private_plane hx hn hg
  have hm := cost_split (crossed B A) G (same U V)
  rw [cost_clear_on hs] at hm
  have := cost_compressed hb A
  have := cost_le (crossed B A) (same U V)
  have := h.double
  change 3 ≤ cost A G
  omega

theorem reached (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : t.ncard = 4) :
    3 ≤ cost (blade U V E) t := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two hu
  have hh : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  have he := Set.eq_of_subset_of_ncard_le hh ((h.limit Set.sdiff_subset
    (one_band h.two hx hx0)).trans hn.ge)
  rw [he] at hn ⊢
  exact h.reaches hx hx0 hn

theorem silent (hx : x ∈ U) (hn : x ≠ 0) (hg : (band U x).ncard = 4)
    (hy : y ∈ blade U V E) (hy' : ∀ i ∈ band U x, y i = 0) : y ∈ U := by
  have hm := h.reaches hx hn hg
  have hp := full_drop h.low (t := band U x)
    (by rw [h.two,h.high];have := one_band h.two hx hn;omega)
  exact hp ⟨hy,Splice.discard.mpr hy'⟩

theorem meets_gap {i : I} (hv : v ∈ V) (hi : i ∈ gap U V) (hi' : i ∈ band V v) :
    gap U V ⊆ band V v := by
  have hc : cost V (gap U V) ≤ cost V {i} :=
    h.cost_v.le.trans (cost_pos (Set.mem_singleton _) hi.2)
  exact fun j hj => ⟨hj.2,not_not.mpr (cost_no_loss (Set.singleton_subset_iff.mpr hi) hc hv
    (by rintro _ rfl;exact not_not.mp hi'.2) _ hj)⟩

theorem small_reverse (hr : finrank F₃ (crossed V E) ≤ 6) (ht : t ⊆ spots U)
    (hv : cost V t ≤ 1) : t.ncard ≤ 3 := by
  have he : cost E t ≤ 2 := by
    have := h.swap.price_limit (ht.trans h.live) hv
    have := h.reverse
    omega
  by_cases hu : cost U t ≤ 1
  · have := h.limit ht hu
    by_contra! hh
    have := (h.reached ht hu (by omega)).trans
      (cost_mono (show blade U V E ≤ E from inf_le_left) t)
    omega
  have hc := h.free t
  rw [cross_comm,cost_replaced _ h.left (by omega)] at hc
  have hd := cost_gap (show crossed V E ≤ joint V U F E from le_sup_left) t
  have hs : finrank F₃ (joint V U F E) ≤ 7 := h.swap.seven
  have hl := h.swap.price_limit (ht.trans h.live) hv
  have hl' := h.reverse
  have := cost_compressed hv E
  have := cost_mono (show crossed F U ≤ joint V U F E from le_sup_right) t
  omega

theorem large_reverse (hr : finrank F₃ (crossed V E) ≤ 6) (hv : v ∈ V) (hn : v ≠ 0)
    (hg : 4 ≤ (band V v).ncard) : gap U V ⊆ band V v := by
  by_contra! he
  have hh : band V v ⊆ spots U := by
    intro i hi
    by_contra hp
    exact he (h.meets_gap hv ⟨hp,hi.1⟩ hi)
  have := h.small_reverse hr hh (one_band h.two' hv hn)
  omega

theorem low_reverse (hr : finrank F₃ (crossed V E) ≤ 6) (hv : v ∈ V) (hn : v ≠ 0) :
    (band V v).ncard ≤ 4 := by
  by_contra! hh
  have hw := h.large_reverse hr hv hn (by omega)
  let t := band V v \ gap U V
  have ht : t ⊆ spots U := fun _ hi => by_contra fun hp => hi.2 ⟨hp,hi.1.1⟩
  have he : gap U V ∪ t = band V v := by rw [Set.union_comm,Set.sdiff_union_of_subset hw]
  have hc : t.ncard = 3 := by
    have := h.capacity hv hn
    have hd := Set.ncard_union_eq (show Disjoint (gap U V) t from Set.disjoint_sdiff_right)
    rw [he,h.count_gap] at hd
    omega
  have ha : cost (blade U V E) t ≤ 1 := by
    have hm := mute_cost E (gap U V) t
    rw [he,h.cost_e] at hm
    have := h.swap.band_upper hv hn
    have := h.reverse
    unfold blade
    omega
  have hu := (cost_mono h.low t).trans ha
  have hf : 3 ≤ cost F t := hc.ge.trans
    ((h.short ht hu hc.le).trans (cost_compressed ha _))
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two hu
  have hs : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  have hg := (h.expensive hx hx0 (hf.trans (subcost _ hs))).2.2
  have hm := (h.cheap (one_band h.two hx hx0) Set.sdiff_subset).trans hf
  have hl : band U x ⊆ band V v := fun i hi => ⟨h.live hi.1,not_not.mpr
    (cost_no_loss hs hm (h.right hv) (fun _ hi => not_not.mp hi.1.2) _ hi)⟩
  have hd : Disjoint (band U x) (gap U V) := Set.disjoint_left.mpr fun _ hi hj => hj.1 hi.1
  have hp := Set.ncard_mono (Set.union_subset hl hw)
  rw [Set.ncard_union_eq hd,h.count_gap] at hp
  have := h.capacity hv hn
  have := h.far
  omega

theorem pair_reverse (r : Quartet V) (hr : finrank F₃ (crossed V E) ≤ 6) (hne : i ≠ j) :
    (r.set i).ncard + (r.set j).ncard ≤ 7 := by
  have hi : (r.set i).ncard ≤ 4 := h.low_reverse hr (r.mem _) (r.nz _)
  have hj : (r.set j).ncard ≤ 4 := h.low_reverse hr (r.mem _) (r.nz _)
  by_contra! hh
  have hi' : gap U V ⊆ r.set i := h.large_reverse hr (r.mem _) (r.nz _) (by
    change 4 ≤ (r.set i).ncard;omega)
  have hj' : gap U V ⊆ r.set j := h.large_reverse hr (r.mem _) (r.nz _) (by
    change 4 ≤ (r.set j).ncard;omega)
  obtain ⟨p,hp⟩ := h.more
  exact Set.disjoint_left.mp (r.disjoint hne) (hi' hp) (hj' hp)

theorem rear : finrank F₃ (crossed V E) = 7 := by
  have := h.swap.seven_left
  by_contra! hh
  obtain ⟨r⟩ := quartet h.two'
  have := h.pair_reverse r (by omega) (by decide : (0 : Fin 4) ≠ 1)
  have := h.pair_reverse r (by omega) (by decide : (2 : Fin 4) ≠ 3)
  have := h.pair_reverse r (by omega) (by decide : (0 : Fin 4) ≠ 2)
  have := h.pair_reverse r (by omega) (by decide : (0 : Fin 4) ≠ 3)
  have := h.pair_reverse r (by omega) (by decide : (1 : Fin 4) ≠ 2)
  have := h.pair_reverse r (by omega) (by decide : (1 : Fin 4) ≠ 3)
  have := r.total
  have := seats_card V
  have := h.opposite
  have := h.size
  omega

theorem right_full : joint U V E F = crossed E V := by
  symm
  exact Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [cross_comm,h.rear,h.exact])

theorem by_right : crossed U F ≤ crossed V E := by
  rw [cross_comm V E,← h.right_full]
  exact le_sup_left

omit h in
theorem matched_band (ha : Aligned U V E F x) (ht : t ⊆ spots U) (hu : cost U t ≤ 1) :
    cost V t ≤ 1 := by
  rw [← cost_twice V ht,← ha.matched,cost_faithful _ (fun i hi => ha.phase.ge (ht hi))]
  exact hu

theorem aligned_limit (ha : Aligned U V E F x) :
    finrank F₃ (combinedWords U E F x) ≤ 5 := by
  by_contra! hh
  obtain ⟨q⟩ := quartet h.two
  let L := combinedWords U E F x
  have h₁ (i : Fin 4) : cost L (q.set i) ≤ 3 := by
    have hc := cost_increase L (q.sub i)
    rw [cross_comm,ha.products,cost_twice _ (q.sub i),h.right_full,cross_comm] at hc
    have hv := matched_band ha (q.sub i) (q.one i)
    exact hc.trans ((cost_compressed hv _).trans (h.reverse_cost ((q.sub i).trans h.live) hv))
  have hl (i : Fin 4) := h.limit (q.sub i) (q.one i)
  exact (q.square_size L ha.support hh ha.bilinear h₁
    (fun _ ht => ha.square_lower ht) (fun i => (hl i).trans (by decide)) h.long).2 hl

theorem scaled_square (ha : Aligned U V E F x) :
    finrank F₃ (crossed (localWords F (spots U)) (localWords F (spots U))) ≤ 9 := by
  have hl : action U x ≤ localWords F (spots U) := ha.matched.le.trans (Submodule.map_mono h.right)
  have hh := square_gap hl
  have he : finrank F₃ (action U x) = 2 := by
    rw [act_cost,ha.phase,cost_clear_on (Set.Subset.refl _),h.two]
  have hf : finrank F₃ (localWords F (spots U)) = 4 := h.fee
  rw [hf,he,cross_cut (act_cover _ ha.phase.le),cross_act,
    show quadratic (4-2) = 3 by rfl] at hh
  have := (act_bound (crossed U F) x).trans h.six.le
  omega

omit h in
theorem scaled_cost (ha : Aligned U V E F x) (A : Space F₃ I) :
    finrank F₃ (crossed (action A x) (localWords F (spots U))) = cost (crossed A F) (spots U) := by
  rw [cross_cut (act_cover _ ha.phase.le),cross_act,act_cost,ha.phase]

theorem tight_lift (ha : Aligned U V E F x) :
    combinedWords U E F x = localWords F (spots U) ⊔ action (blade U V E) x := by
  let L := localWords F (spots U)
  have he : ¬action (blade U V E) x ≤ L := by
    intro hn
    have hh := finrank_mono (cross_mono hn (le_refl L))
    unfold L at hh
    rw [scaled_cost ha] at hh
    have := h.shield_main
    have := h.scaled_square ha
    omega
  have hh : L < L ⊔ action (blade U V E) x := lt_of_le_of_ne le_sup_left
    (fun hm => he (le_sup_right.trans hm.ge))
  have hi := Submodule.finrank_lt_finrank_of_lt hh
  have hf : finrank F₃ L = 4 := h.fee
  have := h.aligned_limit ha
  exact (Submodule.eq_of_le_of_finrank_le
    (show L ⊔ action (blade U V E) x ≤ combinedWords U E F x from
      sup_le_sup le_rfl (act_mono _ inf_le_left)) (by omega)).symm

theorem upper_pencil (ha : Aligned U V E F x) :
    crossed U (combinedWords U E F x) ≤ crossed U F := by
  rw [h.tight_lift ha,cross_comm,cross_join,cross_comm _ U,cross_cut (Set.Subset.refl _),
    cross_act,cross_comm (blade U V E),← cross_act,ha.matched,sup_le_iff]
  refine ⟨le_rfl,?_⟩
  let A := blade U V E
  have hh : localWords (crossed A V) (spots U) ≤ localWords (crossed U F) (spots U) :=
    Submodule.map_mono h.cross
  rw [local_eq (show spots (crossed U F) ⊆ spots U by rw [cross_sites];exact Set.inter_subset_left)]
    at hh
  unfold localWords at hh
  rw [retained_product] at hh
  rw [
    ← cross_cut (retain_spots V (spots U)),cross_comm]
  exact hh

theorem impossible_aligned (ha : Aligned U V E F x) : False := by
  let L := localWords F (spots U)
  let H := combinedWords U E F x
  have hl : action U x ≤ L := ha.matched.le.trans (Submodule.map_mono h.right)
  have he : crossed H (action U x) ≤ crossed L L := by
    rw [cross_comm,cross_act]
    refine (act_mono _ (h.upper_pencil ha)).trans ?_
    have hh := cross_mono hl (le_refl L)
    rw [show crossed (action U x) L = action (crossed U F) x by
      unfold L
      rw [cross_cut (act_cover _ ha.phase.le),cross_act]] at hh
    exact hh
  have hv : finrank F₃ (action U x) = 2 := by
    rw [act_cost,ha.phase,cost_clear_on (Set.Subset.refl _),h.two]
  have hf : finrank F₃ L = 4 := h.fee
  have hh : finrank F₃ H ≤ 5 := h.aligned_limit ha
  have hs : finrank F₃ (crossed L L) ≤ 9 := h.scaled_square ha
  have hm := products_bound (show L ≤ H from le_sup_left) hl he le_rfl
  have hc : 12 ≤ finrank F₃ (crossed H L) := by
    refine le_trans ?_ (finrank_mono (cross_mono (show action E x ≤ H from le_sup_right) le_rfl))
    unfold L
    rw [scaled_cost ha]
    exact h.span.ge.trans (h.free _)
  rw [hv,hf] at hm
  omega

theorem independent : finrank F₃ (crossed U V) = 4 := by
  by_contra hn
  have hd : finrank F₃ (crossed U V) = 3 := by have := h.uv;omega
  obtain ⟨r,hr,he⟩ := h.ratio hd h.live
  exact h.impossible_aligned ⟨h.toFrame,hr,he,h.exact⟩

theorem cap (i : Fin 4) : (q.set i).ncard ≤ 4 := h.limit (q.sub i) (q.one i)

theorem high_charge (hi : 3 ≤ (q.set i).ncard) :
    cost V (q.set i) + 1 ≤ cost F (q.set i) := by
  by_cases hh : (q.set i).ncard = 3
  · have hm : cost F (q.set i) = 2 ∧ cost V (q.set i) = 1 :=
      h.triple_cost (q.mem _) (q.nz _) hh
    omega
  have := h.cap q i
  have := h.four (q.sub i) (q.one i) (by omega)
  have := (cost_bound V (q.set i)).trans h.two'.le
  omega

theorem another (i : Fin 4) : ∃ j, i ≠ j ∧ 3 ≤ (q.set j).ncard := by
  obtain ⟨j,k,l,hh,hk,hj⟩ := sort_around i (fun g => (q.set g).ncard)
  have := h.cap q i
  have := (hh.sum (fun g => (q.set g).ncard)).trans (q.total.trans h.span)
  exact ⟨j,hh.ij,by omega⟩

theorem full_reverse (hi : (q.set i).ncard = 4) : cost V (q.set i) = 2 := by
  obtain ⟨j,hij,hj⟩ := h.another q i
  have := h.high_charge q hj
  have := h.four (q.sub i) (q.one i) hi
  have := q.pair_rise h.right hij
  have := h.independent
  have := h.six
  have := (cost_bound V (q.set i)).trans h.two'.le
  omega

theorem joint_charge (hi : 3 ≤ (q.set i).ncard) (hj : 3 ≤ (q.set j).ncard) (hij : i ≠ j) :
    q.strip V F i ⊓ q.strip V F j = crossed U V := by
  apply q.tight_pair h.right hij
  have := h.high_charge q hi
  have := h.high_charge q hj
  have := h.independent
  have := h.six
  omega

theorem in_four (hi : (q.set i).ncard = 4) :
    ∃ t ⊆ q.set i, t.ncard = 3 ∧ cost V t ≤ 1 ∧ cost F t ≤ 2 := by
  have hc := local_ann (crossed U F) (q.set i)
  rw [line_amount (q.sub i) (q.one i),h.four (q.sub i) (q.one i) hi,hi] at hc
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := mute (High.ann (crossed U F)) (q.set i)ᶜ)
    (by omega)
  let t := supp x
  have ht : t ⊆ q.set i := fun j hj => by_contra fun hp => hj (muted hx hp)
  have he : cost U t + cost F t ≤ t.ncard := charged_product hx.1
  have ha : cost (blade U V E) t + cost V t ≤ t.ncard :=
    charged_product (High.mem_ann.mpr (fun _ hz => High.mem_ann.mp hx.1 _ (h.cross hz)))
  have hh : t.ncard ≤ 3 := by
    by_contra! hh
    have hh' : t = q.set i := Set.eq_of_subset_of_ncard_le ht (by omega)
    rw [hh'] at ha
    have := h.reached (q.sub i) (q.one i) hi
    have := h.full_reverse q hi
    omega
  obtain ⟨j,hj⟩ : t.Nonempty := by
    by_contra hn
    exact hx' (funext fun j => by_contra fun hh => hn ⟨j,hh⟩)
  have hu := cost_pos hj (q.sub _ (ht hj))
  have hf := cost_pos hj (h.back.full j)
  have hs := ht.trans (q.sub i)
  have hm := (subcost _ ht).trans (q.one i)
  have := h.distinct hs hm (by omega)
  refine ⟨t,ht,by omega,?_,by omega⟩
  by_contra! hn
  have := h.triple hs hm (by omega) hn
  omega

theorem on_triple (ht : t ⊆ spots U) (hu : cost U t ≤ 1) (hn : t.ncard = 3)
    (hc : cost F t ≤ 2) (hx : x ∈ F) (hy : y ∈ F) (hs : t ⊆ supp x) (hs' : t ⊆ supp y) :
    ∃ r : F₃, ∀ i ∈ t, y i = r*x i := by
  by_contra hh
  let A := {i ∈ t | y i = x i}
  let B := {i ∈ t | y i = -x i}
  have he : t ⊆ A ∪ B := by
    intro i hi
    rcases (show ∀ x y : F₃, x ≠ 0 → y ≠ 0 → y = x ∨ y = -x by decide)
      _ _ (hs hi) (hs' hi) with hy|hy
    · exact Or.inl ⟨hi,hy⟩
    exact Or.inr ⟨hi,hy⟩
  have hl (s : Set I) (hsub : s ⊆ t) (r : F₃) (hr : ∀ i ∈ s, y i = r*x i) : s.ncard ≤ 1 := by
    by_contra! hs''
    have hp := collinear_cost hc hx hy hs (Set.nonempty_of_ncard_ne_zero (by omega)) hh hsub hr
    have := h.distinct (hsub.trans ht) ((subcost _ hsub).trans hu) hs''
    omega
  have := hl A (fun _ hi => hi.1) 1 (fun _ hi => by rw [one_mul];exact hi.2)
  have := hl B (fun _ hi => hi.1) (-1) (fun _ hi => by rw [neg_one_mul];exact hi.2)
  have := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  omega

theorem full_three (hi : (q.set i).ncard = 4) (hx : x ∈ F) (hs : q.set i ⊆ supp x) :
    x ∈ q.base V F i := by
  obtain ⟨t,ht,hn,hv,hf⟩ := h.in_four q hi
  have he : q.base V F i = slide V F t := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le_sup le_rfl (show mute F (q.set i) ≤ mute F t from fun _ hy =>
        ⟨hy.1,Splice.discard.mpr fun _ hj => muted hy (ht hj)⟩)) ?_
    have := slide_size h.right (q.set i)
    have := slide_size h.right t
    have := h.four (q.sub i) (q.one i) hi
    have := h.full_reverse q hi
    have := h.distinct (ht.trans (q.sub i)) ((subcost _ ht).trans (q.one i)) (by omega)
    unfold Quartet.base
    omega
  rw [he]
  obtain ⟨v,hv,hv'⟩ := full_line hv ((ht.trans (q.sub i)).trans h.live)
  obtain ⟨r,hr⟩ := h.on_triple (ht.trans (q.sub i)) ((subcost _ ht).trans (q.one i))
    hn hf (h.right hv) hx hv' (ht.trans hs)
  refine mem_sup.mpr ⟨r • v,smul_mem _ _ hv,x - r • v,⟨sub_mem hx (smul_mem _ _ (h.right hv)),
    Splice.discard.mpr ?_⟩,add_sub_cancel _ _⟩
  intro j hj
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hr j hj,sub_self]

theorem biform (hi : (q.set i).ncard = 4) :
    ∃ z ∈ crossed U V, supp z = q.set i := by
  obtain ⟨j,hij,hj⟩ := h.another q i
  obtain ⟨p,hp,hz,hs⟩ := h.private_word (q.mem i) (q.nz i) hi
  refine ⟨q.word j * p,?_,Set.Subset.antisymm ?_ ?_⟩
  · rw [← h.joint_charge q (by omega : 3 ≤ (q.set i).ncard) hj hij]
    exact ⟨channel_prod _ (q.mem j) (h.full_three q hi hp hs),q.strip_one _ _ j (act _ hp)⟩
  · intro l hl
    exact ⟨supp_sub (q.mem j) (left_ne_zero_of_mul hl),hz (right_ne_zero_of_mul hl)⟩
  exact fun l hl => mul_ne_zero (q.carries hij hl) (hs hl)

theorem no_shared (hij : i ≠ j) (hs : s ⊆ q.set i) (hs' : 2 ≤ s.ncard)
    (ht : t ⊆ q.set j) (ht' : 2 ≤ t.ncard) (hv : v ∈ V) (hn : v ≠ 0)
    (hs0 : s ⊆ zeros v) (ht0 : t ⊆ zeros v) : False := by
  have hs₁ := hs.trans (q.sub i)
  have ht₁ := ht.trans (q.sub j)
  have hh : s ∪ t ⊆ band V v := fun _ hi => ⟨h.live (Set.union_subset hs₁ ht₁ hi),
    Set.union_subset hs0 ht0 hi⟩
  have hm := disjoint_cost (A := F) hh (q.mem j) (fun _ hi => q.carries hij (hs hi))
    (fun _ hi => not_not.mp (ht hi).2)
  rw [cross_comm,line_amount ht₁ ((subcost _ ht).trans (q.one _))] at hm
  have := h.distinct hs₁ ((subcost _ hs).trans (q.one _)) hs'
  have := h.distinct ht₁ ((subcost _ ht).trans (q.one _)) ht'
  have := cost_mono h.by_right (band V v)
  have := cost_compressed (one_band h.two' hv hn) E
  have := h.reverse_cost (show band V v ⊆ spots V from Set.sdiff_subset)
    (one_band h.two' hv hn)
  omega

end FinalFrame

structure Repeat (q : Quartet U) (V : Space F₃ I) (i : Fin 4) (p : I) : Prop where
  mem : p ∈ q.set i
  twice : ∃ t ⊆ q.set i, p ∈ t ∧ 2 ≤ t.ncard ∧ cost V t ≤ 1

def ReadsTwo (U : Space F₃ I) (p r : I) : Prop :=
  ∀ x ∈ U, x p = 0 → x r = 0 → x = 0

namespace FinalFrame

variable (h : FinalFrame U V E F) (q : Quartet U) {i j k l : Fin 4} {p r : I}

omit [Fintype I] in
theorem simple_repeat (hi : 2 ≤ (q.set i).ncard) (hc : cost V (q.set i) ≤ 1) :
    ∃ p, Repeat q V i p := by
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show (q.set i).ncard ≠ 0 by omega)
  exact ⟨p,hp,_,Set.Subset.refl _,hp,hi,hc⟩

theorem separate_u (hij : i ≠ j) (hp : p ∈ q.set i) (hr : r ∈ q.set j) :
    ReadsTwo U p r := by
  intro x hx h1 h2
  obtain ⟨a,b,rfl⟩ := (q.apart _ _ hij).expand q.dim (q.mem _) (q.mem _) hx
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,not_not.mp hp.2,smul_zero,zero_add,smul_eq_mul] at h1
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,not_not.mp hr.2,smul_zero,add_zero,smul_eq_mul] at h2
  rw [(mul_eq_zero.mp h1).resolve_right (q.carries hij hp),
    (mul_eq_zero.mp h2).resolve_right (q.carries hij.symm hr),zero_smul,zero_smul,add_zero]

include h

theorem repeat_large (hi : 3 ≤ (q.set i).ncard) : ∃ p, Repeat q V i p := by
  by_cases hh : (q.set i).ncard = 3
  · exact simple_repeat q (by omega) (h.triple_cost (q.mem i) (q.nz i) hh).2.le
  have := h.cap q i
  obtain ⟨t,ht,hn,hv,_⟩ := h.in_four q (by omega : (q.set i).ncard = 4)
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  exact ⟨p,ht hp,t,ht,hp,by omega,hv⟩

theorem separate_v (hij : i ≠ j) (hp : Repeat q V i p) (hr : Repeat q V j r) :
    ReadsTwo V p r := by
  intro v hv h1 h2
  by_contra hn
  obtain ⟨s,hs,hp,hs',hs''⟩ := hp.twice
  obtain ⟨t,ht,hr,ht',ht''⟩ := hr.twice
  refine h.no_shared q hij hs hs' ht ht' hv hn ?_ ?_
  · exact (one_split hs'' hv ((hs.trans (q.sub i)).trans h.live)).resolve_left fun he => he hp h1
  exact (one_split ht'' hv ((ht.trans (q.sub j)).trans h.live)).resolve_left fun he => he hr h2

end FinalFrame

section

variable {p r m n : I}

omit [Fintype I] in
theorem cross_sign (h : ReadsTwo U p r) (hx : x ∈ U) (hy : y ∈ U)
    (ht : x m = 0) (ht' : y m ≠ 0)
    (hp : x p ≠ 0) (hr : x r ≠ 0) (hp' : y p ≠ 0) (hr' : y r ≠ 0) :
    x p * y r = -(x r * y p) := by
  refine ((show ∀ a b : F₃, a ≠ 0 → b ≠ 0 → a = b ∨ a = -b by decide)
    _ _ (mul_ne_zero hp hr') (mul_ne_zero hr hp')).resolve_left ?_
  intro he
  have hh : x p • y - y p • x = 0 := by
    refine h _ (sub_mem (smul_mem _ _ hy) (smul_mem _ _ hx)) ?_ ?_ <;>
      rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,sub_eq_zero]
    · exact mul_comm _ _
    rw [he,mul_comm]
  have hm := congrFun hh m
  rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,ht,smul_zero,sub_zero] at hm
  exact mul_ne_zero hp ht' hm

omit [Fintype I] in
theorem two_signs (hu : x p * y r = -(x r * y p)) (hv : u p * v r = -(u r * v p))
    (hr : x r * u r + y r * v r = 0) (hy : y r ≠ 0) (hn : v r ≠ 0) :
    x p * u p + y p * v p = 0 := by
  apply (mul_eq_zero.mp (show (x p * u p + y p * v p) * (y r * v r) = 0 from ?_)).resolve_right
    (mul_ne_zero hy hn)
  calc
    _ = (x p * y r) * (u p * v r) + y p * v p * (y r * v r) := by ring
    _ = (x r * u r + y r * v r) * (y p * v p) := by rw [hu,hv];ring
    _ = 0 := by rw [hr,zero_mul]

omit [Fintype I] in
theorem sign_transfer (hu : x p * y r = -(x r * y p))
    (hpr : ReadsTwo V p r) (hmp : ReadsTwo V m p) (hmr : ReadsTwo V m r)
    (hnp : ReadsTwo V n p) (hnr : ReadsTwo V n r) (hnm : ReadsTwo V n m)
    (hx : x r ≠ 0) (hy : y r ≠ 0) (hv : v ∈ V) (hw : w ∈ V)
    (hm : v m = 0) (hn : w n = 0) (hr : x r * v r + y r * w r = 0) :
    x p * v p + y p * w p = 0 := by
  by_cases hv' : v = 0
  · rw [hv',Pi.zero_apply,mul_zero,zero_add] at hr ⊢
    rw [hnr _ hw hn ((mul_eq_zero.mp hr).resolve_left hy),Pi.zero_apply,mul_zero]
  have hw' : w ≠ 0 := by
    intro he
    rw [he,Pi.zero_apply,mul_zero,add_zero] at hr
    exact hv' (hmr _ hv hm ((mul_eq_zero.mp hr).resolve_left hx))
  have hs : w r ≠ 0 := fun hh => hw' (hnr _ hw hn hh)
  have he := cross_sign hpr hv hw hm (fun hh => hw' (hnm _ hw hn hh))
    (fun hh => hv' (hmp _ hv hm hh)) (fun hh => hv' (hmr _ hv hm hh))
    (fun hh => hw' (hnp _ hw hn hh)) hs
  exact two_signs hu he hr hy hs

end

namespace Quartet

variable (q : Quartet U) {i j k l : Fin 4}

theorem form (hz : z ∈ crossed U V) (hs : supp z = q.set i) (hh : Quad i j k l) :
    ∃ v ∈ V, ∃ w ∈ V, z = q.word j * v + q.word k * w ∧
      (∀ m ∈ q.set k, v m = 0) ∧ (∀ n ∈ q.set j, w n = 0) := by
  rw [cross_comm,cross_two V q.dim (q.mem _) (q.mem _) (q.apart _ _ hh.jk)] at hz
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := mem_sup.mp hz
  change supp (q.word j * v + q.word k * w) = q.set i at hs
  refine ⟨v,hv,w,hw,rfl,?_,?_⟩
  · intro m hm
    have he : (q.word j * v + q.word k * w) m = 0 :=
      by_contra fun hn => Set.disjoint_left.mp (q.disjoint hh.ik) (hs.le hn) hm
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,not_not.mp hm.2,zero_mul,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (q.carries hh.jk.symm hm)
  intro n hn
  have he : (q.word j * v + q.word k * w) n = 0 :=
    by_contra fun hh' => Set.disjoint_left.mp (q.disjoint hh.ij) (hs.le hh') hn
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,not_not.mp hn.2,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (q.carries hh.jk hn)

end Quartet

namespace FinalFrame

variable (h : FinalFrame U V E F) (q : Quartet U) {i j k l : Fin 4}
include h

theorem no_match (hh : Quad i j k l) (hz : z ∈ crossed U V) (hs : supp z = q.set i)
    (hi : ∃ p, Repeat q V i p) (hj : ∃ p, Repeat q V j p)
    (hk : ∃ p, Repeat q V k p) (hl : ∃ p, Repeat q V l p) : False := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨n,hn⟩ := hj
  obtain ⟨m,hm⟩ := hk
  obtain ⟨r,hr⟩ := hl
  obtain ⟨v,hv,w,hw,rfl,hm',hn'⟩ := q.form hz hs hh
  have hu := cross_sign (separate_u q hh.il hp.mem hr.mem) (q.mem j) (q.mem k)
    (not_not.mp hn.mem.2) (q.carries hh.jk hn.mem)
    (q.carries hh.ij hp.mem) (q.carries hh.jl.symm hr.mem)
    (q.carries hh.ik hp.mem) (q.carries hh.kl.symm hr.mem)
  have he : (q.word j * v + q.word k * w) r = 0 :=
    by_contra fun hr' => Set.disjoint_left.mp (q.disjoint hh.il) (hs.le hr') hr.mem
  exact hs.ge hp.mem (sign_transfer hu (h.separate_v q hh.il hp hr)
    (h.separate_v q hh.ik.symm hm hp) (h.separate_v q hh.kl hm hr)
    (h.separate_v q hh.ij.symm hn hp) (h.separate_v q hh.jl hn hr)
    (h.separate_v q hh.jk hn hm) (q.carries hh.jl.symm hr.mem)
    (q.carries hh.kl.symm hr.mem) hv hw (hm' _ hm.mem) (hn' _ hn.mem) he)

theorem triples (hs : ∀ i, (q.set i).ncard = 3) : False := by
  let T := q.set 1 ∪ q.set 2 ∪ q.set 3
  have hc (i : Fin 4) : cost (crossed U V) (q.set i) ≤ 1 :=
    (cost_compressed (q.one i) _).trans (h.triple_cost (q.mem _) (q.nz _) (hs i)).2.le
  have ht : cost (crossed U V) T ≤ 3 := by
    have := cost_split (crossed U V) (q.set 1) (q.set 2)
    have := cost_split (crossed U V) (q.set 1 ∪ q.set 2) (q.set 3)
    have := hc 1
    have := hc 2
    have := hc 3
    unfold T
    omega
  have hm := cost_pay (crossed U V) T
  have := h.independent
  obtain ⟨z,hz,hz'⟩ := nonzero_of_dim (A := mute (crossed U V) T) (by unfold mute;omega)
  have he : supp z ⊆ q.set 0 := by
    intro p hp
    have hl := supp_sub hz.1 hp
    rw [cross_sites] at hl
    have hs := q.cover_four.ge hl.1
    exact by_contra fun hn => hp (muted hz (by unfold T;simp only [Set.mem_union] at hs ⊢;tauto))
  have hg : supp z = q.set 0 := by
    obtain ⟨p,hp⟩ : (supp z).Nonempty := by
      by_contra hn
      exact hz' (funext fun p => by_contra fun hh => hn ⟨p,hh⟩)
    refine Set.Subset.antisymm he (fun j hj => one_support (hc _) hz.1 (he hp) hp hj ?_)
    change j ∈ spots (crossed U V)
    rw [cross_sites]
    exact ⟨q.sub _ hj,h.live (q.sub _ hj)⟩
  have hr (i : Fin 4) := h.repeat_large q (hs i).ge
  have hh : Quad 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact h.no_match q hh hz.1 hg (hr _) (hr _) (hr _) (hr _)

theorem some_four : ∃ i, (q.set i).ncard = 4 := by
  by_contra! hh
  have he (i : Fin 4) : (q.set i).ncard ≤ 3 := by have := h.cap q i;have := hh i;omega
  have := he 0
  have := he 1
  have := he 2
  have := he 3
  have := q.total.trans h.span
  apply h.triples q
  intro i
  have hq : Quad 0 1 2 3 := ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩
  rcases hq.total i with rfl|rfl|rfl|rfl <;> omega

theorem split (hh : Quad i j k l) (hi : (q.set i).ncard = 4) (hj : 2 ≤ cost V (q.set j)) :
    ∃ v ∈ V, v ≠ 0 ∧ q.set i ⊆ supp v ∧ q.set k ∪ q.set l ⊆ zeros v := by
  obtain ⟨z,hz,hs⟩ := h.biform q hi
  obtain ⟨v,hv,w,hw,rfl,_,hw'⟩ := q.form hz hs hh
  have he : w = 0 := by
    funext p
    have := (cost_bound V Set.univ).trans h.two'.le
    exact cost_no_loss (Set.subset_univ _) (this.trans hj) hw hw' _ trivial
  rw [he,mul_zero,add_zero] at hs
  have hl : q.set i ⊆ supp v := fun p hp => right_ne_zero_of_mul (hs.ge hp)
  obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show (q.set i).ncard ≠ 0 by omega)
  refine ⟨v,hv,fun hn => hl hp (congrFun hn _),hl,?_⟩
  apply Set.union_subset
  · intro r hr hr'
    exact Set.disjoint_left.mp (q.disjoint hh.ik) (hs.le (mul_ne_zero
      (q.carries hh.jk.symm hr) hr')) hr
  intro r hr hr'
  exact Set.disjoint_left.mp (q.disjoint hh.il) (hs.le (mul_ne_zero
    (q.carries hh.jl.symm hr) hr')) hr

theorem single (hh : Quad i j k l) (hi : (q.set i).ncard = 4)
    (hj : (q.set j).ncard = 3) (hk : (q.set k).ncard = 3) (hl : (q.set l).ncard = 2) :
    False := by
  have hv : cost V (q.set l) ≤ 1 := by
    by_contra! hn
    obtain ⟨v,hv,hv',_,hs⟩ := h.split q hh.turn.flip hi hn
    exact h.no_shared q hh.jk (Set.Subset.refl _) (by omega)
      (Set.Subset.refl _) (by omega) hv hv' (Set.subset_union_left.trans hs)
      (Set.subset_union_right.trans hs)
  obtain ⟨z,hz,hs⟩ := h.biform q hi
  exact h.no_match q hh hz hs (h.repeat_large q (by omega)) (h.repeat_large q hj.ge)
    (h.repeat_large q hk.ge) (simple_repeat q hl.ge hv)

theorem reservoir (hh : Quad i j k l) (hi : (q.set i).ncard = 4) (hv : v ∈ V)
    (hn : v ≠ 0) (hs : q.set i ⊆ supp v)
    (ht : q.set k ∪ q.set l ⊆ zeros v) (hk : (q.set k).ncard = 3)
    (hl : (q.set l).ncard = 1) : False := by
  let R := band V v
  have hr : q.set k ∪ q.set l ⊆ R := fun p hp =>
    ⟨h.live (Set.union_subset (q.sub k) (q.sub l) hp),ht hp⟩
  have hg : gap U V ⊆ supp v := by
    intro p hp
    by_contra hn'
    have hw := h.meets_gap hv hp (show p ∈ band V v from ⟨hp.2,hn'⟩)
    have hd : Disjoint (q.set k ∪ q.set l) (gap U V) := Set.disjoint_left.mpr
      fun _ hu hw => hw.1 (Set.union_subset (q.sub k) (q.sub l) hu)
    have hm := (Set.ncard_mono (Set.union_subset hr hw)).trans (h.capacity hv hn)
    rw [Set.ncard_union_eq hd,Set.ncard_union_eq (q.disjoint hh.kl),hk,hl,h.count_gap] at hm
    contradiction
  have he : 3 ≤ cost E R := by
    obtain ⟨p,hp⟩ := Set.nonempty_of_ncard_ne_zero (show (q.set l).ncard ≠ 0 by omega)
    have ht : 2 ≤ cost E (q.set k) := by
      by_contra! hh
      have := h.face.small _ (by omega : cost E (q.set k) ≤ 1)
      omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ht (cost_strict E (h.left (q.mem k))
      (fun _ hm => not_not.mp hm.2) (hr (Or.inr hp)) (q.carries hh.kl.symm hp)
      (Set.subset_union_left.trans hr)))
  have hc : cost E (supp v) ≤ 4 := by
    have := band_sum E hv
    have := h.rear
    unfold R at he
    omega
  have := cost_pay E (supp v)
  have := h.five
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := mute E (supp v)) (by unfold mute;omega)
  have ha : x ∈ blade U V E := ⟨hx.1,Splice.discard.mpr fun _ hp => muted hx (hg hp)⟩
  have hu := h.silent (q.mem i) (q.nz i) hi ha (fun _ hp => muted hx (hs hp))
  apply h.clean _ hu hx' _ hv hn
  funext p
  by_cases hp : v p = 0
  · exact mul_eq_zero_of_right _ hp
  exact mul_eq_zero_of_left (muted hx hp) _

theorem sorted (hh : Quad i j k l) (hi : (q.set i).ncard = 4)
    (h₁ : (q.set l).ncard ≤ (q.set k).ncard) (h₂ : (q.set k).ncard ≤ (q.set j).ncard) :
    False := by
  have := (hh.sum (fun g => (q.set g).ncard)).trans (q.total.trans h.span)
  have := h.cap q j
  by_cases hj : (q.set j).ncard = 4
  · obtain ⟨v,hv,hn,hs,ht⟩ := h.split q hh hi (h.full_reverse q hj).ge
    have hk : (q.set k).ncard ≠ 4 := by
      intro hk
      have hc : q.set k ⊆ band V v := fun _ hp => ⟨h.live (q.sub _ hp),ht (Or.inl hp)⟩
      have := (subcost _ hc).trans (one_band h.two' hv hn)
      have := h.full_reverse q hk
      omega
    have hl : (q.set l).ncard ≤ 1 := by
      by_contra! hh'
      exact h.no_shared q hh.kl (Set.Subset.refl _) (by omega) (Set.Subset.refl _) hh' hv hn
        (Set.subset_union_left.trans ht) (Set.subset_union_right.trans ht)
    exact h.reservoir q hh hi hv hn hs ht (by omega) (by omega)
  exact h.single q hh hi (by omega) (by omega) (by omega)

theorem impossible : False := by
  obtain ⟨q⟩ := quartet h.two
  obtain ⟨i,hi⟩ := h.some_four q
  obtain ⟨j,k,l,hh,hk,hj⟩ := sort_around i (fun g => (q.set g).ncard)
  exact h.sorted q hh hi hk hj

end FinalFrame

end

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {p q : Lemmata.MatmulRank23.Ternary.V F₃} {o o' : s}

theorem LastPair.impossible (h : LastPair a b c P Q s d e) : False :=
  h.final_frame.impossible

theorem triple : Triple I := by
  intro a b c P Q s d e h
  have ht : 2 ≤ (both a c P Q s).ncard := h.at_least_two
  by_contra! hh
  have he : (both a c P Q s).ncard = 2 := by omega
  rcases h.frame.extra_zeros he with hl|hr
  · exact (h.last_pair he hl).impossible
  exact (h.swap.last_pair (by rw [turn_both];exact he)
    (by rw [holes,reverse_cols,reverse_rows];exact hr)).impossible

/-- A disjoint pair across slots forces the residual pinned configuration. -/
theorem meeting (H : AtCaps I) (hn : Fintype.card I ≤ 22) (hd : Residual.DisjointPair I) :
    AtPin I :=
  Triple.meeting triple H hn hd

end

end Lemmata.MatmulRank23.Ternary.Ds
