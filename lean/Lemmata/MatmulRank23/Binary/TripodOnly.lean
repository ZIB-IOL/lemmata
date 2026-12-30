module

public import Lemmata.MatmulRank23.Binary.BendFour

@[expose] public section

/-!
# Forcing full output width

A space of dimension at most two on the first part cannot realize the required readings.
This excludes the last triangular configuration and leaves three dyadic tests.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {f : Vec} {g : ↥s → F₂}
variable {e : F₂} {z : Vec}
structure Dock (d : Bool) (a b c : Labels) (s : Positions) (v : ↥s) (f : Vec) (g : ↥s → F₂)
    (x : Vec) (e : F₂) (z y : Vec) (Y : Label) : Prop extends High d a b c s v f g x e z where
  other : PrivateAt d a b s y Y
  diff : y ≠ x
  short : Y 1 0 = 0
  full : Y 1 2 = 1

namespace Dock

variable (h : Dock d a b c s v f g x e z y Y)
include h

theorem coupling : spire d c s v ⬝ᵥ x = 1 := h.side_one h.own h.bright h.edge

theorem ray_short : ray d a v Y 0 = 0 := by simp [ray,basisVec,h.short]

theorem ray_full : ray d a v Y 2 = 1 := by simp [ray,basisVec,h.full]

theorem visible : sidePair Y ≠ 0 :=
  fun he => one_ne_zero (h.full.symm.trans (congrFun he 1))

theorem image : outerScan d c s (back d a b s Y 1 (spire d c s v)) x = ray d a v Y := by
  exact (h.spire_scan h.edge Y x).trans (by rw [h.coupling,one_smul])

theorem off_line {t W} (ht : PrivateAt d a b s t W) (hn : x ≠ t) (r) (k) :
    outerScan d c s (back d a b s W r k) x = 0 ∨
      outerScan d c s (back d a b s W r k) x = ray d a v Y := by
  apply or_iff_not_imp_left.mpr
  intro hu
  rw [← h.image]
  exact (h.twelve h.triangular_ten).remote_line h.own (ExteriorTen.LocalWord.away ht hn _)
    (ExteriorTen.LocalWord.away h.other h.diff.symm _) hu
    (h.image.trans_ne (Patch.ray_ne h.visible _ _ _))

theorem control : x ⬝ᵥ f = 1 ∧ ∀ t, front d a b s crown 0 t ⬝ᵥ g = t ⬝ᵥ x ∧
    front d a b s crown 1 t ⬝ᵥ g = 0 := by
  obtain ⟨k,hk,_⟩ := h.primary
  refine h.striking ((h.twelve h.triangular_ten).unit h.own) ?_
  intro r t
  rcases h.off_line hk (h.not_primary hk).symm r t with he|he <;> rw [he]
  · rfl
  exact h.ray_short

theorem mark_sub : support g ⊆ panel d a s 0 := by
  have hv : g v = 0 := by
    have hh := h.edge_spike h.edge
    simpa using mem_perp.mp hh _ (Submodule.mem_sup_right h.mark_mem)
  intro k hk
  rcases h.cases_at k with ht|ht|ht|ht
  · exact absurd (h.u_quiet ht) (mem_support.mp hk)
  · exact absurd (ht.symm ▸ hv) (mem_support.mp hk)
  · exact ht
  exact absurd (h.right_test hv (fun j => (h.angle.quiet _ h.mark_mem 1 j).2.2) ht) (mem_support.mp hk)

theorem identify : x = secondAt d b v := by
  have he (t : Vec) : t ⬝ᵥ x = (t ⬝ᵥ secondAt d b v) * (spire d c s v ⬝ᵥ x) := by
    rw [← (h.control.2 t).1,← (h.control.2 (spire d c s v)).1]
    have eq (k) := (h.control.2 k).2
    rw [← add_zero (front _ _ _ _ _ _ _ ⬝ᵥ g),← eq t,← add_dotProduct,
      ← add_zero (front d a b s crown 0 (spire d c s v) ⬝ᵥ g),← eq (spire d c s v),← add_dotProduct]
    rw [support_dot _ g,support_dot _ g,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have ht := h.mark_sub hi
    simp [front,h.left ht,dotProduct_add,dotProduct_smul,h.arm,h.on_panel ht,
      add_mul,add_assoc,CharTwo.add_self_eq_zero,mul_comm,mul_assoc]
  funext k
  simpa [basisVec,h.coupling] using he (basisVec k)

end Dock

abbrev panelCut (d a b s) := restrict F₂ (litPanel d a b s)
abbrev panelRoom (d a b s) := perp (puncture (rows (localSide d b s 1)) (litPanel d a b s))

theorem Bend.panel_floor (h : Bend d a b c s v) :
    2 ≤ width (rows (localSide d b s 1)) (litPanel d a b s) := by
  let L := litPanel d a b s
  let F (k) := (cornerX d a s + cornerZ d a s) * localRow d c s 1 k
  let B := localSide d b s 1
  have hd (j k) : onSet F (L ∪ {v}) j ⬝ᵥ onSet B (L ∪ {v}) k = if j = k then 1 else 0 := by
    have hh : F j ⬝ᵥ B k = if j = k then 1 else 0 := by
      rw [show F j ⬝ᵥ B k = ((cornerX d a s + cornerZ d a s) * localSide d b s 1 k) ⬝ᵥ
        localRow d c s 1 j by simp [F,B,dotProduct,mul_right_comm]]
      simp [add_mul,add_dotProduct,h.angle.readX,h.angle.readZ,eq_comm]
    rw [onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_dot,← hh]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_union,mem_singleton,not_or] at hi
    rcases h.cases_at i with ht|ht|ht|ht
    · exact mul_eq_zero_of_right _ (congrFun (h.on_u ht) k)
    · exact False.elim (hi.2 ht)
    · have he : secondAt d b i = 0 := not_not.mp fun hn => hi.1 (mem_litPanel.mpr ⟨ht,hn⟩)
      exact mul_eq_zero_of_right _ (congrFun he k)
    simp [F,(mem_panel.mp ht).1,(mem_panel.mp ht).2,CharTwo.add_self_eq_zero]
  have hw : width (rows B) (L ∪ {v}) = 3 := by rw [width,← rows_onSet,dual_dim hd];rfl
  have hh := width_union (rows B) L {v}
  have ht := width_le_card (rows B) {v}
  rw [card_singleton] at ht
  change 2 ≤ width (rows B) L
  omega

namespace Dock

variable (h : Dock d a b c s v f g x e z y Y)
include h

theorem room : finrank F₂ (panelRoom d a b s) ≤ 2 := by
  have hh := perp_dim (puncture (rows (localSide d b s 1)) (litPanel d a b s))
  rw [Fintype.card_coe] at hh
  have hu := h.panel_floor
  have := h.lit_four
  unfold panelRoom
  unfold width at hu
  omega

theorem join {w : ↥s → F₂}
    (hw : ∀ j, (cornerX d a s * localSide d b s 1 j) ⬝ᵥ w = 0)
    (hr : ∀ i ∈ panel d a s 1, w i = 0) : panelCut d a b s w ∈ panelRoom d a b s := by
  rw [panelRoom,← rows_onSet,mem_perp]
  intro q hq
  rw [dotProduct_comm]
  apply dot_zero_rows _ hq
  intro j
  rw [dotProduct_comm,panelCut,onSet,Function.comp_apply,restricted_dot,← hw j]
  have hh : ∀ i ∉ litPanel d a b s, (cornerX d a s * localSide d b s 1 j) i * w i = 0 := by
    intro i hi
    rcases h.cases_at i with ht|ht|ht|ht
    · simp only [edgeU,mem_compl,arc,mem_union,mem_support,not_or,not_not] at ht
      simp [ht.1]
    · simp [ht,(h.edge_bits h.edge).1]
    · have he : secondAt d b i = 0 := not_not.mp fun hn => hi (mem_litPanel.mpr ⟨ht,hn⟩)
      simp [show localSide d b s 1 j i = 0 from congrFun he _]
    simp [hr i ht]
  rw [dotProduct,← sum_subset (subset_univ _) (fun i _ hi => hh i hi)]
  apply sum_congr rfl
  intro i hi
  simp [(mem_panel.mp (mem_litPanel.mp hi).1).1]

end Dock

abbrev traceRow (d c s v x) (l : Vec) :=
  rectangle (localN d c s) l x + l 1 • Pi.single v (1 : F₂)

def Tests (d : Bool) (a : Labels) (s : Positions) (v : ↥(s : Positions)) (w : ↥s → F₂) :=
  w v = 0 ∧ ∀ i ∈ panel d a s 1, w i = 0

namespace Dock

variable (h : Dock d a b c s v f g x e z y Y)
include h

theorem row_mem (j) : Tests d a s v (localRow d c s 2 j) ∧
    panelCut d a b s (localRow d c s 2 j) ∈ panelRoom d a b s := by
  have he : localRow d c s 2 j v = 0 := by simp [h.spire_out h.edge 2,basisVec]
  have hr := fun i hi => h.right_test he (fun k => h.angle.passZ 1 k j) (i := i) hi
  exact ⟨⟨he,hr⟩,h.join (fun k => h.angle.passX 1 k j) hr⟩

theorem mark_test : Tests d a s v g ∧ panelCut d a b s g ∈ panelRoom d a b s := by
  have ht (i) (hi : i ∉ panel d a s 0) : g i = 0 :=
    not_not.mp fun hh => hi (h.mark_sub (mem_support.mpr hh))
  have hr (i) (hi : i ∈ panel d a s 1) := ht i (by simp [(mem_panel.mp hi).2])
  exact ⟨⟨ht v (by simp [(h.edge_bits h.edge).1]),hr⟩,h.join
    (fun j => (h.angle.quiet _ h.mark_mem 1 j).1) hr⟩

theorem trace_test (l : Vec) : Tests d a s v (traceRow d c s v x l) ∧
    panelCut d a b s (traceRow d c s v x l) ∈ panelRoom d a b s := by
  have he : traceRow d c s v x l v = 0 := by
    have hh (r j) : localN d c s (r,j) v = basisVec 1 r * spire d c s v j := h.spire_out h.edge _ _
    have ht : x ⬝ᵥ spire d c s v = 1 := by rw [dotProduct_comm,h.coupling]
    simp [traceRow,rectangle,column,Finset.sum_apply,hh,basisVec,Pi.single_apply,ite_mul,mul_ite,
      ← mul_assoc]
    simp_rw [mul_right_comm (x _) (l 1)]
    rw [← Finset.sum_mul,← dotProduct,ht,one_mul,CharTwo.add_self_eq_zero]
  have hx (j) : (cornerX d a s * localSide d b s 1 j) ⬝ᵥ traceRow d c s v x l = 0 := by
    have hh (r k) : (cornerX d a s * localSide d b s 1 j) ⬝ᵥ localN d c s (r,k) = 0 := by
      fin_cases r
      · exact (h.angle.quiet _ (Code.row_mem _ k) 1 j).1
      · exact (h.angle.readX _ _ _).trans (by simp)
      exact h.angle.passX _ _ _
    simp [traceRow,rectangle,column,dotProduct_add,dotProduct_sum,dotProduct_smul,
      hh,(h.edge_bits h.edge).1]
  have hz (j) : (cornerZ d a s * localSide d b s 1 j) ⬝ᵥ traceRow d c s v x l = 0 := by
    have hh (r k) : (cornerZ d a s * localSide d b s 1 j) ⬝ᵥ localN d c s (r,k) =
        if r = 1 ∧ j = k then 1 else 0 := by
      fin_cases r
      · exact (h.angle.quiet _ (Code.row_mem _ k) 1 j).2.2
      · simpa using! h.angle.readZ 1 j k
      exact h.angle.passZ _ _ _
    simp [traceRow,rectangle,column,dotProduct_add,dotProduct_sum,dotProduct_smul,
      hh,(h.edge_bits h.edge).2.2,ite_and,h.identify,secondAt,vectorAt]
    rw [mul_comm,CharTwo.add_self_eq_zero]
  have hr := fun i hi => h.right_test he hz (i := i) hi
  exact ⟨⟨he,hr⟩,h.join hx hr⟩

end Dock

theorem room_use {I : Type} [Fintype I] {C : Code F₂ I} (hc : finrank F₂ C ≤ 2)
    {G T M A B W : I → F₂} (hg : G ∈ C) (ht : T ∈ C) (hm : M ∈ C)
    (hag : A ⬝ᵥ G = 1) (hat : A ⬝ᵥ T = 0) (hbt : B ⬝ᵥ T ≠ 0)
    (hwg : W ⬝ᵥ G = 0) (hwt : W ⬝ᵥ T = 0) : W ⬝ᵥ M = 0 := by
  let l : Fin 2 → I → F₂ := ![G,T]
  have he : rows l = C := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact hg
      exact ht
    have hh : finrank F₂ (rows l) = 2 := by
      change finrank F₂ (rows l) = Fintype.card (Fin 2)
      apply finrank_span_eq_card
      apply Fintype.linearIndependent_iff.mpr
      intro c hz i
      simp only [l,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hz
      have ha := congrArg (A ⬝ᵥ ·) hz
      simp [dotProduct_add,dotProduct_smul,hag,hat] at ha
      rw [ha,zero_smul,zero_add] at hz
      have hb := congrArg (B ⬝ᵥ ·) hz
      simp [dotProduct_smul,hbt] at hb
      fin_cases i
      · exact ha
      exact hb
    exact hc.trans hh.ge
  rw [← he] at hm
  apply dot_zero_rows _ hm
  intro i
  fin_cases i
  · exact hwg
  exact hwt

namespace Dock

variable (h : Dock d a b c s v f g x e z y Y)
include h

theorem compare_cut (X : Label) (t : Vec) {w} (hw : Tests d a s v w) :
    panelCut d a b s (front d a b s X 1 t) ⬝ᵥ panelCut d a b s w =
      front d a b s X 1 t ⬝ᵥ w := by
  rw [panelCut,restricted_dot]
  apply sum_subset (subset_univ _)
  intro i _ hi
  rcases h.cases_at i with ht|ht|ht|ht
  · simp [front,h.on_u ht]
  · simp [ht,hw.1]
  · have hb : secondAt d b i = 0 := not_not.mp fun hn => hi (mem_litPanel.mpr ⟨ht,hn⟩)
    simp [front,hb]
  simp [hw.2 i ht]

theorem vanish_on_m {l : Vec} (ha : front d a b s (cap e z) 1 f ⬝ᵥ g = 1)
    (ht : front d a b s (cap e z) 1 f ⬝ᵥ traceRow d c s v x l = 0)
    {u} (hb : front d a b s (cap e z) 1 u ⬝ᵥ traceRow d c s v x l ≠ 0)
    (t : Vec) (hg : front d a b s Y 1 t ⬝ᵥ g = 0)
    (hu : front d a b s Y 1 t ⬝ᵥ traceRow d c s v x l = 0)
    (j) : front d a b s Y 1 t ⬝ᵥ localRow d c s 2 j = 0 := by
  rw [← h.compare_cut _ _ (h.row_mem j).1]
  exact room_use h.room h.mark_test.2 (h.trace_test l).2 (h.row_mem j).2
    ((h.compare_cut _ _ h.mark_test.1).trans ha) ((h.compare_cut _ _ (h.trace_test _).1).trans ht)
    ((h.compare_cut _ _ (h.trace_test _).1).trans_ne hb) ((h.compare_cut _ _ h.mark_test.1).trans hg)
    ((h.compare_cut _ _ (h.trace_test _).1).trans hu)

end Dock

abbrev knife (z m : Vec) : Vec := ![z 1 + m 1 * z 2,1,m 1]

theorem knife_aux (z m w : Vec) (hm : m 0 = 0) (hn : m 2 = 1) (hw : w 0 = 0)
    (ht : knife z m ⬝ᵥ w = 0) : w = 0 ∨ w = m := by
  simp [knife,dotProduct,Fin.sum_univ_three,hw] at ht
  rcases bits (w 2) with hh|hh
  · left
    simp [hh] at ht
    funext j
    fin_cases j <;> simp [ht,hw,hh]
  right
  simp [hh] at ht
  have he := add_right_cancel (ht.trans (CharTwo.add_self_eq_zero _).symm)
  funext j
  fin_cases j <;> simp [he,hw,hh,hm,hn]

namespace Dock

variable (h : Dock d a b c s v f g x e z y Y)
include h

theorem slice_z : knife z (ray d a v Y) ⬝ᵥ z = 0 := by
  simp [knife,dotProduct,Fin.sum_univ_three,h.tip,add_comm,add_left_comm,CharTwo.add_self_eq_zero]

theorem slice_y : knife z (ray d a v Y) ⬝ᵥ ray d a v Y = 0 := by
  simp [knife,dotProduct,Fin.sum_univ_three,h.short,h.full,CharTwo.add_self_eq_zero]

theorem match_test (W : Label) (t l : Vec) (hl : l ⬝ᵥ ray d a v W = 0) :
    front d a b s W 1 t ⬝ᵥ traceRow d c s v x l = l ⬝ᵥ outerScan d c s (back d a b s W 1 t) x := by
  unfold traceRow
  rw [h.scan,dotProduct_add,dotProduct_smul,dotProduct_add,dotProduct_smul,dotProduct_single,
    innerScan,scan_eval,add_comm]
  congr 1
  unfold ray at hl
  rw [dotProduct_add,dotProduct_smul,basisVec,dotProduct_single,mul_one] at hl
  rw [show l ⬝ᵥ W 1 = shade (trim d a) W v.val * l 1 from
    add_right_cancel (hl.trans (CharTwo.add_self_eq_zero _).symm)]
  simp [front,here,h.identify,Code.restrict,mul_comm,mul_left_comm]

theorem ray_top : ray d a v (cap e z) = z := by
  have hh : shade (trim d a) (cap e z) v.val = 0 := h.skip
  simp [ray,hh]

theorem low_hits (t) :
    front d a b s Y 1 t ⬝ᵥ g = 0 ∧
    front d a b s Y 1 t ⬝ᵥ traceRow d c s v x (knife z (ray d a v Y)) = 0 := by
  have hh := h.through Y 1 t x
  rw [h.short,mul_zero,zero_add,h.control.1,one_mul] at hh
  rw [← hh,h.match_test Y t _ h.slice_y]
  rcases h.off_line h.other h.diff.symm 1 t with he|he <;> rw [he]
  · simp
  exact ⟨h.ray_short,h.slice_y⟩

theorem upper_hits : front d a b s (cap e z) 1 f ⬝ᵥ g = 1 ∧
    front d a b s (cap e z) 1 f ⬝ᵥ traceRow d c s v x (knife z (ray d a v Y)) = 0 := by
  obtain ⟨t,_,_,ht,_,he⟩ := h.focus
  rw [he,dotProduct_comm f t,ht,h.match_test _ _ _ (by rw [h.ray_top];exact h.slice_z),h.column,dotProduct_zero]
  exact ⟨rfl,rfl⟩

theorem unusual (t : Vec) : outerScan d c s (back d a b s (cap e z) 1 t) x ≠ ray d a v Y := by
  intro he
  rw [← h.image] at he
  have hh := (h.twelve h.triangular_ten).separate (ExteriorTen.LocalWord.home h.own _)
    (ExteriorTen.LocalWord.away h.other h.diff.symm _) he
  exact Patch.ray_ne h.visible d a v (h.image.symm.trans (he.symm.trans hh))

theorem independent_test :
    ∃ t, front d a b s (cap e z) 1 t ⬝ᵥ traceRow d c s v x (knife z (ray d a v Y)) ≠ 0 := by
  obtain ⟨k,_,_,_,_,he⟩ := h.focus
  obtain ⟨t,hn,hx,hk⟩ := two_perp x k
  have ht (u) : outerScan d c s (back d a b s (cap e z) 1 t) u 0 = t ⬝ᵥ u := by
    rw [h.through,he,hk,cap_second,h.tip,mul_zero,add_zero,mul_one]
  refine ⟨t,?_⟩
  rw [h.match_test _ _ _ (by rw [h.ray_top];exact h.slice_z)]
  intro hz
  have hu := (knife_aux z _ _ h.ray_short h.ray_full ((ht x).trans hx) hz).resolve_right (h.unusual _)
  obtain ⟨u,ht'⟩ := hit_vector hn
  have hh := (h.twelve h.triangular_ten).own_zero (ExteriorTen.LocalWord.home h.own _) hu u
  exact zero_ne_one ((congrFun hh 0).symm.trans ((ht u).trans ht'))

theorem low_read (t j) : front d a b s Y 1 t ⬝ᵥ localRow d c s 2 j = 0 := by
  obtain ⟨u,hu⟩ := h.independent_test
  exact h.vanish_on_m h.upper_hits.1 h.upper_hits.2 hu t (h.low_hits t).1 (h.low_hits t).2 j

theorem impossible : False := by
  have hh := (h.twelve h.triangular_ten).cost h.other
  rw [h.side_three h.other h.visible] at hh
  obtain ⟨u,hu,hn⟩ := blind_hit (w := shadow d a s Y) (n := outerN d c s) (by omega) 2
  obtain ⟨t,ht⟩ := hit_vector hn
  have he := congrFun (h.scan Y 1 t u) 2
  have hm : innerScan d c s (front d a b s Y 1 t) u 2 = 0 := by
    rw [innerScan,scan_project]
    change u ⬝ᵥ (fun j => front d a b s Y 1 t ⬝ᵥ localRow d c s 2 j) = 0
    simp [h.low_read]
  rw [show outerScan d c s (back d a b s Y 1 t) u 2 = 0 from scan_blind hu _,Pi.add_apply,hm,
    add_zero,Pi.smul_apply,smul_eq_mul,h.full,mul_one,dotProduct_comm,ht] at he
  exact zero_ne_one he

end Dock

theorem Patch.triangular_impossible (h : Patch d a b c s (tile 1 1)) : False := by
  obtain ⟨a',b',v,H⟩ := h.normalize
  obtain ⟨f,g,F⟩ := H.face
  obtain ⟨x,e,z,H⟩ := F.high
  obtain ⟨y,Y,hy,hd,hs,hf⟩ := H.other_lift
  exact Dock.impossible ⟨H,hy,hd,hs,hf⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

open TensorRank

theorem Inside.nine_outputs (h : Inside d a b c s) (hw : width (plane (trim d a)) sᶜ = 3) :
    9 ≤ width (rows (table d c)) s := by
  by_contra! hh
  obtain ⟨_,_,_,ht|ht⟩ := h.square_case hw hh
  · exact ht.trace_impossible
  exact ht.triangular_impossible

theorem rank_iff_tripod :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔ ∃ d a b c s, Tripod d a b c s := by
  rw [rank_iff_normal_inside]
  constructor
  · rintro ⟨_,_,_,_,_,h,hw⟩
    obtain ⟨_,_,ht⟩ := h.tripod hw (h.nine_outputs hw)
    exact ⟨_,_,_,_,_,ht⟩
  rintro ⟨_,_,_,_,_,h⟩
  exact ⟨_,_,_,_,_,h.toInside,h.width_eq⟩

end Lemmata.MatmulRank23.Binary
