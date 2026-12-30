module

public import Lemmata.MatmulRank23.Binary.InnerPencils

@[expose] public section

/-!
# Activity outside the first support

In the triangular form, recover words from their readings against the two short rows.
Localize this recovery at positions with only the third corner active.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {x y z : I → F₂}
    {b : PlaneRows F₂ I} {l m : Axis → I → F₂} {Q : Code F₂ I}

namespace Angle

variable (h : Angle x y z b l m Q)
include h

theorem recover {w} (hw : w ∈ leftover m Q) (i : I) :
    w i = if x i = 0 ∧ z i = 0 then 0 else
      (∑ j, ((x * l j) ⬝ᵥ w) * b 0 j i) + ∑ j, ((z * l j) ⬝ᵥ w) * b 1 j i := by
  let n (t : ShortIndex) := x * flat b t + z * flat b t + z * (x * flat b t)
  let f (t : ShortIndex) := stripRows x z t.1 * l t.2
  have hn (t : ShortIndex) (j : I) : n t j = if x j = 0 ∧ z j = 0 then 0 else flat b t j := by
    rcases bits (x j) with hx|hx <;> rcases bits (z j) with hz|hz <;>
      simp [n,hx,hz,CharTwo.add_self_eq_zero]
  have hd (p t) : f p ⬝ᵥ n t = if p = t then 1 else 0 := by
    rw [← h.reach p t]
    apply sum_congr rfl
    intro j _
    rw [hn]
    split
    · next hh =>
        have he := central (x := x) (z := z) p.1 j (by simp [arc,hh])
        simp [f,he]
    rfl
  have he : rows n = leftover m Q := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      have ha : x * flat b t ∈ leftover m Q :=
        h.mixed (Submodule.mul_mem_mul (row_mem _ 0) (row_mem _ _))
      have hb : z * flat b t ∈ leftover m Q :=
        h.mixed (Submodule.mul_mem_mul (row_mem _ 1) (row_mem _ _))
      exact Submodule.add_mem _ (Submodule.add_mem _ ha hb) (h.keep_z ha)
    rw [h.six,dual_dim hd];decide
  rw [← he] at hw
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  have ha (j) := dual_eval hd c (0,j)
  have hb (j) := dual_eval hd c (1,j)
  change ∀ j, (x * l j) ⬝ᵥ _ = _ at ha
  change ∀ j, (z * l j) ⬝ᵥ _ = _ at hb
  simp only [ha,hb,Finset.sum_apply,Pi.smul_apply,hn,smul_eq_mul]
  split
  · simp
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,flat]

end Angle

theorem enough_spikes {A : Type} {n : A → I → F₂} {s : Finset I}
    (hs : s.card ≤ 2) (hm : ∀ t, n t ∈ Q) (ho : ∀ t, SupportedOn s (n t))
    (hl : ∀ i ∈ s, ∃ t, n t i ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ t, n t i ≠ n t j)
    (i) (hi : i ∈ s) : Pi.single i 1 ∈ Q := by
  obtain ⟨t,ht⟩ := hl i hi
  have ht' := (bits _).resolve_left ht
  by_cases hh : ∀ j, j ≠ i → n t j = 0
  · have he : n t = Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · simp [hk,ht']
      simp [hh k hk,hk]
    rw [← he];exact hm _
  push Not at hh
  obtain ⟨j,hj,hv⟩ := hh
  have hj' : j ∈ s := by_contra fun hn => hv (ho t j hn)
  have he : s = {i,j} := (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj'))
    (by simpa [hj.symm] using hs)).symm
  obtain ⟨r,hr⟩ := hd _ hi _ hj' hj.symm
  have hw : Pi.single i 1 = n r + n r j • n t := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [ht']
      revert hr
      generalize n r i = a
      generalize n r j = b
      revert a b;decide
    by_cases hu : k = j
    · simp [hu,hj,(bits _).resolve_left hv,CharTwo.add_self_eq_zero]
    have hn : k ∉ s := by simp [he,hk,hu]
    simp [hk,ho _ _ hn]
  rw [hw];exact Q.add_mem (hm _) (Q.smul_mem _ (hm _))

namespace Angle

variable (h : Angle x y z b l m Q)
include h

theorem edge_mask (r j) : (z * b r j + z * (x * b r j)) ∈ leftover m Q :=
  Submodule.add_mem _ (h.mixed (Submodule.mul_mem_mul (row_mem _ 1) (row_mem (flat b) (r,j))))
    (h.keep_z (h.mixed (Submodule.mul_mem_mul (row_mem _ 0) (row_mem (flat b) (r,j)))))

theorem second_spike (hh : ∀ i, x i = 0 → z i = 0 → y i = 1)
    {i} (hx : x i = 0) (hz : z i = 1) (hi : Pi.single i 1 ∈ leftover m Q) :
    readRow (b 1) (fun j => l j i) = Pi.single i 1 := by
  funext k
  by_cases hk : x k = 0 ∧ z k = 0
  · have he (j) : b 1 j k = 0 := by
      have := h.recover (h.on_edge j) k
      simpa [hk,hh _ hk.1 hk.2] using this
    have hn : k ≠ i := fun e => one_ne_zero (hz.symm.trans (e ▸ hk.2))
    simp [readRow,Finset.sum_apply,he,hn]
  have hw := h.recover hi k
  simpa [hk,dotProduct_single,hx,hz,readRow,Finset.sum_apply] using hw.symm

end Angle

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem active (i : s) : cornerX d a s i ≠ 0 ∨ cornerY d a s i ≠ 0 ∨ cornerZ d a s i ≠ 0 := by
  let x := cornerX d a s
  let y := cornerY d a s
  let z := cornerZ d a s
  by_contra! hh
  have ht := h.triangular_ten
  have hi : i.val ∉ jetSet d a 1 1 := by
    rw [mem_jetSet]
    exact (show ∀ X : Cell, X 0 0 = 0 → X 0 1 = 0 → X 1 0 = 0 → ¬ litJet 1 1 X by
      unfold litJet;decide) _ hh.1 hh.2.1 hh.2.2
  have he : jetSet d a 1 1 = s.erase i.val := by
    have hu := h.scheme.jet_width 1 1
    apply eq_of_subset_of_card_le (subset_erase.mpr ⟨h.jet_sub (by unfold litJet;decide),hi⟩)
    rw [card_erase_of_mem i.property];omega
  have hs : arc y z \ support x ⊆ (arc x y)ᶜ.erase i ∪ (arc x z)ᶜ.erase i := by
    intro k hk
    have hn : k ≠ i := by
      rintro rfl
      simp [arc,y,z,hh] at hk
    have hu := mem_jetSet.mp (he.symm ▸ mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hn,k.property⟩ :
      k.val ∈ jetSet d a 1 1)
    have hv : ∀ X : Cell, litJet 1 1 X → X 0 0 = 0 → X 0 1 = 0 ∨ X 1 0 = 0 := by
      unfold litJet;decide
    simp only [mem_sdiff,mem_union,mem_erase,mem_compl,not_or,arc,mem_support,not_not] at hk ⊢
    have hw : y k = 0 ∨ z k = 0 := hv _ hu hk.2
    tauto
  have hw := (card_le_card hs).trans (card_union_le _ _)
  rw [card_erase_of_mem (by simp [arc,x,y,hh]),card_erase_of_mem (by simp [arc,x,z,hh]),
    card_compl,card_compl,Fintype.card_coe,ht] at hw
  obtain ⟨ha,hb⟩ := h.ruling_arcs
  have := h.angle.active_three
  unfold x y z at *
  omega

theorem active_side (i : s) : ∃ r j, localSide d b s r j i ≠ 0 := by
  obtain ⟨t,ht⟩ := input_ne (basisVec_pivot 0) d (h.scheme.cycle.cycle.nonzero i.val)
  rw [zero_eq,sideRows_eq] at ht
  rcases t with ⟨r,j⟩|j
  · exact ⟨r,j,ht⟩
  exact False.elim (ht (h.off _ i.property j))

theorem quiet_spike (i : s) (v) (hv : v ∈ rows (localRow d c s 0))
    (hs : ∀ j, j ≠ i → v j = 0) : v i = 0 := by
  obtain ⟨r,j,hj⟩ := h.active_side i
  obtain ⟨hx,hy,hz⟩ := h.angle.quiet v hv r j
  have he (f : ↥s → F₂) (hf : (f * localSide d b s r j) ⬝ᵥ v = 0) (hn : f i ≠ 0) : v i = 0 := by
    rw [dotProduct,sum_eq_single i] at hf
    · exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hn hj)
    · intro k _ hk; simp [hs k hk]
    simp
  exact (h.active i).elim (he _ hx) (fun ht => ht.elim (he _ hy) (he _ hz))

theorem jet_all : jetSet d a 1 1 = s := by
  have ht := h.jet_sub (i := 1) (j := 1) (by unfold litJet;decide)
  have hc := h.scheme.jet_width 1 1
  apply eq_of_subset_of_card_le ht
  by_contra! hh
  have := h.triangular_ten
  have hz : width (rows (coord d c 0)) (jetSet d a 1 1) = 0 := by omega
  rw [width,← rows_onSet,Submodule.finrank_eq_zero] at hz
  have hu := h.jet_rank (i := 1) (j := 1) (by unfold litJet;decide)
  have he : rows (localRow d c s 0) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hv (k : s) (hk : k.val ∈ jetSet d a 1 1) : localRow d c s 0 j k = 0 := by
      have hw := row_mem (onSet (coord d c 0) (jetSet d a 1 1)) j
      rw [hz,Submodule.mem_bot] at hw
      exact congrFun hw ⟨k,hk⟩
    change localRow d c s 0 j = 0
    funext k
    by_cases hk : k.val ∈ jetSet d a 1 1
    · exact hv k hk
    refine h.quiet_spike k _ (row_mem _ _) (fun l hl => hv l ?_)
    by_contra ht'
    have hw := card_sdiff_of_subset ht
    have he : (s \ jetSet d a 1 1).card ≤ 1 := by omega
    exact hl (Subtype.ext (card_le_one.mp he _ (mem_sdiff.mpr ⟨l.property,ht'⟩)
      _ (mem_sdiff.mpr ⟨k.property,hk⟩)))
  rw [width,← rows_onSet,he,finrank_bot] at hu
  omega

theorem apart {i j : s} (hne : i ≠ j) (hx : cornerX d a s i = cornerX d a s j)
    (hy : cornerY d a s i = cornerY d a s j) (hz : cornerZ d a s i = cornerZ d a s j) :
    ∃ r k, localSide d b s r k i ≠ localSide d b s r k j := by
  by_contra! hh
  have he : b i.val = b j.val := by
    apply input_eq (d := d) (basisVec_pivot 0)
    rw [sideRows_eq,zero_eq]
    rintro (⟨r,k⟩|k)
    · exact hh _ _
    exact (h.off _ i.property k).trans (h.off _ j.property k).symm
  have H : Patch d (addAt a j.val i.val) b (addAt c i.val j.val) s (tile 1 1) := by
    refine ⟨⟨(h.scheme.cycle.flip (Subtype.coe_ne_coe.mpr hne) he).cycle.cycle,h.many,h.bound,h.exterior⟩,?_⟩
    intro k hk
    have hu : innerSquare d (addAt a j.val i.val) k = innerSquare d a k := by
      funext r t
      simp [innerSquare,coord,addAt_other (show k ≠ j.val by rintro rfl;exact hk j.property)]
    rw [hu];exact h.shape _ hk
  have hv (r t) (ht : localBit d a s r t i = localBit d a s r t j) :
      localBit d (addAt a j.val i.val) s r t j = 0 := by
    change coord d a r t i.val = coord d a r t j.val at ht
    change coord d (addAt a j.val i.val) r t j.val = 0
    simp [coord,view] at ht ⊢
    rw [ht,CharTwo.add_self_eq_zero]
  exact absurd (H.active j) (by simp [cornerX,cornerY,cornerZ,hv 1 1 hx,hv 1 2 hy,hv 2 1 hz])

theorem off_x (i : s) (hi : cornerX d a s i = 0) :
    cornerY d a s i = 0 ∧ cornerZ d a s i = 1 ∨ cornerY d a s i = 1 ∧ cornerZ d a s i = 0 := by
  have hh : ∀ X : Cell, litJet 1 1 X → X 0 0 = 0 →
      X 0 1 = 0 ∧ X 1 0 = 1 ∨ X 0 1 = 1 ∧ X 1 0 = 0 := by unfold litJet;decide
  exact hh _ (mem_jetSet.mp (by rw [h.jet_all];exact i.property : i.val ∈ jetSet d a 1 1)) hi

end Patch

abbrev edgeV (d a s) := (arc (cornerX d a s) (cornerY d a s))ᶜ
abbrev edgeU (d a s) := (arc (cornerX d a s) (cornerZ d a s))ᶜ
abbrev vectorAt {I : Type} (l : Axis → I → F₂) (i : I) : Vec := fun j => l j i

namespace Patch

variable (h : Patch d a b c s (tile 1 1))
include h

theorem edge_size : (edgeV d a s).card ≤ 2 ∧ (edgeU d a s).card ≤ 2 ∧
    3 ≤ (edgeV d a s).card + (edgeU d a s).card := by
  have he : (support (cornerX d a s))ᶜ ⊆ edgeV d a s ∪ edgeU d a s := by
    intro i hi
    simp only [edgeV,edgeU,mem_union,mem_compl,not_or,arc,mem_support,not_not] at hi ⊢
    have := h.off_x i hi
    tauto
  have hw := (h.angle.three_off.trans (card_le_card he)).trans (card_union_le _ _)
  refine ⟨?_,?_,hw⟩ <;> rw [card_compl,Fintype.card_coe,h.triangular_ten] <;>
    obtain ⟨ha,hb⟩ := h.ruling_arcs <;> omega

theorem edge_bits {i} (hi : i ∈ edgeV d a s) :
    cornerX d a s i = 0 ∧ cornerY d a s i = 0 ∧ cornerZ d a s i = 1 := by
  simp only [edgeV,mem_compl,not_or,arc,mem_union,mem_support,not_not] at hi
  have := h.off_x i hi.1
  simp [hi] at *
  assumption

theorem edge_spike {i} (hi : i ∈ edgeV d a s) :
    Pi.single i 1 ∈ leftover (localRow d c s 2) (rows (localRow d c s 0)) := by
  let n (t : ShortIndex) := cornerZ d a s * flat (localSide d b s) t +
    cornerZ d a s * (cornerX d a s * flat (localSide d b s) t)
  have he (t) (k) (hk : k ∈ edgeV d a s) : n t k = flat (localSide d b s) t k := by
    obtain ⟨hx,_,hz⟩ := h.edge_bits hk
    simp [n,hx,hz]
  refine enough_spikes (n := n) h.edge_size.1 (fun t => h.angle.edge_mask t.1 t.2) ?_ ?_ ?_ _ hi
  · intro t k hk
    by_cases hx : cornerX d a s k = 0
    · have hz := h.off_x k hx
      simp only [edgeV,mem_compl,not_not,arc,mem_union,mem_support,hx,ne_eq,not_true_eq_false,
        false_or] at hk
      simp [n,(hz.resolve_left (fun ht => hk ht.1)).2]
    simp [n,(bits _).resolve_left hx,CharTwo.add_self_eq_zero]
  · intro k hk
    obtain ⟨r,j,hj⟩ := h.active_side k
    exact ⟨(r,j),by rw [he _ _ hk];exact hj⟩
  intro k hk j hj hkj
  obtain ⟨hx,hy,hz⟩ := h.edge_bits hk
  obtain ⟨hx',hy',hz'⟩ := h.edge_bits hj
  obtain ⟨r,t,ht⟩ := h.apart hkj (hx.trans hx'.symm) (hy.trans hy'.symm) (hz.trans hz'.symm)
  exact ⟨(r,t),by rw [he _ _ hk,he _ _ hj];exact ht⟩

theorem local_spike {i} (hi : i ∈ edgeV d a s) :
    readRow (localSide d b s 1) (vectorAt (localRow d c s 1) i) = Pi.single i 1 := by
  obtain ⟨hx,_,hz⟩ := h.edge_bits hi
  refine h.angle.second_spike ?_ hx hz (h.edge_spike hi)
  intro k hk ht
  exact ((h.off_x _ hk).resolve_left (by simp [ht])).1

end Patch

end Lemmata.MatmulRank23.Binary
