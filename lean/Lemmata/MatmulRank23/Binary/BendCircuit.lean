module

public import Lemmata.MatmulRank23.Binary.BendCancel

@[expose] public section

/-!
# Bounding a selected set of positions

Localize the adjusted test on the first part. Orthogonality to the output rows bounds the
number of positions with equal input columns.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {f : Vec} {g : ↥s → F₂}
variable {e : F₂} {z : Vec}
theorem Bend.live_side (h : Bend d a b c s v) (i : ↥s) :
    firstAt d b i ≠ 0 ∨ secondAt d b i ≠ 0 := by
  obtain ⟨r,k,hk⟩ := h.active_side i
  fin_cases r
  · exact .inl fun he => hk (congrFun he k)
  exact .inr fun he => hk (congrFun he k)

theorem Bend.live_left (h : Bend d a b c s v) (hi : i ∈ panel d a s 0) : firstAt d b i ≠ 0 := by
  intro he
  have hh := h.left hi
  rw [show ridge d b c v i = 0 by simp [ridge,he],zero_smul,zero_add] at hh
  exact ((h.live_side i).resolve_left (not_not.mpr he)) (hh.symm.trans he)

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem left_out (hi : i ∈ edgeU d a s) : maskAt d a s e z i = 0 := by
  obtain ⟨t,ht⟩ := hit_vector ((h.live_side i).resolve_right (not_not.mpr (h.on_u hi)))
  have hh := h.off_u (h.skew_cold t) hi
  rwa [skew_at,h.on_u hi,smul_zero,add_zero,dotProduct_comm,ht,mul_one] at hh

theorem straight_left (he : e = 0) (hi : i ∈ panel d a s 0) : maskAt d a s e z i = 0 := by
  obtain ⟨t,ht⟩ := hit_vector (h.live_left hi)
  have hh := h.halves (h.skew_cold t) (e := 1)
    (by rw [skew_at,show maskAt d a s e z v = 0 from h.skip,zero_mul])
    (by intro k hk;rw [skew_at,h.right hk,he,zero_smul,zero_add,dotProduct_zero,mul_zero])
  have hu := congrFun hh i
  rwa [skew_at,show e • secondAt d b i = 0 by rw [he,zero_smul],add_zero,dotProduct_comm,ht,mul_one] at hu

theorem slant : e = 1 := by
  apply (bits _).resolve_left
  intro he
  have hn : z ≠ 0 := fun hh => one_ne_zero (h.tip.symm.trans (congrFun hh 0))
  have hz : z ≠ basisVec 1 := fun hh => one_ne_zero (h.tip.symm.trans ((congrFun hh 0).trans (by decide)))
  have hp := h.scheme.priced_zero.pencil (dir 1) (dir_ne 1) z (basisVec 1) hn (basisVec_ne _) hz
  have hc : simpleLabel (dir 1) z = cap e z := by
    rw [he]
    ext r j
    fin_cases r <;> simp [simpleLabel,dir]
  have hb : shade (trim d a) (simpleLabel (dir 1) (basisVec 1)) = coord d a 2 1 := by
    funext k
    simp [shade_basis,dir,Fin.sum_univ_two,trim]
  rw [hc,hb] at hp
  let t := insert v (panel d a s 1)
  let O := support (shadow d a s (cap e z))
  have hh : support (shade (trim d a) (cap e z)) ∪ support (coord d a 2 1) ⊆
      O.image Subtype.val ∪ t.image Subtype.val := by
    intro k hk
    by_cases hk' : k ∈ s
    · let j : ↥s := ⟨k,hk'⟩
      refine mem_union_right _ (mem_image.mpr ⟨j,?_,rfl⟩)
      have hu : maskAt d a s e z j ≠ 0 ∨ cornerZ d a s j ≠ 0 :=
        by simpa only [mem_union,mem_support] using! hk
      rcases h.cases_at j with hj|hj|hj|hj
      · have hv : cornerZ d a s j = 0 := by
          simp only [edgeU,mem_compl,arc,mem_union,mem_support,not_or,not_not] at hj;exact hj.2
        simp [h.left_out hj,hv] at hu
      · exact mem_insert.mpr (.inl hj)
      · simp [h.straight_left he hj,(mem_panel.mp hj).2] at hu
      exact mem_insert_of_mem hj
    have hu := (mem_union.mp hk).resolve_right
      (fun hh => mem_support.mp hh (h.corner_off (by decide) (by decide) (.inr rfl) _ hk'))
    exact mem_union_left _ (mem_image.mpr ⟨⟨k,mem_compl.mpr hk'⟩,mem_support.mpr (by simpa only [mem_support] using! hu),rfl⟩)
  have hu := (hp.trans (card_le_card hh)).trans (card_union_le _ _)
  have ho : (O.image Subtype.val).card ≤ 3 := card_image_le.trans (h.side_three h.own h.bright).le
  have ht : (t.image Subtype.val).card ≤ 4 :=
    card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right h.panel_width.2 _))
  omega

end High

abbrev pureSet (d a b c s v) :=
  (panel d a s 0).filter fun i => ridge d b c v i = 0

@[simp] theorem mem_pureSet :
    i ∈ pureSet d a b c s v ↔ i ∈ panel d a s 0 ∧ ridge d b c v i = 0 := mem_filter

theorem Bend.right_live (h : Bend d a b c s v) (hi : i ∈ panel d a s 1) : secondAt d b i ≠ 0 :=
  (h.live_side i).resolve_left (not_not.mpr (h.right hi))

theorem Bend.probe_away (h : Bend d a b c s v) {w : Vec} (hw : w ≠ 0)
    (hz : spire d c s v ⬝ᵥ w = 0) : ∃ t, t ⬝ᵥ secondAt d b v = 0 ∧ t ⬝ᵥ w = 1 := by
  obtain ⟨t,ht⟩ := hit_vector hw
  refine ⟨t + (t ⬝ᵥ secondAt d b v) • spire d c s v,?_,?_⟩
  · rw [add_dotProduct,smul_dotProduct,h.arm,smul_eq_mul,mul_one,CharTwo.add_self_eq_zero]
  rw [add_dotProduct,smul_dotProduct,hz,smul_zero,add_zero,dotProduct_comm,ht]

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem right_out (hi : i ∈ panel d a s 1) : maskAt d a s e z i = 0 := by
  obtain ⟨t,ht,hu⟩ := h.probe_away (h.right_live hi) (h.on_panel hi)
  have he := h.halves (h.skew_cold t) (e := 0)
    (by rw [skew_at,show maskAt d a s e z v = 0 from h.skip,zero_mul])
    (by
      intro k hk
      rw [skew_at,h.left hk,h.slant,one_smul,add_assoc,ZModModule.add_self,add_zero,
        dotProduct_smul,ht,smul_zero,mul_zero])
  have hh := congrFun he i
  rw [skew_at,h.right hi,h.slant,one_smul,zero_add,hu,mul_one] at hh
  rw [h.slant]
  exact hh

theorem selected (hi : i ∈ support (maskAt d a s e z)) : i ∈ pureSet d a b c s v := by
  have hn := mem_support.mp hi
  rcases h.cases_at i with ht|ht|ht|ht
  · exact False.elim (hn (h.left_out ht))
  · rw [ht] at hn;exact False.elim (hn h.skip)
  · refine mem_pureSet.mpr ⟨ht,?_⟩
    have hh := h.halves (h.skew_cold (spire d c s v)) (e := 1)
      (by rw [skew_at,show maskAt d a s e z v = 0 from h.skip,zero_mul])
      (by intro k hk;rw [skew_at,h.right_out hk,zero_mul])
    have he := congrFun hh i
    rw [skew_at,(bits _).resolve_left hn,one_mul,h.left ht,h.slant,one_smul,add_assoc,
      ZModModule.add_self,add_zero,dotProduct_smul,h.arm,smul_eq_mul,mul_one] at he
    exact he
  exact False.elim (hn (h.right_out ht))

end High

theorem two_perp (x y : Vec) : ∃ t : Vec, t ≠ 0 ∧ t ⬝ᵥ x = 0 ∧ t ⬝ᵥ y = 0 := by
  let m : Fin 2 → Vec := ![x,y]
  have hn : perp (rows m) ≠ ⊥ := by
    intro he
    have hh := perp_dim (rows m)
    rw [he,finrank_bot,zero_add,Fintype.card_fin] at hh
    have hb : finrank F₂ (rows m) ≤ 2 := rows_card m
    omega
  obtain ⟨t,ht,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨t,hn,(dotProduct_comm _ _).trans (ht _ (row_mem m 0)),
    (dotProduct_comm _ _).trans (ht _ (row_mem m 1))⟩

theorem no_scan {t z : Vec} (hn : z ≠ 0) (hh : ∀ u : Vec, (t ⬝ᵥ u) • z = 0) : t = 0 := by
  by_contra ht
  obtain ⟨u,hu⟩ := hit_vector ht
  exact hn (by simpa [hu] using hh u)

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem column : ∀ t, outerScan d c s (back d a b s (cap e z) 1 f) t = 0 := by
  obtain ⟨y,hy,_,hf,hu,ht⟩ := h.focus
  apply scan_full h.low hu
  intro t
  change outerScan d c s (back d a b s (cap e z) 1 f) t 0 = 0
  rw [h.through,ht,dotProduct_comm f y,hf,cap_second,h.tip,mul_one,mul_one,dotProduct_comm,
    CharTwo.add_self_eq_zero]

theorem supply (t : Vec) :
    innerScan d c s (front d a b s (cap e z) 1 f) t = (f ⬝ᵥ t) • z := by
  have he := h.column t
  rw [h.scan,cap_second] at he
  exact (add_left_cancel (he.trans (ZModModule.add_self _).symm))

theorem enough (t : Vec) (ht : t ≠ 0) (hx : t ⬝ᵥ x = 0) :
    ∃ i ∈ support (maskAt d a s e z), t ⬝ᵥ secondAt d b i ≠ 0 := by
  by_contra! hh
  have hz : front d a b s (cap e z) 1 t = 0 := by
    funext k
    by_cases hk : k ∈ support (maskAt d a s e z)
    · simp [front,hh k hk]
    have hm : here d a s (cap e z) k = 0 := by simpa [maskAt] using hk
    simp [front,hm]
  have he (u) : outerScan d c s (back d a b s (cap e z) 1 t) u = (t ⬝ᵥ u) • z := by
    rw [h.scan,hz]
    funext j; simp [innerScan,Code.scan]
  apply ht
  apply no_scan (fun (he : z = 0) => one_ne_zero (h.tip.symm.trans (congrFun he _)))
  intro u
  rw [← he]
  exact (h.twelve h.triangular_ten).own_zero (ExteriorTen.LocalWord.home h.own _)
    ((he x).trans (by rw [hx,zero_smul])) _

theorem at_least_two : 2 ≤ (support (maskAt d a s e z)).card := by
  by_contra! ht
  obtain ⟨t,hn,hx,_⟩ := two_perp x x
  obtain ⟨i,hi,_⟩ := h.enough _ hn hx
  obtain ⟨u,hu,hx',hi'⟩ := two_perp x (secondAt d b i)
  obtain ⟨j,hj,hj'⟩ := h.enough _ hu hx'
  rw [card_le_one.mp (Nat.le_of_lt_succ ht) _ hj _ hi] at hj'
  exact hj' hi'

end High

abbrev trail (d c s) := rows (localRow d c s 0)
abbrev slack (d c s) := leftover (localRow d c s 2) (trail d c s)
variable {w : ↥s → F₂}

namespace Face

variable (h : Face d a b c s v f g)
include h

theorem span_last : finrank F₂ (trail d c s) = 1 := by
  have hh := h.jet_rank (i := 1) (j := 1) (by unfold litJet;decide)
  rw [h.triangular_ten,width,← rows_onSet] at hh
  exact Nat.add_left_cancel hh

theorem mark_mem : g ∈ trail d c s := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.live
  have hh : localRow d c s 0 j ∈ trail d c s := row_mem _ _
  rwa [h.last,(bits _).resolve_left hj,one_smul] at hh

theorem unique (hw : w ∈ perp (slack d c s)) (hn : w ≠ 0)
    (hy : ∀ j, (cornerY d a s * localSide d b s 0 j) ⬝ᵥ w = 0) : w = g := by
  apply unique_word h.span_last.le _ h.mark_mem hn h.mark
  rw [slack,leftover,perp_perp] at hw
  obtain ⟨l,hl,q,hq,rfl⟩ := Submodule.mem_sup.mp hw
  have he (j) : (cornerY d a s * localSide d b s 0 j) ⬝ᵥ l = 0 := by
    have := hy j
    rwa [dotProduct_add,(h.angle.quiet _ hq _ _).2.1,add_zero] at this
  have ht (j k) : (cornerY d a s * localSide d b s 0 j) ⬝ᵥ localRow d c s 2 k =
      if j = k then 1 else 0 := by simp [h.angle.readY]
  rw [dual_zero ht hl he,zero_add];exact hq

theorem pure_both (hi : i ∈ pureSet d a b c s v) :
    firstAt d b i = secondAt d b i := by
  obtain ⟨hi,hz⟩ := mem_pureSet.mp hi
  rw [h.left hi,hz,zero_smul,zero_add]

theorem pure_relation (hs : SupportedOn (pureSet d a b c s v) w)
    (hb : ∀ k, localSide d b s 1 k ⬝ᵥ w = 0) (hn : w ≠ 0) : w = g := by
  have he (k) : localSide d b s 0 k ⬝ᵥ w = 0 := by
    rw [← hb k]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ pureSet d a b c s v
    · exact congrArg (· * w i) (congrFun (h.pure_both hi) k)
    simp [hs i hi]
  have hw : w ∈ perp (slack d c s) := by
    intro q hq
    apply h.angle.orth (v := w) _ _ hq
    · rw [mem_perp]
      intro t ht
      rw [dotProduct_comm]
      apply dot_zero_rows _ ht
      rintro ⟨r,j⟩
      rw [dotProduct_comm]
      fin_cases r
      · exact he j
      exact hb j
    intro i hi
    apply hs
    intro ht
    exact hi (mem_union_left _ (mem_support.mpr (by simp [(mem_panel.mp (mem_pureSet.mp ht).1).1])))
  apply h.unique hw hn
  intro j
  rw [← mem_perp.mp hw _ (h.angle.on_edge j)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ pureSet d a b c s v
  · have hh : localSide d b s 0 j i = localSide d b s 1 j i := congrFun (h.pure_both hi) j
    simp [hh]
  simp [hs _ hi]

end Face

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {f : Vec} {g : ↥s → F₂}
theorem width_vec {I : Type} [Fintype I] (l : Axis → I → F₂) (t : Finset I) :
    width (rows l) t = finrank F₂ (rows (vectorAt (onSet l t))) := by
  rw [width,← rows_onSet]
  let A : Matrix Axis t F₂ := Matrix.of (onSet l t)
  change finrank F₂ (rows A.row) = finrank F₂ (rows A.col)
  rw [rows,rows,← Matrix.rank_eq_finrank_span_cols,← Matrix.rank_eq_finrank_span_row]

theorem width_plane {I : Type} [Fintype I] {l : Axis → I → F₂} {t : Finset I}
    {x : Vec} (hx : x ≠ 0) (hh : ∀ i ∈ t, x ⬝ᵥ vectorAt l i = 0) : width (rows l) t ≤ 2 := by
  rw [width_vec]
  let R := rows (vectorAt (onSet l t))
  have hm : x ∈ perp R := by
    rw [mem_perp]
    intro v hv
    rw [dotProduct_comm]
    apply dot_zero_rows _ hv
    intro i;exact hh _ i.property
  have hh : finrank F₂ (perp R) ≠ 0 := fun he => hx (by rwa [Submodule.finrank_eq_zero.mp he] at hm)
  have := perp_dim R
  rw [Fintype.card_fin] at this
  change finrank F₂ R ≤ 2
  omega

namespace Face

variable (h : Face d a b c s v f g)
include h

theorem pure_large {t : Finset ↥s} (ht : t ⊆ pureSet d a b c s v) (hc : 3 ≤ t.card) :
    support g ⊆ t := by
  have hw : width (rows (localSide d b s 1)) t ≤ 2 :=
    width_plane (h.spire_ne h.edge) (fun _ hi => h.on_panel (mem_pureSet.mp (ht hi)).1)
  have hh := shorten_lower (perp (rows (localSide d b s 1))) t
  rw [perp_perp] at hh
  have he : ∃ w ∈ shorten (perp (rows (localSide d b s 1))) tᶜ, w ≠ 0 := by
    by_contra! hz
    have hu : shorten (perp (rows (localSide d b s 1))) tᶜ = ⊥ := eq_bot_iff.mpr (fun x hx => hz x hx)
    rw [hu,finrank_bot] at hh
    omega
  obtain ⟨w,hm,hn⟩ := he
  obtain ⟨hp,hq⟩ := mem_shorten.mp hm
  have hg := h.pure_relation (w := w) (fun i hi => hq i (mem_compl.mpr (mt (fun hj => ht hj) hi)))
    (fun k => mem_perp.mp hp _ (row_mem _ _)) hn
  rw [← hg]
  intro i hi
  exact not_not.mp fun ht => mem_support.mp hi (hq i (mem_compl.mpr ht))

theorem pure_bound : (pureSet d a b c s v).card ≤ 3 := by
  by_contra! ht
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.mark
  have hm : i ∈ support g := mem_support.mpr hi
  have hh := h.pure_large (erase_subset i _) (by
    rw [card_erase_of_mem (h.pure_large (Subset.refl _) ht.le hm)];omega)
  exact notMem_erase i _ (hh hm)

theorem mark_size {t : F₂} (hs : support g ⊆ panel d a s t) : 3 ≤ (support g).card := by
  have he (r k) : ∑ i ∈ support g, localSide d b s r k i = 0 := by
    rw [← support_dot,← (h.angle.quiet g h.mark_mem r k).1,support_dot,support_dot]
    apply sum_congr rfl
    intro i hi
    simp [(mem_panel.mp (hs hi)).1]
  by_contra! hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h.mark
  have hm : i ∈ support g := mem_support.mpr hi
  by_cases ht : (support g).card ≤ 1
  · have hs : support g = {i} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simpa)).symm
    obtain ⟨r,k,hk⟩ := h.active_side i
    exact hk (by simpa [hs] using he r k)
  obtain ⟨j,l,hjl,hu⟩ := card_eq_two.mp (show (support g).card = 2 by omega)
  have hj := mem_panel.mp (hs (show j ∈ support g by simp [hu]))
  have hl := mem_panel.mp (hs (show l ∈ support g by simp [hu]))
  have hb (r k) : localSide d b s r k j = localSide d b s r k l := by
    have hh := he r k
    simp [hu,hjl] at hh
    exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)
  obtain ⟨r,k,hk⟩ := h.active_side j
  have hy := (h.angle.quiet g h.mark_mem r k).2.1
  rw [support_dot,hu,sum_insert (by simp [hjl]),sum_singleton,Pi.mul_apply,Pi.mul_apply,← hb,
    ← add_mul] at hy
  have hey := add_right_cancel (((mul_eq_zero.mp hy).resolve_right hk).trans
    (CharTwo.add_self_eq_zero _).symm)
  obtain ⟨r,k,hk⟩ := h.apart hjl (hj.1.trans hl.1.symm) hey (hj.2.trans hl.2.symm)
  exact hk (hb _ _)

theorem pure_eq (ht : 3 ≤ (pureSet d a b c s v).card) : support g = pureSet d a b c s v := by
  have hs := h.pure_large (Subset.refl _) ht
  exact eq_of_subset_of_card_le hs (h.pure_bound.trans (h.mark_size fun _ hi => (mem_pureSet.mp (hs hi)).1))

end Face

end Lemmata.MatmulRank23.Binary
