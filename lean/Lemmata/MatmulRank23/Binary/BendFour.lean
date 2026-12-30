module

public import Lemmata.MatmulRank23.Binary.BendCircuit

@[expose] public section

/-!
# Counting positions in the first part

The adjusted test is unique. Comparing its readings on both parts bounds the support of the
second input column in the first part by four.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j : ↥s} {X Y : Label} {x y : Vec}
variable {v : ↥s}
variable {f : Vec} {g : ↥s → F₂}
variable {e : F₂} {z : Vec}
abbrev crown : Label := ![basisVec 0,0]

theorem ray_neq (d a) (i : ↥s) (hn : sidePair X ≠ sidePair Y) : ray d a i X ≠ ray d a i Y := by
  intro he
  apply hn
  rw [← ray_pair d a i,← ray_pair d a i,he]

theorem Patch.third_kills (h : Patch d a b c s (tile 1 1))
    (hv : v ∈ edgeV d a s) (hx : PrivateAt d a b s x X) (hy : PrivateAt d a b s y Y)
    (hn : sidePair X ≠ 0) (hm : sidePair Y ≠ 0) (hd : sidePair X ≠ sidePair Y)
    {t W} (ht : PrivateAt d a b s t W) (h1 : t ≠ x) (h2 : t ≠ y) : spire d c s v ⬝ᵥ t = 0 := by
  apply (bits _).resolve_right
  intro he
  have hh (A : Label) : outerScan d c s (back d a b s A 1 (spire d c s v)) t = ray d a v A :=
    (h.spire_scan hv A _).trans (by rw [he,one_smul])
  apply ray_neq d a v hd
  rw [← hh,← hh]
  exact (h.twelve h.triangular_ten).remote_line ht (ExteriorTen.LocalWord.away hx h1 _)
    (ExteriorTen.LocalWord.away hy h2 _) ((hh _).trans_ne (Patch.ray_ne hn _ _ _))
    ((hh _).trans_ne (Patch.ray_ne hm _ _ _))

namespace Face

variable (h : Face d a b c s v f g)
include h

theorem primary : ∃ t, PrivateAt d a b s t crown ∧ spire d c s v ⬝ᵥ t = 0 := by
  obtain ⟨x,X,hx,hn⟩ := h.side_witness
  obtain ⟨y,Y,hy,hm,hd⟩ := h.side_other X
  obtain ⟨t,w,h1,h2,ht⟩ := (h.twelve h.triangular_ten).avoid y x
  obtain ⟨W,rfl⟩ := lift_shadow ht.mem
  have hz := h.third_kills h.edge hy hx hm hn hd ht h1 h2
  have hw : sidePair W = 0 := by
    by_contra hh
    exact zero_ne_one (hz.symm.trans (h.side_one ht hh h.edge))
  have hu : W 0 0 = 1 := by
    apply (bits _).resolve_left
    intro he
    apply ht.nz
    rw [h.shadow_eq (Y := 0) he (by simpa [sidePair] using hw)]
    simp [shadow]
  have he : shadow d a s W = shadow d a s crown := h.shadow_eq hu (by rw [hw];decide)
  rw [he] at ht
  exact ⟨_,ht,hz⟩

theorem striking (hx : x ≠ 0)
    (hh : ∀ r t, outerScan d c s (back d a b s crown r t) x 0 = 0) :
    x ⬝ᵥ f = 1 ∧ ∀ t, front d a b s crown 0 t ⬝ᵥ g = t ⬝ᵥ x ∧
      front d a b s crown 1 t ⬝ᵥ g = 0 := by
  have he (r t) := h.through crown r t x
  have hu : x ⬝ᵥ f = 1 := by
    apply (bits _).resolve_left
    intro hz
    obtain ⟨t,ht⟩ := hit_vector hx
    have := he 0 t
    rw [hh,hz,zero_mul,add_zero,dotProduct_comm,ht,one_mul] at this
    exact zero_ne_one this
  refine ⟨hu,fun t => ⟨?_,?_⟩⟩
  · have := he 0 t
    rw [hh,hu,one_mul,show crown 0 0 = 1 from rfl,mul_one] at this
    exact add_left_cancel (this.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have := he 1 t
  rw [hh,hu,one_mul,show crown 1 0 = 0 from rfl,mul_zero,zero_add] at this
  exact this.symm

theorem crown_large (hy : PrivateAt d a b s y crown) (hp : support g ⊆ pureSet d a b c s v) :
    4 ≤ (support (shadow d a s crown)).card := by
  by_contra! hh
  have H := h.twelve h.triangular_ten
  have hc := H.cost hy
  obtain ⟨t,ht,hn⟩ := blind_hit (n := outerN d c s) (w := shadow d a s crown) (by omega) 0
  obtain ⟨_,he⟩ := h.striking hn (fun _ _ => scan_blind ht _)
  apply hn
  funext k
  have hu : front d a b s crown 0 (basisVec k) ⬝ᵥ g = front d a b s crown 1 (basisVec k) ⬝ᵥ g := by
    rw [support_dot,support_dot]
    apply sum_congr rfl
    intro i hi
    simp [front,h.pure_both (hp hi)]
  rw [(he _).1,(he _).2,basisVec,single_dotProduct,one_mul] at hu
  exact hu

end Face

namespace High
variable {e : F₂} {z : Vec} (h : High d a b c s v f g x e z)
include h

theorem not_primary (hy : PrivateAt d a b s y crown) : y ≠ x :=
  h.side_diff hy h.own (by rw [show sidePair crown = 0 by decide];exact Ne.symm h.bright)

theorem sum_mark (hy : PrivateAt d a b s y crown) (hp : support g = pureSet d a b c s v)
    (k : Axis) : localSide d b s 1 k ⬝ᵥ maskAt d a s e z = y k := by
  have H := h.twelve h.triangular_ten
  have he (t) : outerScan d c s (back d a b s (cap e z) 1 t) y 0 = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ group (outerQ d b s) y
    · exact mul_eq_zero_of_left (ExteriorTen.LocalWord.away h.own (h.not_primary hy) _ i hi) _
    exact mul_eq_zero_of_right _ (H.point_kills hy (h.crown_large hy hp.le) _ _ hi)
  have hn := H.unit hy
  have hf : y ⬝ᵥ f = 1 := by
    apply (bits _).resolve_left
    intro hz
    obtain ⟨t,ht⟩ := hit_vector hn
    have hh := h.through (cap e z) 1 t y
    rw [he,cap_second,h.tip,hz,zero_mul,add_zero,dotProduct_comm,ht,mul_one] at hh
    exact zero_ne_one hh
  have hh := h.through (cap e z) 1 (basisVec k) y
  rw [he,cap_second,h.tip,hf,one_mul,basisVec,single_dotProduct,one_mul,mul_one] at hh
  rw [← show front d a b s (cap e z) 1 (basisVec k) ⬝ᵥ g = y k from
    add_left_cancel (hh.symm.trans (CharTwo.add_self_eq_zero _).symm)]
  apply sum_congr rfl
  intro i _
  by_cases hi : maskAt d a s e z i = 0
  · simp [front,show here d a s (cap e z) i = 0 from hi]
  have hg := (bits _).resolve_left (mem_support.mp (hp.symm ▸ h.selected (mem_support.mpr hi) : i ∈ support g))
  simp [front,maskAt,hg,basisVec,secondAt,vectorAt,mul_comm]

end High

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem unique_maskAt {t : Vec} {e' : F₂} {z' : Vec} (H : High d a b c s v f g t e' z') :
    maskAt d a s e z = maskAt d a s e' z' := by
  let w := maskAt d a s e z
  let u := maskAt d a s e' z'
  let P := pureSet d a b c s v
  have hw : support w ⊆ P := fun _ hi => h.selected hi
  have hu : support u ⊆ P := fun _ hi => H.selected hi
  by_cases hp : P.card ≤ 2
  · have he : support w = support u := (eq_of_subset_of_card_le hw (hp.trans h.at_least_two)).trans
      (eq_of_subset_of_card_le hu (hp.trans H.at_least_two)).symm
    change w = u
    funext k
    have hh := mem_support.symm.trans ((show k ∈ support w ↔ k ∈ support u by rw [he]).trans mem_support)
    rcases bits (w k) with hk|hk <;> rcases bits (u k) with hl|hl <;> simp [hk,hl] at *
  have hg := h.pure_eq (show 3 ≤ P.card by omega)
  obtain ⟨y,hy,_⟩ := h.primary
  by_contra hn
  have he : w+u = g := by
    apply h.pure_relation
    · intro k hk
      have hw' : w k = 0 := not_not.mp fun ht => hk (hw (mem_support.mpr ht))
      have hu' : u k = 0 := not_not.mp fun ht => hk (hu (mem_support.mpr ht))
      simp [hw',hu']
    · intro k
      rw [dotProduct_add,show localSide d b s 1 k ⬝ᵥ w = y k from h.sum_mark hy hg k,
        show localSide d b s 1 k ⬝ᵥ u = y k from H.sum_mark hy hg k,CharTwo.add_self_eq_zero]
    intro ht
    exact hn (add_right_cancel (ht.trans (ZModModule.add_self _).symm))
  have hd : Disjoint (support w) (support u) := by
    apply disjoint_left.mpr
    intro k hk hl
    have ht : k ∈ support g := hg.symm ▸ hw hk
    have hh := congrFun he k
    rw [Pi.add_apply,(bits _).resolve_left (mem_support.mp hk),(bits _).resolve_left (mem_support.mp hl),
      CharTwo.add_self_eq_zero] at hh
    exact mem_support.mp ht hh.symm
  have hh := (card_le_card (union_subset hw hu)).trans h.pure_bound
  rw [card_union_of_disjoint hd] at hh
  exact absurd ((Nat.add_le_add h.at_least_two H.at_least_two).trans hh) (by decide)

theorem unique_high {t : Vec} {e' : F₂} {z' : Vec} (H : High d a b c s v f g t e' z') : z = z' := by
  obtain ⟨y,hy⟩ := hit_vector h.live
  have he : front d a b s (cap e z) 1 f = front d a b s (cap e' z') 1 f :=
    congrArg (· * localProbe d b s 1 f) (h.unique_maskAt H)
  have hh := h.supply y
  rw [he,H.supply,hy,one_smul,one_smul] at hh
  exact hh.symm

theorem other_lift : ∃ y Y, PrivateAt d a b s y Y ∧ y ≠ x ∧ Y 1 0 = 0 ∧ Y 1 2 = 1 := by
  obtain ⟨y,Y,hy,hn,hd⟩ := h.side_other (cap e z)
  have he := h.side_diff hy h.own hd
  have ht : Y 1 0 = 0 := by
    apply (bits _).resolve_right
    intro ht
    obtain ⟨z',ht',_,hp,hs⟩ := h.adjust h.edge hy ht
    have H : High d a b c s v f g y (Y 0 0) z' := ⟨h.toFace,ht',hp,hs⟩
    have hu : shadow d a s (cap e z) = shadow d a s (cap (Y 0 0) z') := by rw [h.slant,H.slant,h.unique_high H]
    obtain ⟨i,hi,hi'⟩ := h.own.hit
    rw [hu] at hi
    exact he ((mem_group.mp (hp.sub hi)).symm.trans hi')
  refine ⟨y,Y,hy,he,ht,(bits _).resolve_left ?_⟩
  intro hh
  apply hn
  ext i;fin_cases i <;> simp [sidePair,ht,hh]

theorem meets : ∃ i ∈ pureSet d a b c s v, g i = 1 := by
  obtain ⟨y,hy,_,hf,_,hh⟩ := h.focus
  have he := hh f
  rw [dotProduct_comm f y,hf] at he
  by_contra! hz
  have hu : front d a b s (cap e z) 1 f ⬝ᵥ g = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ support (maskAt d a s e z)
    · rw [(bits _).resolve_right (hz i (h.selected hi)),mul_zero]
    have hm : here d a s (cap e z) i = 0 := by simpa [maskAt] using hi
    simp [front,hm]
  exact zero_ne_one (hu.symm.trans he)

theorem right_free {w : ↥s → F₂} (hs : SupportedOn (panel d a s 1) w)
    (he : ∀ j, localSide d b s 1 j ⬝ᵥ w = 0) : w = 0 := by
  have hz (t : ↥s → F₂) (j) : (t * localSide d b s 0 j) ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ panel d a s 1
    · simp [show localSide d b s 0 j i = 0 from congrFun (h.right hi) j]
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
      · simpa only [one_mul] using! hz 1 j
      exact he j
    intro i hi
    apply hs
    intro ht
    exact hi (mem_union_left _ (mem_support.mpr (by simp [(mem_panel.mp ht).1])))
  by_contra hn
  have hh := h.unique hw hn (hz _)
  obtain ⟨i,hi,hg⟩ := h.meets
  have hu : i ∉ panel d a s 1 := fun ht =>
    zero_ne_one ((mem_panel.mp (mem_pureSet.mp hi).1).2.symm.trans (mem_panel.mp ht).2)
  exact zero_ne_one ((hs i hu).symm.trans ((congrFun hh i).trans hg))

theorem right_test {w : ↥s → F₂} (hv : w v = 0)
    (he : ∀ j, (cornerZ d a s * localSide d b s 1 j) ⬝ᵥ w = 0)
    (hi : i ∈ panel d a s 1) : w i = 0 := by
  have hw : cornerZ d a s * w = 0 := by
    apply h.right_free
    · intro k hk
      rcases h.cases_at k with ht|ht|ht|ht
      · simp only [edgeU,mem_compl,arc,mem_union,mem_support,not_or,not_not] at ht
        simp [ht.2]
      · simp [ht,hv]
      · simp [(mem_panel.mp ht).2]
      contradiction
    intro j
    rw [← he j]
    simp [dotProduct,mul_left_comm,mul_comm]
  simpa [(mem_panel.mp hi).2] using congrFun hw i

theorem right_two : (panel d a s 1).card = 2 := by
  apply le_antisymm _ h.panel_width.1
  have hw : width (rows (localSide d b s 1)) (panel d a s 1) ≤ 2 :=
    width_plane (h.spire_ne h.edge) (fun _ hi => h.on_panel hi)
  have he := shorten_lower (perp (rows (localSide d b s 1))) (panel d a s 1)
  have ht : shorten (perp (rows (localSide d b s 1))) (panel d a s 1)ᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hm
    obtain ⟨hp,hq⟩ := mem_shorten.mp hm
    exact h.right_free (fun i hi => hq i (mem_compl.mpr hi)) (fun k => mem_perp.mp hp _ (row_mem _ _))
  rw [perp_perp,ht,finrank_bot,zero_add] at he
  exact he.trans hw

end High

noncomputable def prong (d : Bool) (a b : Labels) (s : Positions) (t : Vec) :=
  cornerY d a s * localProbe d b s 0 t +
    (cornerY d a s * localProbe d b s 1 t + cornerZ d a s * (cornerY d a s * localProbe d b s 1 t))

theorem Bend.blade (h : Bend d a b c s v) (t) :
    cornerY d a s * localProbe d b s 1 t ∈ slack d c s := by
  rw [localProbe,readRow,Finset.mul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (h.angle.on_edge j)

theorem slack_pair {w} (hw : w ∈ slack d c s) (j) : w ⬝ᵥ localRow d c s 2 j = 0 := by
  rw [dotProduct_comm]
  exact mem_perp.mp hw _ (Submodule.mem_sup_left (row_mem _ _))

theorem Bend.read_wing (h : Bend d a b c s v) (t) (j) :
    (cornerY d a s * localProbe d b s 0 t) ⬝ᵥ localRow d c s 2 j = t j := by
  simp [localProbe,readRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,h.angle.readY]

namespace Face

variable (h : Face d a b c s v f g)
include h

theorem prong_read (t j) : prong d a b s t ⬝ᵥ localRow d c s 2 j = t j := by
  rw [prong,add_dotProduct,add_dotProduct,h.read_wing,slack_pair (h.blade _),
    slack_pair (h.angle.keep_z (h.blade _)),add_zero,add_zero]

theorem prong_quiet (t) : prong d a b s t ⬝ᵥ g = 0 := by
  have he {w} (hw : w ∈ slack d c s) : w ⬝ᵥ g = 0 := by
    rw [dotProduct_comm]
    exact mem_perp.mp hw _ (Submodule.mem_sup_right h.mark_mem)
  rw [prong,add_dotProduct,add_dotProduct,he (h.blade _),he (h.angle.keep_z (h.blade _)),add_zero,add_zero]
  have hh (j) := (h.angle.quiet _ h.mark_mem 0 j).2.1
  simp [localProbe,readRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,hh]

theorem prong_sub (ht : x ⬝ᵥ secondAt d b v = 0) : SupportedOn (edgeU d a s) (prong d a b s x) := by
  intro i hi
  rcases h.cases_at i with hk|rfl|hk|hk
  · contradiction
  · simp [prong,(h.edge_bits h.edge).2.1]
  · simp [prong,h.left hk,dotProduct_add,dotProduct_smul,ht,(mem_panel.mp hk).2,
      CharTwo.add_self_eq_zero]
  simp [prong,h.right hk,(mem_panel.mp hk).2,CharTwo.add_self_eq_zero]

theorem u_quiet (hi : i ∈ edgeU d a s) : g i = 0 := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((edgeU d a s).erase i).card by rw [card_erase_of_mem hi,h.sizes.2];decide)
  obtain ⟨hij,hj⟩ := mem_erase.mp hj
  obtain ⟨t,hn,ht,hu⟩ := two_perp (secondAt d b v) (firstAt d b j)
  have he : edgeU d a s = {i,j} := (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [h.sizes.2];simp [hij.symm])).symm
  have hh (k) (hk : k ≠ i) : prong d a b s t k = 0 := by
    by_cases hj' : k = j
    · simp [prong,hj',hu,h.on_u hj]
    exact h.prong_sub ht _ (by simp [he,hk,hj'])
  have hp := h.prong_quiet t
  rw [dotProduct,sum_eq_single i (by intro k _ hk;simp [hh k hk]) (by simp)] at hp
  apply (mul_eq_zero.mp hp).resolve_left
  intro hz
  have hw : prong d a b s t = 0 := funext fun k => by by_cases hk : k = i <;> simp [hk,hz,hh]
  apply hn
  funext k
  rw [← h.prong_read t k,hw,zero_dotProduct];rfl

end Face

namespace Bend

variable (h : Bend d a b c s v)
include h

theorem colored (k) : ∃ t : Vec, ∀ i : ↥s, cornerY d a s i * secondAt d b i k = t ⬝ᵥ secondAt d b i := by
  let w := cornerY d a s * localSide d b s 1 k
  have he : w ∈ cold d c s := by
    rw [cold,mem_perp]
    intro t ht
    rw [dotProduct_comm]
    apply dot_zero_rows _ ht
    rintro ⟨r,j⟩
    fin_cases r
    · exact (h.angle.quiet _ (row_mem _ j) 1 k).2.1
    · exact h.angle.passY _ _ _
    exact (h.angle.readY _ _ _).trans (by simp)
  have hv : w v = 0 := by simp [w,(h.edge_bits h.edge).2.1]
  exact ⟨_,h.to_second he hv⟩

theorem color_exists (e : F₂) : ∃ i ∈ panel d a s 0, cornerY d a s i ≠ e := by
  by_contra! hh
  obtain ⟨i,j,_,hu⟩ := card_eq_two.mp h.sizes.2
  obtain ⟨t,hn,hi,hj⟩ := two_perp (firstAt d b i) (firstAt d b j)
  have he : (cornerY d a s + e • cornerX d a s) * localProbe d b s 0 t = 0 := by
    funext k
    rcases h.cases_at k with hk|rfl|hk|hk
    · rw [hu] at hk
      rcases mem_insert.mp hk with rfl|hk
      · simp [hi]
      rw [mem_singleton.mp hk]
      simp [hj]
    · simp [h.base]
    · simp [hh k hk,(mem_panel.mp hk).1,CharTwo.add_self_eq_zero]
    simp [h.right hk]
  apply hn
  funext k
  have hh (j) := h.angle.passX 0 j k
  have ht := congrArg (· ⬝ᵥ localRow d c s 2 k) he
  rw [add_mul,smul_mul_assoc,add_dotProduct,smul_dotProduct,h.read_wing] at ht
  simpa [localProbe,readRow,Finset.mul_sum,sum_dotProduct,smul_dotProduct,hh] using ht

omit h in
theorem plane_line {a b t u : Vec} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (ht : t ≠ 0) (hu : u ≠ 0) (hat : a ⬝ᵥ t = 0) (hau : a ⬝ᵥ u = 0)
    (hbt : b ⬝ᵥ t = 0) (hbu : b ⬝ᵥ u = 0) : t = u := by
  let l : Fin 2 → Vec := ![a,b]
  have hw : finrank F₂ (rows l) ≥ 2 := by
    by_contra! hh
    exact hab (unique_word (Nat.le_of_lt_succ hh) (row_mem l 0) (row_mem l 1) ha hb)
  have hp := perp_dim (rows l)
  rw [Fintype.card_fin] at hp
  have hm {w} (h1 : a ⬝ᵥ w = 0) (h2 : b ⬝ᵥ w = 0) : w ∈ perp (rows l) := by
    rw [mem_perp]
    intro v hv
    rw [dotProduct_comm]
    apply dot_zero_rows _ hv
    intro k
    rw [dotProduct_comm]
    fin_cases k
    · exact h1
    exact h2
  exact unique_word (by omega) (hm hat hbt) (hm hau hbu) ht hu

end Bend

abbrev litPanel (d a b s) := (panel d a s 0).filter fun i => secondAt d b i ≠ 0

@[simp] theorem mem_litPanel :
    i ∈ litPanel d a b s ↔ i ∈ panel d a s 0 ∧ secondAt d b i ≠ 0 := mem_filter

namespace High

variable (h : High d a b c s v f g x e z)
include h

theorem left_five : (panel d a s 0).card ≤ 5 := by
  have hd : Disjoint (panel d a s 0) (panel d a s 1) :=
    disjoint_left.mpr fun _ hi hj => zero_ne_one ((mem_panel.mp hi).2.symm.trans (mem_panel.mp hj).2)
  have he : panel d a s 0 ∪ panel d a s 1 ⊆ support (cornerX d a s) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hh := card_le_card he
  rw [card_union_of_disjoint hd,h.right_two] at hh
  have hu := h.angle.three_off
  rw [card_compl,Fintype.card_coe,h.triangular_ten] at hu
  omega

theorem lit_four : (litPanel d a b s).card ≤ 4 := by
  by_contra! hh
  have he : litPanel d a b s = panel d a s 0 :=
    eq_of_subset_of_card_le (filter_subset _ _) (h.left_five.trans hh)
  have hn {k} (hk : k ∈ panel d a s 0) : secondAt d b k ≠ 0 :=
    (mem_litPanel.mp (he.symm ▸ hk : k ∈ litPanel d a b s)).2
  let F (i : ↥s) := (cornerY d a s i,ridge d b c v i)
  have hi : Set.InjOn F ↑(panel d a s 0) := by
    intro i hi j hj hij
    have hy : cornerY d a s i = cornerY d a s j := congrArg Prod.fst hij
    have hr : ridge d b c v i = ridge d b c v j := congrArg Prod.snd hij
    obtain ⟨k,hk,hk'⟩ := h.color_exists (cornerY d a s i)
    obtain ⟨p,hp⟩ := Function.ne_iff.mp (hn hk)
    obtain ⟨t,ht⟩ := h.colored p
    let u := t + cornerY d a s i • basisVec p
    have hu (l) : u ⬝ᵥ secondAt d b l = (cornerY d a s l + cornerY d a s i) * secondAt d b l p := by
      simp [u,add_dotProduct,smul_dotProduct,← ht,basisVec,add_mul]
    have hne : u ⬝ᵥ secondAt d b k ≠ 0 := by
      rw [hu]
      exact mul_ne_zero (fun hh => hk' (add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm))) hp
    have hu' : u ≠ 0 := by intro hh;apply hne;rw [hh,zero_dotProduct]
    have hs : spire d c s v ≠ u := fun hh => hne (hh ▸ h.on_panel hk)
    have hb := Bend.plane_line (h.spire_ne h.edge) hu' hs (hn hi) (hn hj) (h.on_panel hi) (h.on_panel hj)
      (by rw [hu,CharTwo.add_self_eq_zero,zero_mul]) (by rw [hu,hy,CharTwo.add_self_eq_zero,zero_mul])
    have ha := h.left hi
    rw [hr,hb,← h.left hj] at ha
    by_contra ht'
    obtain ⟨r,l,hl⟩ := h.apart ht' ((mem_panel.mp hi).1.trans (mem_panel.mp hj).1.symm) hy
      ((mem_panel.mp hi).2.trans (mem_panel.mp hj).2.symm)
    fin_cases r
    · exact hl (congrFun ha _)
    exact hl (congrFun hb _)
  rw [he,← card_image_of_injOn hi] at hh
  have hu := card_le_univ ((panel d a s 0).image F)
  exact absurd (hh.trans_le hu) (by decide)

end High

end Lemmata.MatmulRank23.Binary
