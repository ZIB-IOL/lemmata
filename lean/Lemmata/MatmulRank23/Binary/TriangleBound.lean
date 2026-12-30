module

public import Lemmata.MatmulRank23.Binary.LineProjection
public import Lemmata.MatmulRank23.Binary.Passive
public import Lemmata.MatmulRank23.Binary.Distinct
public import Lemmata.MatmulRank23.Binary.PointZone
public import Lemmata.MatmulRank23.Binary.PencilFloor

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D R : Code F₂ I} {r : I → F₂}

def NoPrivate (q : Axis → I → F₂) (D : Code F₂ I) : Prop :=
  ∀ x w, w ∈ D → support w ⊆ group q x → w = 0

theorem Stable.trivial_of_noPrivate (h : Stable q R) (hd : R ≤ D) (hn : NoPrivate q D) :
    R = ⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro w hw
  change w = 0
  funext j
  have he := hn (point q j) _ (hd (h.localize (point q j) hw)) (by
    intro k hk
    by_contra ht
    exact mem_support.mp hk (by simp [mask,ht]))
  simpa [mask] using congrFun he j

theorem NoPrivate.split (h : NoPrivate q D) (hq : Covers q) (hl : 2 ≤ finrank F₂ D)
    (hu : finrank F₂ (rows q * D) ≤ finrank F₂ D + 1) :
    finrank F₂ (rows q * D) = finrank F₂ D + 1 ∧ Stable q (rows q * D) := by
  constructor
  · by_contra hn
    have hh : Stable q D := fun i _ hx => hq.split (by omega) i hx
    rw [hh.trivial_of_noPrivate le_rfl h,finrank_bot] at hl
    omega
  by_contra hn
  obtain ⟨r,h1,h2,hh⟩ := crossing_cut hq hu hn
  rw [h1.trivial_of_noPrivate inf_le_left h,h2.trivial_of_noPrivate inf_le_left h,finrank_bot] at hh
  omega

theorem Stable.mask_big [DecidableEq I] {A : Type} {n : A → I → F₂}
    (h : Stable q R) (ho : R ≤ perp (rows n)) (hc : Covers n)
    (he : ∀ x, DistinctOn n (group q x)) {j : I}
    {w} (hw : w ∈ R) (hne : w j ≠ 0) :
    3 ≤ (support (mask (group q (point q j)) w)).card := by
  by_contra! hh
  have hz := no_tiny hc (he (point q j)) (ho (h.localize (point q j) hw)) (by
    intro k hk
    by_contra ht
    exact mem_support.mp hk (by simp [mask,ht])) (by omega)
  exact hne (by simpa [mask] using congrFun hz j)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D R : Code F₂ I} {r : I → F₂}

structure Triangles (q : Axis → I → F₂) (R : Code F₂ I) : Prop where
  size : ∀ i ∈ occupied R, (group q (point q i)).card = 3
  const : ∀ w ∈ R, ∀ i j, point q i = point q j → w i = w j

theorem Stable.triangles [DecidableEq I] {A : Type} {n : A → I → F₂}
    (h : Stable q R) (ho : R ≤ perp (rows n)) (hc : Covers n)
    (he : ∀ x, DistinctOn n (group q x)) (hs : ∀ x, (group q x).card ≤ 3) :
    Triangles q R := by
  have hh (w) (hw : w ∈ R) (i) (hi : w i ≠ 0) :
      group q (point q i) = support (mask (group q (point q i)) w) := by
    symm
    apply eq_of_subset_of_card_le _ ((hs _).trans (h.mask_big ho hc he hw hi))
    intro j hj
    by_contra ht
    exact mem_support.mp hj (by simp [mask,ht])
  constructor
  · intro i hi
    obtain ⟨w,hw,hi⟩ := mem_occupied.mp hi
    exact le_antisymm (hs _) (by rw [hh w hw i hi];exact h.mask_big ho hc he hw hi)
  intro w hw i j hij
  have hv (i j) (he : point q i = point q j) (hi : w i ≠ 0) : w j = 1 := by
    have hj : j ∈ group q (point q i) := mem_group.mpr he.symm
    rw [hh w hw i hi] at hj
    exact (bits _).resolve_left fun hz => mem_support.mp hj (by simp [mask,hz])
  rcases bits (w i) with hi|hi
  · exact hi.trans (not_not.mp fun hj => zero_ne_one (hi.symm.trans (hv j i hij.symm hj))).symm
  exact hi.trans (hv i j hij (hi ▸ one_ne_zero)).symm

variable (h : Triangles q R)
include h

theorem Triangles.card (s : Finset I) (hs : s ⊆ occupied R)
    (he : ∀ i ∈ s, ∀ j, point q i = point q j → j ∈ s) :
    s.card = (s.image (point q)).card * 3 := by
  rw [card_eq_sum_card_image (point q) s]
  apply sum_const_nat
  rintro _ hi
  obtain ⟨i,his,rfl⟩ := mem_image.mp hi
  refine Eq.trans ?_ (h.size _ (hs his))
  congr 1
  ext j
  exact mem_filter.trans ((and_iff_right_of_imp (fun hj => he _ his j hj.symm)).trans mem_group.symm)

theorem Triangles.many : 3 * finrank F₂ R ≤ (occupied R).card := by
  classical
  let s := occupied R
  let t := s.image (point q)
  have he (i) (hi : i ∈ s) (j) (hej : point q i = point q j) : j ∈ s := by
    obtain ⟨w,hw,hi'⟩ := mem_occupied.mp hi
    exact mem_occupied.mpr ⟨w,hw,by rwa [← h.const _ hw i j hej]⟩
  have hh (x : t) : ∃ i ∈ s, point q i = x.val := mem_image.mp x.property
  choose f hf hf' using hh
  let u := univ.image f
  have hu : u.card ≤ t.card := card_image_le.trans (card_univ.trans (Fintype.card_coe _)).le
  have hw : width R u = finrank F₂ R := by
    apply width_exact
    intro w hw hz
    funext j
    by_contra hj
    have ht : point q j ∈ t := mem_image_of_mem _ (mem_occupied.mpr ⟨_,hw,hj⟩)
    let x : t := ⟨_,ht⟩
    exact hj ((h.const w hw j _ (hf' x).symm).trans (hz _ (mem_image_of_mem f (mem_univ x))))
  have hh := (hw.ge.trans (width_le_card _ _)).trans hu
  rw [h.card s (Subset.refl _) he,mul_comm _ 3]
  exact Nat.mul_le_mul_left _ hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem moving_eq (d : Bool) (b : Labels) (u : Vec) :
    movingSet d b u = (silent b (rulingSpace d u))ᶜ := by
  have he := ruling_exterior d u b
  ext i
  rw [mem_movingSet]
  constructor
  · intro hn
    by_contra ht
    exact hn (funext fun j => he.off i ht j)
  intro hi hz
  obtain ⟨j,hj⟩ := he.cover ⟨i,hi⟩
  exact hj (congrFun hz j)

theorem Oriented.table_cover (h : Oriented d a b c) (s : Positions) :
    Covers (onSet (table d c) s) := by
  intro i
  obtain ⟨v,hv⟩ := Function.ne_iff.mp (h.cycle.nonzero i.val)
  obtain ⟨w,rfl⟩ := (axes d).surjective v
  exact ⟨w,hv⟩

theorem Oriented.exterior_unique (h : Oriented d a b c) (hu : u ≠ 0)
    (hf : Globally (fun a => PhysicalBound a (22-s.card))) (hs : s = movingSet d b u)
    (x : Vec) : DistinctOn (onSet (table d c) s) (group (onSet (lost d b u) s) x) := by
  intro i hi j hj he
  by_contra hn
  have hc : c i.val = c j.val := table_eq d (fun _ => he _)
  have heq : Code.point (lost d b u) j.val = Code.point (lost d b u) i.val :=
    (mem_group.mp hj).trans (mem_group.mp hi).symm
  have hne := mem_movingSet.mp (hs ▸ j.property : j.val ∈ movingSet d b u)
  have hl := moving_drop heq hne
  have hh := (h.flip (mt Subtype.ext hn) hc).cycle.cycle.global hf
    _ (show Ruling (rulingSpace d u) from ⟨d,u,hu,rfl⟩)
  rw [moving_eq,card_compl,Fintype.card_fin,← hs] at hl
  have : s.card ≤ 22 := card_le_univ _
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.keep_three (h : Oriented d a b c) (hp : u p = 1)
    {t : Finset s} (ht : 10 ≤ t.card) :
    3 ≤ width (puncture (plane (projected d a u p)) s) t := by
  by_contra! hh
  have he := h.two_cost hp (h.global fun h => h.block_thirteen)
    ((width_image _ s t).trans (show _ ≤ 2 from Nat.le_of_lt_succ hh))
  rw [card_image_of_injective _ Subtype.val_injective] at he
  omega

theorem Oriented.full_triangles (h : Oriented d a b c) (hp : u p = 1)
    (hf : Globally (fun a => PhysicalBound a (22-s.card))) (hs : s = movingSet d b u)
    (hc : 12 ≤ s.card) (hu : s.card ≤ 13) (hb : PencilBound b 10) :
    let q := onSet (lost d b u) s
    let D := puncture (plane (projected d a u p)) s
    let R := rows q * D
    s.card = 13 ∧ Triangles q R ∧ 12 ≤ (occupied R).card := by
  intro q D R
  have hn : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have he : Exterior (lost d b u) s := by rw [hs,moving_eq];exact ruling_exterior _ _ _
  have h1 : 3 ≤ finrank F₂ D := by
    by_contra! hh
    have := h.two_cost hp (h.global fun h => h.block_thirteen) (s := s) (Nat.le_of_lt_succ hh)
    omega
  have h2 : finrank F₂ R + 9 ≤ s.card := (he.cost (h.slice hp) (h.pivot hp)).2
  have h3 (x) : (group q x).card + 10 ≤ s.card := hb.group_size hn he x
  have h4 : 3 ≤ finrank F₂ R := h1.trans (he.cover.product D)
  have heq : Stable q R ∧ (s.card = 13 → 4 ≤ finrank F₂ R) := by
    by_cases ht : 4 ≤ finrank F₂ D ∨ s.card = 12
    · have h5 : finrank F₂ R ≤ finrank F₂ D := by omega
      have hh := he.cover.equal h5
      change R = D at hh
      rw [hh]
      exact ⟨fun i _ hw => he.cover.split h5 i hw,by omega⟩
    have hh : NoPrivate q D := by
      intro x w hw hsub
      let g := group q x
      have hg := h3 x
      have ht' : 10 ≤ gᶜ.card := by
        rw [card_compl,Fintype.card_coe]
        unfold g; omega
      have hl := h.keep_three hp ht'
      change 3 ≤ width D gᶜ at hl
      have hu := map_dim D (Code.restrict F₂ gᶜ)
      have hz : shorten D gᶜ = ⊥ := Submodule.finrank_eq_zero.mp (by
        unfold width puncture at hl; unfold shorten; omega)
      exact show w ∈ (⊥ : Code F₂ s) from hz ▸
        (show w ∈ shorten D gᶜ from mem_shorten.mpr ⟨hw,fun i hi =>
          not_not.mp fun hn => mem_compl.mp hi (hsub (mem_support.mpr hn))⟩)
    obtain ⟨hw,hh⟩ := hh.split he.cover (by omega) (by change finrank F₂ R ≤ _;omega)
    change finrank F₂ R = _ at hw
    exact ⟨hh,by omega⟩
  have hh : Triangles q R := heq.1.triangles (he.orthogonal (h.slice hp)) (h.table_cover s)
    (h.exterior_unique hn hf hs) (fun x => by have := h3 x;omega)
  have hm := hh.many
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (occupied R).card by omega)
  have ht := h3 (Code.point q i)
  rw [hh.size _ hi] at ht
  exact ⟨by omega,hh,by have := heq.2;omega⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Code.occupied_product {I : Type} [Fintype I] {D : Code F₂ I} {q : Axis → I → F₂} :
    occupied (rows q * D) ⊆ occupied D := by
  intro i hi
  by_contra ht
  have he : rows q * D ≤ LinearMap.ker (LinearMap.proj i) := by
    apply mul_rows_le
    intro l w hw
    exact LinearMap.mem_ker.mpr (mul_eq_zero_of_right _ (not_not.mp fun hn =>
      ht (mem_occupied.mpr ⟨_,hw,hn⟩) : w i = 0))
  obtain ⟨w,hw,hne⟩ := mem_occupied.mp hi
  exact hne (LinearMap.mem_ker.mp (he hw))

theorem Oriented.atom_free (h : Oriented d a b c) (hp : u p = 1)
    {x : Test} (hx : x ∈ rulingSpace d u) (hne : x ≠ 0)
    (hs : active b x ⊆ (occupied (puncture (plane (projected d a u p)) s)).image Subtype.val) :
    4 ≤ weight b x := by
  let T := rulingSpace d u ⊓ K b (active b x)ᶜ
  have hx' : x ∈ T := ⟨hx,mem_K.mpr fun j hj => not_not.mp fun hn =>
    mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩
  have hd : 1 ≤ dim T := by
    by_contra! hh
    exact hne (show x ∈ (⊥ : Space) from
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hh : dim T ≤ 0))) ▸ hx')
  have he : (silent b T)ᶜ = active b x := by
    apply le_antisymm _ (active_silent hx')
    intro j hj
    by_contra ht
    exact mem_compl.mp hj (mem_silent.mpr fun y hy => mem_K.mp hy.2 _ (mem_compl.mpr ht))
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hl := h.varying hu (T := T) inf_le_left
  have hw := h.pencil_width hp (T := T) inf_le_left
  dsimp only at hw
  rw [he] at hl hw
  have hh : 0 < (active b x).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hh
  have hpos : 0 < width (plane (projected d a u p)) (active b x) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hj)
    obtain ⟨_,⟨w,hw,rfl⟩,hne⟩ := mem_occupied.mp hi
    by_contra! hz
    have hh := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    have ht : Code.restrict F₂ (active b x) w ∈ puncture (plane (projected d a u p)) (active b x) :=
      ⟨_,hw,rfl⟩
    rw [hh,Submodule.mem_bot] at ht
    exact hne (congrFun ht ⟨_,hj⟩)
  unfold weight; omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem ruling_constant {x : Test} (hx : x ∈ rulingSpace d u) {i j : Fin 22}
    (he : point (lost d b u) i = point (lost d b u) j) : encode b x i = encode b x j := by
  obtain ⟨v,rfl⟩ := hx
  have hh (t) : lost d b u t i = lost d b u t j := congrFun he t
  simp [line_eval,Finset.sum_apply,hh]

theorem triangle_multiple {R : Code F₂ s} (hh : Triangles (onSet (lost d b u) s) R)
    {x : Test} (hx : x ∈ rulingSpace d u)
    (hs : active b x ⊆ (occupied R).image Subtype.val) : 3 ∣ weight b x := by
  let t := (occupied R).filter (fun i => i.val ∈ active b x)
  have he : t.image Subtype.val = active b x := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hj).2
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hs hi)
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hi⟩,rfl⟩
  have hl : t.card = weight b x := (card_image_of_injective t Subtype.val_injective).symm.trans
    (congrArg card he)
  rw [← hl,hh.card t (filter_subset _ _)]
  · exact dvd_mul_left _ _
  intro i hi j hij
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨w,hw,hi⟩ := mem_occupied.mp hi
  have hj : j ∈ occupied R := mem_occupied.mpr ⟨w,hw,by rwa [← hh.const _ hw i j hij]⟩
  exact mem_filter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,fun hz =>
    (mem_filter.mp hi').2 ((ruling_constant hx (b := b) (i := i.val) (j := j.val) hij).trans hz)⟩⟩

theorem ruling_pencil_on (hu : u ≠ 0) {t : Positions} (he : Exterior (lost d b u) s)
    (hs : t ⊆ s) (hc : s.card ≤ t.card + 1) :
    2 ≤ dim (rulingSpace d u ⊓ K b tᶜ) := by
  have hw : width (rows (lost d b u)) sᶜ = 0 := by
    have hz : onSet (lost d b u) sᶜ = 0 := funext fun i => funext fun j =>
      he.off j.val (mem_compl.mp j.property) i
    rw [width,← rows_onSet,hz]
    rw [show rows (0 : Axis → ↥(sᶜ) → F₂) = ⊥ by simp [rows],finrank_bot]
  have hh := width_union (rows (lost d b u)) sᶜ (s \ t)
  have ht := width_le_card (rows (lost d b u)) (s \ t)
  rw [card_sdiff_of_subset hs] at ht
  have hsub : tᶜ ⊆ sᶜ ∪ (s \ t) := by
    intro j hj
    by_cases hj' : j ∈ s
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj',mem_compl.mp hj⟩)
    exact mem_union_left _ (mem_compl.mpr hj')
  have := (width_mono _ hsub).trans hh
  have := line_width d b hu tᶜ
  unfold rulingSpace
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.no_triangles (h : Oriented d a b c) (hp : u p = 1)
    (he : Exterior (lost d b u) s) (hc : s.card = 13) (hb : EvenDyads b 8)
    {R : Code F₂ s}
    (hh : Triangles (onSet (lost d b u) s) R) (hm : 12 ≤ (occupied R).card)
    (hr : R = rows (onSet (lost d b u) s) * puncture (plane (projected d a u p)) s) :
    False := by
  let t := (occupied R).image Subtype.val
  have ht : 12 ≤ t.card := by
    unfold t
    rwa [card_image_of_injective _ Subtype.val_injective]
  have hs : t ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  let T := rulingSpace d u ⊓ K b tᶜ
  have hd : 2 ≤ dim T := ruling_pencil_on hu he hs (by omega)
  have hw (x) (hx : x ∈ T) (hne : x ≠ 0) : 9 ≤ weight b x ∧ active b x ⊆ t := by
    have ha := active_compl hx.2
    rw [compl_compl] at ha
    have hm := triangle_multiple hh hx.1 ha
    have hs' : occupied R ⊆ occupied (puncture (plane (projected d a u p)) s) := by
      rw [hr];exact occupied_product
    have hl := h.atom_free hp hx.1 hne (ha.trans (image_mono Subtype.val hs'))
    have hv := hb x (Ruling.one (R := rulingSpace d u) ⟨d,u,hu,rfl⟩ hx.1 hne)
    exact ⟨by omega,ha⟩
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (S := T) (by omega)
  obtain ⟨y,hy,hy',hz⟩ := third_point hd x
  obtain ⟨h1,h1'⟩ := hw _ hx hx'
  obtain ⟨h2,h2'⟩ := hw _ hy hy'
  have h3 := (hw _ (T.add_mem hx hy) hz).1
  have hh := union_weight (encode b x) (encode b y)
  rw [← map_add] at hh
  change 2 * (active b x ∪ active b y).card = weight b x + weight b y + weight b (x+y) at hh
  have := card_le_card ((union_subset h1' h2').trans hs)
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}

theorem Oriented.step_physical {k : ℕ} (h : Oriented d a b c) (hu : u ≠ 0)
    (hf : Globally (fun a => PhysicalBound a k)) (hk : k = 10 ∨ k = 9)
    (hb : PencilBound b 10) (he : EvenDyads b 8) :
    (silent b (rulingSpace d u)).card + 1 ≤ k := by
  by_contra! hh
  have ht := h.cycle.cycle.global hf (rulingSpace d u) ⟨d,u,hu,rfl⟩
  let s := movingSet d b u
  have hc : s.card = 22 - k := by
    unfold s; rw [moving_eq,card_compl,Fintype.card_fin]; omega
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
  have hp := (bits _).resolve_left hp
  have hf' : Globally (fun a => PhysicalBound a (22-s.card)) := by
    rw [show 22 - s.card = k by omega]
    exact hf
  obtain ⟨hc',h1,h2⟩ := h.full_triangles hp hf' rfl (by omega) (by omega) hb
  have hl : Exterior (lost d b u) s := by rw [show s = _ from moving_eq d b u];exact ruling_exterior _ _ _
  exact h.no_triangles hp hl hc' he h1 h2 rfl

theorem physical_step {k : ℕ} (hf : Globally (fun a => PhysicalBound a k))
    (hk : k = 10 ∨ k = 9) (hb : Globally (fun a => PencilBound a 10))
    (he : Globally (fun a => EvenDyads a 8)) : Globally (fun a => PhysicalBound a (k-1)) := by
  rintro a b c h _ ⟨d,u,hu,rfl⟩
  cases d
  · have := h.rotate.rotate.backward.step_physical hu hf hk (hb h) (he h)
    unfold rulingSpace at this;omega
  · have := h.rotate.orient.step_physical hu hf hk (hb h) (he h)
    unfold rulingSpace at this;omega

/-- The two pencil hypotheses suffice here even without strengthening the
nine-position floor for three block tests. -/
theorem physical_eight (hb : Globally (fun a => PencilBound a 10))
    (he : Globally (fun a => EvenDyads a 8)) : Globally (fun a => PhysicalBound a 8) :=
  physical_step (k := 9) (physical_step (k := 10) (fun h => h.physical_ten) (by decide) hb he)
    (by decide) hb he

end Lemmata.MatmulRank23.Binary
