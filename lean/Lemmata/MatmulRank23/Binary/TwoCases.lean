module

public import Lemmata.MatmulRank23.Binary.LastFive

@[expose] public section

/-!
# The two orientations of a shared nine

Applying the private support estimate in the opposite orientation gives a parity obstruction
unless a wide thirteen already exists.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q : Axis → I → F₂}
    {D : Code F₂ I} {w y e : I → F₂} {X Y : Vec}

omit [DecidableEq I] [Fintype I] in
theorem rows_agree {i j : I} (h : point q i = point q j) {v} (hv : v ∈ rows q) :
    v i = v j := by
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hv
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun k _ => congrArg (f k • ·) (congrFun h k)

omit [Fintype I] [DecidableEq I] in
theorem stable_on_two
    (hs : ∀ v ∈ D, ∀ i, v i ≠ 0 → point q i = X ∨ point q i = Y) :
    Stable q (rows q * D) := by
  by_contra hn
  obtain ⟨i,j,v,hv,hne⟩ := code_cross hn
  have hex : ∃ k, (X k = X i * X j ∧ Y k = Y i * Y j) ∨
      (X i * X j = 0 ∧ Y i * Y j = 0) := by
    refine ⟨if X i * X j = 0 then (if X i = 0 then i else j) else
      (if Y i = 0 then i else j),?_⟩
    rcases bits (X i) with h1|h1 <;> rcases bits (X j) with h2|h2 <;>
      rcases bits (Y i) with h3|h3 <;> rcases bits (Y j) with h4|h4 <;>
      simp [h1,h2,h3,h4]
  obtain ⟨k,hk⟩ := hex
  have he (f : Axis → F₂) (t) (ht : point q t = f) (j) : q j t = f j := congrFun ht j
  apply hne
  rcases hk with h|h
  · convert Submodule.mul_mem_mul (row_mem q k) hv using 1
    funext t
    by_cases ht : v t = 0
    · simp [ht]
    rcases hs v hv t ht with ht|ht
    · simp [he _ _ ht,h.1,mul_assoc]
    simp [he _ _ ht,h.2,mul_assoc]
  · convert (rows q * D).zero_mem using 1
    funext t
    by_cases ht : v t = 0
    · simp [ht]
    rcases hs v hv t ht with ht|ht
    · simp [he _ _ ht,← mul_assoc,h.1]
    simp [he _ _ ht,← mul_assoc,h.2]

theorem anchor_extra (hw : w ∈ D) (hy : y ∈ D) (he : e ∈ D)
    (h1 : support w ⊆ group q X) (h2 : support y ⊆ group q Y) (hne : X ≠ Y)
    (h3 : Varies e w) (h4 : Varies e y) (hd : finrank F₂ D = 3)
    (hn : ¬Stable q (rows q * D)) :
    ∃ k ∈ support e, k ∉ support w ∪ support y := by
  obtain ⟨i,hi,hi'⟩ := h3.bits_on.2
  obtain ⟨j,hj,hj'⟩ := h4.bits_on.2
  obtain ⟨k,hk,hk'⟩ := h3.bits_on.1
  have hw1 := (bits _).resolve_left (mem_support.mp hi)
  have hw2 := (bits _).resolve_left (mem_support.mp hk)
  have hy1 := (bits _).resolve_left (mem_support.mp hj)
  have he1 := (bits _).resolve_left hk'
  have hz (t) (ht : t ∈ support w) : y t = 0 := not_not.mp fun ht' => hne
    ((mem_group.mp (h1 ht)).symm.trans (mem_group.mp (h2 (mem_support.mpr ht'))))
  have hz' : w j = 0 := not_not.mp fun ht => mem_support.mp hj (hz j (mem_support.mpr ht))
  let f : Fin 3 → I → F₂ := ![w,y,e]
  let g : Fin 3 → I → F₂ := ![Pi.single i 1,Pi.single j 1,Pi.single k 1 - Pi.single i 1]
  have hg (a b) : g a ⬝ᵥ f b = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [g,f,sub_dotProduct,hw1,hw2,hy1,he1,hz i hi,hz k hk,hz',hi',hj']
  have hf : rows f = D := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      fin_cases a
      · exact hw
      · exact hy
      exact he
    rw [dual_dim hg,Fintype.card_fin,hd]
  by_contra! hh
  apply hn
  apply stable_on_two (X := X) (Y := Y)
  intro v hv t ht
  by_cases ht' : t ∈ support w ∪ support y
  · exact (mem_union.mp ht').imp (fun h => mem_group.mp (h1 h)) (fun h => mem_group.mp (h2 h))
  have h0 (a) : f a t = 0 := by
    fin_cases a
    · exact not_not.mp fun h => ht' (mem_union_left _ (mem_support.mpr h))
    · exact not_not.mp fun h => ht' (mem_union_right _ (mem_support.mpr h))
    exact not_not.mp fun h => ht' (hh t (mem_support.mpr h))
  rw [← hf] at hv
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hv
  exact False.elim (ht (by simp [Finset.sum_apply,h0]))

theorem anchor_line (hw : w ∈ D) (hy : y ∈ D) (he : e ∈ D)
    (hc : Covers q) (h1 : support w ⊆ group q X) (h2 : support y ⊆ group q Y) (hne : X ≠ Y)
    (h3 : Varies e w) (h4 : Varies e y) (hd : finrank F₂ D = 3)
    (hr : finrank F₂ (rows q * D) = 4) (hn : ¬Stable q (rows q * D))
    (h5 : (support w).card = 4) (h6 : (support y).card = 5) :
    ∃ t : Finset I, 10 ≤ t.card ∧ width (rows q) t ≤ 2 := by
  obtain ⟨k,hk,hk'⟩ := anchor_extra hw hy he h1 h2 hne h3 h4 hd hn
  have hdj : Disjoint (support w) (support y) := disjoint_left.mpr fun i hi hj =>
    hne ((mem_group.mp (h1 hi)).symm.trans (mem_group.mp (h2 hj)))
  refine ⟨insert k (support w ∪ support y),by rw [card_insert_of_notMem hk',card_union_of_disjoint hdj,h5,h6],?_⟩
  apply le_trans _ (anchor_cost hw hy he hc h1 h2 hne h3 h4 hr)
  apply width_contract
  intro v hv hz i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact hz _ hk
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨j,hj,hj'⟩ := h3.bits_on.1
    exact (rows_agree ((mem_group.mp (h1 hi)).trans (mem_group.mp (h1 hj)).symm) hv).trans
      (hz _ (mem_support.mpr hj'))
  obtain ⟨j,hj,hj'⟩ := h4.bits_on.1
  exact (rows_agree ((mem_group.mp (h2 hi)).trans (mem_group.mp (h2 hj)).symm) hv).trans
    (hz _ (mem_support.mpr hj'))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {s : Finset I} {l x : Vec} {p : Axis} {w : I → F₂}

omit [DecidableEq I] in
theorem private_perp (hc : Covers q) (hw : w ∈ D) (hs : support w ⊆ group q x)
    (ho : rows q * D ≤ perp (rows n)) : w ∈ perp (rows n) := by
  by_cases hn : w = 0
  · rw [hn]; exact Submodule.zero_mem _
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  obtain ⟨k,hk⟩ := hc i
  have he := constant_product (q := q) (x := x) (w := w)
    (fun j hj => not_not.mp fun ht => hj (hs (mem_support.mpr ht))) k
  rw [← congrFun (mem_group.mp (hs (mem_support.mpr hi))) k] at he
  change q k * w = q k i • w at he
  rw [(bits _).resolve_left hk,one_smul] at he
  rw [← he]
  exact ho (Submodule.mul_mem_mul (row_mem q k) hw)

theorem Pivot.odd_exterior (hp : Pivot z q n) (hl : l p = 1)
    (hc : Covers (column n l)) (hi : Fintype.card I = 13)
    (ht : 10 ≤ s.card) (hs : width (rows q) s ≤ 2)
    (hw : w ∈ perp (rows q)) (hg : support w = group (column n l) x)
    (hn : 3 ≤ width (rows q) (support w)) : False := by
  have hf := hp.varying s
  rw [card_compl] at hf
  have he : sᶜ.card = 3 := by rw [card_compl];omega
  have hb : width (rows (column n l)) sᶜ ≤ 1 := by
    have := (hp.plus_two (s := sᶜ) (by rwa [compl_compl]) hl).trans (width_le_card _ _)
    omega
  obtain ⟨v,hv,hv',hz⟩ := lost_word (hs.trans_lt (show 2 < finrank F₂ (rows q) by rw [hp.q_dim];decide))
  have hu : support v = sᶜ := by
    apply eq_of_subset_of_card_le (fun i hi => mem_compl.mpr (fun h => mem_support.mp hi (hz i h)))
    have hh : width (rows q) (support v)ᶜ < 3 := by
      by_contra! h
      have hh := map_dim (rows q) (restrict F₂ (support v)ᶜ)
      rw [hp.q_dim] at hh
      have ht : v ∈ shorten (rows q) (support v)ᶜ :=
        mem_shorten.mpr ⟨hv,fun i hi => by simpa using hi⟩
      have hh' : finrank F₂ (shorten (rows q) (support v)ᶜ) ≠ 0 :=
        Submodule.finrank_eq_zero.not.mpr fun h => hv' (by simpa [h] using ht)
      change width (rows q) (support v)ᶜ + finrank F₂ (shorten (rows q) (support v)ᶜ) = 3 at hh
      omega
    have := hp.varying (support v)ᶜ
    rw [compl_compl] at this
    omega
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ support w, j ∉ s := by
    by_contra! h
    have := width_mono (rows q) (show support w ⊆ s from fun _ hi => h _ hi)
    omega
  have hvw : support v ⊆ support w := by
    rw [hu,hg]
    rw [hg] at hj
    exact fun i hi => mem_group.mpr ((funext (narrow_constant hc hb hi (mem_compl.mpr hj')) :
      point (column n l) i = point (column n l) j).trans (mem_group.mp hj))
  have h0 := mem_perp.mp hw v hv
  rw [dotProduct_comm,support_dot,sum_congr rfl (g := fun _ => (1 : F₂))
    (fun i hi => (bits _).resolve_left (mem_support.mp (hvw hi))),sum_const,hu,he] at h0
  exact (by decide : (3 : ℕ) • (1 : F₂) ≠ 0) h0

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}

theorem Oriented.mirror (h : Oriented d a b c) : Oriented (!d) a c b := by
  cases d
  · exact h.reverse.orient
  exact h.direct.backward

theorem mirror_narrow (hp : u p = 1) (h : Narrow (projected d a u p) s l r) :
    Narrow (projected (!d) a l r) s u p := by
  refine ⟨hp,fun i j k hk => ?_⟩
  by_cases hj : j = p
  · rw [hj,hp,one_mul]
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hj
  have hh := h.aligned t (r.succAbove i) k hk
  have aux (a b c d x y : F₂) (h : a + x*b = y*(c + x*d)) : a + y*c = x*(b + y*d) := by
    rw [mul_add] at h ⊢
    rw [← CharTwo.add_eq_zero] at h ⊢
    simpa only [add_assoc,add_comm,add_left_comm,mul_left_comm,mul_assoc,mul_comm] using h
  cases d <;> simp [projected,coord,view,axes] at hh ⊢ <;> exact aux _ _ _ _ _ _ hh

theorem NinePair.mirror (h : NinePair d a b c u p T s l r) (hn : ¬ WideThirteen) :
    ∃ U, NinePair (!d) a c b l r U s u p := by
  have H := h.scheme.scheme.mirror
  have hm := mirror_narrow h.scheme.pivot h.narrow
  have hh := H.thirteen_support h.narrow.pivot h.scheme.size
    (grid_small h.scheme.pivot (fun i hi => funext fun j => funext fun k =>
      hm.cross j k i (mem_compl.mp hi)))
  rcases (hh.thirteen rfl).2 with he | ⟨he,_⟩
  · exact (hn ⟨_,_,_,_,_,_,_,_,hh,he⟩).elim
  exact ⟨_,hh,hm,he,by rw [Bool.not_not,h.same],by rw [← h.same,h.size],by rw [← h.same];exact h.sub,h.bound⟩

theorem on_column (d : Bool) (c : Labels) (l : Vec) (o : Positions) :
    column (onSet (table d c) o) l = onSet (lost (!d) c l) o := by
  rw [← show column (table d c) l = lost (!d) c l from funext (column_lost d c l)]
  funext j
  simp [column,onSet,map_sum]

namespace NinePair

variable (h : NinePair d a b c u p T s l r)
include h

theorem private_side (hn : ¬ WideThirteen) :
    let o := movingSet d b u
    let D := puncture (plane (projected d a u p)) o
    let q := onSet (lost d b u) o
    ∃ y w, w ∈ D ∧ support w = group q y ∧
      (support w).card = 5 ∧ (support w).image Subtype.val ⊆ sᶜ ∧
      3 ≤ width (rows (onSet (lost (!d) c l) o)) (support w) ∧
      w ∈ perp (rows (onSet (lost (!d) c l) o)) := by
  intro o D q
  obtain ⟨y,w,hw,ht,h1,h2,h3,h4⟩ := h.another
  have he : (support w).card = 5 := by
    by_contra hle
    exact hn (h.four_gives_wide hw (by omega) h4)
  have e : Exterior (lost d b u) o := by unfold o;rw [moving_eq];exact ruling_exterior _ _ _
  have hh := (h.scheme.scheme.cycle.cycle.global (fun h => h.pencil_eight)).group_size h.scheme.unit e y
  rw [show o.card = 13 from h.outside] at hh
  refine ⟨y,w,hw,eq_of_subset_of_card_le ht (by unfold q;omega),he,h3,by rw [width_image_eq];exact h4,?_⟩
  have hv := private_perp e.cover hw ht (e.orthogonal (h.scheme.scheme.slice h.scheme.pivot))
  rw [← on_column]
  intro v hv'
  apply hv
  exact (show rows (Code.column (onSet (table d c) o) l) ≤ rows (onSet (table d c) o) from
    Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem _ (i,j))))) hv'

theorem ten_on_line (hn : ¬ WideThirteen) :
    let o := movingSet d b u
    ∃ t : Finset o, 10 ≤ t.card ∧ width (rows (onSet (lost d b u) o)) t ≤ 2 := by
  intro o
  let D := puncture (plane (projected d a u p)) o
  let q := onSet (lost d b u) o
  let n := onSet (table d c) o
  have H := h.scheme.scheme
  have e : Exterior (lost d b u) o := by unfold o;rw [moving_eq];exact ruling_exterior _ _ _
  have P := (H.pivot h.scheme.pivot).restrict_to e.off
  have A := H.slice h.scheme.pivot
  obtain ⟨x,hx,hx'⟩ := h.point
  obtain ⟨w,hw,hw',hc,he⟩ := h.word
  have hs : support w ⊆ group q x :=
    fun i hi => mem_group.mpr (hx' i.val (mem_inter.mpr ⟨he (mem_image_of_mem _ hi),i.property⟩))
  obtain ⟨y,v,hv,hg,h5,hout,_,_⟩ := h.private_side hn
  have hxy : x ≠ y := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
    intro hh
    have hi' := mem_support.mpr hi
    have hj := hs hi'
    rw [hh] at hj
    exact mem_compl.mp (hout (mem_image_of_mem _ (hg.symm ▸ hj : i ∈ support v))) (he (mem_image_of_mem _ hi'))
  have H1 := H.nine_product h.scheme.pivot (s := silent b (rulingSpace d u)) rfl h.size
    (by rw [← moving_eq];exact h.width_three.le)
  dsimp only at H1
  rw [← moving_eq] at H1
  have hr : rows q * D = perp (rows n) := H1.2.2.1
  have hns : ¬Stable q (rows q * D) := by
    rw [hr]
    intro ht
    have hu := ht.perp_stable
    rw [perp_perp] at hu
    exact h.cross hu
  have hvar : ∃ f ∈ D, Varies f w := by
    apply private_varies e.cover hw hs hr
    intro hm
    have ht : DistinctOn n (support w) := by
      have hh := H.exterior_unique h.scheme.unit (by rw [h.outside]; exact h.bound) rfl x
      exact fun i hi j hj => hh i (hs hi) j (hs hj)
    have hf : 3 ≤ width (rows n) (support w) := by
      have hh := distinct_bound ht (fun i _ => H.table_cover _ i)
      by_contra! hlt
      have : 2 ^ width (rows n) (support w) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hd : width (rows (Code.column n l)) (support w) < 3 := by
      unfold n
      rw [on_column,width_image_eq]
      exact (width_mono _ he).trans_lt (h.column.trans_lt (by decide))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
    have hh := (A.supply h.narrow.pivot h.zero).missing_extra hx
      ((P.private_rect hs hf hm).2 l) (D := D) (fun r => ⟨_,row_mem (flat _) (r,_),rfl⟩)
      hw ⟨i,mem_support.mpr hi,hi⟩ (A.missing_word h.narrow.pivot h.zero hw hd x)
    have hu : width D (support w) + width (rows n) (support w) ≤ (support w).card := by
      apply width_orthogonal
      intro f hf g hg
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
      have hk := (bits _).resolve_left hk
      have hz := mem_perp.mp (hr.le (Submodule.mul_mem_mul (row_mem q k) hf)) _ (hm g hg)
      rw [dotProduct,← sum_subset (subset_univ (support w)) (by intro j _ hj; simp [mask,hj])] at hz
      refine Eq.trans ?_ hz
      apply sum_congr rfl
      intro j hj
      have hq : q k j = 1 := (congrFun (mem_group.mp (hs hj)) k).trans hk
      simp [mask,hj,hq]
    omega
  obtain ⟨f,hf,hfw,hfv⟩ := varies_both hvar (show ∃ f ∈ D, Varies f v from
    private_five P e.cover hv hg.le hr h5)
  exact anchor_line hw hv hf e.cover hs hg.le hxy hfw hfv H1.1 H1.2.2.2 hns hc h5

end NinePair

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset TensorRank

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space} {l : Vec} {r : Axis}

theorem NinePair.wide (h : NinePair d a b c u p T s l r) : WideThirteen := by
  by_contra hn
  obtain ⟨U,hm⟩ := h.mirror hn
  have he : movingSet (!d) c l = movingSet d b u := by rw [moving_eq,moving_eq,h.same]
  have hv := hm.private_side hn
  simp only [Bool.not_not] at hv
  rw [he] at hv
  obtain ⟨x,w,_,hg,_,_,hw,hp⟩ := hv
  obtain ⟨t,ht,ht'⟩ := h.ten_on_line hn
  have e : Exterior (lost d b u) (movingSet d b u) := by rw [moving_eq];exact ruling_exterior _ _ _
  have f : Exterior (lost (!d) c l) (movingSet d b u) := by rw [← he,moving_eq];exact ruling_exterior _ _ _
  have P := (h.scheme.scheme.pivot h.scheme.pivot).restrict_to e.off
  refine P.odd_exterior h.narrow.pivot ?_ (by rw [Fintype.card_coe,h.outside]) ht ht' hp (x := x) ?_ hw
  · rw [on_column];exact f.cover
  rw [on_column];exact hg

theorem rank_iff_two_cases :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔ HasTen ∨
      (Globally (fun a => PhysicalBound a 9) ∧ WideThirteen) := by
  rw [rank_iff_last]
  apply or_congr_right
  constructor
  · rintro ⟨hb,hw|⟨d,a,b,c,u,p,T,s,l,r,h,_⟩⟩
    · exact ⟨hb,hw⟩
    exact ⟨hb,h.wide⟩
  exact fun h => ⟨h.1,.inl h.2⟩

end Lemmata.MatmulRank23.Binary
