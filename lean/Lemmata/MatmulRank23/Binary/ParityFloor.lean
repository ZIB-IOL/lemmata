module

public import Lemmata.MatmulRank23.Binary.PencilSeven
public import Lemmata.MatmulRank23.Binary.Fourteen

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {x y z : Test}
variable {T : Space}

theorem Decomposes.even_floor (h : Decomposes 3 22 a b c) (he : EvenDyads a 8)
    (hx : x ≠ 0) (hw : 2 ∣ weight a x) :
    (rk x = 2 ∧ weight a x = 6) ∨ 8 ≤ weight a x := by
  have hh : rk x * 3 ≤ weight a x := h.weight_ge _
  have := rk_pos hx
  have := he x
  omega

theorem Oriented.six_support (h : Oriented d a b c) (hu : u ≠ 0)
    (ht : x ∈ block d (lineMap d u u)) (hx : rk x = 2) (hw : weight a x = 6) :
    active a x ⊆ silent b (rulingSpace d u) := by
  have hl := h.block_line_eq hu hx ht
  have he := (rowsOn b (active a x)).rank_le_card_height
  rw [Fintype.card_coe] at he
  have hh := line_width d b hu (active a x)
  have hr : Ruling (rulingSpace d u) := ⟨d,u,hu,rfl⟩
  have hd := hr.dimension
  have hi : rulingSpace d u ⊓ K b (active a x) = rulingSpace d u := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    change dim _ ≤ dim _
    unfold weight at hw; unfold rulingSpace at *; omega
  exact (subset_silent _ _).trans (silent_anti (inf_eq_left.mp hi))

structure SparseSix (a : Labels) (T : Space) : Prop where
  lower : ∀ x ∈ T, x ≠ 0 → weight a x = 6 ∨ 8 ≤ weight a x
  unique : ∀ x ∈ T, weight a x = 6 → ∀ y ∈ T, weight a y = 6 → x = y

theorem Oriented.sparse (h : Oriented d a b c) (hu : u ≠ 0)
    (ht : T ≤ block d (lineMap d u u)) (he : EvenDyads a 8)
    (hb : PhysicalBound b 8) (hw : ∀ x ∈ T, 2 ∣ weight a x) : SparseSix a T := by
  have hf (x) (hx : x ∈ T) (hn : x ≠ 0) :
      (rk x = 2 ∧ weight a x = 6) ∨ 8 ≤ weight a x :=
    by cases d; exact h.reverse.even_floor he hn (hw x hx); exact h.direct.even_floor he hn (hw x hx)
  have hs (x) (hx : x ∈ T) (h6 : weight a x = 6) : active a x ⊆ silent b (rulingSpace d u) := by
    have hn : x ≠ 0 := by
      intro hz; rw [hz] at h6; have hh : weight a 0 = 0 := by change wt (encode a 0) = 0; rw [map_zero,wt_zero]
      omega
    exact h.six_support hu (ht hx) ((hf x hx hn).resolve_right (by omega)).1 h6
  refine ⟨fun x hx hn => (hf x hx hn).imp And.right id,?_⟩
  intro x hx h1 y hy h2
  by_contra hn
  have hne : x+y ≠ 0 := fun h0 => hn (add_left_cancel ((ZModModule.add_self x).trans h0.symm))
  have := hf _ (T.add_mem hx hy) hne
  have := active_weight a x y
  have := (card_le_card (union_subset (hs _ hx h1) (hs _ hy h2))).trans (hb _ ⟨d,u,hu,rfl⟩)
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space}

theorem SparseSix.count [Fintype T] (h : SparseSix a T)
    (hs : ∀ x ∈ T, active a x ⊆ s) :
    let V := univ.filter (fun x : T => weight a x.val = 6)
    let W := univ.filter (fun x : T => 10 ≤ weight a x.val)
    V.card ≤ 1 ∧ 8 * Fintype.card T + 2 * W.card ≤ (∑ x : T, weight a x.val) + 8 + 2 * V.card ∧
    2 * (∑ x : T, weight a x.val) ≤ s.card * Fintype.card T := by
  classical
  intro V W
  refine ⟨card_le_one.mpr (fun x hx y hy => Subtype.ext (h.unique _ x.property
    (mem_filter.mp hx).2 _ y.property (mem_filter.mp hy).2)),?_,
    sum_weight_le ((encode a).domRestrict T) s (fun x => hs x x.property)⟩
  have hh (x : T) (_ : x ∈ univ) :
      8 + (if 10 ≤ weight a x.val then 2 else 0) ≤ weight a x.val +
        (if x = 0 then 8 else 0) + (if weight a x.val = 6 then 2 else 0) := by
    by_cases hx : x = 0
    · split_ifs <;> omega
    have := h.lower _ x.property (fun he => hx (Subtype.ext he))
    split_ifs <;> omega
  have hi := sum_le_sum hh
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter, sum_const,
    smul_eq_mul,card_univ] at hi
  simpa [V,W,Nat.mul_comm] using hi

theorem SparseSix.floor (h : SparseSix a T) (hs : ∀ x ∈ T, active a x ⊆ s)
    {k : ℕ} (hk : k ≤ dim T) : 16 * 2^k ≤ s.card * 2^k + 20 := by
  classical
  let _ := Fintype.ofFinite T
  obtain ⟨h1,h2,h3⟩ := h.count hs
  have hh : 16 * Fintype.card T ≤ s.card * Fintype.card T + 20 := by omega
  by_cases hl : 16 ≤ s.card
  · exact (Nat.mul_le_mul_right _ hl).trans (Nat.le_add_right _ _)
  have he : 2^k ≤ Fintype.card T := by
    rw [binary_size];exact Nat.pow_le_pow_right (by decide) hk
  have := Nat.mul_le_mul (Nat.le_of_not_ge hl) (show 2^k ≤ Fintype.card T from he)
  have ht := Nat.mul_le_mul_left (16-s.card) he
  rw [Nat.sub_mul,Nat.sub_mul] at ht
  omega

theorem SparseSix.at_fourteen [Fintype T] (h : SparseSix a T) (hd : 3 ≤ dim T)
    (hs : ∀ x ∈ T, active a x ⊆ s) (hc : s.card ≤ 14) :
    dim T = 3 ∧ s.card = 14 ∧
    (univ.filter (fun x : T => 10 ≤ weight a x.val)).card ≤
      (univ.filter (fun x : T => weight a x.val = 6)).card := by
  obtain ⟨h1,h2,h3⟩ := h.count hs
  have hl := h.floor hs hd
  norm_num at hl
  have he : s.card = 14 := by omega
  rw [he] at h3
  have hh : dim T = 3 := by
    by_contra! hn
    have hu := h.floor (k := 4) hs (by omega)
    norm_num [he] at hu
  have ht : Fintype.card T = 8 := by rw [binary_size,show finrank F₂ T = 3 from hh]; rfl
  exact ⟨hh,he,by omega⟩

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space}

theorem Oriented.even_inside (h : Oriented d a b c) (hm : Globally Middle)
    (hu : u ≠ 0) {v : Vec} (hv : v ≠ 0)
    (ht : T ≤ block d (lineMap d u v)) :
    ∃ S : Space, S ≤ T ∧ dim T ≤ dim S + 1 ∧ SparseSix a S ∧ ∀ x ∈ S, 2 ∣ weight a x := by
  obtain ⟨S,hs,hd,he⟩ := even_subspace a T
  have hb : PhysicalBound b 8 := h.cycle.cycle.global (middle_physical hm)
  have ha : EvenDyads a 8 := h.global fun h => (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).1
  refine ⟨S,hs,hd,h.sparse hu ?_ ha hb he,he⟩
  intro x hx
  exact (line_block hu).mpr ((line_block hv).mp (ht (hs hx)))

theorem Oriented.middle_floor (h : Oriented d a b c) (hm : Globally Middle)
    (hu : u ≠ 0) {v : Vec} (hv : v ≠ 0) (ht : T ≤ block d (lineMap d u v))
    {k : ℕ} (hk : k+1 ≤ dim T) : 16 * 2^k ≤ (silent a T)ᶜ.card * 2^k + 20 := by
  obtain ⟨S,hs,hd,hh,_⟩ := h.even_inside hm hu hv ht
  exact hh.floor (fun _ hx => active_silent (hs hx)) (by omega)

theorem Decomposes.middle_floor (h : Decomposes 3 22 a b c) (hm : Globally Middle)
    (k m : ℕ) (hl : (m-1) * 2^k + 20 < 16 * 2^k) : BlockFloor a (k+1) m := by
  intro d x hx T ht hd
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  rw [he] at ht
  have hh : 16 * 2^k ≤ (silent a T)ᶜ.card * 2^k + 20 := by
    cases d
    · exact h.backward.middle_floor hm hu hv ht hd
    exact h.orient.middle_floor hm hu hv ht hd
  have := card_compl_add_card (silent a T)
  rw [Fintype.card_fin] at this
  by_contra! hn
  have := Nat.mul_le_mul_right (2^k) (show (silent a T)ᶜ.card ≤ m-1 by omega)
  omega

theorem middle_eleven (hm : Globally Middle) : Globally (fun a => BlockFloor a 3 11) :=
  fun h => h.middle_floor hm 2 11 (by decide)

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q z : Axis → I → F₂}
    {D : Code F₂ I} {n : Axis × Axis → I → F₂}
variable {a b : PlaneRows F₂ I} {s : Finset I} {l : Vec} {p : Axis}

omit [DecidableEq I] in
theorem Slice.square_lower (h : Slice a b n q) (hl : Narrow a s l p) :
    6 + width (rows (column n l)) s ≤ width (rows n) s := by
  let f := fun w => restrict F₂ s (n (dropIndex p w))
  let C := puncture (rows (column n l)) s
  have hm : rows f ⊔ C ≤ puncture (rows n) s := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.map_mono ?_)
    · rintro _ ⟨w,rfl⟩
      exact ⟨_,row_mem n _,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (row_mem n (i,j)))
  have he (v) : ∀ w ∈ C, probes a b l p s v ⬝ᵥ w = 0 := by
    unfold C
    rw [← rows_onSet]
    apply dot_zero_rows
    intro j
    change (restrict F₂ s (crossRow a l p 0 v.1) * restrict F₂ s (b 0 v.2)) ⬝ᵥ
      restrict F₂ s (column n l j) = _
    rw [restricted_triple (hl.cross 0 v.1)]
    by_cases hj : v.2 = j <;> simp [crossRow,add_mul,add_dotProduct,smul_dotProduct,h.column_pair,
      hl.pivot,hj,CharTwo.add_self_eq_zero]
  have hh := Submodule.finrank_mono hm
  rw [dual_extra (h.square_dual hl) he,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions}
variable {T : Space}

theorem PencilBound.two_width {m : ℕ} (h : PencilBound b m) (hu : u ≠ 0)
    (hs : 22 < s.card + m) : 2 ≤ width (rows (lost d b u)) s := by
  by_contra! hh
  exact hs.not_ge (h.shortening hu (show width (rows (lost d b u)) s ≤ 1 by omega))

theorem Oriented.late_support (h : Oriented d a b c) (hp : u p = 1)
    (hs : width (plane (projected d a u p)) sᶜ ≤ 2)
    (hc : Covered (plane (projected d a u p)) s) (ht : s.card = 14)
    (hb : PencilBound b 10) (hn : PencilBound c 10) :
    width (rows (lost d b u)) s = 2 ∧ width (rows (table d c)) s = 9 := by
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  have hq := hb.two_width (s := s) (d := d) hu (by omega)
  have H := h.slice hp
  have hw := H.four_cost hs hc
  by_cases hh : width (rows (table d c)) s < 9
  · obtain ⟨l,r,hl,_⟩ := H.narrow hs hh
    have hl' : l ≠ 0 := fun e => one_ne_zero (hl.pivot.symm.trans (congrFun e r))
    have he := H.local_cost hc (H.square_find hl)
    have hh := H.square_lower hl
    have hcol : column (table d c) l = lost (!d) c l := funext (column_lost d c l)
    rw [hcol] at hh
    have := hn.two_width (s := s) (d := !d) hl' (by omega)
    omega
  omega

theorem Oriented.fourteen_of_pencil (h : Oriented d a b c) (hp : u p = 1)
    {v : Vec} (hv : v ≠ 0) (ht : T ≤ block d (lineMap d u v)) (hd : 4 ≤ dim T)
    (hb : PencilBound b 10) : (silent a T).card + 14 ≤ 22 := by
  have hh := h.thirteen hp hv ht (h.cycle.cycle.global (fun h => h.physical_ten))
    (h.cycle.global (fun h => h.physical_ten)) hd
  by_contra! hn
  obtain ⟨hw,hc⟩ := h.block_support hp hv ht
  have he := card_compl_add_card (silent a T)
  rw [Fintype.card_fin] at he
  have hq := h.lost_le_one hp (h.cycle.global (fun h => h.physical_ten))
    (by rw [compl_compl];omega) hc (by omega)
  have hu : u ≠ 0 := fun e => one_ne_zero (hp.symm.trans (congrFun e p))
  have := hb.shortening hu hq
  omega

theorem pencil_iff_fourteen : Globally (fun a => PencilBound a 10) ↔
    Globally (fun a => BlockFloor a 4 14) := by
  constructor
  · intro hb a b c h d x hx T ht hd
    obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
    rw [he] at ht
    cases d
    · exact h.backward.fourteen_of_pencil hp hv ht hd (hb h.rotate)
    exact h.orient.fourteen_of_pencil hp hv ht hd (hb h.rotate.rotate)
  intro hf a b c h
  have hm : Globally Middle := middle_of_fourteen hf
  exact (h.middle_local (hm h.rotate) (hm h.rotate.rotate)).2

end Lemmata.MatmulRank23.Binary
