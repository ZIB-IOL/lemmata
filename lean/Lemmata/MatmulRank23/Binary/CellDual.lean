module

public import Lemmata.MatmulRank23.Binary.DualCell

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include h hx he

theorem ArrayData.unique_part {X : SplitIndex → F₂} {a c : Fin 2 × Wide → F₂}
    (ha : a ∈ blockSpace g b q x) (hc : c ∈ beams (transposeGrid g) (inputs b q) (rest g x))
    (hs : a + c = physical X) : part g b q n u (slot g x) X = a := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp (h.direct he hx)
  · exact Submodule.sub_mem _ (part_mem _ _) ha
  · have hh := part_add h.toSquare hx X
    have hz := sub_eq_sub_iff_add_eq_add.mpr (hh.trans hs.symm |>.trans (add_comm _ _))
    rw [hz]
    exact Submodule.sub_mem _ hc (part_mem _ _)

omit h hx he [Fintype A] [DecidableEq I] in
theorem other_block {y : Cell} (hy : y ≠ 0) (hne : y ≠ x) :
    blockSpace g b q y ≤ beams (transposeGrid g) (inputs b q) (rest g x) := by
  apply beams_mono
  intro i hi
  exact in_cells.mpr ((in_patch.mp hi).symm ▸ mem_erase.mpr ⟨hne,mem_erase.mpr ⟨hy,mem_univ _⟩⟩)

theorem ArrayData.projection {X : SplitIndex → F₂} {y : Cell} (hy : y ≠ 0)
    (hp : physical X ∈ blockSpace g b q y) :
    part g b q n u (slot g x) X = if x = y then physical X else 0 := by
  split
  next hxy =>
    subst y
    exact h.unique_part hx he hp (Submodule.zero_mem _) (add_zero _)
  next hxy =>
    exact h.unique_part hx he (Submodule.zero_mem _) (other_block hy (Ne.symm hxy) hp) (zero_add _)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def applyLabel (v : Pair) (a : Label) : Vec := fun j => ∑ i, v i * a i j

def flattenLabel (a : Label) : ShortIndex → F₂ := Function.uncurry a

def padLabel (a : Label) : Wide → F₂ := Sum.elim (flattenLabel a) (fun _ => 0)

def testBeam (v : Pair) (a : Label) : SplitIndex → F₂ := beam v (flattenLabel a)

theorem physical_test (v : Pair) (a : Label) : physical (testBeam v a) = beam v (padLabel a) := by
  ext ⟨i,p|j⟩
  · rfl
  · exact (mul_zero _).symm

def evalCell (x : Cell) (v : Pair) (a b : Label) : Pair :=
  fun i => applyLabel v a ⬝ᵥ applyLabel (x i) b

variable {I A : Type} [Fintype I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A}

def firstAt (g : Grid I) (n : A → I → F₂) (u : ShortIndex → A) (x : Cell) (w : I → F₂) :
    Label := fun i j => ∑ l ∈ slot g x, n (u (i,j)) l * w l

theorem component_at (x : Cell) (p : SplitIndex) (i : Fin 2) (l : Wide) :
    component g b q n u (slot g x) p (i,l) =
      x i p.2.1 * firstAt g n u x (inputs b q l) p.1 p.2.2 := by
  rw [component,Finset.sum_apply,firstAt,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  change n _ _ * (cell (transposeGrid g) j i p.2.1 * inputs b q l j) = _
  rw [in_patch.mp hj,mul_left_comm]

theorem part_at (x : Cell) (v : Pair) (B : Label) (i : Fin 2) (l : Wide) :
    part g b q n u (slot g x) (testBeam v B) (i,l) =
      evalCell x v (firstAt g n u x (inputs b q l)) B i := by
  simp only [part,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,component_at,testBeam,beam,
    LinearMap.coe_mk,AddHom.coe_mk,flattenLabel,Function.uncurry,evalCell,applyLabel,
    dotProduct,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include h hx he

theorem ArrayData.physical_rule {y : Cell} (hy : y ≠ 0) {v : Pair} {B : Label}
    (hp : beam v (padLabel B) ∈ blockSpace g b q y) (l : Wide) :
    evalCell x v (firstAt g n u x (inputs b q l)) B =
      if x = y then padLabel B l • v else 0 := by
  rw [← physical_test] at hp
  have hh := h.projection hx he hy hp
  funext i
  rw [← part_at,hh]
  split
  · rw [physical_test]
    exact mul_comm _ _
  · rfl

theorem ArrayData.off_rule {y : Cell} (hy : y ≠ 0) {v : Pair} {B : Label}
    (hp : beam v (padLabel B) ∈ blockSpace g b q y)
    (hne : x ≠ y) {w : I → F₂} (hw : w ∈ rows (inputs b q)) :
    evalCell x v (firstAt g n u x w) B = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨l,rfl⟩ := hw
    rw [h.physical_rule hx he hy hp,ite_eq_right hne]
  | zero => ext i; simp [evalCell,applyLabel,firstAt,dotProduct]
  | add a c _ _ ha hc =>
    have hh : evalCell x v (firstAt g n u x (a+c)) B =
        evalCell x v (firstAt g n u x a) B + evalCell x v (firstAt g n u x c) B := by
      ext i
      simp only [evalCell,applyLabel,firstAt,Pi.add_apply,mul_add,sum_add_distrib,dotProduct,add_mul]
    rw [hh,ha,hc,add_zero]
  | smul r a _ ha =>
    rcases bits r with hr|hr
    · ext i; simp [hr,evalCell,applyLabel,firstAt,dotProduct]
    · rwa [hr,one_smul]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I]

def secondSpace (g : Grid I) (b : PlaneRows F₂ I) (q : Axis → I → F₂) (x : Cell) :=
  rows (fun i : slot g x => atPos (inputs b q) i.val)

theorem second_mem {g : Grid I} {x : Cell} {j} (hj : j ∈ slot g x)
    (b : PlaneRows F₂ I) (q : Axis → I → F₂) :
    atPos (inputs b q) j ∈ secondSpace g b q x := row_mem _ (⟨j,hj⟩ : slot g x)

theorem second_beam {g : Grid I} {b : PlaneRows F₂ I} {q : Axis → I → F₂} {x : Cell}
    {B : Wide → F₂} (hB : B ∈ secondSpace g b q x) (t : Fin 2) :
    beam (ray x t) B ∈ blockSpace g b q x := by
  suffices hh : secondSpace g b q x ≤ (blockSpace g b q x).comap (beam (ray x t)) from hh hB
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have he := beam_mem (transposeGrid g) (inputs b q) j.property t
  rw [in_patch.mp j.property] at he
  exact he

theorem dyad_beam {g : Grid I} {b : PlaneRows F₂ I} {q : Axis → I → F₂} {i j : Axis}
    {B : Wide → F₂} (hB : B ∈ secondSpace g b q (tile i j)) :
    beam (dir i) B ∈ blockSpace g b q (tile i j) := by
  obtain ⟨t,ht⟩ := ray_exists (tile_ne i j)
  exact (tile_ray i j t).resolve_left ht ▸ second_beam hB t

theorem unit_beam {g : Grid I} {b : PlaneRows F₂ I} {q : Axis → I → F₂} {x : Cell}
    (hu : x ∈ invertibles) {B : Wide → F₂} (hB : B ∈ secondSpace g b q x) (v : Pair) :
    beam v B ∈ blockSpace g b q x := by
  have he : ∀ a : Cell, kind a = .unit → ∀ w : Pair, w = 0 ∨ w = ray a 0 ∨
      w = ray a 1 ∨ w = ray a 0 + ray a 1 := by decide
  rcases he _ (in_invertibles.mp hu) v with h|h|h|h
  · rw [h,beam_zero]; exact Submodule.zero_mem _
  · rw [h]; exact second_beam hB _
  · rw [h]; exact second_beam hB _
  have hh : beam v B = beam (ray x 0) B + beam (ray x 1) B := by ext; simp [h,beam,add_mul]
  rw [hh]
  exact Submodule.add_mem _ (second_beam hB _) (second_beam hB _)

variable {A : Type} [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
include h


theorem ArrayData.slot_size {x} (hx : x ≠ 0) :
    finrank F₂ (secondSpace g b q x) = sizes g b n x := by
  rw [secondSpace,span_at]
  have hu := h.sizes_valid.two hx
  unfold sizes reduced at *
  rw [slot,flip_patch]
  rw [flip_patch] at hu
  have hv := h.patch_cost (flip_ne.mpr hx)
  have hl := distinct_bound (h.diff _ (flip_ne.mpr hx)) (fun i _ => h.second i)
  unfold charge at *
  by_contra hn
  generalize width (rows (inputs b q)) (patch g (flipCell x)) = d at *
  have : d ≤ 1 := by omega
  interval_cases d <;> omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def simpleLabel (z : Pair) (f : Vec) : Label := fun i j => z i * f j

theorem simple_apply (v z : Pair) (f : Vec) :
    applyLabel v (simpleLabel z f) = (v ⬝ᵥ z) • f := by
  ext j
  simp [applyLabel,simpleLabel,dotProduct,add_mul,mul_assoc]

theorem simple_eval (x : Cell) (v z : Pair) (a : Label) (f : Vec) :
    evalCell x v a (simpleLabel z f) = (applyLabel v a ⬝ᵥ f) • (fun i => x i ⬝ᵥ z) := by
  ext i
  simp [evalCell,simple_apply,dotProduct_smul,mul_comm]

theorem pad_ne {z : Pair} {f : Vec} (hz : z ≠ 0) (hf : f ≠ 0) :
    ∃ l, padLabel (simpleLabel z f) l = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  exact ⟨.inl (i,j),(bits _).resolve_left (show z i * f j ≠ 0 from mul_ne_zero hi hj)⟩

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)
    {x : Cell} (hx : x ≠ 0) (he : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include h hx he

theorem ArrayData.not_rank_one (hu : x ∈ invertibles) {z : Pair} {f : Vec}
    (hz : z ≠ 0) (hf : f ≠ 0)
    (hs : padLabel (simpleLabel z f) ∈ secondSpace g b q x) : False := by
  obtain ⟨l,hl⟩ := pad_ne hz hf
  have hh (v : Pair) (hv : v ≠ 0) : (fun i => x i ⬝ᵥ z) = v := by
    have hu := h.physical_rule hx he hx (unit_beam hu hs v) l
    rw [ite_eq_left rfl,hl,one_smul,simple_eval] at hu
    generalize applyLabel _ _ ⬝ᵥ f = a at hu
    rcases bits a with ha|ha
    · rw [ha,zero_smul] at hu
      exact absurd hu.symm hv
    · simpa [ha] using hu
  exact (show dir 0 ≠ dir 1 by decide) ((hh _ (dir_ne 0)).symm.trans (hh _ (dir_ne 1)))

omit hx in
theorem ArrayData.avoid {i j : Axis} {z : Pair} {f : Vec} (hz : z ≠ 0) (hf : f ≠ 0)
    (hs : padLabel (simpleLabel z f) ∈ secondSpace g b q (tile i j)) :
    dir j ⬝ᵥ z ≠ 0 := by
  intro hn
  obtain ⟨l,hl⟩ := pad_ne hz hf
  have hh := h.physical_rule (tile_ne i j) he (tile_ne i j) (dyad_beam hs) l
  have hv : (fun r => tile i j r ⬝ᵥ z) = 0 := by
    ext r
    change (dir i r • dir j) ⬝ᵥ z = 0
    rw [smul_dotProduct,hn,smul_zero]
  rw [simple_eval,hv,smul_zero,ite_eq_left rfl,hl,one_smul] at hh
  exact dir_ne i hh.symm

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ}

def marked (g : Grid I) (x : Cell) := (slot g x).card = 3

def localized (C : Code F₂ I) (s : Finset I) := ∃ w ∈ C, w ≠ 0 ∧ support w ⊆ s

variable (h : ArrayData g b n q u e k) {x : Cell} (hx : x ≠ 0)
include h hx

theorem ArrayData.three : (slot g x).card ≤ 3 := by
  have hh := h.slot_size hx
  rw [secondSpace,span_at] at hh
  have hd : DistinctOn (inputs b q) (slot g x) := by
    rw [slot,flip_patch]
    exact h.diff _ (flip_ne.mpr hx)
  have := (distinct_bound hd (fun i _ => h.second i)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (hh.le.trans (h.sizes_valid.two hx)))
  omega

theorem ArrayData.mark_two (hm : marked g x) : sizes g b n x = 2 := by
  have hd : DistinctOn (inputs b q) (slot g x) := by
    rw [slot,flip_patch]
    exact h.diff _ (flip_ne.mpr hx)
  have hh := h.slot_size hx
  rw [secondSpace,span_at] at hh
  have hl := distinct_bound hd (fun i _ => h.second i)
  rw [hh,show (slot g x).card = 3 from hm] at hl
  have hu := h.sizes_valid.two hx
  by_contra hn
  have := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show sizes g b n x ≤ 1 by omega))
  omega

theorem ArrayData.local_iff : localized (baseCode g b n) (slot g x) ↔ marked g x := by
  have hh : width (baseCode g b n) (slot g x) + sizes g b n x = (slot g x).card :=
    Nat.add_sub_of_le (width_le_card _ _)
  constructor
  · rintro ⟨w,hw,hn,hs⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hp : width (baseCode g b n) (slot g x) ≠ 0 := by
      intro hz
      have hm : restrict F₂ (slot g x) w ∈ puncture (baseCode g b n) (slot g x) := ⟨_,hw,rfl⟩
      rw [Submodule.finrank_eq_zero.mp hz,Submodule.mem_bot] at hm
      exact hi (congrFun hm ⟨i,hs (mem_support.mpr hi)⟩)
    have hd : DistinctOn (inputs b q) (slot g x) := by
      rw [slot,flip_patch]
      exact h.diff _ (flip_ne.mpr hx)
    have hl := distinct_bound hd (fun i _ => h.second i)
    have hu := h.slot_size hx
    rw [secondSpace,span_at] at hu
    rw [hu] at hl
    have := h.three hx
    unfold marked
    by_contra he
    have := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show sizes g b n x ≤ 1 by omega))
    have := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show sizes g b n x ≤ 0 by omega))
    omega
  · intro hm
    have := h.mark_two hx hm
    unfold marked at hm
    by_contra hn
    have he : puncture (baseCode g b n) (slot g x) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨w,hw,rfl⟩
      have hl : mask (slot g x) w ∈ baseCode g b n := by
        rw [slot,flip_patch]
        exact h.split _ _ hw
      have hz : mask (slot g x) w = 0 := by
        by_contra hz
        exact hn ⟨_,hl,hz,fun j hj => by
          by_contra he
          exact mem_support.mp hj (by simp only [mask,ite_eq_right he])⟩
      rw [Submodule.mem_bot]
      funext i
      change w i.val = 0
      simpa only [mask,ite_eq_left i.property,Pi.zero_apply] using congrFun hz i.val
    rw [width,he,finrank_bot] at hh
    omega

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

def SpecialAxis {I : Type} [Fintype I] (b : PlaneRows F₂ I) (q : Axis → I → F₂)
    (e : I → F₂) (C : Code F₂ I) (z : Pair) : Prop :=
  ∀ w ∈ C, w ≠ 0 → ∃ f : Vec, f ≠ 0 ∧
    ∀ l, (e * inputs b q l) ⬝ᵥ w = padLabel (simpleLabel z f) l

def normalPair (y : Pair) : Pair := fun r => if r = 0 then y 1 else y 0

theorem normalPair_ne : ∀ y, y ≠ 0 → normalPair y ≠ 0 := by decide

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {x : Label}
    {l : Vec} {p : Axis} {y : Pair} (h : Slice a b n q)

include h
theorem Slice.special (ha : DyadAxis x l p y) :
    let o := (zone a x)ᶜ
    SpecialAxis (planeOn b o) (onSet q o) (remSide a x p y)
      (baseCode (remGrid a x l p) (planeOn b o) (onSet n o)) (normalPair y) := by
  intro o w hw hn
  rw [← h.column_base ha] at hw
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
  have hf : f ≠ 0 := fun he => hn (by simp [he])
  refine ⟨f,hf,?_⟩
  rintro (⟨r,j⟩|j)
  · have he (t : Axis) : (remSide a x p y * planeOn b o r j) ⬝ᵥ onSet (column n l) o t =
        if j = t then normalPair y r else 0 := by
      have hh (i) (hi : i ∉ o) : side a p y i = 0 :=
        ((ha.zone i).mp (not_not.mp (mt mem_compl.mpr hi))).2
      rw [remSide,planeOn,onSet,onSet,Function.comp_apply,Function.comp_apply,restricted_triple hh]
      by_cases hj : j = t <;>
        simp [column,dotProduct_sum,dotProduct_smul,h.side_pair,ha.pivot,hj,normalPair]
    change (remSide a x p y * planeOn b o r j) ⬝ᵥ _ = normalPair y r * f j
    dsimp [o] at he ⊢
    simp [dotProduct_sum,dotProduct_smul,he]
    exact mul_comm _ _
  · change (remSide a x p y * onSet q o j) ⬝ᵥ _ = 0
    rw [dotProduct_comm]
    apply h.side_orth ha _ (row_mem _ _)
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [rows_onSet]
    exact ⟨_,Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (row_mem _ _)),rfl⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] {g : Grid I}
    {b : PlaneRows F₂ I} {n : A → I → F₂} {q : Axis → I → F₂}
    {u : ShortIndex → A} {e : I → F₂} {k : ℕ} (h : ArrayData g b n q u e k)


variable {z : Pair} (hz : z ≠ 0) (hs : SpecialAxis b q e (baseCode g b n) z)

omit [Fintype A] [DecidableEq I] in
include hs in
theorem SpecialAxis.member {x} (hl : localized (baseCode g b n) (slot g x)) :
    ∃ f : Vec, f ≠ 0 ∧ padLabel (simpleLabel z f) ∈ secondSpace g b q x := by
  obtain ⟨w,hw,hn,ht⟩ := hl
  obtain ⟨f,hf,he⟩ := hs w hw hn
  have hh : padLabel (simpleLabel z f) =
      ∑ i ∈ slot g x, (e i * w i) • atPos (inputs b q) i := by
    funext l
    rw [← he,dotProduct,← sum_subset (subset_univ (slot g x)) (by
      intro i _ hi
      have hh : w i = 0 := Classical.byContradiction fun hn => hi (ht (mem_support.mpr hn))
      simp [hh]),Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    exact mul_right_comm (e i) (inputs b q l i) (w i)
  refine ⟨f,hf,?_⟩
  rw [hh]
  exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (second_mem hi _ _))

include h hs hz
variable (ht : 12 + finrank F₂ (beams (transposeGrid g) q univ) =
      11 + k + unitCount (sizes g b n))
include ht

theorem ArrayData.mark_rule {x} (hx : x ≠ 0) (hm : marked g x) :
    ∃ i j, x = tile i j ∧ dir j ⬝ᵥ z ≠ 0 := by
  obtain ⟨f,hf,hb⟩ := hs.member ((h.local_iff hx).mpr hm)
  rcases classify_cell hx with hu|⟨i,j,rfl⟩
  · exact absurd hb (h.not_rank_one hx ht hu hz hf)
  · exact ⟨i,j,rfl,h.avoid ht hz hf hb⟩

omit ht in
theorem ArrayData.mark_lit {x} (hx : x ≠ 0) (hm : marked g x) :
    ((slot g x) ∩ lit q).card ≤ 2 := by
  obtain ⟨f,hf,hb⟩ := hs.member ((h.local_iff hx).mpr hm)
  have he : finrank F₂ (secondSpace g b q x) = 2 := (h.slot_size hx).trans (h.mark_two hx hm)
  have hd : DistinctOn (inputs b q) (slot g x) := by
    rw [slot,flip_patch]
    exact h.diff _ (flip_ne.mpr hx)
  obtain ⟨l,hl⟩ := pad_ne hz hf
  let S := secondSpace g b q x
  let B := padLabel (simpleLabel z f)
  have hn : B ≠ 0 := fun h0 => one_ne_zero (hl.symm.trans (congrFun h0 l))
  classical
  have hu : ∃ i ∈ slot g x, atPos (inputs b q) i = B := by
    by_contra! hne
    let a : slot g x → S := fun i => ⟨_,second_mem i.property b q⟩
    have hi : Function.Injective a := fun i j he => Subtype.ext (hd _ i.property _ j.property
      (fun l => congrFun (congrArg Subtype.val he) l))
    have hh : (univ.image a) ⊆ (univ.erase (0 : S)).erase ⟨B,hb⟩ := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      obtain ⟨l,hl⟩ := h.second i
      exact mem_erase.mpr ⟨fun he => hne i i.property (congrArg Subtype.val he),
        mem_erase.mpr ⟨fun he => hl (congrFun (congrArg Subtype.val he) l),mem_univ _⟩⟩
    have hc := card_le_card hh
    have he' : (⟨B,hb⟩ : S) ≠ 0 := fun he => hn (congrArg Subtype.val he)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe,
      card_erase_of_mem (by simp [he']),card_erase_of_mem (mem_univ _),card_univ,binary_size,he] at hc
    unfold marked at hm
    omega
  obtain ⟨i,hi,he⟩ := hu
  have ht : (slot g x) ∩ lit q ⊂ slot g x := by
    refine ⟨inter_subset_left,fun hh => ?_⟩
    obtain ⟨j,hj⟩ := (mem_filter.mp (mem_inter.mp (hh hi)).2).2
    exact hj (congrFun he (.inr j))
  exact Nat.le_of_lt_succ ((card_lt_card ht).trans_eq hm)

end Lemmata.MatmulRank23.Binary.Code
