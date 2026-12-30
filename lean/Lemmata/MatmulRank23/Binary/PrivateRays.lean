module

public import Lemmata.MatmulRank23.Binary.MultiplierFive
public import Lemmata.MatmulRank23.Binary.DyadAxis
public import Lemmata.MatmulRank23.Binary.Recover
public import Lemmata.MatmulRank23.Binary.Tiny
public import Lemmata.MatmulRank23.Binary.CellDual
public import Lemmata.MatmulRank23.Binary.BaseChange

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (h : Full a b n Q)
    (ht : t*t ≠ t)
include h
omit [CharP k 2] in
theorem Full.same_read {w : I → k} (hw : w ∈ rows n) (r s : Fin 2) (i j) :
    (a r i * w) ⬝ᵥ b s j = if r = s then (moving a t i * b 0 j) ⬝ᵥ w else 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hw
  have he (r s) : (a r i * b s j) ⬝ᵥ (∑ p, c p • n p) =
      if r = s then c (i,j) else 0 := by
    by_cases h' : r = s <;> simp [dotProduct_sum,dotProduct_smul,h.pairing,h']
  have hh (w : I → k) : (a r i * w) ⬝ᵥ b s j = (a r i * b s j) ⬝ᵥ w := by
    simp [dotProduct,mul_right_comm]
  rw [hh,he,moving,add_mul,smul_mul_assoc,add_dotProduct,smul_dotProduct,he,he]
  simp

omit [CharP k 2] in
theorem Full.row_cost {s : Finset I} {C : Code k I} (hc : C ≤ rows n)
    (hs : ∀ w ∈ C, ∀ j ∉ s, w j = 0) {x : Axis → k} {p : Axis}
    (he : ∀ i j, j ∈ s → moving a t i j = x i * moving a t p j) :
    2 * finrank k C ≤ s.card := by
  let L := (restrict k s).comp (assemble fun r => a r p)
  have hk : copies (Fin 2) C ⊓ LinearMap.ker L = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro z hz h0
    have hz' := mem_copies.mp hz
    have h1 : (∑ r, a r p * z r) = 0 := by
      funext j
      by_cases hj : j ∈ s
      · exact congrFun (LinearMap.mem_ker.mp h0) ⟨j,hj⟩
      simp [Finset.sum_apply,hs _ (hz' _) _ hj]
    funext r
    apply dual_zero (l := fun q : Axis × Axis => moving a t q.1 * b 0 q.2)
      (h.physical t) (hc (hz' r))
    rintro ⟨i,j⟩
    have hp : (moving a t p * b 0 j) ⬝ᵥ z r = 0 := by
      have hh := congrArg (· ⬝ᵥ b r j) h1
      rw [sum_dotProduct,zero_dotProduct] at hh
      simpa only [h.same_read (t := t) (hc (hz' _)),sum_ite_eq',mem_univ,ite_true] using hh
    have hh : (moving a t i * b 0 j) ⬝ᵥ z r = x i * ((moving a t p * b 0 j) ⬝ᵥ z r) := by
      rw [dotProduct,dotProduct,Finset.mul_sum]
      apply sum_congr rfl
      intro l _
      by_cases hl : l ∈ s
      · simp only [Pi.mul_apply];rw [he i l hl];simp [mul_assoc]
      simp [hs _ (hz' r) _ hl]
    exact hh.trans (by rw [hp,mul_zero])
  have hh := map_dim (copies (Fin 2) C) L
  rw [hk,finrank_bot,Nat.add_zero,copies_dim,Fintype.card_fin] at hh
  rw [← hh]
  exact Submodule.finrank_le _ |>.trans (by rw [finrank_pi,Fintype.card_coe])

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

noncomputable def polybit (z : Pair) (t : Ext) := inc (z 0) + t * inc (z 1)

theorem Regular.polybit_inj {t : Ext} (ht : Regular t) : Function.Injective (fun z => polybit z t) := by
  intro x y he
  have hh : inc (x 0 + y 0) + t * inc (x 1 + y 1) = 0 := by
    rw [map_add,map_add,mul_add,add_add_add_comm]
    exact CharTwo.add_eq_zero.mpr he
  obtain ⟨h0,h1⟩ := ht.separate hh
  funext i
  fin_cases i
  · exact CharTwo.add_eq_zero.mp h0
  · exact CharTwo.add_eq_zero.mp h1

theorem Regular.binary_ratio {t : Ext} (ht : Regular t) {x y u v : Pair} {r : Ext}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hu : polybit u t = r * polybit x t) (hv : polybit v t = r * polybit y t) :
    r = 0 ∨ r = 1 := by
  have he : inc (u 0 * y 0 + v 0 * x 0) +
      t * inc (u 1 * y 0 + u 0 * y 1 + v 1 * x 0 + v 0 * x 1) +
      t*t * inc (u 1 * y 1 + v 1 * x 1) = 0 := by
    have hh : polybit u t * polybit y t + polybit v t * polybit x t = 0 := by
      rw [hu,hv,mul_right_comm r,CharTwo.add_self_eq_zero]
    rw [← hh]
    simp only [map_add,map_mul,polybit]
    ring
  have hm := ht.middle _ _ _ he
  have hz : u 1 * y 0 + u 0 * y 1 + v 1 * x 0 + v 0 * x 1 = 0 := by exact (map_eq_zero_iff inc inc.injective).mp hm
  rw [hm,mul_zero,add_zero,mul_assoc] at he
  have ht2 : Regular (t*t) := by
    constructor
    · intro h
      have hs : (t*t+t)^2 = 0 := by rw [CharTwo.add_sq,pow_two,pow_two,h,CharTwo.add_self_eq_zero]
      exact ht.first (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hs))
    · intro h
      have hh : (t*t+t+1)^2 = 0 := by rw [CharTwo.add_sq,CharTwo.add_sq,one_pow,pow_two,pow_two,h,CharTwo.add_self_eq_zero]
      exact ht.second (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp hh))
  have hh := ht2.separate (by rw [mul_assoc];exact he)
  have hf : ∀ x y u v : Pair, x ≠ 0 → y ≠ 0 → x ≠ y →
      u 0*y 0 + v 0*x 0 = 0 → u 1*y 1 + v 1*x 1 = 0 →
      u 1*y 0+u 0*y 1+v 1*x 0+v 0*x 1 = 0 → u = 0 ∨ u = x := by
    intro x y u v hx hy hxy
    obtain ⟨i,rfl⟩ := dirs x hx
    obtain ⟨j,rfl⟩ := dirs y hy
    clear hx hy
    revert hxy i j u v
    decide
  have hx' : polybit x t ≠ 0 := fun h => hx (ht.polybit_inj (h.trans (by simp [polybit])))
  rcases hf x y u v hx hy hxy hh.1 hh.2 hz with h|h
  · left; exact (mul_eq_zero.mp (hu.symm.trans (by simp [h,polybit]))).resolve_right hx'
  right; exact mul_right_cancel₀ hx' (hu.symm.trans (by rw [h,one_mul]))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

open Classical in
noncomputable def sampleRay {I k : Type} [Field k] [Fintype I] (m : Axis → I → k)
    (p : Axis) (x : Axis → k) :=
  univ.filter (fun j => ∀ i, m i j = x i * m p j)

theorem mem_sampleRay {I k : Type} [Field k] [Fintype I] {m : Axis → I → k}
    {p : Axis} {x : Axis → k} {j} :
    j ∈ sampleRay m p x ↔ ∀ i, m i j = x i * m p j := by
  classical
  simp [sampleRay]

abbrev multCode {I k : Type} [Field k] (m : Axis → I → k) (N : Code k I) :=
  rows m * (N / rows m)

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (l : Late a b n Q t)
include l

theorem Late.sampleRay_width [Infinite k] [DecidableEq I] (x : Axis → k) (p : Axis) :
    let m := moving a t
    2 * width (multCode m (rows n)) (sampleRay m p x) ≤ (sampleRay m p x).card := by
  intro m
  let s := sampleRay m p x
  let E := multCode m (rows n)
  let L := LinearMap.mulLeft k (indicator k s)
  have he : Preserves E (indicator k s) := by
    apply l.select
    intro i hi
    rw [mem_sampleRay] at hi
    push Not at hi
    obtain ⟨r,hr⟩ := hi
    refine ⟨m r - x r • m p,Submodule.sub_mem _ (row_mem _ _)
      (Submodule.smul_mem _ _ (row_mem _ _)),sub_ne_zero.mpr hr,?_⟩
    exact fun j hj => sub_eq_zero.mpr (mem_sampleRay.mp hj _)
  have hC : E.map L ≤ rows n := by
    rintro _ ⟨w,hw,rfl⟩
    exact mul_div_le (rows m) (rows n) (he _ hw)
  have hh : puncture E s ≤ puncture (E.map L) s := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    funext j
    change indicator k s j.val * w j.val = _
    simp [indicator,j.property,restrict]
  have hc := (Submodule.finrank_mono hh).trans (width_le _ _)
  refine (Nat.mul_le_mul_left 2 hc).trans (l.row_cost (t := t) hC ?_ (x := x) (p := p)
    (fun i j hj => mem_sampleRay.mp hj i))
  rintro _ ⟨w,_,rfl⟩ j hj
  exact mul_eq_zero_of_left (show indicator k s j = 0 by simp [indicator,s,hj]) _

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

noncomputable abbrev liftPlane (a : PlaneRows F₂ I) := fun r => extend ∘ a r

structure Sharp (a b : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (q : Axis → I → F₂) (t : Ext)
    : Prop extends Late (liftPlane a) (liftPlane b) (extend ∘ n) (rows (extend ∘ q)) t where
  good : Regular t
  distinct : Function.Injective (label a)

noncomputable abbrev sampleAt (a : PlaneRows F₂ I) (t : Ext) := moving (liftPlane a) t

def colAt (a : PlaneRows F₂ I) (i : Axis) (j : I) : Pair := fun r => a r i j

omit [Fintype I] [DecidableEq I] in
theorem sampleAt_eval (i : Axis) (j : I) : sampleAt a t i j = polybit (colAt a i j) t := rfl

variable (h : Sharp a b n q t) {X : Axis → Ext} {p : Axis}
include h

omit [DecidableEq I] in
theorem Sharp.pivot_ne {j} (hj : j ∈ sampleRay (sampleAt a t) p X) :
    sampleAt a t p j ≠ 0 := by
  obtain ⟨i,hi⟩ := h.covers h.regular h.seen j
  intro hz
  exact hi ((mem_sampleRay.mp hj i).trans (by rw [hz,mul_zero]))

omit [DecidableEq I] in
theorem Sharp.col_ne {j} (hj : j ∈ sampleRay (sampleAt a t) p X) :
    colAt a p j ≠ 0 := fun he => h.pivot_ne hj (by rw [sampleAt_eval,he];simp [polybit])

omit [DecidableEq I] in
theorem Sharp.col_inj : Set.InjOn (colAt a p) ↑(sampleRay (sampleAt a t) p X) := by
  intro i hi j hj he
  apply h.distinct
  funext r l
  have hh : colAt a l i = colAt a l j := by
    apply h.good.polybit_inj
    change sampleAt a t l i = sampleAt a t l j
    rw [mem_sampleRay.mp hi,mem_sampleRay.mp hj,sampleAt_eval p i,sampleAt_eval p j,he]
  exact congrFun hh r

omit [DecidableEq I] in
theorem Sharp.ray_size : (sampleRay (sampleAt a t) p X).card ≤ 3 := by
  have hh : (sampleRay (sampleAt a t) p X).image (colAt a p) ⊆ univ.erase 0 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨h.col_ne hi,mem_univ _⟩
  have he := card_le_card hh
  rw [card_image_of_injOn h.col_inj] at he
  exact he.trans (by decide)

omit [DecidableEq I] in
theorem Sharp.ray_long (hc : 2 ≤ (sampleRay (sampleAt a t) p X).card) :
    ∃ x : Vec, x p = 1 ∧ X = extend x := by
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hc
  have he := h.pivot_ne hi
  have hp := mul_right_cancel₀ he ((mem_sampleRay.mp hi p).symm.trans (one_mul _).symm)
  have hh (l) : ∃ v, X l = inc v := by
    rcases h.good.binary_ratio (h.col_ne hi) (h.col_ne hj) (mt (h.col_inj hi hj) hij)
      (u := colAt a l i) (v := colAt a l j) (r := X l)
      (mem_sampleRay.mp hi l) (mem_sampleRay.mp hj l) with hl|hl
    · exact ⟨0,hl.trans (map_zero _).symm⟩
    exact ⟨1,hl.trans (map_one _).symm⟩
  choose x hx using hh
  exact ⟨x,inc.injective ((hx _).symm.trans (hp.trans (map_one _).symm)),funext hx⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {k I : Type} [Field k] [CharP k 2] [Fintype I] {a b : PlaneRows k I}
    {n : Axis × Axis → I → k} {Q : Code k I} {t : k} (l : Late a b n Q t)
include l

omit l [CharP k 2] in
theorem transfer_one {m dm v w : Axis → I → k} {N : Code k I}
    (ht : ∀ x ∈ N, ∀ i j, (dm i * w j) ⬝ᵥ x = (m i * v j) ⬝ᵥ x)
    {u : I → k} (hu : u ∈ rows m) :
    ∃ du, ∀ z ∈ (N / rows m : Code k I), readout m v (u*z) = readout m w (du*z) := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  refine ⟨∑ i, c i • dm i,fun z hz => ?_⟩
  funext j l
  have he (i) : (m j * v l) ⬝ᵥ (m i * z) = (m j * w l) ⬝ᵥ (dm i * z) := by
    simpa [dotProduct,mul_comm,mul_left_comm,mul_assoc] using
      (ht _ (mem_rows_div.mp hz j) i l).symm
  simp [readout,Finset.sum_mul,he]

theorem Late.local_bound [Infinite k] [DecidableEq I] (C : Code k I)
    (hc : C ≤ multCode (moving a t) (rows n)) (s : Finset I)
    (hs : ∀ i ∉ s, ∀ x ∈ C, x i = 0) : finrank k C ≤ width (perp (rows n)) s := by
  let m := moving a t
  let N := rows n
  let M := rows m
  let D := N / M
  obtain ⟨u,hu,hn⟩ := (l.covers l.regular l.seen).everywhere
  obtain ⟨du,hd⟩ := transfer_one (l.tangent t).derivative hu
  obtain ⟨_,h1,h2,h3⟩ := l.equality
  let L := LinearMap.mulLeft k u
  let C' := D ⊓ C.comap L
  let F := (restrict k s).comp (LinearMap.mulLeft k du)
  let P := puncture (perp N) s
  have hh : C ≤ C'.map L := by
    intro x hx
    obtain ⟨z,hz,he⟩ := saturated hu hn (h2.trans h1.symm) _ (hc hx)
    exact ⟨z,⟨hz,Submodule.mem_comap.mpr (show u*z ∈ C by rwa [he])⟩,he⟩
  have hk : C' ⊓ (perp P).comap F = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro z hz h0
    have hz' (i) (hi : i ∉ s) : z i = 0 :=
      (mul_eq_zero.mp (hs i hi (L z) hz.2)).resolve_left (hn i)
    have hmem : u*z ∈ rows n := mem_div.mp hz.1 _ hu
    have hx : readout m (b 0) (u*z) = 0 := by
      rw [hd _ hz.1]
      funext i j
      have hy : m i * vanishing b t j ∈ perp N :=
        h3.le (Submodule.mul_mem_mul (row_mem _ i) (Submodule.mem_sup_left (row_mem _ j)))
      have ht : restrict k s (m i * vanishing b t j) ⬝ᵥ restrict k s (du*z) = 0 :=
        mem_perp.mp (show F z ∈ perp P from h0) _ ⟨_,hy,rfl⟩
      rw [restricted_dot,sum_subset (subset_univ _) (by intro i _ hi; simp [hz' i hi])] at ht
      exact ht
    have he := Submodule.disjoint_def.mp (disjoint_iff.mpr (l.kernel t)) _ hmem
      (LinearMap.mem_ker.mpr hx)
    exact funext fun j => (mul_eq_zero.mp (congrFun he j)).resolve_left (hn j)
  have he := map_dim C' ((perp P).mkQ.comp F)
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,hk,finrank_bot,Nat.add_zero] at he
  refine (Submodule.finrank_mono hh).trans ((Submodule.finrank_map_le _ _).trans ?_)
  rw [← he]
  have hl := (perp P).finrank_quotient_add_finrank
  rw [finrank_pi] at hl
  have := perp_dim P
  exact Submodule.finrank_le _ |>.trans (by change _ ≤ finrank k P; omega)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

noncomputable abbrev core (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (t : Ext) :=
  multCode (sampleAt a t) (rows (extend ∘ n))

open Classical in
noncomputable def inscope (C : Code Ext I) : Finset I := univ.filter (fun i => ∃ w ∈ C, w i ≠ 0)

omit [DecidableEq I] in
theorem mem_inscope {C : Code Ext I} {i} : i ∈ inscope C ↔ ∃ w ∈ C, w i ≠ 0 := by
  classical
  simp [inscope]

variable (h : Sharp a b n q t)
include h

theorem Sharp.selects (X : Axis → Ext) (p : Axis) :
    Preserves (core a n t) (indicator Ext (sampleRay (sampleAt a t) p X)) := by
  apply h.select
  intro i hi
  rw [mem_sampleRay] at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  let m := sampleAt a t
  refine ⟨m r - X r • m p,Submodule.sub_mem _ (row_mem _ _)
    (Submodule.smul_mem _ _ (row_mem _ _)),sub_ne_zero.mpr hr,?_⟩
  exact fun j hj => sub_eq_zero.mpr (mem_sampleRay.mp hj _)

theorem Sharp.presence {p : Axis} {X : Axis → Ext} {j} (hj : j ∈ inscope (core a n t))
    (hr : j ∈ sampleRay (sampleAt a t) p X) :
    2 ≤ (inscope (core a n t) ∩ sampleRay (sampleAt a t) p X).card := by
  obtain ⟨w,hw,hne⟩ := mem_inscope.mp hj
  let s := sampleRay (sampleAt a t) p X
  let v := indicator Ext s * w
  have hv : v ∈ core a n t := h.selects X p _ hw
  have hh : v ≠ 0 := fun he => hne (by simpa [v,s,indicator,hr] using congrFun he j)
  let C := Submodule.span Ext {v}
  have hc : C ≤ core a n t := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have he : finrank Ext C = 1 := finrank_span_singleton hh
  have hl := h.row_cost (t := t) (hc.trans (mul_div_le _ _))
    (s := inscope (core a n t) ∩ s) (x := X) (p := p) (by
      intro z hz i hi
      by_cases hj : i ∈ inscope (core a n t)
      · have ht : i ∉ s := fun hs => hi (mem_inter.mpr ⟨hj,hs⟩)
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
        simp [v,indicator,ht]
      exact not_not.mp fun ht => hj (mem_inscope.mpr ⟨_,hc hz,ht⟩))
    (fun i j hj => mem_sampleRay.mp (mem_inter.mp hj).2 i)
  rwa [he,mul_one] at hl

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable (h : Sharp a b n q t)
include h

theorem Sharp.no_two {w : I → Ext} {j} (hw : w j ≠ 0)
    (ho : ∀ r i, extend (a r i) ⬝ᵥ w = 0) {s : Finset I}
    (hs : ∀ i ∉ s, w i = 0) : 3 ≤ s.card := by
  by_contra! hh
  have hj : j ∈ s := not_not.mp fun ht => hw (hs _ ht)
  let t' := s.erase j
  have ht : t'.card ≤ 1 := by rw [show t' = _ from rfl,card_erase_of_mem hj];omega
  have he (r i) : extend (a r i) j * w j + ∑ l ∈ t', extend (a r i) l * w l = 0 := by
    rw [add_sum_erase _ (fun l => extend (a r i) l * w l) hj,sum_subset (subset_univ _) (by intro i _ hi; simp [hs i hi])]
    exact ho r i
  obtain ⟨r,i,hi⟩ := h.seen j
  change extend (a r i) j ≠ 0 at hi
  by_cases hn : t'.Nonempty
  · obtain ⟨l,hl⟩ := card_eq_one.mp (le_antisymm ht (card_pos.mpr hn))
    have hjl : l ≠ j := (mem_erase.mp (show l ∈ s.erase j by change l ∈ t';simp [hl])).1
    have hh (r i) : extend (a r i) j * w j = extend (a r i) l * w l := by
      have := he r i
      rw [hl,sum_singleton] at this
      exact CharTwo.add_eq_zero.mp this
    have hv : w l ≠ 0 := fun hz => mul_ne_zero hi hw ((hh r i).trans (mul_eq_zero_of_right _ hz))
    apply hjl
    apply h.distinct
    funext u p
    have hu := hh u p
    change a u p l = a u p j
    rcases bits (a u p j) with he|he <;> rcases bits (a u p l) with hl|hl <;>
      simp only [extend,Function.comp_apply,he,hl,map_zero,map_one,one_mul,zero_mul] at hu ⊢
    all_goals first | exact absurd hu.symm hv | exact absurd hu hw
  have := he r i
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,add_zero] at this
  exact mul_ne_zero hi hw this

theorem Sharp.full_row {p : Axis} {X : Axis → Ext} {j} (hj : j ∈ inscope (core a n t))
    (hr : j ∈ sampleRay (sampleAt a t) p X) {v} (hv : v ∈ rows (extend ∘ q)) (hne : v j ≠ 0) :
    let s := sampleRay (sampleAt a t) p X
    s.card = 3 ∧ ∀ i ∈ s, v i ≠ 0 ∧ i ∈ inscope (core a n t) := by
  intro s
  obtain ⟨w,hw,hj'⟩ := mem_inscope.mp hj
  let z := indicator Ext s * w
  have hz : z ∈ core a n t := h.selects X p _ hw
  have hn : z ∈ rows (extend ∘ n) := mul_div_le _ _ hz
  classical
  let u := s.filter (fun i => v i * z i ≠ 0)
  have he : 3 ≤ u.card := by
    apply h.no_two (w := v*z) (j := j) (by simp [z,indicator,show j ∈ s from hr,hj',hne])
    · intro r i
      have hh := dot_zero_rows (h.rel r i _ hv) hn
      simpa [dotProduct,mul_assoc,liftPlane] using hh
    intro i hi
    by_cases h : i ∈ s
    · exact not_not.mp fun ht => hi (mem_filter.mpr ⟨h,ht⟩)
    simp [z,indicator,h]
  have hu : u = s := eq_of_subset_of_card_le (filter_subset _ _) (h.ray_size.trans he)
  rw [hu] at he
  refine ⟨le_antisymm h.ray_size he,fun i hi => ?_⟩
  have hm := mul_ne_zero_iff.mp (mem_filter.mp (hu.symm ▸ hi : i ∈ u)).2
  exact ⟨hm.1,mem_inscope.mpr ⟨_,hz,hm.2⟩⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

def longRow (a : PlaneRows F₂ I) (x : Vec) : Finset I :=
  univ.filter (fun j => ∃ z, label a j = simpleLabel z x)

omit [DecidableEq I] in
theorem in_longRow {x : Vec} {j} :
    j ∈ longRow a x ↔ ∃ z, label a j = simpleLabel z x := by simp [longRow]

omit [DecidableEq I] in
theorem Regular.row_eq (ht : Regular t) (a : PlaneRows F₂ I) {x : Vec} {p : Axis}
    (hp : x p = 1) : longRow a x = sampleRay (sampleAt a t) p (extend x) := by
  ext j
  rw [mem_sampleRay,in_longRow]
  constructor
  · rintro ⟨z,hz⟩ i
    have hh (r i) : a r i j = z r * x i := congrFun (congrFun hz r) i
    simp [sampleAt_eval,polybit,colAt,hh,hp,extend,inc]
    ring
  intro hh
  refine ⟨colAt a p j,?_⟩
  funext r i
  have he : colAt a i j = x i • colAt a p j := by
    apply ht.polybit_inj
    dsimp only
    rw [← sampleAt_eval,hh,sampleAt_eval]
    simp [polybit,extend,inc]
    ring
  exact (congrFun he _).trans (mul_comm _ _)

variable (h : Sharp a b n q t)
include h

theorem Sharp.has_row {j} (hj : j ∈ inscope (core a n t)) :
    ∃ x : Vec, x ≠ 0 ∧ j ∈ longRow a x := by
  obtain ⟨p,hp⟩ := h.covers h.regular h.seen j
  let m := sampleAt a t
  let X := fun i => m i j / m p j
  have hr : j ∈ sampleRay m p X := mem_sampleRay.mpr (fun _ => (div_mul_cancel₀ _ hp).symm)
  have hc := (h.presence hj hr).trans (card_le_card inter_subset_right)
  obtain ⟨x,hp,he⟩ := h.ray_long hc
  rw [he] at hr
  exact ⟨x,fun hz => one_ne_zero (hp.symm.trans (congrFun hz _)),by rwa [h.good.row_eq _ hp]⟩

omit [DecidableEq I] in
theorem Sharp.row_unique {j x y} (hx : j ∈ longRow a x) (hy : j ∈ longRow a y) :
    x = y := by
  obtain ⟨u,hu⟩ := in_longRow.mp hx
  obtain ⟨v,hv⟩ := in_longRow.mp hy
  obtain ⟨r,p,hp⟩ := h.seen j
  have h1 (i) : a r i j = u r * x i := congrFun (congrFun hu r) i
  have h2 (i) : a r i j = v r * y i := congrFun (congrFun hv r) i
  have hn : a r p j ≠ 0 := fun he => hp (by simp [liftPlane,extend,he])
  have hu' := (bits (u r)).resolve_left fun he => hn (by rw [h1,he,zero_mul])
  have hv' := (bits (v r)).resolve_left fun he => hn (by rw [h2,he,zero_mul])
  exact funext fun i => by simpa [hu',hv'] using (h1 i).symm.trans (h2 i)

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}

noncomputable def privateRows (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂)
    (t : Ext) (s : Finset I) :=
  univ.filter (fun x : Vec => x ≠ 0 ∧ ((inscope (core a n t) ∩ s) ∩ longRow a x).Nonempty)

theorem mem_privateRows {s : Finset I} {x} :
    x ∈ privateRows a n t s ↔ x ≠ 0 ∧ ∃ j ∈ s, j ∈ inscope (core a n t) ∧ j ∈ longRow a x := by
  simp only [privateRows,mem_filter,mem_univ,true_and]
  unfold Finset.Nonempty
  simp only [mem_inter]
  grind

omit [DecidableEq I] in
theorem width_zero_off {s : Finset I} {C : Code Ext I} (hs : ∀ i ∈ s, i ∉ inscope C) :
    width C s = 0 := by
  rw [width,Submodule.finrank_eq_zero]
  apply eq_bot_iff.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact show restrict Ext s w = 0 from funext fun i => not_not.mp fun ht =>
    hs i.val i.property (mem_inscope.mpr ⟨w,hw,ht⟩)

variable (h : Sharp a b n q t)
include h

theorem Sharp.private_rank (s : Finset I) :
    width (core a n t) s ≤ (privateRows a n t s).card := by
  let C := core a n t
  have hh (X : Finset Vec) (hs : ∀ x ∈ X, x ≠ 0) : width C (X.biUnion (longRow a)) ≤ X.card := by
    induction X using Finset.induction_on with
    | empty => simp [width_zero_off (s := (∅ : Finset I)) (C := C) (by simp)]
    | @insert x X hx ih =>
      have hn := hs x (mem_insert_self _ _)
      obtain ⟨p,hp⟩ := Function.ne_iff.mp hn
      have hp := (bits _).resolve_left hp
      have ht : width C (longRow a x) ≤ 1 := by
        rw [h.good.row_eq _ hp]
        have hl := h.sampleRay_width (extend x) p
        have hu := h.ray_size (X := extend x) (p := p)
        change 2 * width C (sampleRay (sampleAt a t) p (extend x)) ≤ (sampleRay (sampleAt a t) p (extend x)).card at hl
        omega
      rw [biUnion_insert,card_insert_of_notMem hx,add_comm]
      exact (width_union _ _ _).trans (Nat.add_le_add ht (ih (fun _ h => hs _ (mem_insert_of_mem h))))
  let X := privateRows a n t s
  let u := X.biUnion (longRow a)
  have he : width C (s \ u) = 0 := by
    apply width_zero_off
    intro i hi hj
    obtain ⟨x,hx,hx'⟩ := h.has_row hj
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨x,
      mem_privateRows.mpr ⟨hx,i,(mem_sdiff.mp hi).1,hj,hx'⟩,hx'⟩)
  have ht := hh X fun _ hx => (mem_privateRows.mp hx).1
  have hsub : s ⊆ u ∪ (s \ u) := by intro i hi; simp [hi]
  exact (width_mono C hsub).trans ((width_union _ _ _).trans (by rw [he,add_zero];exact ht))

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable (h : Sharp a b n q t)
include h

theorem Sharp.five : 5 ≤ (privateRows a n t univ).card := by
  have he : finrank Ext (core a n t) = 5 := h.equality.2.2.1
  simpa only [width_univ,he] using h.private_rank univ

theorem Sharp.balance (s : Finset I) (P : Code F₂ I) (hp : P ≤ perp (rows n))
    (hs : ∀ i ∉ s, ∀ w ∈ P, w i = 0) :
    finrank F₂ P ≤ 4 + (privateRows a n t s).card := by
  let C := core a n t
  let N := rows (extend ∘ n)
  have he : finrank Ext C = 5 := h.equality.2.2.1
  have hn : finrank Ext N = 9 := h.first_dim
  have hd : finrank Ext (perp N) = 9 := by
    have := perp_dim N
    have := h.size
    omega
  have hh : over P ≤ perp N ⊓ LinearMap.ker (restrict Ext sᶜ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    constructor
    · apply mem_perp.mpr
      intro y hy
      rw [dotProduct_comm]
      apply dot_zero_rows _ hy
      intro p
      have h0 := mem_perp.mp (hp x.property) _ (row_mem n p)
      rw [dotProduct_comm] at h0
      change extend x.val ⬝ᵥ extend (n p) = 0
      rw [extend,extend,← RingHom.map_dotProduct,h0,map_zero]
    · apply LinearMap.mem_ker.mpr
      exact funext fun i => by
        change extend x.val i.val = 0
        simp [extend,hs i.val (mem_compl.mp i.property) _ x.property]
  have hl := h.local_bound (C ⊓ LinearMap.ker (restrict Ext s)) inf_le_left sᶜ (by
    intro i hi x hx
    exact congrFun (show restrict Ext s x = 0 from hx.2) ⟨i,by simpa using hi⟩)
  have hu := Submodule.finrank_mono hh
  rw [over_dim] at hu
  have h1 := map_dim (perp N) (restrict Ext sᶜ)
  have h2 := map_dim C (restrict Ext s)
  have h3 := h.private_rank s
  change width C s ≤ _ at h3
  change _ ≤ width (perp N) sᶜ at hl
  unfold width puncture at hl h3
  omega

end Lemmata.MatmulRank23.Binary.Code
