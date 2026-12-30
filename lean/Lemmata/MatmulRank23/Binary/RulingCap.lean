module

public import Lemmata.MatmulRank23.Binary.LineProjection
public import Lemmata.MatmulRank23.Binary.PrivateEvaluation
public import Lemmata.MatmulRank23.Binary.PencilFloor
public import Lemmata.MatmulRank23.Binary.TriangleBound
public import Lemmata.MatmulRank23.Binary.TightTriple
public import Lemmata.MatmulRank23.Binary.PencilTen

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] {q : Axis → I → F₂} {D : Code F₂ I}

theorem Covers.near (h : Covers q) (hl : finrank F₂ (rows q * D) ≤ finrank F₂ D + 1) :
    ∃ B : Code F₂ I, B ≤ rows q * D ∧ Stable q B ∧
      finrank F₂ D ≤ finrank F₂ (D ⊓ B : Code F₂ I) + 1 ∨
      Stable q (rows q * D) := by
  by_cases hh : Stable q (rows q * D)
  · exact ⟨D,.inr hh⟩
  obtain ⟨r,h1,h2,he⟩ := crossing_cut h hl hh
  let B := (cutCode D r ⊔ cutCode D (1-r) : Code F₂ I)
  have hs : Stable q B := by
    intro i w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    rw [mul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h1 _ _ hx)) (Submodule.mem_sup_right (h2 _ _ hy))
  have hb : B ≤ D := sup_le inf_le_left inf_le_left
  have ht : rows q * B ≤ B := mul_rows_le hs
  have heq := h.equal (Submodule.finrank_mono ht)
  refine ⟨B,.inl ⟨heq.ge.trans (prod_mono le_rfl hb),hs,?_⟩⟩
  rw [inf_eq_right.mpr hb]
  have hi : cutCode D r ⊓ cutCode D (1-r) = ⊥ := by
    rw [← disjoint_iff,Submodule.disjoint_def]
    intro w hw hw'
    have h0 := (mem_cutCode.mp hw').2
    rw [sub_mul,one_mul,(mem_cutCode.mp hw).2,sub_self] at h0
    exact h0.symm
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (cutCode D r) (cutCode D (1-r))
  rw [hi,finrank_bot,add_zero] at hh
  unfold B
  omega

variable [DecidableEq I]

theorem Stable.targets (h : Stable q (rows q * D)) {w} (hw : w ∈ D) {x : Vec} (hx : x ≠ 0) :
    mask (group q x) w ∈ rows q * D := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
  have hp := (bits _).resolve_left hp
  have hh := h.localize x (Submodule.mul_mem_mul (row_mem q p) hw)
  have he : mask (group q x) (q p * w) = mask (group q x) w := by
    funext j
    by_cases hj : j ∈ group q x
    · have hq : q p j = 1 := (congrFun (mem_group.mp hj) p).trans hp
      simp [mask,hj,hq]
    simp [mask,hj]
  rwa [he] at hh

omit [DecidableEq I] in
theorem codim_one_sum {B : Code F₂ I}
    (hd : finrank F₂ D ≤ finrank F₂ (D ⊓ B : Code F₂ I) + 1)
    {u v} (hu : u ∈ D) (hv : v ∈ D) (hun : u ∉ B) (hvn : v ∉ B) : u+v ∈ B := by
  let C := (D ⊓ B : Code F₂ I)
  have hh : C ⊔ Submodule.span F₂ {u} = D := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)))
    have := Submodule.finrank_lt_finrank_of_lt
      (show C < C ⊔ Submodule.span F₂ {u} from lt_of_le_not_ge le_sup_left
        (fun h => hun (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).2))
    unfold C at *
    omega
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp (hh.ge hv)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases bits c with hc|hc
  · rw [hc,zero_smul,add_zero] at he
    exact absurd (he ▸ hw.2) hvn
  rw [← he,hc,one_smul,add_left_comm,ZModModule.add_self,add_zero]
  exact hw.2

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {t : Ext}
variable {w : I → F₂} {i : Axis} {x : Vec}

def Exposure (a : PlaneRows F₂ I) (n : Axis × Axis → I → F₂) (q : Axis → I → F₂) (i : Axis) :=
  let s := (zeroAt a i)ᶜ
  ∃ D : Code F₂ s, puncture (rows q) s ≤ D ∧ 4 ≤ finrank F₂ D ∧
    finrank F₂ (rows (onSet (arg a i) s) * D) + 9 ≤ s.card ∧
    rows (onSet (arg a i) s) * D ≤ perp (puncture (rows n) s)

theorem quiet_of_restrict {s : Finset I} (hs : s = (zeroAt a i)ᶜ)
    (h : ∀ x : Vec, x ≠ 0 → mask (group (onSet (arg a i) s) x) (restrict F₂ s w) ∈
      perp (puncture (rows n) s)) : Quiet a n w i := by
  intro x hx y hy
  have he : mask (group (onSet (arg a i) s) x) (restrict F₂ s w) =
      restrict F₂ s (mask (group (arg a i) x) w) := by
    funext j
    have hu : j ∈ group (onSet (arg a i) s) x ↔ j.val ∈ group (arg a i) x :=
      mem_group.trans (mem_group (q := arg a i) (j := j.val)).symm
    by_cases hj : j.val ∈ group (arg a i) x <;> simp only [restrict,LinearMap.coe_mk,
      AddHom.coe_mk,mask,hu,hj,↓reduceIte]
  have hz := mem_perp.mp (h x hx) _ ⟨y,hy,rfl⟩
  rw [he,restricted_dot] at hz
  change y ⬝ᵥ mask (group (arg a i) x) w = 0
  rw [dotProduct,← sum_subset (subset_univ s) _]
  · exact hz
  intro j _ hj
  rw [hs,notMem_compl] at hj
  have hu : j ∉ group (arg a i) x := fun hh =>
    hx ((mem_group.mp hh).symm.trans (mem_group.mp hj))
  simp [mask,hu]

theorem calm_of_exposure (hc : Fintype.card I = 18) (he : ∀ i, Exposure a n q i) : Calm a n q := by
  intro i
  let s := (zeroAt a i)ᶜ
  let m := onSet (arg a i) s
  obtain ⟨D,hd,hl,hu,ho⟩ := he i
  have hm : Covers m := by
    intro j
    have hn : point (arg a i) j.val ≠ 0 := fun h =>
      mem_compl.mp j.property (mem_group.mpr h)
    exact Function.ne_iff.mp hn
  let R := rows m * D
  have hr : finrank F₂ R + 9 ≤ s.card := hu
  have hg : finrank F₂ D ≤ finrank F₂ R := hm.product D
  have hs : s.card + (zeroAt a i).card = 18 := by rw [← hc];exact card_compl_add_card _
  have hf (hh : Stable m R) (w) (hw : w ∈ rows q) : Quiet a n w i :=
    quiet_of_restrict rfl fun _ hx => ho (hh.targets (hd ⟨w,hw,rfl⟩) hx)
  refine ⟨by omega,fun h => hf ?_,?_⟩
  · have hh : finrank F₂ R ≤ finrank F₂ D := by omega
    have hr : R = D := hm.equal hh
    rw [hr]
    exact fun i _ hx => hm.split hh i hx
  intro hh w hw v hv hn hv'
  obtain ⟨B,hB|hB⟩ := hm.near (D := D) (by change finrank F₂ R ≤ _;omega)
  · obtain ⟨hb,hst,hb'⟩ := hB
    have hi (z) (hz : restrict F₂ s z ∈ B) : Quiet a n z i :=
      quiet_of_restrict rfl (fun x _ => ho (hb (hst.localize x hz)))
    apply hi
    rw [map_add]
    exact codim_one_sum hb' (hd ⟨w,hw,rfl⟩) (hd ⟨v,hv,rfl⟩)
      (mt (hi w) hn) (mt (hi v) hv')
  exact absurd (hf hB _ hw) hn

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}

structure FourRuling (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (o : Positions) : Prop where
  scheme : Oriented d a b c
  pivot : u p = 1
  off : ∀ j ∉ o, ∀ r i, projected d a u p r i j = 0
  card : o.card = 18

namespace FourRuling

variable (h : FourRuling d a b c u p o)
include h

theorem outer : o = exterior d a u p := by
  have he : exterior d a u p ⊆ o := by
    intro j hj
    obtain ⟨r,i,hi⟩ := (mem_filter.mp hj).2
    exact not_not.mp fun ht => hi (h.off j ht r i)
  apply (eq_of_subset_of_card_le he _).symm
  have := (h.scheme.delete h.pivot).2
  rw [card_compl,Fintype.card_fin] at this
  have := h.card
  omega

theorem optimize : ∃ a' b' c', FourRuling d a' b' c' u p o ∧
    ∀ x y z, FourRuling d x y z u p o → (movingSet d b' u).card ≤ (movingSet d y u).card := by
  classical
  let P (m : ℕ) := ∃ x y z, FourRuling d x y z u p o ∧ (movingSet d y u).card = m
  have he : ∃ m, P m := ⟨_,a,b,c,h,rfl⟩
  obtain ⟨a',b',c',hc,hm⟩ := Nat.find_spec he
  exact ⟨a',b',c',hc,fun x y z hh => hm.le.trans (Nat.find_min' he ⟨x,y,z,hh,rfl⟩)⟩

theorem two : finrank F₂ (rows (onSet (lost d b u) o)) = 2 := by
  rw [rows_onSet]
  have hh := h.scheme.delete h.pivot
  rw [← h.outer] at hh
  have hu := (h.scheme.pivot h.pivot).varying o
  have he := card_compl_add_card o
  rw [Fintype.card_fin,h.card] at he
  change width _ _ = _
  omega

theorem minimum (w) (hw : w ∈ rows (onSet (lost d b u) o)) (hn : w ≠ 0) : 4 ≤ (support w).card := by
  let t := (support w)ᶜ
  let D := rows (onSet (lost d b u) o)
  have he : width D t < 2 := by
    have hu : w ∈ shorten D t :=
      mem_shorten.mpr ⟨hw,fun j hj => by simpa [t] using hj⟩
    have hl := Submodule.finrank_eq_zero.not.mpr (show shorten D t ≠ ⊥ by
      intro hz
      exact hn (by simpa [hz] using hu))
    have hh : width D t + finrank F₂ (shorten D t) = 2 := (map_dim D _).trans h.two
    omega
  unfold D at he
  rw [rows_onSet] at he
  have hu : u ≠ 0 := fun he => one_ne_zero (h.pivot.symm.trans (congrFun he _))
  have hh := (h.scheme.cycle.cycle.global (fun h => h.pencil_eight)).shortening hu
    (d := d) ((width_image _ o t).trans (show _ ≤ 1 by omega))
  rw [card_image_of_injective _ Subtype.val_injective,show t = _ from rfl,card_compl,Fintype.card_coe,h.card] at hh
  omega

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
namespace FourRuling
variable (h : FourRuling d a b c u p o)
include h

theorem distinct (hs : Stage 2) : Function.Injective (label (planeOn (projected d a u p) o)) := by
  intro i j he
  by_contra hn
  let m := projected d a u p
  let x := label m i.val
  have hx : x ≠ 0 := by
    have hi : i.val ∈ exterior d a u p := h.outer.le i.property
    obtain ⟨r,k,hk⟩ := (mem_filter.mp hi).2
    exact fun e => hk (congrFun (congrFun e r) k)
  have hh : insert i.val (insert j.val oᶜ) ⊆ zone m x := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_zone.mpr (.inr rfl)
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_zone.mpr (.inr he.symm)
    exact mem_zone.mpr (.inl (funext fun r => funext (h.off k (mem_compl.mp hk) r)))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [mt Subtype.ext hn,i.property]),
    card_insert_of_notMem (by simp [j.property]),card_compl,Fintype.card_fin,h.card] at ht
  exact PointCut.no_two hs ⟨h.scheme,h.pivot,hx,by change _ ≤ (zone m x).card + 2;omega⟩

theorem neat (hs : Stage 2) (hm : ∀ x y z, FourRuling d x y z u p o →
    (movingSet d b u).card ≤ (movingSet d y u).card) :
    Neat (planeOn (projected d a u p) o) (planeOn (shortSide d b p) o)
      (onSet (table d c) o) (onSet (lost d b u) o) := by
  refine ⟨?_,(Fintype.card_coe _).trans h.card,h.two,h.distinct hs,h.scheme.table_cover _,?_,h.minimum⟩
  · rw [h.outer]
    exact h.scheme.quotient h.pivot
  intro i j hi he hc
  by_contra hn
  have hij := mt Subtype.ext hn
  have h' := h.scheme.flip hij (table_eq d (fun _ => hc _))
  have hl := hm _ _ _ ⟨h',h.pivot,?_,h.card⟩
  · exact (moving_drop (i := i.val) (j := j.val) (d := d) (b := b) (u := u) he.symm
      (fun e => hi (he.trans e))).not_ge hl
  intro k hk r l
  have hki : k ≠ i.val := fun e => hk (e.symm ▸ i.property)
  exact (congrFun (congrFun (projected_other d a u p hki j.val) r) l).trans (h.off k hk r l)

theorem many (H : Neat (planeOn (projected d a u p) o) (planeOn (shortSide d b p) o)
      (onSet (table d c) o) (onSet (lost d b u) o)) :
    11 ≤ (lit (onSet (lost d b u) o)).card := by
  let t := lit (onSet (lost d b u) o)
  let N := rows (table d c)
  have hn : 5 ≤ width (rows (onSet (table d c) o)) t := by
    have hh : width N (oᶜ ∪ t.image Subtype.val) = 9 := by
      apply (h.scheme.pivot h.pivot).full_on
      intro i hi j
      simp only [mem_union,mem_compl,not_or,not_not] at hi
      exact not_not.mp fun ht => hi.2 (mem_image.mpr
        ⟨⟨i,hi.1⟩,mem_filter.mpr ⟨mem_univ _,j,ht⟩,rfl⟩)
    have hu := width_union N oᶜ (t.image Subtype.val)
    have hl := width_le_card N oᶜ
    rw [card_compl,Fintype.card_fin,h.card] at hl
    have := width_image N o t
    rw [rows_onSet]
    change 5 ≤ width (puncture N o) t
    omega
  let P := plane (planeOn (projected d a u p) o) * rows (onSet (lost d b u) o)
  have hp : 6 ≤ width P t := H.relation_floor.trans_eq (width_exact (by
    intro x hx hh
    exact funext fun i => by
      by_cases hi : i ∈ t
      · exact hh _ hi
      exact relations_off hi x hx)).symm
  apply (Nat.add_le_add hp hn).trans
  apply width_orthogonal
  intro x hx y hy
  rw [sum_subset (subset_univ _) (by intro i _ hi; simp [show x i = 0 from relations_off hi x hx])]
  exact H.orth hx _ hy

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
variable {v : Vec} {s : Positions} {r : Axis}

theorem Oriented.extra_pencil (h : Oriented d a b c) (hv : v r = 1)
    (_hu : u p = 1) (hs : ∀ j ∉ s, ∀ k, lost d a v k j = u k * lost d a v p j)
    (hh : ∃ j ∈ s, Code.point (lost d b u) j ≠ 0) :
    7 ≤ width (rows (table d b)) s := by
  let N := rows (table d b)
  let Q := rows (lost d b u)
  have he := h.cycle.pivot hv
  let z := coord d c r
  let q := lost d a v
  let n := table d b
  have hd (i j : Axis × Axis) : (z i.1 * q i.2) ⬝ᵥ n j = if i = j then 1 else 0 :=
    he i.1 i.2 j
  have hn : finrank F₂ N = 9 := dual_dim (l := fun i : Axis × Axis => z i.1 * q i.2) hd
  have hl : shorten N s ≤ Q := by
    intro w hw
    obtain ⟨hw,h0⟩ := mem_shorten.mp hw
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp hw
    let x := ∑ i, f i • n i
    have hh (i k) : f (i,k) = f (i,p) * u k := by
      rw [← dual_eval (l := fun i : Axis × Axis => z i.1 * q i.2) hd f (i,k),
        ← dual_eval (l := fun i : Axis × Axis => z i.1 * q i.2) hd f (i,p)]
      change (z i * q k) ⬝ᵥ x = ((z i * q p) ⬝ᵥ x) * u k
      rw [dotProduct,dotProduct,Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ s
      · simp [show x j = 0 from h0 _ hj]
      simp only [Pi.mul_apply,show q k j = _ from hs _ hj k]
      ring
    have hc : x = ∑ i, f (i,p) • lost d b u i := by
      unfold x
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      unfold lost
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro j _
      rw [hh i j,mul_smul]
      rfl
    change x ∈ Q
    rw [hc]
    exact Submodule.sum_mem _ (fun j _ => Q.smul_mem _ (row_mem _ j))
  obtain ⟨j,hj,hj'⟩ := hh
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hj'
  have ht : shorten N s < Q := lt_of_le_not_ge hl (fun hc =>
    hi ((mem_shorten.mp (hc (row_mem (lost d b u) i))).2 _ hj))
  have hm := (Submodule.finrank_lt_finrank_of_lt ht).trans_le (rows_card _)
  change finrank F₂ (shorten N s) < 3 at hm
  have hu : width N s + finrank F₂ (shorten N s) = 9 := (map_dim N _).trans hn
  change 7 ≤ width N s
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
variable {v : Vec} {s : Positions} {r : Axis}

def through (d : Bool) (a : Labels) (u : Vec) (p : Axis) (v : Vec) :=
  univ.filter (fun j => ∃ r, label (projected d a u p) j r ⬝ᵥ v ≠ 0)

theorem through_eval (d : Bool) (a : Labels) (u : Vec) (p : Axis) (v : Vec) (j r) :
    label (projected d a u p) j r ⬝ᵥ v =
      lost d a v (p.succAbove r) j + u (p.succAbove r) * lost d a v p j := by
  simp [label,projected,lost,Finset.sum_apply,dotProduct,mul_add,mul_sum,mul_comm,mul_left_comm,sum_add_distrib]

theorem through_off (hu : u p = 1) {j} (hj : j ∉ through d a u p v) (k) :
    lost d a v k j = u k * lost d a v p j := by
  by_cases hh : k = p
  · rw [hh,hu,one_mul]
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hh
  exact CharTwo.add_eq_zero.mp (not_not.mp fun ht => hj (mem_filter.mpr
    ⟨mem_univ _,r,by rwa [through_eval]⟩))

theorem through_support (hu : u p = 1) (hv : v ≠ 0) :
    ∃ T ≤ rulingSpace d v, 2 ≤ dim T ∧ (silent a T)ᶜ = through d a u p v := by
  let s := through d a u p v
  let T := rulingSpace d v ⊓ K a sᶜ
  have he : width (rows (lost d a v)) sᶜ ≤ 1 := by
    let x := Code.restrict F₂ sᶜ (lost d a v p)
    have hl : puncture (rows (lost d a v)) sᶜ ≤ Submodule.span F₂ {x} := by
      rw [← rows_onSet]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨u i,funext fun j =>
        (through_off hu (mem_compl.mp j.property) i).symm⟩
    refine (Submodule.finrank_mono hl).trans ?_
    by_cases hx : x = 0
    · rw [hx,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton hx).le
  have hl : width (rows (lost d a v)) sᶜ + dim T = 3 := line_width d _ hv _
  refine ⟨T,inf_le_left,by omega,?_⟩
  apply le_antisymm
  · intro j hj
    exact not_not.mp fun ht => mem_compl.mp hj (((subset_silent _ _).trans (silent_anti inf_le_right)) (mem_compl.mpr ht))
  intro j hj
  obtain ⟨r,hr⟩ := (mem_filter.mp hj).2
  apply mem_compl.mpr
  intro hn
  let x : Vec := Pi.single (p.succAbove r) 1 + u (p.succAbove r) • Pi.single p 1
  have hx (k) : encode a (lineMap d v x) k = label (projected d a u p) k r ⬝ᵥ v := by
    rw [through_eval,line_eval]
    simp [x,Finset.sum_apply,Pi.single_apply,add_mul,ite_mul,mul_ite,sum_add_distrib]
  have ht : lineMap d v x ∈ T := by
    refine ⟨LinearMap.mem_range_self _ _,mem_K.mpr ?_⟩
    intro k hk
    change encode a (lineMap d v x) k = 0
    rw [hx]
    exact not_not.mp fun he => mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,r,he⟩)
  exact hr ((hx _).symm.trans (mem_silent.mp hn _ ht))

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
variable {v : Vec} {s : Positions} {r : Axis}

theorem Oriented.width_floor (h : Oriented d a b c) (hu : u p = 1)
    {k m : ℕ} (hf : BlockFloor a k m)
    (hs : 22 < s.card + m) : 6 < width (plane (projected d a u p)) s + k := by
  have hn : u ≠ 0 := fun e => one_ne_zero (hu.symm.trans (congrFun e _))
  have hr := line_rank d hn hn
  let B := block d (lineMap d u u)
  have he := testing_dim a s B
  have ht := block_dim d (lineMap d u u)
  rw [hr] at ht
  change _ = dim (block d (lineMap d u u)) at he
  unfold B at he
  rw [h.plane_testing hu hn] at he
  by_contra! hh
  have hc : k ≤ dim (B ⊓ K a s) := by
    unfold B
    unfold width at hh
    omega
  have := hf _ _ hr _ inf_le_left hc
  have hee := card_le_card ((subset_silent a s).trans (silent_anti (show B ⊓ K a s ≤ K a s from inf_le_right)))
  unfold B at hee
  omega

theorem Oriented.through_bound (h : Oriented d a b c) (hu : u p = 1) (hv : v ≠ 0)
    (hs : Stage 2) (hh : (through d a u p v).card ≤ 9) :
    ∀ j ∈ through d a u p v, Code.point (lost d b u) j = 0 := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  have hr := (bits _).resolve_left hr
  obtain ⟨T,ht,hd,he⟩ := through_support (a := a) (d := d) hu hv
  have hl := h.cycle.pencil_width hr ht
  dsimp only at hl
  rw [he] at hl
  have hp := h.cycle.pencil_eight hv ht hd
  rw [← he] at hh
  have h8 : 8 ≤ (silent a T)ᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  rw [he] at h8 hh
  by_contra! hn
  have he := h.extra_pencil hr hu (fun _ hj => through_off hu hj) hn
  have h9 := h.cycle.width_two hr h8
  have h9 := h.cycle.width_floor hr (h.cycle.global hs.floor) (s := through d a u p v) (by omega)
  omega

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
namespace FourRuling
variable (h : FourRuling d a b c u p o)
include h

theorem plenty (hs : Stage 2) (hm : 11 ≤ (lit (onSet (lost d b u) o)).card) :
    Plenty (planeOn (projected d a u p) o) (onSet (lost d b u) o) := by
  refine ⟨hm,?_⟩
  intro s _ D hd he
  have hp := perp_dim D
  rw [Fintype.card_fin] at hp
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.finrank_eq_zero.not.mp (show finrank F₂ (perp D) ≠ 0 by omega))
  let t := through d a u p v
  have ht : t ⊆ o := by
    intro j hj
    obtain ⟨r,hr⟩ := (mem_filter.mp hj).2
    exact not_not.mp fun ht => hr (by simp [dotProduct,label,h.off j ht])
  have hu : Disjoint t (s.image Subtype.val) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    obtain ⟨r,hr⟩ := (mem_filter.mp hj).2
    exact hr (hv _ (mem_copies.mp (he (labels_mem hi)) r))
  have hl := card_le_card (union_subset ht (show s.image Subtype.val ⊆ o by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.property))
  rw [card_union_of_disjoint hu,card_image_of_injective _ Subtype.val_injective,h.card] at hl
  obtain ⟨T,hT,hD,hE⟩ := through_support (a := a) (d := d) h.pivot hn
  have hh := h.scheme.cycle.pencil_eight hn hT hD
  have hc : 8 ≤ t.card := by
    unfold t
    rw [← hE,card_compl,Fintype.card_fin]
    omega
  by_contra! h9
  have hz := h.scheme.through_bound h.pivot hn hs (show t.card ≤ 9 by omega)
  let A := lit (onSet (lost d b u) o)
  have heq : Disjoint t (A.image Subtype.val) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    obtain ⟨r,hr⟩ := (mem_filter.mp hi).2
    exact hr (congrFun (hz i.val hj) r)
  have hb := card_le_card (union_subset ht (show A.image Subtype.val ⊆ o by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.property))
  rw [card_union_of_disjoint heq,card_image_of_injective _ Subtype.val_injective,h.card] at hb
  unfold A at hb
  omega

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
variable {v : Vec} {r : Axis}


theorem lift_pair_zero (hu : u p = 1) (z : Pair) : liftPair u p z ⬝ᵥ u = 0 := by
  rw [dotProduct,Fin.sum_univ_succAbove _ p]
  simp [liftPair,hu,CharTwo.add_self_eq_zero]

theorem Oriented.inside_plane (h : Oriented d a b c) (hv : v r = 1) (hz : v ⬝ᵥ u = 0) :
    rows (lost d b u) ≤ plane (projected (!d) b v r) := by
  have hn : v ≠ 0 := fun e => one_ne_zero (hv.symm.trans (congrFun e _))
  rw [← h.exchange.plane_code hv hn,← line_code]
  apply Submodule.map_mono
  rintro _ ⟨x,rfl⟩
  rw [line_block hn]
  intro k
  have he (j) : view (!d) (lineMap d u x) j k = u j * x k := by
    have hi : view (!d) (lineMap d u x) j k = view d (lineMap d u x) k j := by cases d <;> rfl
    rw [hi,view_lineMap]
    exact mul_comm _ _
  simp only [he,← mul_assoc,← Finset.sum_mul]
  exact mul_eq_zero_of_left hz _

theorem turn_table (d : Bool) (c : Labels) : rows (table (!d) c) = rows (table d c) := by
  have he (d : Bool) : rows (table (!d) c) ≤ rows (table d c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    cases d <;> exact row_mem _ (j,i)
  exact le_antisymm (he d) (by simpa using he (!d))

theorem arg_lost (d : Bool) (a : Labels) (u : Vec) (p i : Axis) (o : Positions) :
    arg (planeOn (projected d a u p) o) i = onSet (lost (!d) a (liftPair u p (dir i))) o := by
  funext k j
  change _ = lost (!d) a (liftPair u p (dir i)) k j.val
  rw [lost_project]
  rfl

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}
namespace FourRuling
variable (h : FourRuling d a b c u p o)
include h

theorem exposure (hs : Stage 2) (hf : Globally (fun a => BlockFloor a 3 10)) (i : Axis) :
    Exposure (planeOn (projected d a u p) o) (onSet (table d c) o) (onSet (lost d b u) o) i := by
  let v := liftPair u p (dir i)
  have hv : v ≠ 0 := liftPair_ne _ _ (dir_ne i)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  have hr := (bits _).resolve_left hr
  let m := lost (!d) a v
  let N := rows (table d c)
  let s := (zeroAt (planeOn (projected d a u p) o) i)ᶜ
  let M := onSet m o
  have he : arg (planeOn (projected d a u p) o) i = M := arg_lost _ _ _ _ _ _
  have h0 (j) (hj : j ∉ o) (l) : m l j = 0 := by
    unfold m v
    rw [lost_project]
    simp [h.off j hj]
  have h1 (j : o) (hj : j ∉ s) (l) : M l j = 0 := by
    have hu : j ∈ zeroAt (planeOn (projected d a u p) o) i := not_not.mp (mt mem_compl.mpr hj)
    unfold zeroAt at hu
    rw [he] at hu
    exact congrFun (mem_group.mp hu) l
  let D := plane (projected (!d) b v r)
  have hm : movingSet (!d) a v ⊆ s.image Subtype.val := by
    intro j hj
    have hn := mem_movingSet.mp hj
    have hj' : j ∈ o := not_not.mp fun ht => hn (funext (h0 _ ht))
    exact mem_image.mpr ⟨⟨j,hj'⟩,not_not.mp (fun hn' => hn (funext (h1 ⟨j,hj'⟩ hn'))),rfl⟩
  have hh : 13 ≤ (s.image Subtype.val).card := by
    have hl := h.scheme.global hs.physical _ (show Ruling (rulingSpace (!d) v) from ⟨_,_,hv,rfl⟩)
    have := card_le_card hm
    rw [moving_eq,card_compl,Fintype.card_fin] at this
    omega
  have hw : 4 ≤ width (puncture D o) s := by
    refine le_trans ?_ (width_image D o s)
    have := h.scheme.exchange.width_floor hr (h.scheme.exchange.global hf)
      (s := s.image Subtype.val) (by omega)
    change 4 ≤ width (plane (projected (!d) b v r)) _
    omega
  have H := h.scheme.exchange
  have hp := ((H.pivot hr).restrict_to h0).restrict_to h1
  have hn := hp.dim
  rw [rows_onSet,rows_onSet,turn_table] at hn
  have ho : rows (onSet M s) * puncture (puncture D o) s ≤ perp (puncture (puncture N o) s) := by
    apply mul_rows_le
    rintro j _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change Code.restrict F₂ s (Code.restrict F₂ o y) ⬝ᵥ
      (Code.restrict F₂ s (M j) * Code.restrict F₂ s (Code.restrict F₂ o x)) = 0
    rw [dotProduct_comm,restricted_triple (fun k hk => h1 k hk j)]
    change (Code.restrict F₂ o (m j) * Code.restrict F₂ o x) ⬝ᵥ Code.restrict F₂ o y = 0
    rw [restricted_triple (fun k hk => h0 k hk j),mul_comm,dotProduct_comm]
    have hu := (H.slice hr).orthogonal
    rw [turn_table] at hu
    exact hu (Submodule.mul_mem_mul hx (row_mem m j)) _ hy
  refine ⟨puncture (puncture D o) s,?_,hw,?_,?_⟩
  · rw [rows_onSet]
    exact Submodule.map_mono (Submodule.map_mono (h.scheme.inside_plane hr (lift_pair_zero h.pivot _)))
  · change finrank F₂ (rows (onSet (arg (planeOn (projected d a u p) o) i) s) * puncture (puncture D o) s) + 9 ≤ s.card
    rw [he]
    have hdim := perp_dim (puncture (puncture N o) s)
    rw [Fintype.card_coe] at hdim
    exact (Nat.add_le_add (Submodule.finrank_mono ho) hn.ge).trans_eq hdim
  change rows (onSet _ s) * _ ≤ _
  rw [he,rows_onSet (table d c)]
  exact ho

end FourRuling

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {o : Positions}

/-- With four labels in the ruling, optimize by flips. Three binary
arguments then require incompatible numbers of vanishing evaluations. -/
theorem FourRuling.impossible (h : FourRuling d a b c u p o)
    (hs : Stage 2) (hf : Globally (fun a => BlockFloor a 3 10)) : False := by
  obtain ⟨_,_,_,h,hm⟩ := h.optimize
  have H := h.neat hs hm
  exact H.impossible (h.plenty hs (h.many H)) (calm_of_exposure H.size (h.exposure hs hf))

theorem Oriented.silent_le_three (h : Oriented d a b c)
    (hs : Stage 2) (hf : Globally (fun a => BlockFloor a 3 10))
    {x : Test} (hx : rk x = 1) : (silent a (block d x)).card ≤ 3 := by
  obtain ⟨u,v,p,hp,hv,he⟩ := block_line d hx
  rw [he]
  have hl : silent a (block d (lineMap d u v)) ⊆ (exterior d a u p)ᶜ := by
    intro l hl
    apply mem_compl.mpr
    intro ho
    obtain ⟨r,i,hi⟩ := (mem_filter.mp ho).2
    rw [← plane_eval] at hi
    exact hi (mem_silent.mp hl _ (plane_mem hv hp _ _))
  have hu := (h.delete hp).2
  have hh := card_compl_add_card (exterior d a u p)
  rw [Fintype.card_fin] at hh
  have := card_le_card hl
  by_contra! hh'
  exact FourRuling.impossible (o := exterior d a u p)
    ⟨h,hp,fun _ hj => projected_zero hj,by omega⟩ hs hf

theorem Stage.middle (hs : Stage 2) (hf : Globally (fun a => BlockFloor a 3 10)) :
    Globally Middle := by
  intro a b c h
  refine ⟨?_,hs.capacity h,(hs.floor h).capacity (by decide) (by decide)⟩
  intro d x hx s hs' hr
  have he : K a s = block d x := by
    apply Submodule.eq_of_le_of_finrank_le hs'
    change dim _ ≤ dim _
    have := block_dim d x
    have := K_dim a s
    omega
  have hh := card_le_card (subset_silent a s)
  rw [he] at hh
  cases d
  · exact hh.trans (h.backward.silent_le_three hs hf hx)
  · exact hh.trans (h.orient.silent_le_three hs hf hx)

end Lemmata.MatmulRank23.Binary
