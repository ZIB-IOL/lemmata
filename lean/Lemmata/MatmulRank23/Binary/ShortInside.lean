module

public import Lemmata.MatmulRank23.Binary.BranchSplit
public import Lemmata.MatmulRank23.Binary.TwoCases

@[expose] public section

/-!
# From a wide thirteen to physical positions

The two rotations exclude the independent configuration under the nine-position bound. A
shared row is handled by the support of a single relation.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

open TensorRank

namespace Branch

variable (h : Branch d a b c s)
variable (g : Branch d c a b (coreSet d a s)ᶜ)
include h g

theorem split_tip (r) : ∃ j ∈ tipSet d c (coreSet d a s)ᶜ r, j ∉ s := by
  obtain ⟨⟨i,hi,hi'⟩,k,hk,hk'⟩ := h.tip_divides g r
  have hik : i ≠ k := fun he => tip_disjoint hk' (arm_or_joint (he ▸ hi'))
  have ht : tipSet d a s r = {i,k} := (eq_of_subset_of_card_le
    (show {i,k} ⊆ tipSet d a s r from insert_subset hi (singleton_subset_iff.mpr hk))
    (by rw [h.tip_card,card_pair hik])).symm
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((tipSet d c (coreSet d a s)ᶜ r).erase k).card by
    rw [card_erase_of_mem hk',g.tip_card];decide)
  obtain ⟨hjk,hj⟩ := mem_erase.mp hj
  refine ⟨j,hj,?_⟩
  intro hs
  rw [h.parts] at hs
  have he (t) (hv : j ∈ tipSet d a s t) : False := by
    have hu := (h.tip_cases g hv).resolve_left (fun h => tip_disjoint hj (arm_or_joint h))
    rw [← g.tip_unique hj hu,ht] at hv
    have := (mem_insert.mp hv).resolve_right (fun hh => hjk (mem_singleton.mp hh))
    exact tip_disjoint hj (arm_or_joint (this.symm ▸ hi'))
  exact (mem_union.mp ((mem_union.mp hs).resolve_left (mem_compl.mp (mem_tip_iff.mp hj).1))).elim (he _) (he _)

end Branch

abbrev Site := Fin 22

structure Crossed (d : Bool) (a b c : Labels) (s : Positions) (R : Label)
    (i j k : Fin 2 → Site) : Prop extends Branch d a b c s where
  line : R ≠ 0
  shape : inTwo (bitLabel 4) (bitLabel 16) R
  mono : ∀ l ∈ jointSet d a s, label (trim d b) l = 0 ∨ label (trim d b) l = R
  different : ∀ r, i r ≠ j r
  pair : ∀ r, armSet d a s r = {i r,j r}
  diag : ∀ r t, armBit d b t (i r) = if r = t then 1 else 0
  inner : ∀ r, inTwo (bitLabel 4) (bitLabel 16) (label (trim d b) (j r))
  end_mem : ∀ r, k r ∈ tipSet d a s r
  end_inner : ∀ r, inTwo (bitLabel 4) (bitLabel 16) (label (trim d b) (k r))

theorem crossed_of_branch (h : HasBranch) (hn : ¬ShortNine) :
    ∃ d a b c s R i j k, Crossed d a b c s R i j k := by
  obtain ⟨d,a,b,c,s,h⟩ := h
  obtain ⟨b',c',H,G⟩ := h.rotate hn
  obtain ⟨a',b'',U,V⟩ := G.rotate hn
  have hs := U.joint_away V
  rw [compl_compl] at hs
  obtain ⟨R,hr,hl⟩ := V.overlap_line H hs
  choose i j hd hp hi hj using U.split_arm V
  choose k hk he using U.split_tip V
  refine ⟨_,_,_,_,_,R,i,j,k,V,hr,?_,hl,hd,hp,?_,fun r => U.outside _ (hj r),hk,fun r => U.outside _ (he r)⟩
  · by_contra ht
    have he (l) (hh : l ∈ jointSet d b'' (coreSet d c' (coreSet d a s)ᶜ)ᶜ) : label (trim d c') l = 0 :=
      (hl l hh).resolve_right (fun hz => ht (hz ▸ U.outside l (mem_compl.mp (U.joint_away V hh))))
    have hm := V.scheme.cycle.cycle.trim_zero he
    rw [V.joint_card] at hm
    omega
  intro r t
  by_cases ht : r = t
  · subst t
    exact ((bits _).resolve_left (mem_tip_iff.mp (hi r)).2.2).trans (ite_eq_left rfl).symm
  rw [ite_eq_right ht,alt_of_ne (Ne.symm ht)]
  exact U.tip_alt (hi r)

namespace Crossed
variable {R : Label} {i j k : Fin 2 → Site} (h : Crossed d a b c s R i j k)
include h

theorem arm_mem (r) : j r ∈ armSet d a s r := by rw [h.pair];simp

theorem read_arm (r : Fin 2) (t l m : Axis) :
    coord d b t l (i r) * coord d c 0 m (i r) +
    coord d b t l (j r) * coord d c 0 m (j r) +
    ∑ p ∈ jointSet d a s, coord d b t l p * coord d c 0 m p =
      if r.succ = l ∧ t = m then 1 else 0 := by
  let D := armSet d a s r ∪ jointSet d a s
  have he (p) : p ∈ D ↔ midBit d a r p ≠ 0 := by
    constructor
    · intro hp
      rcases mem_union.mp hp with hi|hi
      · exact (mem_arm_iff.mp hi).2.1
      exact (mem_joint_iff.mp hi).2 r
    intro ht
    have hs : p ∈ s := not_not.mp fun hn => ht ((h.fork.off r).1 p hn)
    by_cases hz : midBit d a (alt r) p = 0
    · exact mem_union_left _ (mem_arm_iff.mpr ⟨hs,ht,hz⟩)
    apply mem_union_right
    apply mem_joint_iff.mpr
    refine ⟨hs,fun u => ?_⟩
    by_cases hu : u = r
    · subst u;exact ht
    rw [alt_of_ne hu];exact hz
  have hh : ∑ p ∈ D, coord d b t l p * coord d c 0 m p =
      (midBit d a r * coord d b t l) ⬝ᵥ coord d c 0 m := by
    unfold dotProduct
    rw [← sum_subset (subset_univ D) (by intro p _ hp; simp [not_not.mp (mt (he p).mpr hp)])]
    exact sum_congr rfl fun p hp => by simp [(bits _).resolve_left ((he p).mp hp)]
  have hd : Disjoint (armSet d a s r) (jointSet d a s) := by
    exact disjoint_left.mpr fun _ hp hq => (mem_joint_iff.mp hq).2 _ (mem_arm_iff.mp hp).2.2
  rw [show D = _ from rfl,sum_union hd,h.pair,sum_pair (h.different r)] at hh
  rw [hh]
  simpa only [midBit,table,Prod.mk.injEq,true_and] using h.scheme r.succ l 0 t (0,m)

theorem diag_read (r : Fin 2) (m) : coord d c 0 m (i r) = if r.succ = m then 1 else 0 := by
  have ht (p) (hp : p ∈ jointSet d a s) : coord d b r.succ r.succ p = 0 := by
    rcases h.mono p hp with hh|hh
    · exact congrFun (congrFun hh r) r.succ
    exact (congrFun (congrFun hh r) r.succ).trans ((axes_iff.mp h.shape r).2)
  have he := h.read_arm r r.succ r.succ m
  have hi : coord d b r.succ r.succ (i r) = 1 := (h.diag r r).trans (ite_eq_left rfl)
  have hj : coord d b r.succ r.succ (j r) = 0 := (axes_iff.mp (h.inner r) r).2
  rw [sum_eq_zero (fun p hp => by rw [ht p hp,zero_mul]),hi,hj] at he
  simpa using he

theorem compare (r t : Fin 2) (u l : Axis) :
    coord d b u l (j r) * coord d c 0 0 (j r) + (if t.succ = l ∧ u = 0 then 1 else 0) =
    coord d b u l (j t) * coord d c 0 0 (j t) + (if r.succ = l ∧ u = 0 then 1 else 0) := by
  have he (v) := h.read_arm v u l 0
  simp only [h.diag_read,Fin.succ_ne_zero,ite_false,mul_zero,zero_add] at he
  rw [← he r,← he t,add_left_comm]

theorem active_arm : ∃ r, coord d c 0 0 (j r) = 1 := by
  by_contra! hh
  have hz (r) := (bits _).resolve_right (hh r)
  have := h.compare 0 1 0 1
  simp [hz] at this

theorem activation (r : Fin 2) (hr : coord d c 0 0 (j r) = 1) :
    R (alt r) r.succ = 1 ∧ R r (alt r).succ = 0 := by
  let f := coord d b (alt r).succ r.succ
  let g := coord d b r.succ (alt r).succ
  let l := coord d c 0
  have aux {w : Word} (hw : ∀ p ∈ jointSet d a s, w p = 0)
      (hm : ∀ m : Axis, m ≠ r.succ →
        w (j r) * l m (j r) + ∑ p ∈ jointSet d a s, w p * l m p =
          if (alt r).succ = m then 1 else 0) : False := by
    have hh (m : Axis) (hn : m ≠ r.succ) := hm m hn
    have hs (m) : ∑ p ∈ jointSet d a s, w p * l m p = 0 := sum_eq_zero fun p hp => by rw [hw p hp,zero_mul]
    simp only [hs,add_zero] at hh
    have hz := hh 0 (Fin.succ_ne_zero _).symm
    rw [show l 0 (j r) = 1 from hr,mul_one,ite_eq_right (Fin.succ_ne_zero _)] at hz
    have := hh (alt r).succ (fun he => alt_ne r (Fin.succ_inj.mp he))
    simp [hz] at this
  have hf (m : Axis) (hn : m ≠ r.succ) :
      f (j r) * l m (j r) + ∑ p ∈ jointSet d a s, f p * l m p =
        if (alt r).succ = m then 1 else 0 := by
    have he := h.read_arm r (alt r).succ r.succ m
    rw [h.diag_read,ite_eq_right (Ne.symm hn),mul_zero,zero_add] at he
    simpa [f,l] using he
  have h1 : R (alt r) r.succ = 1 := by
    apply (bits _).resolve_left
    intro hz
    apply aux (w := f) _ hf
    intro p hp
    change label (trim d b) p (alt r) r.succ = 0
    rcases h.mono p hp with hh|hh <;> simp [hh,hz]
  refine ⟨h1,(bits _).resolve_right fun h2 => ?_⟩
  apply aux (w := f+g)
  · intro p hp
    change label (trim d b) p (alt r) r.succ + label (trim d b) p r (alt r).succ = 0
    rcases h.mono p hp with hh|hh <;> simp [hh,h1,h2,CharTwo.add_self_eq_zero]
  intro m hn
  have he : g (j r) * l m (j r) + ∑ p ∈ jointSet d a s, g p * l m p = 0 := by
    have hh := h.read_arm r r.succ (alt r).succ m
    rw [h.diag_read,ite_eq_right (Ne.symm hn),mul_zero,zero_add] at hh
    simpa [g,l,Ne.symm (alt_ne r)] using hh
  simp only [Pi.add_apply,add_mul,sum_add_distrib]
  rw [add_add_add_comm,hf m hn,he,add_zero]

theorem arm_zero (r : Fin 2) (hr : coord d c 0 0 (j r) = 1) :
    label (trim d b) (j r) = 0 := by
  have ht : coord d c 0 0 (j (alt r)) = 0 := by
    apply (bits _).resolve_right
    intro ht
    have := (h.activation (alt r) ht).1
    rw [alt_alt,(h.activation r hr).2] at this
    exact zero_ne_one this
  funext u l
  have hh := h.compare r (alt r) u.succ l
  rw [hr,ht,mul_one,mul_zero,ite_eq_right (fun he => u.succ_ne_zero he.2),
    ite_eq_right (fun he => u.succ_ne_zero he.2),add_zero,add_zero] at hh
  exact hh

omit h in
theorem axis_line (r : Fin 2) (R Z : Label)
    (hs : inTwo (bitLabel 4) (bitLabel 16) R)
    (hz : inTwo (bitLabel 4) (bitLabel 16) Z)
    (hr : R (alt r) r.succ = 1 ∧ R r (alt r).succ = 0)
    (ht : Z r (alt r).succ = 0) : Z = 0 ∨ Z = R := by
  fin_cases r <;> rcases hs with rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr rfl | exact absurd hr (by decide) |
      exact absurd ht (by decide)

theorem impossible (hn : ¬ShortNine) : False := by
  obtain ⟨r,hr⟩ := h.active_arm
  have hk := h.pure_tip hn (h.end_mem r) r.succ (alt r).succ
    (fun hh => alt_ne r (Fin.succ_inj.mp hh).symm)
  have he := axis_line r R _ h.shape (h.end_inner r) (h.activation r hr) hk
  let J := jointSet d a s
  have hu : insert (k r) (insert (j r) J) ⊆ zone (trim d b) R := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_zone.mpr he
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_zone.mpr (.inl (h.arm_zero r hr))
    exact mem_zone.mpr (h.mono _ ht)
  have hj : j r ∉ J := fun ht => (mem_joint_iff.mp ht).2 _ (mem_arm_iff.mp (h.arm_mem r)).2.2
  have ht : k r ∉ insert (j r) J := by
    intro hh
    apply Branch.tip_disjoint (h.end_mem r)
    rcases mem_insert.mp hh with he|he
    · rw [he];exact Branch.arm_or_joint (h.arm_mem r)
    rw [core_eq];exact mem_union_right _ he
  have hh := (card_le_card hu).trans (h.scheme.cycle.cycle.zone_trim h.line).1
  rw [card_insert_of_notMem ht,card_insert_of_notMem hj,show J.card = 5 from h.joint_card] at hh
  omega

end Crossed

theorem branch_forces_nine (h : HasBranch) : ShortNine := by
  by_contra hn
  obtain ⟨_,_,_,_,_,_,_,_,_,H⟩ := crossed_of_branch h hn
  exact H.impossible hn

theorem IndependentAxes.nine (h : Oriented d a b c) (hb : NineBound)
    (hi : IndependentAxes d a b c u p s) (hp : u p = 1) : ShortNine := by
  by_contra hn
  obtain ⟨y,z,e,hy,hz,hd,hf⟩ := hi
  have H := ((h.change (dual_base hp)).change (liftShort_dual (dual_rule hy hz hd))).turn e
  apply hn
  apply branch_forces_nine
  refine ⟨_,_,_,_,s,H.make_branch hb hn hf.exactSize ?_⟩
  rw [trim_change,trim_liftShort,trim_base]
  exact hf.outside

theorem Oriented.ten_full (h : Oriented d a b c) (hb : NineBound) (hn : ¬ShortNine)
    (hp : u p = 1) (hs : s.card ≤ 10) (hw : width (plane (projected d a u p)) sᶜ ≤ 3) :
    9 ≤ width (rows (table d c)) s := by
  by_contra! hh
  obtain ⟨l,r,hr,v,hv,he⟩ := (h.slice hp).triple_jet hw hh
  rw [show column (table d c) l = lost (!d) c l from funext (column_lost d c l)] at he
  have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
  have hl : l ≠ 0 := fun h => one_ne_zero (hr.symm.trans (congrFun h r))
  have := card_le_card hv
  have hc : v.card = 9 := by
    by_contra hh
    have := (h.cycle.cycle.global hb).lost_positive d hu (s := v) (by omega)
    have := (h.cycle.global hb).lost_positive (!d) hl (s := v) (by omega)
    omega
  have hz : width (rows (lost d b u)) v = 0 := by omega
  have ht := lost_zero_width.mp hz
  have H := h.coincident hp hl hc.ge ht (lost_zero_width.mp (by omega))
    (eq_of_subset_of_card_le ht ((h.cycle.cycle.global hb _ ⟨d,u,hu,rfl⟩).trans hc.ge))
  exact hn ⟨_,_,_,_,_,_,_,h,hp,hc,hz,H.2.le⟩

theorem Oriented.ten_repeat (h : Oriented d a b c) (hb : NineBound) (hn : ¬ShortNine)
    (hp : u p = 1) (hs : s.card ≤ 10) (hw : width (plane (projected d a u p)) sᶜ ≤ 3)
    {v : Vec} (hv : v ≠ 0) : 2 ≤ width (rows (lost (!d) a v)) sᶜ := by
  have := h.no_repeat hs (h.ten_full hb hn hp hs hw) hv
  have := line_width (!d) a hv sᶜ
  omega

theorem Oriented.max_exterior (h : Oriented d a b c) (hn : ¬ShortNine)
    (hp : u p = 1) (hs : s.card = 13) (e : Exterior (lost d b u) s) :
    Stable (onSet (lost d b u) s) (perp (rows (onSet (table d c) s))) := by
  have hw : width (rows (lost d b u)) sᶜ = 0 := by
    rw [width,← rows_onSet,Submodule.finrank_eq_zero]
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact funext fun j => e.off _ (mem_compl.mp j.property) k
  have he : s.card ≤ width (plane (projected d a u p)) s + 9 := by
    by_contra! hh
    exact hn ⟨_,_,_,_,_,_,sᶜ,h,hp,by rw [card_compl,Fintype.card_fin,hs],hw,
      by rw [compl_compl];omega⟩
  exact (e.tight (h.slice hp) (h.pivot hp) he).2.2.perp_stable

structure SharedRow (d : Bool) (a b c : Labels) (s : Positions) : Prop where
  scheme : Oriented d a b c
  nine : NineBound
  size : s.card = 13
  outside : EquationsOn (trim d a) s (bitLabel 4) (bitLabel 2)

theorem SharedAxis.standard (h : Oriented d a b c) (hb : NineBound) (hp : u p = 1)
    (hs : s.card = 13) (he : SharedAxis d a u p s) : ∃ a b c, SharedRow d a b c s := by
  obtain ⟨y,l,m,hy,hl,hm,hd,h1⟩ := he
  obtain ⟨z,hz,hzy⟩ : ∃ z : Pair, z ≠ 0 ∧ y ≠ z :=
    (by decide : ∀ y : Pair, ∃ z : Pair, z ≠ 0 ∧ y ≠ z) y
  obtain ⟨e,hl',hm'⟩ := long_basis hl hm hd
  have H := ((h.change (dual_base hp)).change (liftShort_dual (dual_rule hy hz hzy))).turn e
  refine ⟨_,_,_,H,hb,hs,?_⟩
  rw [trim_change,trim_liftShort,trim_base]
  have hh := (h1.acted (dualTwo y z)).frame e
  have h2 (i) : dualTwo y z i ⬝ᵥ y = if i = 0 then 1 else 0 := dual_rule hy hz hzy i 0
  rw [rowAct_simple,rowAct_simple,inFrame_simple,inFrame_simple,← hl',← hm',funext h2] at hh
  convert hh using 1
  all_goals funext i j; simp only [simpleLabel,Basis.equivFun_self];fin_cases i <;> fin_cases j <;> decide

theorem row_shape {R : Label} : inTwo (bitLabel 4) (bitLabel 2) R ↔ R 0 0 = 0 ∧ R 1 = 0 := by
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> decide
  rintro ⟨hz,hr⟩
  have he : R = R 0 2 • bitLabel 4 + R 0 1 • bitLabel 2 := by
    funext r j
    fin_cases r <;> fin_cases j <;> simp [bitLabel,hz,hr]
  rw [he]
  exact inTwo_add_smul _ _ _ _

namespace SharedRow

variable (h : SharedRow d a b c s)
include h

theorem off (i) (hi : i ∉ s) : coord d a 1 0 i = 0 ∧ point (coord d a 2) i = 0 :=
  row_shape.mp (h.outside _ hi)

theorem moving : s = movingSet (!d) a (basisVec 2) := by
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    rw [mem_movingSet,← row_lost] at hi
    exact not_not.mp fun ht => hi (h.off i ht).2
  rw [moving_eq,card_compl,Fintype.card_fin,h.size]
  have ht : (silent a (rulingSpace (!d) (basisVec 2))).card ≤ 9 :=
    h.scheme.global h.nine _ ⟨_,_,basisVec_ne _,rfl⟩
  omega

theorem exterior : Exterior (coord d a 2) s := by
  rw [h.moving,moving_eq,row_lost]
  exact ruling_exterior _ _ _

theorem cell_bound (hn : ¬ShortNine) {v : Positions} (hv : v ⊆ s)
    (i) (he : ∀ j ∈ v, point (coord d a 2) j = point (coord d a 2) i ∧ coord d a 1 0 j = coord d a 1 0 i) :
    v.card ≤ 2 := by
  by_contra! hh
  let t := s \ v
  have ht : t.card ≤ 10 := by
    rw [show t = _ from rfl,card_sdiff_of_subset hv,h.size];omega
  have hw : width (plane (projected d a (basisVec 0) 0)) tᶜ ≤ 3 := by
    rw [trim_eq]
    apply h.outside.three (Z := label (trim d a) i)
    intro j hj hj'
    obtain ⟨hl,hr⟩ := he j (not_not.mp fun ht => hj' (mem_sdiff.mpr ⟨hj,ht⟩))
    apply row_shape.mpr
    change coord d a 1 0 j + coord d a 1 0 i = 0 ∧ point (coord d a 2) j + point (coord d a 2) i = 0
    rw [hr,hl,CharTwo.add_self_eq_zero,ZModModule.add_self];simp
  have hl := h.scheme.ten_repeat h.nine hn (basisVec_pivot 0) ht hw (basisVec_ne 2)
  rw [← row_lost] at hl
  have hu : width (rows (coord d a 2)) tᶜ ≤ 1 := by
    let m : Unit → Vec := fun _ => point (coord d a 2) i
    refine le_trans (width_by_columns _ _ (D := rows m) ?_) ((rows_card m).trans (by simp))
    intro j hj
    change point (coord d a 2) j ∈ rows m
    by_cases hs : j ∈ s
    · rw [(he j (not_not.mp fun ht => mem_compl.mp hj (mem_sdiff.mpr ⟨hs,ht⟩))).1]
      exact row_mem m ()
    rw [(h.off j hs).2];exact zero_mem _
  omega

theorem stable (hn : ¬ShortNine) :
    Stable (onSet (coord d a 2) s) (perp (rows (onSet (table d c) s))) := by
  have he := h.exterior
  rw [row_lost] at he ⊢
  have hh := h.scheme.exchange.max_exterior hn (basisVec_pivot 2) h.size he
  rwa [rows_onSet,rows_table,← rows_onSet] at hh

theorem distinct (x) : DistinctOn (onSet (table d c) s) (group (onSet (coord d a 2) s) x) := by
  have hh := h.scheme.exchange.exterior_unique (basisVec_ne 2)
    (by rw [h.size];exact h.nine) h.moving x
  rw [← row_lost] at hh
  intro i hi j hj he
  apply hh i hi j hj
  rintro ⟨r,l⟩
  cases d <;> exact he (l,r)

theorem relation {r : Axis} (hr : r ≠ 0) {j : Axis} (hoff : SupportedOn s (coord d a r j)) (k) :
    restrict F₂ s (coord d a r j) * restrict F₂ s (zeroColumn d b k) ∈ perp (rows (onSet (table d c) s)) := by
  intro z hz
  change z ⬝ᵥ _ = 0
  rw [dotProduct_comm]
  apply dot_zero_rows _ hz
  intro p
  rw [onSet,Function.comp_apply,restricted_triple hoff]
  exact (h.scheme r 0 j k p).trans (ite_eq_right (fun he => hr he.1))

theorem vanish (hn : ¬ShortNine) (k) (i : s) : zeroColumn d b k i = 0 := by
  let x := point (coord d a 2) i
  let X := onSet (coord d a 2) s
  let y := restrict F₂ s (coord d a 1 0)
  let q := restrict F₂ s (zeroColumn d b k)
  obtain ⟨j,hj⟩ := h.exterior.cover i
  have hj : X j i = 1 := (bits _).resolve_left hj
  let v := if y i = 1 then y else X j + y
  have he : v i = 1 := by rcases bits (y i) with h1|h1 <;> simp [v,h1,hj]
  have hw : v * q ∈ perp (rows (onSet (table d c) s)) := by
    have hu : y * q ∈ perp (rows (onSet (table d c) s)) :=
      h.relation (by decide : (1 : Axis) ≠ 0) (fun l hl => (h.off l hl).1) _
    unfold v
    split
    · exact hu
    rw [add_mul]
    exact Submodule.add_mem _ (h.relation (by decide : (2 : Axis) ≠ 0)
      (fun l hl => h.exterior.off _ hl j) k) hu
  let w := mask (group X x) (v*q)
  have ht : support w ⊆ group X x := by
    intro l hl
    by_contra hh
    exact mem_support.mp hl (by simp [w,mask,hh])
  have hc : (support w).card ≤ 2 := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply h.cell_bound hn (fun l hl => by obtain ⟨z,_,rfl⟩ := mem_image.mp hl;exact z.property) i
    intro l hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    have hx : point X z = point X i := mem_group.mp (ht hz)
    refine ⟨hx,?_⟩
    change y z = y i
    have h1 : v z ≠ 0 := by
      intro hu
      exact mem_support.mp hz (by simp [w,mask,hu])
    have h2 : X j z = 1 := (congrFun hx j).trans hj
    rcases bits (y i) with hy|hy <;> rcases bits (y z) with hy'|hy' <;>
      simp [v,hy,hy',h2,CharTwo.add_self_eq_zero] at h1 ⊢
  have hz : w = 0 := no_tiny (h.scheme.table_cover s) (h.distinct x)
    ((h.stable hn).localize x hw) ht hc
  change q i = 0
  simpa only [w,mask,mem_group.mpr (show point X i = x from rfl),ite_true,Pi.mul_apply,he,one_mul,
    Pi.zero_apply] using congrFun hz i

theorem short : ShortNine := by
  by_contra hn
  have hw := (h.scheme.cycle.cycle.global h.nine).lost_positive d (basisVec_ne 0)
    (s := s) (by rw [h.size];decide)
  rw [zero_eq,width,← rows_onSet] at hw
  have he : rows (onSet (zeroColumn d b) s) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact funext (h.vanish hn k)
  rw [he,finrank_bot] at hw
  exact lt_irrefl _ hw

end SharedRow

theorem WideThirteen.short (hw : WideThirteen) (hb : NineBound) : ShortNine := by
  obtain ⟨d,a,b,c,u,p,T,s,H,he⟩ := hw
  rcases H.wide_shape he with hs|hi
  · obtain ⟨_,_,_,hh⟩ := hs.standard H.scheme hb H.pivot H.size
    exact hh.short
  exact hi.nine H.scheme hb H.pivot

theorem rank_iff_ten_or_nine :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔ HasTen ∨ (NineBound ∧ ShortNine) := by
  constructor
  · rw [rank_iff_two_cases]
    rintro (ht|⟨hb,hw⟩)
    · exact .inl ht
    exact .inr ⟨hb,hw.short hb⟩
  rintro (ht|⟨_,d,a,b,c,u,p,t,h,_⟩)
  · exact rank_iff_two_cases.mpr (.inl ht)
  apply (Tensor.rank_le_iff _ _).mpr
  apply (rankLE_iff_decomposes 3 22).mpr
  cases d
  · exact ⟨a,b,c,h.reverse⟩
  exact ⟨a,c,b,h.direct⟩

/-- Before normalizing the pivot, the silent set has at least nine positions and the
projected width on its complement is three. -/
structure ShortInside (d : Bool) (a b c : Labels) (u : Vec) (p : Axis) (s : Positions) : Prop where
  scheme : Oriented d a b c
  pivot : u p = 1
  physical : s = silent b (rulingSpace d u)
  many : 9 ≤ s.card
  width_eq : width (plane (projected d a u p)) sᶜ = 3

theorem rank_iff_inside :
    Tensor.rank (matmulTensor 3) ≤ 22 ↔ ∃ d a b c u p s, ShortInside d a b c u p s := by
  constructor
  · rw [rank_iff_ten_or_nine]
    rintro (⟨d,a,b,c,u,p,T,s,h,he,_⟩|⟨hb,d,a,b,c,u,p,t,h,hp,ht,hw,hh⟩)
    · refine ⟨_,_,_,_,_,_,_,h.scheme,h.pivot,rfl,(by rw [he];decide),?_⟩
      have e := ruling_exterior d u b
      have hc := e.cost (h.scheme.slice h.pivot) (h.scheme.pivot h.pivot)
      rw [card_compl,Fintype.card_fin,he] at hc
      have := h.scheme.width_floor h.pivot (h.scheme.global h.bound)
        (s := (silent b (rulingSpace d u))ᶜ) (by rw [card_compl,Fintype.card_fin,he];decide)
      omega
    have hu : u ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h p))
    have hc := h.cycle.cycle.global hb _ ⟨d,u,hu,rfl⟩
    refine ⟨_,_,_,_,_,_,t,h,hp,eq_of_subset_of_card_le (lost_zero_width.mp hw) (hc.trans ht.ge),ht.ge,?_⟩
    have := h.width_floor hp (h.global fun h => h.block_thirteen) (s := tᶜ)
      (by rw [card_compl,Fintype.card_fin,ht];decide)
    omega
  rintro ⟨d,a,b,c,u,p,s,h⟩
  apply (Tensor.rank_le_iff _ _).mpr
  apply (rankLE_iff_decomposes 3 22).mpr
  cases d
  · exact ⟨a,b,c,h.scheme.reverse⟩
  exact ⟨a,c,b,h.scheme.direct⟩

end Lemmata.MatmulRank23.Binary
