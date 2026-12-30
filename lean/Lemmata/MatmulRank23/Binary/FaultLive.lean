module

public import Lemmata.MatmulRank23.Binary.TripodLoose

@[expose] public section

/-!
# Minimizing the exceptional support

Choose a smallest exceptional support among configurations with two tight tests. On it, the
transverse input column is a fixed vector times the unique output relation.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r : Vec} {g : ↥s → F₂}

/-- Keep the preceding slot fixed and the two tests other than `k` tight. Among such
schemes with these prescribed tests, minimize the support of test `k`. -/
structure Fault (d : Bool) (a b c : Labels) (s : Positions) (k : Axis) : Prop
    extends Tripod d a b c s where
  regular : ∀ i, i ≠ k → Straight d a b i
  minimal : ∀ a' c', Tripod d a' b c' s → (∀ i, i ≠ k → Straight d a' b i) →
    (pads d a s k).card ≤ (pads d a' s k).card

theorem Tripod.fault (h : Tripod d a b c s) : ∃ a c k, Fault d a b c s k := by
  classical
  obtain ⟨k,hk⟩ := h.loose
  let P (n : ℕ) := ∃ a c, Tripod d a b c s ∧ (∀ i, i ≠ k → Straight d a b i) ∧ (pads d a s k).card = n
  have he : ∃ n, P n := ⟨_,a,c,h,fun _ hi => (h.one_loose hi).resolve_right hk,rfl⟩
  obtain ⟨a',c',H,hr,hc⟩ := Nat.find_spec he
  exact ⟨_,_,_,H,hr,fun a' c' h' hr' => hc.le.trans (Nat.find_min' he ⟨a',c',h',hr',rfl⟩)⟩

theorem flip_at (d : Bool) (a : Labels) (i p q) :
    atomWord d (addAt a p q) i p = atomWord d a i p + atomWord d a i q := by
  simp [atomWord,leg,shade_basis,trim,coord,view,mul_add,sum_add_distrib]

theorem flip_away (d : Bool) (a : Labels) (i p q r) (hr : r ≠ p) :
    atomWord d (addAt a p q) i r = atomWord d a i r := by
  simp [atomWord,leg,shade_basis,trim,coord,addAt_other hr]

namespace Fault

variable (h : Fault d a b c s k)
include h

theorem bad : ¬Straight d a b k := by
  obtain ⟨i,hi⟩ := h.loose
  by_cases ht : i = k
  · exact ht ▸ hi
  exact False.elim (hi (h.regular _ ht))

end Fault

/-- The transverse readings for test `k` are multiples of one vector `r`, with coefficients
given by the nonzero output relation `g`. -/
structure Skewed (d : Bool) (a b c : Labels) (s : Positions) (k : Axis)
    (r : Vec) (g : ↥s → F₂) : Prop extends Fault d a b c s k where
  rn : r ≠ 0
  gn : g ≠ 0
  rel : g ∈ cold d c s
  at_pin : ∀ p, pin d a s k p • shortAt d b s k p = g p • r

theorem Fault.line (h : Fault d a b c s k) : ∃ r g, Skewed d a b c s k r g := by
  let w (l) := pin d a s k * inVec d b s k l
  have hw (l) : w l ∈ cold d c s := by
    apply mem_perp.mpr
    intro v hv
    rw [dotProduct_comm]
    apply dot_zero_rows _ hv
    rintro ⟨i,j⟩
    exact (h.dual k k l i j).trans (by simp)
  have hn := (h.pure_iff k).not.mp h.bad
  push Not at hn
  obtain ⟨p,hp,hn⟩ := hn
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  have hne : w l ≠ 0 := by
    intro hz
    apply hl
    have := congrFun hz p
    rw [show w l p = pin d a s k p * shortAt d b s k p l from rfl,pin_one hp,one_mul] at this
    exact this
  refine ⟨_,_,h,hn,hne,hw l,?_⟩
  intro q
  funext m
  have he : w m q = w l q * w m p := by
    by_cases hz : w m = 0
    · simp [hz]
    rw [unique_word h.cold_dim.le (hw _) (hw _) hz hne,
      show w l p = 1 from (bits _).resolve_left (by simpa [w,pin_one hp] using! hl),mul_one]
  simpa only [w,Pi.mul_apply,pin_one hp,one_mul] using! he

namespace Fault

variable (h : Fault d a b c s k)
include h

theorem separate (hp : p₁ ∈ pads d a s k) (hq : p₂ ∈ pads d a s k)
    (hu : ∀ j, j ≠ k → p₁ ∈ pads d a s j → p₂ ∈ pads d a s j) (he : b p₁.val = b p₂.val) : p₁ = p₂ := by
  by_contra ht
  have H : Tripod d (addAt a p₂.val p₁.val) b (addAt c p₁.val p₂.val) s := by
    refine ⟨⟨(h.scheme.cycle.flip (Subtype.coe_ne_coe.mpr ht) he).cycle.cycle,h.many,h.bound,h.exterior⟩,?_⟩
    intro i p hh
    by_contra hn
    apply mem_support.mp hh
    rw [flip_away _ _ _ _ _ _ (by rintro rfl;exact hn p₂.property)]
    exact h.on_atom i p hn
  have hh := h.minimal _ _ H (by
    intro i hi
    apply (H.pure_iff _).mpr
    intro q hq
    apply (h.pure_iff _).mp (h.regular i hi)
    have hh : atomWord d (addAt a p₂.val p₁.val) i q.val ≠ 0 := by simpa only [pads,mem_support] using! hq
    by_cases hq' : q = p₂
    · subst q
      rw [flip_at] at hh
      by_contra ht
      rw [show atomWord d a i p₂.val = 0 from pin_zero ht,
        show atomWord d a i p₁.val = 0 from pin_zero (mt (hu i hi) ht),add_zero] at hh
      exact hh rfl
    rw [flip_away _ _ _ _ _ _ (Subtype.coe_ne_coe.mpr hq')] at hh
    exact mem_support.mpr hh)
  rw [h.pad_count,H.pad_count] at hh
  have hs : atomSet d (addAt a p₂.val p₁.val) k ⊂ atomSet d a k := by
    have hz : p₂.val ∉ atomSet d (addAt a p₂.val p₁.val) k := by
      rw [atomSet,mem_support,not_not,flip_at,show atomWord d a k p₂.val = 1 from pin_one hq,
        show atomWord d a k p₁.val = 1 from pin_one hp,CharTwo.add_self_eq_zero]
    refine ⟨?_,fun h => hz (h (mem_support.mpr (by simpa only [pads,mem_support] using! hq)))⟩
    intro i hi
    have hn : i ≠ p₂.val := by rintro rfl;contradiction
    have hh := mem_support.mp hi
    rw [flip_away _ _ _ _ _ _ hn] at hh
    exact mem_support.mpr hh
  exact (card_lt_card hs).not_ge hh

end Fault

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

theorem on_k (hp : p₁ ∈ pads d a s k) : shortAt d b s k p₁ = g p₁ • r := by
  simpa only [pin_one hp,one_smul] using h.at_pin p₁

theorem off_k (hp : p₁ ∉ pads d a s k) : g p₁ = 0 := by
  have he := h.at_pin p₁
  rw [pin_zero hp,zero_smul] at he
  exact (smul_eq_zero.mp he.symm).resolve_right h.rn

theorem joint (hi : i ≠ k) (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k) :
    g p₁ = 1 ∧ shortAt d b s k p₁ = r := by
  have hn := h.nonzero_input p₁ hi ((h.pure_iff _).mp (h.regular i hi) _ hp)
  rw [h.on_k hq] at hn ⊢
  rcases bits (g p₁) with hg|hg <;> simp_all only [zero_smul,one_smul,ne_eq,not_true_eq_false,and_self]

theorem same_input (hi : i ≠ k) (he : shortAt d b s i p₁ = shortAt d b s i p₂)
    (hf : shortAt d b s k p₁ = shortAt d b s k p₂) : b p₁.val = b p₂.val := by
  apply input_eq (d := d) (basisVec_pivot 0)
  rw [sideRows_eq,zero_eq]
  rintro (⟨l,m⟩|m)
  · let u (p : ↥s) : Pair := fun z => sideRows d b z m p.val
    have hu (j p) : normal j ⬝ᵥ u p = shortAt d b s j p m := by
      change _ = probe (sideRows d b) (normal j) m p.val
      simp [probe,dotProduct,u]
    have hd : u p₁ = u p₂ := (by decide : ∀ i j : Axis, i ≠ j → ∀ u v : Pair,
      normal i ⬝ᵥ u = normal i ⬝ᵥ v → normal j ⬝ᵥ u = normal j ⬝ᵥ v → u = v)
      i k hi _ _ (by rw [hu,hu,he]) (by rw [hu,hu,hf])
    exact congrFun hd l
  exact (h.off _ p₁.property m).trans (h.off _ p₂.property m).symm

theorem only (hi : i ≠ k) (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k)
    (hp' : p₂ ∈ pads d a s i) (hq' : p₂ ∈ pads d a s k) : p₁ = p₂ := by
  apply h.separate hq hq'
  · intro j hj hu
    by_cases he : i = j
    · exact he ▸ hp'
    exact False.elim (disjoint_left.mp (h.disjoint he (h.regular _ hi) (h.regular _ hj)) hp hu)
  apply h.same_input hi
  · rw [(h.pure_iff _).mp (h.regular _ hi) _ hp,(h.pure_iff _).mp (h.regular _ hi) _ hp']
  rw [(h.joint hi hp hq).2,(h.joint hi hp' hq').2]

theorem determine {v : ↥s → F₂} (hg : g ⬝ᵥ v = 0)
    (hz : ∀ i j m, i ≠ j → (pin d a s i * inVec d b s j m) ⬝ᵥ v = 0) : v = 0 := by
  have he : v ∈ rows (localN d c s) := by
    rw [← perp_perp (rows (localN d c s)),mem_perp]
    intro w hw
    by_cases hn : w = 0
    · simp [hn]
    rw [unique_word h.cold_dim.le hw h.rel hn h.gn,hg]
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F₂).mp he
  let m (i : Axis × Axis) := pin d a s i.1 * inVec d b s (i.1+1) i.2
  have hd (i j : Axis × Axis) : m i ⬝ᵥ localN d c s j = if i = j then 1 else 0 := by
    obtain ⟨i,r⟩ := i
    obtain ⟨j,l⟩ := j
    have hn : i ≠ i+1 := (by decide : ∀ i : Axis, i ≠ i+1) i
    simpa [hn] using! h.dual i (i+1) r j l
  apply sum_eq_zero
  rintro ⟨i,r⟩ _
  rw [← dual_eval hd f (i,r)]
  exact (congrArg (fun z : F₂ => z • localN d c s (i,r))
    (hz i (i+1) r ((by decide : ∀ i : Axis, i ≠ i+1) i))).trans (zero_smul _ _)

theorem covered (H : Three i j k) (p : ↥s) :
    p ∈ pads d a s i ∨ p ∈ pads d a s j ∨ p ∈ pads d a s k := by
  by_contra! hh
  have he : (Pi.single p (1 : F₂) : ↥s → F₂) = 0 := by
    apply h.determine
    · simp [h.off_k hh.2.2]
    intro l m r _
    have hl : p ∉ pads d a s l := by
      rcases H.cases l with rfl|rfl|rfl <;> tauto
    simp [pin_zero hl]
  simpa using congrFun he p

theorem quiet (hi : i ≠ k) (hx : ∀ p ∈ pads d a s i, p ∈ pads d a s k → tone d c s i x p = 0) :
    SupportedOn (pads d a s i) (tone d c s i x) := by
  let v := pin d a s i * tone d c s i x
  have he : tone d c s i x - v = 0 := by
    apply h.determine
    · rw [dotProduct_sub]
      have ht : g ⬝ᵥ tone d c s i x = 0 := by
        rw [dotProduct_comm]
        simp [tone,readRow,sum_dotProduct,smul_dotProduct,Bend.cold_at h.rel]
      rw [ht,zero_sub,neg_eq_zero]
      apply sum_eq_zero
      intro p _
      by_cases hp : p ∈ pads d a s k
      · by_cases hq : p ∈ pads d a s i
        · simp [v,hx _ hq hp]
        simp [v,pin_zero hq]
      simp [h.off_k hp]
    intro l j m _
    by_cases hl : l = i
    · subst l
      apply sum_eq_zero
      intro p _
      by_cases hp : p ∈ pads d a s i
      · simp [v,pin_one hp]
      simp [pin_zero hp]
    rw [dotProduct_sub,show (pin d a s l * inVec d b s j m) ⬝ᵥ tone d c s i x = 0 from by
      simp [tone,readRow,dotProduct_sum,dotProduct_smul,h.dual,hl],zero_sub,neg_eq_zero]
    apply sum_eq_zero
    intro p _
    by_cases hp : p ∈ pads d a s l
    · by_cases hq : p ∈ pads d a s i
      · by_cases hk : l = k
        · subst l;simp [v,hx _ hq hp]
        exact False.elim (disjoint_left.mp (h.disjoint hl (h.regular _ hk) (h.regular _ hi)) hp hq)
      simp [v,pin_zero hq]
    simp [pin_zero hp]
  intro p hp
  simpa [v,pin_zero hp] using congrFun (sub_eq_zero.mp he) p

theorem large_quiet (hi : i ≠ k) (hc : 4 ≤ (pads d a s i).card) (x) :
    SupportedOn (pads d a s i) (tone d c s i x) := by
  have hd : ∀ i j, basisVec i ⬝ᵥ basisVec j = if i = j then 1 else 0 := by decide
  have he := h.scheme.priced_zero.slice.remove_tight hd h.sub (h.regular i hi)
  dsimp only at he
  let m := column (table d c) (basisVec i)
  let t := s \ atomSet d a i
  change 6 + width (rows m) t ≤ (s \ atomSet d a i).card at he
  rw [card_sdiff_of_subset (h.sub _),h.ten] at he
  rw [h.pad_count] at hc
  have hz : puncture (rows m) t = ⊥ := Submodule.finrank_eq_zero.mp (by unfold width at he;omega)
  intro p hp
  have ht : p.val ∈ t := mem_sdiff.mpr ⟨p.property,by simpa only [atomSet,pads,mem_support] using! hp⟩
  have hv : outAt d c s i p = 0 := by
    funext l
    have hu : restrict F₂ t (m l) ∈ puncture (rows m) t := ⟨_,row_mem _ l,rfl⟩
    rw [hz,Submodule.mem_bot] at hu
    have ha : m l p.val = 0 := congrFun hu ⟨_,ht⟩
    simpa [m,column,basisVec_apply,ite_apply] using! ha
  simp [hv]

theorem needs (hi : i ≠ k) (hw : wave d b c s i t x ≠ 0) : (pads d a s i).card = 3 ∧
    ∃ p ∈ pads d a s i, p ∈ pads d a s k ∧ tone d c s i x p = 1 := by
  have hn : ¬ SupportedOn (pads d a s i) (tone d c s i x) := by
    intro ht
    apply hw
    funext p
    by_cases hp : p ∈ pads d a s i
    · simp [wave,(h.pure_iff _).mp (h.regular i hi) _ hp]
    exact mul_eq_zero_of_right _ (ht _ hp)
  constructor
  · have := h.floor i
    by_contra ht
    exact hn (h.large_quiet hi (by omega) _)
  by_contra! hh
  exact hn (h.quiet hi fun p hp hq => (bits _).resolve_right (hh p hp hq))

theorem shared (hi : i ≠ k) (ht : Triad d a b c s i x) :
    (pads d a s i).card = 3 ∧ ∃ p ∈ pads d a s i, p ∈ pads d a s k := by
  have hc := (h.twelve h.ten).cost ht.privateWord
  rw [ht.weight] at hc
  obtain ⟨u,hu,hu'⟩ := blind_hit (w := digit d a s i) (n := outerN d c s) (by omega) i
  obtain ⟨t,htt⟩ := hit_vector hu'
  have hn : wave d b c s i t u ≠ 0 := by
    intro hz
    unfold wave at hz
    have he := h.axis_entry (crossTest i k) i t u i
    rw [apply_cross,ite_eq_left ⟨hi,rfl⟩,mul_one,dotProduct_comm t u,htt,
      hz,dotProduct_zero,add_zero] at he
    unfold outerScan beamOut at he
    rw [h.cross hi,scan_blind hu] at he
    exact zero_ne_one he
  obtain ⟨hh,p,hp,hq,_⟩ := h.needs hi hn
  exact ⟨hh,p,hp,hq⟩

theorem remote_needs (hi : i ≠ k) {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : PrivateAt d a b s y X) (hn : x ≠ y) (hj : coordBit X i = 1) :
    (pads d a s i).card = 3 ∧ ∃ p ∈ pads d a s i, p ∈ pads d a s k ∧ tone d c s i x p = 1 := by
  obtain ⟨t,ht⟩ := hit_vector ((h.twelve h.ten).unit hx)
  apply h.needs hi (t := t)
  intro hz
  have he := h.remote_digit hx hc hy hn i t
  rw [hz,dotProduct_zero,dotProduct_comm t x,ht,hj,one_mul] at he
  exact zero_ne_one he

end Skewed

end Lemmata.MatmulRank23.Binary
