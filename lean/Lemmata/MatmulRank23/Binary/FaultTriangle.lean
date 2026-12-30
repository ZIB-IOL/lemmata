module

public import Lemmata.MatmulRank23.Binary.FaultLive

@[expose] public section

/-!
# A triangle at the exceptional index

There is at most one point with a large private word. In that case the other two private
triples must include the exceptional index.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h
variable {w v : ↥(sᶜ : Positions) → F₂} {z : Vec}
    (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : AtPoint d a b s y v) (hd : 4 ≤ (support v).card)
    (hn : x ≠ y)
include hx hc hy hd hn

theorem both_three (hi : i ≠ k) : (pads d a s i).card = 3 := by
  obtain ⟨z,X,hz,hh⟩ := h.private_hit i
  by_cases he : x = z
  · subst z
    exact (h.remote_needs hi hy hd hz hn.symm hh).1
  exact (h.remote_needs hi hx hc hz he hh).1

theorem third (hz : PrivateAt d a b s z X) (ha : x ≠ z) (hb : y ≠ z) (hi : i ≠ k) :
    coordBit X i ≠ 1 := by
  intro hh
  obtain ⟨_,p,hp,hq,h₁⟩ := h.remote_needs hi hx hc hz ha hh
  obtain ⟨_,q,hu,hv,h₂⟩ := h.remote_needs hi hy hd hz hb hh
  obtain rfl := h.only hi hp hq hu hv
  obtain ⟨t,ht⟩ := hit_vector (show x+y ≠ 0 from by
    intro he;apply hn;exact add_right_cancel (he.trans (ZModModule.add_self y).symm))
  have hw : wave d b c s i t (x+y) ≠ 0 := by
    intro hh'
    have he : wave d b c s i t (x+y) = wave d b c s i t x + wave d b c s i t y := by
      funext p;simp [wave,add_dotProduct,mul_add]
    have hl := congrArg (dotProduct (here d a s X)) (hh'.symm.trans he)
    rw [dotProduct_zero,dotProduct_add,h.remote_digit hx hc hz ha,h.remote_digit hy hd hz hb,
      hh,mul_one,mul_one,← dotProduct_add,dotProduct_comm,ht] at hl
    exact zero_ne_one hl
  obtain ⟨_,q,hu,hv,h₃⟩ := h.needs hi hw
  obtain rfl := h.only hi hp hq hu hv
  simp only [tone_apply] at h₁ h₂ h₃
  rw [add_dotProduct,h₁,h₂,CharTwo.add_self_eq_zero] at h₃
  exact zero_ne_one h₃

end Skewed

theorem eq_of_orthogonal {r x : Vec} (hx : x ≠ 0)
    (h : ∀ t, t ⬝ᵥ r = 0 → t ⬝ᵥ x = 0) : x = r := by
  refine (annih_eq ?_).resolve_left hx
  intro t ht
  rw [dotProduct_comm]
  exact h t ((dotProduct_comm _ _).trans (annih_iff.mp ht))

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

theorem quiet_k (ht : ∀ i, i ≠ k → (pads d a s i).card = 3)
    (hu : t ⬝ᵥ r = 0) (x) : wave d b c s k t x = 0 := by
  obtain ⟨i,j,H⟩ := two_axes k
  funext p
  rcases h.covered H.rotate p with hp|hp|hp
  · exact mul_eq_zero_of_right _ (h.off_tone (ht _ H.ij.symm) hp H.ij.symm x)
  · exact mul_eq_zero_of_right _ (h.off_tone (ht _ H.ik.symm) hp H.ik.symm x)
  simp [wave,h.on_k hp,dotProduct_smul,hu]

theorem unique_large {w v} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : AtPoint d a b s y v) (hd : 4 ≤ (support v).card) : x = y := by
  by_contra hn
  obtain ⟨z,u,hzx,hzy,hz⟩ := (h.twelve h.ten).avoid x y
  obtain ⟨X,rfl⟩ := lift_shadow hz.mem
  obtain ⟨i,hi⟩ := h.shadow_nz hz.nz
  have he : i = k := by
    by_contra hh
    exact h.third hx hc hy hd hn hz hzx.symm hzy.symm hh hi
  subst i
  have hh (t) (ht : t ⬝ᵥ r = 0) : t ⬝ᵥ x = 0 ∧ t ⬝ᵥ y = 0 := by
    have H (u) := h.quiet_k (fun _ => h.both_three hx hc hy hd hn) ht u
    have ha := h.remote_digit hx hc hz hzx.symm k t
    have hb := h.remote_digit hy hd hz hzy.symm k t
    rw [H,dotProduct_zero,hi,mul_one] at ha hb
    exact ⟨ha.symm,hb.symm⟩
  apply hn
  exact (eq_of_orthogonal ((h.twelve h.ten).unit hx) (fun _ ht => (hh _ ht).1)).trans
    (eq_of_orthogonal ((h.twelve h.ten).unit hy) (fun _ ht => (hh _ ht).2)).symm

end Skewed

noncomputable def toggle (d : Bool) (a : Labels) (s : Positions) (i j k : Axis) : ↥s → F₂ :=
  fun p => if p ∈ pads d a s i ∨ p ∈ pads d a s j then 0 else crossBit d a s i j p + pin d a s k p
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

theorem selects (H : Three i j k) (ht : Triad d a b c s i x)
    (hp : p₁ ∉ pads d a s i) (hg : g p₁ ≠ 0) : crossBit d a s i j p₁ = 1 := by
  apply (bits _).resolve_left
  intro hz
  apply hg
  rw [ht.recover H.swap (h.regular _ H.ik) (Triad.cold_screen h.rel)]
  apply sum_eq_zero
  intro r _
  rw [splice_at H.swap,pin_zero hp,hz,zero_mul,zero_mul,zero_add,mul_zero]

theorem pure_toggle (H : Three i j k) (ht : Triad d a b c s i x)
    (hp : toggle d a s i j k p₁ ≠ 0) :
    p₁ ∉ pads d a s i ∧ p₁ ∉ pads d a s j ∧ g p₁ = 0 := by
  have hn : ¬(p₁ ∈ pads d a s i ∨ p₁ ∈ pads d a s j) := by
    intro hh;exact hp (ite_eq_left hh)
  obtain ⟨hi,hj⟩ := not_or.mp hn
  refine ⟨hi,hj,?_⟩
  by_contra hg
  have hk := ((h.covered H p₁).resolve_left hi).resolve_left hj
  apply hp
  rw [toggle,ite_eq_right hn,h.selects H ht hi hg,pin_one hk,CharTwo.add_self_eq_zero]

theorem pure_unique (H : Three i j k) {w : ↥s → F₂}
    (hp : ∀ p, w p ≠ 0 → p ∉ pads d a s i ∧ p ∉ pads d a s j ∧ g p = 0)
    (hw : ∀ l, inVec d b s i l ⬝ᵥ w = 0) : w = 0 := by
  apply h.determine
  · apply sum_eq_zero
    intro p _
    by_cases hz : w p = 0
    · simp [hz]
    simp [(hp p hz).2.2]
  intro l m u hlm
  by_cases hl : l = k
  swap
  · apply sum_eq_zero
    intro p _
    by_cases hz : w p = 0
    · simp [hz]
    obtain ⟨hi,hj,_⟩ := hp p hz
    rcases H.cases l with rfl|rfl|rfl
    · simp [pin_zero hi]
    · simp [pin_zero hj]
    contradiction
  subst l
  rw [← hw u]
  apply sum_congr rfl
  intro p _
  by_cases hz : w p = 0
  · simp [hz]
  obtain ⟨hi,hj,hg⟩ := hp p hz
  have hk := ((h.covered H p).resolve_left hi).resolve_left hj
  have he : inVec d b s i u p = inVec d b s j u p := by
    have hh := H.swap.short_add d b s p
    rw [h.on_k hk,hg,zero_smul,add_zero] at hh
    exact congrFun hh u
  rcases H.cases m with rfl|rfl|rfl
  · simp [pin_one hk]
  · simp [pin_one hk,he]
  contradiction

end Skewed

end Lemmata.MatmulRank23.Binary

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r : Vec} {g : ↥s → F₂}

namespace Skewed

variable (h : Skewed d a b c s k r g)
include h

theorem masked (H : Three i j k) (ht : Triad d a b c s i x) (hu : Triad d a b c s j y)
    {w z} (hz : AtPoint d a b s z w) (hc : 4 ≤ (support w).card)
    (hl : l ≠ k) (m) :
    inVec d b s i m ⬝ᵥ (toggle d a s i j k * tone d c s l z) = if i = l then z m else 0 := by
  have hn : z ≠ x := by
    rintro rfl
    rw [(h.twelve h.ten).single ht.privateWord hz,ht.weight] at hc
    omega
  have he := h.remote_digit hz hc (ht.own H.ij) hn l (basisVec m)
  have he' : pin d a s k ⬝ᵥ wave d b c s l (basisVec m) z = 0 := by
    rw [show pin d a s k ⬝ᵥ wave d b c s l (basisVec m) z = (pin d a s k * pulse d b s l (basisVec m)) ⬝ᵥ tone d c s l z by simp only [wave,dotProduct,Pi.mul_apply,mul_assoc]]
    simp [tone,readRow,dotProduct_sum,dotProduct_smul,h.dual,Ne.symm hl]
  have hr : (crossBit d a s i j + pin d a s k) ⬝ᵥ wave d b c s l (basisVec m) z =
      if i = l then z m else 0 := by
    rw [add_dotProduct,he',add_zero,crossBit,he]
    change _ * applyLabel (normal l) (crossTest i j) l = _
    rw [apply_cross]
    by_cases hil : i = l
    · subst l;simp [H.ij,basisVec]
    simp [hil]
  rw [← hr]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ pads d a s i ∨ p ∈ pads d a s j
  · have hh : wave d b c s l (basisVec m) z p = 0 := by
      rcases hp with hp|hp
      · exact h.single_quiet (h.regular _ H.ik) (h.shared H.ik ht).1 hp _ _ _
      exact h.single_quiet (h.regular _ H.jk) (h.shared H.jk hu).1 hp _ _ _
    rw [hh,Pi.mul_apply,toggle,ite_eq_left hp,zero_mul,mul_zero,mul_zero]
  rw [Pi.mul_apply,toggle,ite_eq_right hp]
  by_cases hn : crossBit d a s i j p + pin d a s k p = 0
  · simp [hn]
  have hh := h.pure_toggle H ht (p₁ := p) (by rwa [toggle,ite_eq_right hp])
  have hk := ((h.covered H p).resolve_left hh.1).resolve_left hh.2.1
  have hl' : shortAt d b s i p = shortAt d b s l p := by
    rcases H.cases l with hi|hj|hk'
    · rw [hi]
    · rw [hj,← H.swap.short_add,h.on_k hk,hh.2.2,zero_smul,add_zero]
    contradiction
  have hm : pulse d b s l (basisVec m) p = inVec d b s i m p := by
    rw [pulse_apply,← hl'];simp [basisVec]
  simp only [wave,Pi.mul_apply,Pi.add_apply,hm,mul_left_comm]

theorem match_inputs (H : Three i j k) (ht : Triad d a b c s i x) (l z m) :
    inVec d b s i m ⬝ᵥ (toggle d a s i j k * tone d c s l z) =
    inVec d b s j m ⬝ᵥ (toggle d a s i j k * tone d c s l z) := by
  apply sum_congr rfl
  intro p _
  by_cases hn : toggle d a s i j k p = 0
  · simp [hn]
  obtain ⟨hi,hj,hg⟩ := h.pure_toggle H ht hn
  have hk := ((h.covered H p).resolve_left hi).resolve_left hj
  have he := H.swap.short_add d b s p
  rw [h.on_k hk,hg,zero_smul,add_zero] at he
  rw [show inVec d b s i m p = inVec d b s j m p from congrFun he _]

theorem no_pair (H : Three i j k) (ht : Triad d a b c s i x) (hu : Triad d a b c s j y)
    {w z} (hz : AtPoint d a b s z w) (hc : 4 ≤ (support w).card) : False := by
  have H' : Three j i k := ⟨H.ij.symm,H.jk,H.ik⟩
  let A := toggle d a s i j k
  let B := toggle d a s j i k
  let u := tone d c s i z
  let v := tone d c s j z
  have ha : A * v = 0 := by
    apply h.pure_unique H
    · intro p hp
      exact h.pure_toggle H ht (left_ne_zero_of_mul (by exact hp : A p * v p ≠ 0))
    intro m
    simpa [H.ij] using h.masked H ht hu hz hc H.jk m
  have hb : A * u - B * v = 0 := by
    apply h.pure_unique H
    · intro p hp
      by_cases hh : A p = 0
      · have hn : B p ≠ 0 := by intro hz;simp [hh,hz] at hp
        obtain ⟨hi,hj,hg⟩ := h.pure_toggle H' hu hn
        exact ⟨hj,hi,hg⟩
      exact h.pure_toggle H ht hh
    intro m
    dsimp only [A,u,B,v]
    rw [dotProduct_sub,← h.match_inputs H' hu,h.masked H ht hu hz hc H.ik,h.masked H' hu ht hz hc H.jk]
    simp
  have he : A * u = 0 := by
    funext p
    have hh := congrFun ha p
    have hh' := congrFun (sub_eq_zero.mp hb) p
    rcases mul_eq_zero.mp (show A p * v p = 0 from hh) with he|he
    · simp [he]
    rw [hh',Pi.mul_apply,he,mul_zero,Pi.zero_apply]
  apply (h.twelve h.ten).unit hz
  funext m
  have hh : inVec d b s i m ⬝ᵥ (A * u) = z m := by simpa using h.masked H ht hu hz hc H.ik m
  rw [he,dotProduct_zero] at hh
  exact hh.symm

theorem apart_axis (ht : Triad d a b c s i x) (hu : Triad d a b c s j y) (hn : x ≠ y) : i ≠ j := by
  rintro rfl
  exact h.at_one (X := liftTest i) (Y := liftTest i) ht.privateWord hu.privateWord hn (fun _ => rfl)

theorem beside {w v} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card)
    (hy : AtPoint d a b s y v) (hn : y ≠ x) : ∃ i, Triad d a b c s i y := by
  have hh := (h.twelve h.ten).big _ hy.mem hy.nz
  have hu : (support v).card = 3 := by
    by_contra ht
    exact hn (h.unique_large hy (by omega) hx hc)
  obtain ⟨X,rfl⟩ := lift_shadow hy.mem
  obtain ⟨i,hi⟩ := h.shadow_nz hy.nz
  exact ⟨_,h.triad_of_hit hy hu hi⟩

theorem next_to {w} (hx : AtPoint d a b s x w) (hc : 4 ≤ (support w).card) :
    ∃ i y z, i ≠ k ∧ Triad d a b c s i y ∧ Triad d a b c s k z := by
  obtain ⟨y,u,hy,_,hu⟩ := (h.twelve h.ten).avoid x x
  obtain ⟨z,v,hz,hn,hv⟩ := (h.twelve h.ten).avoid x y
  obtain ⟨i,ht⟩ := h.beside hx hc hu hy
  obtain ⟨j,hs⟩ := h.beside hx hc hv hz
  have hij := h.apart_axis ht hs hn.symm
  by_cases hi : i = k
  · subst i;exact ⟨_,_,_,hij.symm,hs,ht⟩
  by_cases hj : j = k
  · subst j;exact ⟨_,_,_,hi,ht,hs⟩
  exact False.elim (h.no_pair ⟨hij,hi,hj⟩ ht hs hx hc)

theorem all_if (hs : ∀ x w, AtPoint d a b s x w → (support w).card < 4) (i) :
    ∃ x, Triad d a b c s i x := by
  obtain ⟨x,X,hx,hi⟩ := h.private_hit i
  have := hs _ _ hx
  have := (h.twelve h.ten).big _ hx.mem hx.nz
  exact ⟨x,h.triad_of_hit hx (by omega) hi⟩

theorem triangle : ∃ x, Triad d a b c s k x := by
  by_cases hs : ∀ x w, AtPoint d a b s x w → (support w).card < 4
  · exact h.all_if hs k
  push Not at hs
  obtain ⟨x,w,hx,hc⟩ := hs
  obtain ⟨_,_,_,_,_,ht⟩ := h.next_to hx hc
  exact ⟨_,ht⟩

end Skewed

end Lemmata.MatmulRank23.Binary
