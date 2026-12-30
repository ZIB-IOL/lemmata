module

public import Lemmata.MatmulRank23.Binary.RiftLarge

@[expose] public section

/-!
# Selecting the shared position

Recovery at the meeting of two supports determines a test there. At the remaining positions
where the relation vanishes, the three output rows sum to zero.
-/

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}
variable {i j k l : Axis} {p₁ p₂ o : ↥s} {X Y : Label} {x y t : Vec}
variable {r v : Vec} {g : ↥s → F₂}

namespace Rift

variable (h : Rift d a b c s k i j r u v g)
include h

theorem three : (pads d a s i).card = 3 := by
  obtain ⟨_,ht⟩ := h.all i
  exact (h.shared h.axes.ij.symm ht).1

theorem meet : ∃ p ∈ pads d a s i, p ∈ pads d a s k := by
  obtain ⟨_,ht⟩ := h.all i
  exact (h.shared h.axes.ij.symm ht).2

theorem tight : Straight d a b i := h.regular i h.axes.ij.symm

theorem solo (hp : p₁ ∈ pads d a s k) (hq : shortAt d b s i p₁ = 0) : p₁ ∈ pads d a s i := by
  obtain ⟨p,hi,hk⟩ := h.meet
  have hn := h.nonzero_input p₁ h.axes.ij.symm hq
  have hg : g p₁ = 1 := (bits _).resolve_left (by
    intro hz;apply hn;rw [h.on_k hp,hz,zero_smul])
  have he : b p₁.val = b p.val := by
    apply h.same_input h.axes.ij.symm
    · rw [hq,(h.pure_iff _).mp h.tight _ hi]
    rw [h.on_k hp,hg,one_smul,(h.joint h.axes.ij.symm hi hk).2]
  have hh : p₁ = p := by
    apply h.separate hp hk _ he
    intro l hl hh
    by_cases hn : l = i
    · exact hn.symm ▸ hi
    exact False.elim (h.nonzero_input p₁ (Ne.symm hn) hq ((h.pure_iff _).mp (h.regular _ hl) _ hh))
  exact hh.symm ▸ hi

theorem mixed (hp : p₁ ∉ pads d a s i) (hg : g p₁ ≠ 0) : crossBit d a s i k p₁ = 1 := by
  obtain ⟨_,ht⟩ := h.all i
  have he := congrFun (h.axes.rotate.cross_add d a s) p₁
  rw [Pi.add_apply,pin_zero hp,h.selects h.axes.rotate ht hp hg] at he
  exact add_left_cancel (he.trans (CharTwo.add_self_eq_zero _).symm)

theorem distinct (hp : p₁ ∈ pads d a s k) (hq : p₂ ∈ pads d a s k)
    (hi : p₁ ∉ pads d a s i) (hj : p₁ ∉ pads d a s j)
    (he : shortAt d b s i p₁ = shortAt d b s i p₂) (hg : g p₁ = g p₂) : p₁ = p₂ := by
  apply h.separate hp hq
  · intro l hl ht
    rcases h.axes.cases l with rfl|rfl|rfl
    · contradiction
    · exact (hi ht).elim
    exact (hj ht).elim
  exact h.same_input h.axes.ij.symm he (by rw [h.on_k hp,h.on_k hq,hg])

end Rift

noncomputable def decode (d : Bool) (a c : Labels) (s : Positions) (i : Axis) (w : ↥s → F₂) : Vec :=
  fun l => (pin d a s i * localRow d c s i l) ⬝ᵥ w

namespace Rift

variable (h : Rift d a b c s k i j r u v g)
include h

theorem decode_on {w} (hw : w ∈ screen d a c s i) (hp : p₁ ∈ pads d a s i) :
    w p₁ = decode d a c s i w ⬝ᵥ shortAt d b s k p₁ := by
  obtain ⟨_,ht⟩ := h.all i
  rw [ht.recover h.axes.rotate.swap h.tight hw]
  apply sum_congr rfl
  intro l _
  have he : inVec d b s i l p₁ = 0 := congrFun ((h.pure_iff _).mp h.tight _ hp) _
  rw [splice_at h.axes.rotate.swap,pin_one hp,he,mul_zero,add_zero,one_mul]
  rfl

theorem decode_off {w} (hw : w ∈ screen d a c s i) (hp : p₁ ∉ pads d a s i) (hg : g p₁ = 1) :
    w p₁ = decode d a c s i w ⬝ᵥ shortAt d b s i p₁ := by
  obtain ⟨_,ht⟩ := h.all i
  rw [ht.recover h.axes.rotate h.tight hw]
  apply sum_congr rfl
  intro l _
  rw [splice_at h.axes.rotate,pin_zero hp,h.mixed hp (hg.symm ▸ one_ne_zero),zero_mul,zero_add,one_mul]
  rfl

theorem decode_g (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k) :
    decode d a c s i g = outAt d c s i p₁ := by
  funext l
  rw [decode,dotProduct,sum_eq_single p₁]
  · rw [Pi.mul_apply,pin_one hp,(h.joint h.axes.ij.symm hp hq).1,one_mul,mul_one]
  · intro p _ hn
    by_cases hi : p ∈ pads d a s i
    · have hk : p ∉ pads d a s k := fun he => hn (h.only h.axes.ij.symm hi he hp hq)
      simp [h.off_k hk]
    simp [pin_zero hi]
  simp

theorem output_r (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k) :
    outAt d c s i p₁ ⬝ᵥ r = 1 := by
  have he := h.decode_on (Triad.cold_screen h.rel) hp
  rw [h.decode_g hp hq,(h.joint h.axes.ij.symm hp hq).1,(h.joint h.axes.ij.symm hp hq).2] at he
  exact he.symm

theorem has_mixed : ∃ p, p ∈ wingSet d a s k i ∧ g p = 1 ∧ shortAt d b s i p = u := by
  obtain ⟨p,hp,hk⟩ := h.meet
  by_contra! hh
  have he : tone d c s i r ⬝ᵥ g = 0 := by
    simp [tone,readRow,sum_dotProduct,smul_dotProduct,Bend.cold_at h.rel]
  rw [dotProduct,sum_eq_single p] at he
  · rw [tone_apply,dotProduct_comm,h.output_r hp hk,(h.joint h.axes.ij.symm hp hk).1,one_mul] at he
    exact one_ne_zero he
  · intro q _ hn
    by_cases hz : g q = 0
    · simp [hz]
    have hq : q ∈ pads d a s k := by_contra fun hu => hz (h.off_k hu)
    have hi : q ∉ pads d a s i := fun hu => hn (h.only h.axes.ij.symm hu hq hp hk)
    have hu : q ∉ wingSet d a s k i := by
      intro hx
      exact hi (h.solo hq ((h.left _ hx).resolve_right (hh q hx ((bits _).resolve_left hz))))
    exact mul_eq_zero_of_left (h.tone_support (.inl rfl) _ (by simpa only [mem_union,not_or] using And.intro hi hu)) _
  simp

theorem on_mixed {w} (hw : w ∈ screen d a c s i) {z : F₂}
    (he : ∀ p ∈ pads d a s k, p ∉ pads d a s i → g p = 1 → w p = z) :
    decode d a c s i w ⬝ᵥ u = z ∧ decode d a c s i w ⬝ᵥ (r + v) = z := by
  obtain ⟨p,hp,hg,hu⟩ := h.has_mixed
  obtain ⟨q,hq,hh,hv⟩ := h.flip.has_mixed
  have hi : p ∉ pads d a s i := fun ht => h.un (hu.symm.trans ((h.pure_iff _).mp h.tight _ ht))
  have hj := h.flip.avoids hq
  have ha := h.decode_off hw hi hg
  have hb := h.decode_off hw hj hh
  rw [hu,he _ (mem_inter.mp hp).1 hi hg] at ha
  rw [h.flip.side hq,hh,one_smul,hv,he _ (mem_inter.mp hq).1 hj hh] at hb
  exact ⟨ha.symm,hb.symm⟩

theorem output (hp : p₁ ∈ pads d a s i) (hq : p₁ ∈ pads d a s k) :
    outAt d c s i p₁ ⬝ᵥ r = 1 ∧ outAt d c s i p₁ ⬝ᵥ u = 1 ∧ outAt d c s i p₁ ⬝ᵥ v = 0 := by
  obtain ⟨ha,hb⟩ := h.on_mixed (Triad.cold_screen h.rel) (z := 1) (fun _ _ _ hg => hg)
  rw [h.decode_g hp hq,dotProduct_add,h.output_r hp hq] at hb
  rw [h.decode_g hp hq] at ha
  exact ⟨h.output_r hp hq,ha,add_left_cancel (hb.trans (add_zero _).symm)⟩

theorem cross_function (t) :
    crossBit d a s i k * pulse d b s k t ∈ screen d a c s i := by
  obtain ⟨_,ht⟩ := h.all i
  rw [pulse,readRow,Finset.mul_sum]
  apply Submodule.sum_mem
  intro l _
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (ht.cross_screen h.axes.ij.symm _)

theorem cross_dead (ht : t ⬝ᵥ r = 0) : crossBit d a s i k * pulse d b s k t = 0 := by
  let w := crossBit d a s i k * pulse d b s k t
  have hw : w ∈ screen d a c s i := h.cross_function t
  have hh (p) (hp : p ∈ pads d a s k) : w p = 0 := by
    simp [w,h.on_k hp,dotProduct_smul,ht]
  obtain ⟨p,hp,hk⟩ := h.meet
  have hr := h.decode_on hw hp
  rw [hh p hk,(h.joint h.axes.ij.symm hp hk).2] at hr
  obtain ⟨hu,hv⟩ := h.on_mixed hw (z := 0) (fun q hq _ _ => hh q hq)
  rw [dotProduct_add,← hr,zero_add] at hv
  have he := h.vanish hr.symm hu hv
  obtain ⟨_,hi⟩ := h.all i
  apply hi.wing_detect h.axes.rotate h.tight hw
  intro q hq
  rw [h.decode_on hw hq,he,zero_dotProduct]

theorem selected_on (hp : p₁ ∈ pads d a s i) (hs : crossBit d a s i k p₁ ≠ 0) :
    p₁ ∈ pads d a s k := by
  have hn := h.nonzero_input p₁ h.axes.ij.symm ((h.pure_iff _).mp h.tight _ hp)
  have he : shortAt d b s k p₁ = r := by
    apply eq_of_orthogonal hn
    intro t ht
    have hh := congrFun (h.cross_dead ht) p₁
    rw [Pi.mul_apply,(bits _).resolve_left hs,one_mul,pulse_apply] at hh
    exact hh
  obtain ⟨p,hi,hk⟩ := h.meet
  by_contra ht
  have hh := h.decode_on (Triad.cold_screen h.rel) hp
  rw [h.off_k ht,he,h.decode_g hi hk,h.output_r hi hk] at hh
  exact zero_ne_one hh

theorem selected_joint (hp : p₁ ∈ pads d a s i) (hk : p₁ ∈ pads d a s k) :
    crossBit d a s i k p₁ = 1 := by
  obtain ⟨_,hi⟩ := h.all i
  obtain ⟨t,hr,_,_⟩ := h.duals 1 0 0
  apply (bits _).resolve_left
  intro hz
  have he : crossBit d a s i k * pulse d b s k t = 0 := by
    apply hi.wing_detect h.axes.rotate h.tight (h.cross_function _)
    intro q hq
    by_cases hn : crossBit d a s i k q = 0
    · simp [hn]
    have hh := h.only h.axes.ij.symm hq (h.selected_on hq hn) hp hk
    simp [hh,hz]
  obtain ⟨q,hq,hg,hu⟩ := h.has_mixed
  have hn : q ∉ pads d a s i := fun ht => h.un (hu.symm.trans ((h.pure_iff _).mp h.tight _ ht))
  have hh := congrFun he q
  rw [Pi.mul_apply,h.mixed hn (hg.symm ▸ one_ne_zero),one_mul,pulse_apply,
    h.on_k (mem_inter.mp hq).1,hg,one_smul,hr] at hh
  exact one_ne_zero hh

theorem pure_pair (hp : p₁ ∈ pads d a s i) (hk : p₁ ∈ pads d a s k)
    (hq : p₂ ∈ wingSet d a s k i) (hg : g p₂ = 0) :
    pin d a s k * pulse d b s j (outAt d c s i p₁) =
      Pi.single p₁ 1 + Pi.single p₂ 1 := by
  obtain ⟨hr,hu,hv⟩ := h.output hp hk
  have he {p} (hx : p ∈ wingSet d a s k i) (hz : g p = 0) : shortAt d b s i p = u := by
    refine (h.left _ hx).resolve_left ?_
    intro hh
    have hm := (mem_inter.mp hx).1
    have hn := h.nonzero_input p h.axes.ij.symm hh
    exact hn (by rw [h.on_k hm,hz,zero_smul])
  have hi {p} (hx : p ∈ wingSet d a s k i) (hz : g p = 0) : p ∉ pads d a s i :=
    fun ht => zero_ne_one (hz.symm.trans (h.joint h.axes.ij.symm ht (mem_inter.mp hx).1).1)
  have hn : p₁ ≠ p₂ := by rintro rfl;exact hi hq hg hp
  funext p
  by_cases hh : p = p₁
  · subst p
    have ht := h.equal_on h.axes.rotate h.tight hp
    rw [(h.joint h.axes.ij.symm hp hk).2] at ht
    simp [pin_one hk,ht,hr,Pi.single_eq_of_ne hn]
  by_cases hh' : p = p₂
  · subst p
    simp [pin_one (mem_inter.mp hq).1,h.side hq,hg,he hq hg,hu,Pi.single_eq_of_ne hn.symm]
  rw [Pi.add_apply,Pi.single_eq_of_ne hh,Pi.single_eq_of_ne hh',zero_add]
  by_cases hm : p ∈ pads d a s k
  · rw [Pi.mul_apply,pin_one hm,one_mul]
    rcases h.parts hm with hx|hy
    · rcases bits (g p) with hz|hz
      · exact False.elim (hh' (h.distinct hm (mem_inter.mp hq).1 (hi hx hz) (h.avoids hx)
          ((he hx hz).trans (he hq hg).symm) (hz.trans hg.symm)))
      have ht : shortAt d b s i p = u := (h.left _ hx).resolve_left
        (fun hh₁ => hh (h.only h.axes.ij.symm (h.solo hm hh₁) hm hp hk))
      rw [pulse_apply,h.side hx,hz,one_smul,ht,dotProduct_add,hr,hu,CharTwo.add_self_eq_zero]
    exact h.flip.side_zero hy hv
  simp [pin_zero hm]

theorem pure_out (hp : p₁ ∈ pads d a s i) (hk : p₁ ∈ pads d a s k)
    (hq : p₂ ∈ wingSet d a s k i) (hg : g p₂ = 0) (l) :
    outAt d c s l p₁ + outAt d c s l p₂ = if k = l then outAt d c s i p₁ else 0 := by
  funext m
  have he := h.dual_t k j (outAt d c s i p₁) l m
  rw [h.pure_pair hp hk hq hg,add_dotProduct,single_dotProduct,single_dotProduct,one_mul,one_mul] at he
  simp only [h.axes.ik,ne_eq,not_false_eq_true,true_and] at he
  by_cases hh : k = l <;> simpa [hh] using! he

theorem balance (hq : p₂ ∈ wingSet d a s k i) (hg : g p₂ = 0) (x) :
    tone d c s i x p₂ + tone d c s j x p₂ + tone d c s k x p₂ = 0 := by
  obtain ⟨p,hp,hk⟩ := h.meet
  have hi := h.pure_out hp hk hq hg i
  have hj := h.pure_out hp hk hq hg j
  have hl := h.pure_out hp hk hq hg k
  rw [ite_eq_right h.axes.ij] at hi
  rw [ite_eq_right h.axes.ik,h.off_output h.three hp h.axes.jk,zero_add] at hj
  rw [ite_eq_left rfl,h.off_output h.three hp h.axes.ij.symm,zero_add] at hl
  simp only [tone_apply,hj,hl,dotProduct_zero,add_zero,← dotProduct_add,add_comm (outAt d c s i p₂),hi]

theorem even (hp : p₁ ∈ pads d a s k) (hg : g p₁ = 0) (x) :
    tone d c s i x p₁ + tone d c s j x p₁ + tone d c s k x p₁ = 0 := by
  rcases h.parts hp with ht|ht
  · exact h.balance ht hg _
  rw [add_comm (tone d c s i x p₁)]
  exact h.flip.balance ht hg _

theorem centre (hp : p₁ ∈ pads d a s k) (hg : g p₁ = 0)
    (hu : t ⬝ᵥ u = 0) (hv : t ⬝ᵥ v = 0) : pulse d b s j t p₁ = 0 := by
  rcases h.parts hp with ht|ht
  · rw [pulse_apply,h.side ht,hg,zero_smul,zero_add]
    exact (pulse_apply _ _ _ _ _ _).symm.trans (h.side_zero ht hu)
  exact h.flip.side_zero ht hv

end Rift

end Lemmata.MatmulRank23.Binary
