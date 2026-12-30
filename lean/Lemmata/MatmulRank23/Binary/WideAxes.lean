module

public import Lemmata.MatmulRank23.Binary.PlaneSymmetry
public import Lemmata.MatmulRank23.Binary.TriplePairing

@[expose] public section

/-!
# Dyadic generators for the complement

A rank-two generator reduces the problem to four cases. For each case, the triple estimates
constrain the four evaluation bits at a position.
-/

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {B : Label}

/-- Representatives up to changing both short axes, changing long
coordinates and adding the first equation to the second. -/
def FourForms (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  Possible I (bitLabel 2) ∨ Possible I (bitLabel 11) ∨
    Possible I (bitLabel 4) ∨ Possible I (bitLabel 12)

namespace Possible

variable (h : Possible I B)
include h

theorem extended (h0 : B 0 2 = 1) (h1 : B 1 2 = 0) : FourForms I := by
  have clear {C : Label} (hc : Possible I C) (hc0 : C 0 2 = 1) (hc1 : C 1 2 = 0)
      (he : C 1 1 = 0) : FourForms I := by
    have hh := hc.shear (C 0 0) (C 0 1)
    have hw : sheared (C 0 0) (C 0 1) C = ![![0,0,1],![C 1 0,0,0]] := by
      funext i j
      fin_cases i <;> fin_cases j <;> simp [sheared,shear3,hc0,hc1,he,CharTwo.add_self_eq_zero]
    rw [hw] at hh
    rcases bits (C 1 0) with hz|hz
    · rw [hz,show (![![0,0,1],![0,0,0]] : Label) = bitLabel 4 by decide] at hh
      exact .inr (.inr (.inl hh))
    rw [hz,show (![![0,0,1],![1,0,0]] : Label) = bitLabel 12 by decide] at hh
    exact .inr (.inr (.inr hh))
  rcases bits (B 1 1) with he|he
  · exact clear h h0 h1 he
  apply clear h.shift
  · rw [Pi.add_apply,Pi.add_apply,h0];decide
  · rw [Pi.add_apply,Pi.add_apply,h1];decide
  rw [Pi.add_apply,Pi.add_apply,he];decide

theorem square (h0 : B 0 2 = 0) (h1 : B 1 2 = 0) :
    (¬Planar B ∧ ¬Planar (bitLabel 17+B)) ∨ B = 0 ∨ B = bitLabel 17 ∨ FourForms I := by
  have hh : ∀ a b c d : F₂, let X : Label := ![![a,b,0],![c,d,0]]
    (¬Planar X ∧ ¬Planar (bitLabel 17+X)) ∨ X = 0 ∨ X = bitLabel 17 ∨
    (X = bitLabel 2 ∨ X = bitLabel 8 ∨ X = bitLabel 10 ∨ X = bitLabel 11) ∨
    bitLabel 17 + X = bitLabel 2 ∨ bitLabel 17 + X = bitLabel 8 ∨
    bitLabel 17 + X = bitLabel 10 ∨ bitLabel 17 + X = bitLabel 11 := by
    unfold Planar;decide
  have cases {X} (hx : Possible I X) (he : X = bitLabel 2 ∨ X = bitLabel 8 ∨
      X = bitLabel 10 ∨ X = bitLabel 11) : FourForms I := by
    rcases he with rfl|rfl|rfl|rfl
    · exact .inl hx
    · have ha := hx.swap
      rw [show conjugate swapRows (bitLabel 8) = bitLabel 2 by decide] at ha
      exact .inl ha
    · have ha := hx.shift.add
      rw [show conjugate addRows (bitLabel 17 + bitLabel 10) = bitLabel 2 by decide] at ha
      exact .inl ha
    exact .inr (.inl hx)
  have he : (![![B 0 0,B 0 1,0],![B 1 0,B 1 1,0]] : Label) = B := by
    funext i j;fin_cases i <;> fin_cases j <;> simp [h0,h1]
  specialize hh (B 0 0) (B 0 1) (B 1 0) (B 1 1)
  dsimp only at hh
  rw [he] at hh
  refine hh.imp_right (Or.imp_right (Or.imp_right ?_))
  intro ht
  exact ht.elim (cases h) (cases h.shift)

end Possible

theorem plane_forms (h : Possible I B) :
    (¬Planar B ∧ ¬Planar (bitLabel 17+B)) ∨ B = 0 ∨ B = bitLabel 17 ∨ FourForms I := by
  rcases bits (B 0 2) with h0|h0 <;> rcases bits (B 1 2) with h1|h1
  · exact h.square h0 h1
  · right;right;right
    apply h.swap.extended <;> simp [conjugate,rightTwo,rowAct,applyLabel,swapRows,h0,h1]
  · exact .inr (.inr (.inr (h.extended h0 h1)))
  right;right;right
  apply h.add.extended <;> simp [conjugate,rightTwo,rowAct,applyLabel,addRows,h0,h1,CharTwo.add_self_eq_zero]

theorem pair_left (X Y R : Label) :
    pairLabel (X+Y) R = pairLabel X R + pairLabel Y R := by
  simp [pairLabel,add_dotProduct,add_add_add_comm]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂} {s : Finset I}

set_option synthInstance.maxSize 4096 in
theorem reject2 (h : Priced a b n q) (hs : s.card = 13)
    (he : EquationsOn a s (bitLabel 17) (bitLabel 2)) : False := by
  refine h.blank he (X := (bitLabel 4)) (by unfold Cuts; decide) (by decide) ?_
  intro i hi
  have cover : ∀ a b c d : F₂,
      (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      (b + d ≠ 0 ∨ a + c ≠ 0 ∨ b ≠ 0) →
      (d ≠ 0 ∨ a + b ≠ 0 ∨ c ≠ 0) →
      (d ≠ 0 ∨ a + b ≠ 0 ∨ a + c ≠ 0) →
      (b ≠ 0 ∨ c ≠ 0 ∨ a + d ≠ 0) →
      (b ≠ 0 ∨ c + d ≠ 0 ∨ a + c ≠ 0) →
      (b + d ≠ 0 ∨ a + b + c ≠ 0 ∨ a + b ≠ 0) →
      (b + d ≠ 0 ∨ a + c ≠ 0 ∨ a + b ≠ 0) →
      a = 0 := by decide
  apply cover (pairLabel (bitLabel 4) (label a i))
    (pairLabel (bitLabel 8) (label a i))
    (pairLabel (bitLabel 17) (label a i))
    (pairLabel (bitLabel 32) (label a i))
  all_goals try simp only [← pair_left]
  all_goals refine h.hits hs he ?_ ?_ ?_ ?_ ?_ hi
  all_goals try (unfold Cuts; decide)
  all_goals try (unfold FullTriple; decide)
  all_goals exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩

set_option synthInstance.maxSize 4096 in
theorem reject4 (h : Priced a b n q) (hs : s.card = 13)
    (he : EquationsOn a s (bitLabel 17) (bitLabel 4)) : False := by
  refine h.disjoint hs he (X := (bitLabel 2)) (Y := (bitLabel 27))
    (z := ![0,1]) (f := ![1,0,0]) (g := ![0,0,1])
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Cuts; decide) (by unfold Cuts; decide) (by decide) (by decide)
    (by unfold Cuts; decide) (by unfold Cuts; decide) ?_
  intro i hi
  have cover : ∀ a b c d : F₂,
      (c ≠ 0 ∨ a + b + c ≠ 0 ∨ d ≠ 0) →
      (a ≠ 0 ∨ a + b + c ≠ 0 ∨ d ≠ 0) →
      (b ≠ 0 ∨ a + c ≠ 0 ∨ d ≠ 0) →
      (a + c ≠ 0 ∨ b + c ≠ 0 ∨ d ≠ 0) →
      (c ≠ 0 ∨ a + b + c + d ≠ 0 ∨ a ≠ 0) →
      (c ≠ 0 ∨ a + b + c ≠ 0 ∨ a + d ≠ 0) →
      (c ≠ 0 ∨ a + b + c + d ≠ 0 ∨ b + c ≠ 0) →
      (a ≠ 0 ∨ a + b + c ≠ 0 ∨ c + d ≠ 0) →
      (b ≠ 0 ∨ a + c ≠ 0 ∨ a + d ≠ 0) →
      (a + c ≠ 0 ∨ b + c ≠ 0 ∨ a + d ≠ 0) →
      (a ≠ 0 → b = 0) ∧ (a ≠ 0 ∨ b ≠ 0 → c = 0 ∧ d = 0) := by decide
  rw [show simpleLabel ![0,1] ![1,0,0] = bitLabel 8 by decide,
      show simpleLabel ![0,1] ![0,0,1] = bitLabel 32 by decide]
  apply cover (pairLabel (bitLabel 2) (label a i))
    (pairLabel (bitLabel 27) (label a i))
    (pairLabel (bitLabel 8) (label a i))
    (pairLabel (bitLabel 32) (label a i))
  all_goals try simp only [← pair_left]
  all_goals refine h.hits hs he ?_ ?_ ?_ ?_ ?_ hi
  all_goals try (unfold Cuts; decide)
  all_goals try (unfold FullTriple; decide)
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 2,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 2,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩

set_option synthInstance.maxSize 4096 in
theorem reject11 (h : Priced a b n q) (hs : s.card = 13)
    (he : EquationsOn a s (bitLabel 17) (bitLabel 11)) : False := by
  refine h.blank he (X := (bitLabel 4)) (by unfold Cuts; decide) (by decide) ?_
  intro i hi
  have cover : ∀ a b c d : F₂,
      (b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      (a + c ≠ 0 ∨ b + d ≠ 0 ∨ b ≠ 0) →
      (a + b ≠ 0 ∨ a + c + d ≠ 0 ∨ a + c ≠ 0) →
      (a + b + c ≠ 0 ∨ a + b + d ≠ 0 ∨ a + b ≠ 0) →
      (b ≠ 0 ∨ c ≠ 0 ∨ a + d ≠ 0) →
      (a + b + c ≠ 0 ∨ a + b + d ≠ 0 ∨ b ≠ 0) →
      (a + c ≠ 0 ∨ b + d ≠ 0 ∨ a + b ≠ 0) →
      (a + b ≠ 0 ∨ a + c + d ≠ 0 ∨ c ≠ 0) →
      a = 0 := by decide
  apply cover (pairLabel (bitLabel 4) (label a i))
    (pairLabel (bitLabel 10) (label a i))
    (pairLabel (bitLabel 19) (label a i))
    (pairLabel (bitLabel 32) (label a i))
  all_goals try simp only [← pair_left]
  all_goals refine h.hits hs he ?_ ?_ ?_ ?_ ?_ hi
  all_goals try (unfold Cuts; decide)
  all_goals try (unfold FullTriple; decide)
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩

set_option synthInstance.maxSize 4096 in
theorem reject12 (h : Priced a b n q) (hs : s.card = 13)
    (he : EquationsOn a s (bitLabel 17) (bitLabel 12)) : False := by
  refine h.blank he (X := (bitLabel 31)) (by unfold Cuts; decide) (by decide) ?_
  intro i hi
  have cover : ∀ a b c d : F₂,
      (d ≠ 0 ∨ c ≠ 0 ∨ b ≠ 0) →
      (d ≠ 0 ∨ c ≠ 0 ∨ a + b + c ≠ 0) →
      (b ≠ 0 ∨ a + b + c ≠ 0 ∨ d ≠ 0) →
      (a + b ≠ 0 ∨ b + c + d ≠ 0 ∨ b + c ≠ 0) →
      (a + d ≠ 0 ∨ b + c ≠ 0 ∨ b ≠ 0) →
      (a + b ≠ 0 ∨ b + c + d ≠ 0 ∨ c ≠ 0) →
      (b ≠ 0 ∨ a + b + c ≠ 0 ∨ c + d ≠ 0) →
      (a + d ≠ 0 ∨ b + c ≠ 0 ∨ a + c ≠ 0) →
      a = 0 := by decide
  apply cover (pairLabel (bitLabel 31) (label a i))
    (pairLabel (bitLabel 2) (label a i))
    (pairLabel (bitLabel 12) (label a i))
    (pairLabel (bitLabel 32) (label a i))
  all_goals try simp only [← pair_left]
  all_goals refine h.hits hs he ?_ ?_ ?_ ?_ ?_ hi
  all_goals try (unfold Cuts; decide)
  all_goals try (unfold FullTriple; decide)
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 1,by decide,by decide,by decide⟩
  · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 2,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 0,dir 2,by decide,by decide,by decide⟩
  · exact ⟨dir 1,dir 0,by decide,by decide,by decide⟩
  · exact ⟨dir 2,dir 0,by decide,by decide,by decide⟩

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary.Code

open Module Finset

variable {I : Type} [Fintype I] [DecidableEq I] {a b : PlaneRows F₂ I}
    {n : Axis × Axis → I → F₂} {q : Axis → I → F₂}
    {s : Finset I} {A B : Label}

theorem Priced.other_dyads (h : Priced a b n q) (hs : s.card = 13)
    (he : EquationsOn a s A B) (ha : Planar A) (hn : B ≠ 0) (hd : A ≠ B) :
    ¬Planar B ∧ ¬Planar (A+B) := by
  obtain ⟨e,hA⟩ := ha.normalize
  have H := he.frame e
  rw [hA] at H
  have hp : Possible I (inFrame e B) := ⟨_,_,_,_,_,h.reframe e,hs,H⟩
  rcases plane_forms hp with hh|hh|hh|h₂|h₁₁|h₄|h₁₂
  · rwa [← hA,← inFrame_add,inFrame_planar,inFrame_planar] at hh
  · exact (hn (inFrame_inj e (hh.trans (inFrame_zero e).symm))).elim
  · exact (hd (inFrame_inj e (hA.trans hh.symm))).elim
  · obtain ⟨_,_,_,_,_,p,t,f⟩ := h₂
    exact (reject2 p t f).elim
  · obtain ⟨_,_,_,_,_,p,t,f⟩ := h₁₁
    exact (reject11 p t f).elim
  · obtain ⟨_,_,_,_,_,p,t,f⟩ := h₄
    exact (reject4 p t f).elim
  · obtain ⟨_,_,_,_,_,p,t,f⟩ := h₁₂
    exact (reject12 p t f).elim

theorem equations_basis (hw : width (plane a) sᶜ = 2) :
    ∃ A B, A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧ EquationsOn a s A B := by
  let D := rows (fun i : ↥(sᶜ : Finset I) => atPos (flat a) i.val)
  have hd : finrank F₂ D = 2 := (span_at _ _).trans hw
  let e := Module.finBasisOfFinrankEq F₂ D hd
  let read : D → Label := fun v i j => v.val (i,j)
  have hi : Function.Injective read := fun _ _ h => Subtype.ext (funext fun p =>
    congrFun (congrFun h p.1) p.2)
  refine ⟨read (e 0),read (e 1),fun h => e.ne_zero 0 (hi (show read (e 0) = read 0 from h)),
    fun h => e.ne_zero 1 (hi (show read (e 1) = read 0 from h)),
    fun h => zero_ne_one (e.injective (hi h)),?_⟩
  intro i hi'
  let j : ↥(sᶜ : Finset I) := ⟨i,mem_compl.mpr hi'⟩
  let v : D := ⟨_,row_mem (fun i : ↥(sᶜ : Finset I) => atPos (flat a) i.val) j⟩
  change inTwo _ _ (read v)
  have he := e.sum_repr v
  rw [Fin.sum_univ_two] at he
  rcases bits (e.repr v 0) with h0|h0 <;> rcases bits (e.repr v 1) with h1|h1 <;>
    simp [h0,h1] at he <;> rw [← he]
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr rfl))

theorem Priced.dyad_basis (h : Priced a b n q) (hs : s.card = 13)
    (hw : width (plane a) sᶜ = 2) :
    ∃ A B, A ≠ 0 ∧ B ≠ 0 ∧ A ≠ B ∧ EquationsOn a s A B ∧ ¬Planar A ∧ ¬Planar B := by
  obtain ⟨A,B,ha,hb,hd,he⟩ := equations_basis hw
  have aux {X Y : Label} (hx : X ≠ 0) (hy : Y ≠ 0) (hd : X ≠ Y)
      (he : EquationsOn a s X Y) (hp : Planar X) :
      ∃ U V, U ≠ 0 ∧ V ≠ 0 ∧ U ≠ V ∧ EquationsOn a s U V ∧ ¬Planar U ∧ ¬Planar V := by
    refine ⟨Y,X+Y,hy,fun hz => hd (add_right_cancel (hz.trans (ZModModule.add_self Y).symm)),?_,?_,h.other_dyads hs he hp hy hd⟩
    · exact fun hz => hx (add_right_cancel (hz.symm.trans (zero_add Y).symm))
    simpa only [add_comm Y X] using he.flip.shift
  by_cases hp : Planar A
  · exact aux ha hb hd he hp
  by_cases hp' : Planar B
  · exact aux hb ha hd.symm he.flip hp'
  exact ⟨A,B,ha,hb,hd,he,hp,hp'⟩

omit [DecidableEq I] [Fintype I] in
theorem EquationsOn.narrow {l : Vec} {p : Axis} {y z : Pair} (hp : l p = 1)
    (he : EquationsOn a s (simpleLabel y l) (simpleLabel z l)) : Narrow a s l p := by
  refine ⟨hp,?_⟩
  intro r i k hk
  change label a k r i = l i * label a k r p
  rcases he k hk with h|h|h|h <;> simp [h,simpleLabel,hp,mul_add,mul_comm]

end Lemmata.MatmulRank23.Binary.Code

namespace Lemmata.MatmulRank23.Binary

open Code Module Finset

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {s : Positions} {T : Space}

theorem ExactBlock.dyads (h : ExactBlock d a b c u p T s 13) :
    ∃ (y z : Pair) (l m : Vec), y ≠ 0 ∧ z ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧
      simpleLabel y l ≠ simpleLabel z m ∧
      EquationsOn (projected d a u p) s (simpleLabel y l) (simpleLabel z m) := by
  have hw := h.plane.1.antisymm (h.scheme.width_two h.pivot (by
    rw [card_compl,Fintype.card_fin,h.size];decide))
  obtain ⟨A,B,hA,hB,hd,he,h1,h2⟩ := (h.scheme.priced h.pivot).dyad_basis h.size hw
  obtain ⟨l,r,y,hy⟩ := dyad_axis hA h1
  obtain ⟨m,t,z,hz⟩ := dyad_axis hB h2
  refine ⟨y,z,l,m,hy.nonzero,hz.nonzero,fun h => one_ne_zero (hy.pivot.symm.trans (congrFun h r)),
    fun h => one_ne_zero (hz.pivot.symm.trans (congrFun h t)),?_⟩
  rw [← show A = simpleLabel y l from funext fun i => funext (hy.product i),
    ← show B = simpleLabel z m from funext fun i => funext (hz.product i)]
  exact ⟨hd,he⟩

theorem ExactBlock.wide_axes (h : ExactBlock d a b c u p T s 13)
    (hw : width (rows (table d c)) s = 9) :
    ∃ (y z : Pair) (l m : Vec), y ≠ 0 ∧ z ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0 ∧ l ≠ m ∧
      EquationsOn (projected d a u p) s (simpleLabel y l) (simpleLabel z m) := by
  obtain ⟨y,z,l,m,hy,hz,hl,hm,_,he⟩ := h.dyads
  refine ⟨y,z,l,m,hy,hz,hl,hm,?_,he⟩
  rintro rfl
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hl
  have H := h.scheme.slice h.pivot
  have := H.local_cost (k := 5) h.plane.2 (H.square_find (he.narrow ((bits _).resolve_left hr)))
  have := h.size
  omega

end Lemmata.MatmulRank23.Binary
