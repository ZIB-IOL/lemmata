module

public import Lemmata.TspBounds.Weave.Arms

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior degrees at every city, before choosing a walk. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
variable {J E F : Type} [DecidableEq J] [Fintype J] [Fintype E] [Fintype F] {k : ℕ}

omit [Fintype J] in
lemma mark_tip (b : Bool) (x y : End J) : mark (tip k b x) (tip k b y) = mark x y := by
  simp [mark,(tip_inj k b).eq_iff]

omit [Fintype J] in
lemma mark_off (x y : End J) : mark (tip k false x) (tip k true y) = 0 :=
  ite_eq_right (tip_ne _ _ _)

omit [Fintype J] in
lemma mark_off' (x y : End J) : mark (tip k true x) (tip k false y) = 0 :=
  ite_eq_right (tip_ne _ _ _).symm

variable (G : Road (End J) E) (H : Road (End J) F) (t : J → Bool)
  (a : Segment k J → ℕ) (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ)

lemma bar_u (i : J) (d : Bool) :
    (bars k t).deg r (tip k false (i,d)) = r (i,d) := by
  simp only [deg,inc,bars,mark_tip,mark_off,add_zero]
  simp [mark,mul_ite,eq_comm]

lemma bar_v (i : J) (d : Bool) :
    (bars k t).deg r (tip k true (i,d)) = r (i,d ^^ t i) := by
  simp only [deg,inc,bars,mark_tip,mark_off',zero_add]
  have he (z : End J) : (i,d) = (z.1,z.2 ^^ t z.1) ↔ z = (i,d ^^ t i) := by
    rcases z with ⟨j,b⟩
    simp only [Prod.mk.injEq]
    by_cases h : i = j
    · subst j; cases t i <;> cases b <;> cases d <;> simp
    simp [h,Ne.symm h]
  simp only [mark,he,mul_ite]
  simp

lemma assembly_u (i : J) (d : Bool) :
    (assembly k G H t).deg (counts a r m p) (tip k false (i,d)) =
      a ((i,false), if d then Fin.last k else 0) + (r (i,d) + G.deg m (i,d)) := by
  rw [assembly,deg_join,deg_join,deg_join]
  change (steps k J).deg a _ + ((bars k t).deg r _ +
    ((G.change _).deg m _ + (H.change _).deg p _)) = _
  rw [degree_tip,bar_u]
  simp only [deg,inc,change,Function.comp_apply,mark_tip,mark_off,add_zero,mul_zero,sum_const_zero]

lemma assembly_v (i : J) (d : Bool) :
    (assembly k G H t).deg (counts a r m p) (tip k true (i,d)) =
      a ((i,true), if d then Fin.last k else 0) + (r (i,d ^^ t i) + H.deg p (i,d)) := by
  rw [assembly,deg_join,deg_join,deg_join]
  change (steps k J).deg a _ + ((bars k t).deg r _ +
    ((G.change _).deg m _ + (H.change _).deg p _)) = _
  rw [degree_tip,bar_v]
  simp only [deg,inc,change,Function.comp_apply,mark_tip,mark_off',add_zero,zero_add,mul_zero,
    sum_const_zero]

lemma assembly_middle (i : J × Bool) (j : Fin k) :
    (assembly k G H t).deg (counts a r m p) (centerPt i j) =
      a (i,j.castSucc) + a (i,j.succ) := by
  have he (b) (x : End J) : mark (centerPt i j) (tip k b x) = 0 := ite_eq_right (center_ne _ _ _ _)
  rw [assembly,deg_join,deg_join,deg_join]
  change (steps k J).deg a _ + _ = _
  rw [degree_center]
  simp only [deg,inc,bars,change,Function.comp_apply,he,add_zero,mul_zero,sum_const_zero]

end Weave
