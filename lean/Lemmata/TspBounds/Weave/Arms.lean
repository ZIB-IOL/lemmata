module

public import Lemmata.TspBounds.Weave.Prices
public import Lemmata.TspBounds.Common.Expand

@[expose] public section

namespace Lemmata.TspBounds

/-! A street consists of two arms per switch, rails, list links
and check edges. Endpoints of the exterior roads are indexed by
(switch, contact), with one road for each arm type. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
open TspWeighted (odd odd_false odd_add)
variable {J E F : Type} {k : ℕ}

abbrev End (J : Type) := J × Bool
abbrev Point (k : ℕ) (J : Type) := (J × Bool) × Fin (k+2)
abbrev Segment (k : ℕ) (J : Type) := (J × Bool) × Fin (k+1)
abbrev Street (k : ℕ) (J E F : Type) := Segment k J ⊕ End J ⊕ E ⊕ F

def tip (k : ℕ) (a : Bool) (x : End J) : Point k J :=
  ((x.1,a),if x.2 then Fin.last (k+1) else 0)

def steps (k : ℕ) (J : Type) : Road (Point k J) (Segment k J) where
  src e := (e.1,e.2.castSucc)
  dst e := (e.1,e.2.succ)

def bars (k : ℕ) (t : J → Bool) : Road (Point k J) (End J) where
  src := tip k false
  dst e := tip k true (e.1,e.2 ^^ t e.1)

def assembly (k : ℕ) (G : Road (End J) E) (H : Road (End J) F) (t : J → Bool) :
    Road (Point k J) (Street k J E F) :=
  (steps k J).join ((bars k t).join ((G.change (tip k false)).join (H.change (tip k true))))

def counts (a : Segment k J → ℕ) (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ) :
    Street k J E F → ℕ :=
  Sum.elim a (Sum.elim r (Sum.elim m p))

def fare : Street k J E F → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => rail) (Sum.elim (fun _ => link) (fun _ => side)))

lemma tip_inj (k : ℕ) (a : Bool) : Function.Injective (tip (J := J) k a) := by
  rintro ⟨i,u⟩ ⟨j,v⟩
  cases u <;> cases v <;> simp [tip]

lemma tip_ne (k : ℕ) (x y : End J) : tip k false x ≠ tip k true y :=
  fun h => Bool.false_ne_true (congrArg (fun z => z.1.2) h)

def centerPt (a : J × Bool) (j : Fin k) : Point k J := (a,j.castSucc.succ)

lemma center_ne (a : J × Bool) (j : Fin k) (b : Bool) (x : End J) :
    centerPt a j ≠ tip k b x := by
  intro h
  have he := congrArg (fun z : Point k J => z.2.val) h
  cases hx : x.2 <;> simp [centerPt,tip,hx] at he
  omega

lemma everywhere (P : Point k J → Prop) (ht : ∀ a x, P (tip k a x))
    (hm : ∀ a j, P (centerPt a j)) : ∀ v, P v := by
  rintro ⟨⟨i,b⟩,j⟩
  cases j using Fin.cases with
  | zero => exact ht b (i,false)
  | succ j =>
    cases j using Fin.lastCases with
    | last => exact ht b (i,true)
    | cast j => exact hm (i,b) j

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]

lemma degree_tip (a : Segment k J → ℕ) (i : J) (b d : Bool) :
    (steps k J).deg a (tip k b (i,d)) = a ((i,b), if d then Fin.last k else 0) := by
  rw [deg,sum_eq_single_of_mem _ (mem_univ ((i,b), if d then Fin.last k else 0))]
  · cases d <;> simp [steps,tip,inc,mark]
    grind
  · rintro ⟨v,j⟩ _ hn
    cases d <;> simp [inc,mark,steps,tip] at hn ⊢ <;> grind

lemma degree_center (a : Segment k J → ℕ) (v : J × Bool) (j : Fin k) :
    (steps k J).deg a (centerPt v j) = a (v,j.castSucc) + a (v,j.succ) := by
  simp only [deg,inc,mul_add,sum_add_distrib]
  rw [add_comm (a _)]
  congr 1
  · rw [sum_eq_single_of_mem (v,j.succ) (mem_univ _)]
    · simp [steps,centerPt,mark,Fin.castSucc_succ]
    · rintro ⟨w,i⟩ _ hn
      simp [steps,centerPt,mark] at hn ⊢
      grind
  · rw [sum_eq_single_of_mem (v,j.castSucc) (mem_univ _)]
    · simp [steps,centerPt,mark]
    · rintro ⟨w,i⟩ _ hn
      simp [steps,centerPt,mark] at hn ⊢
      grind

end Weave
