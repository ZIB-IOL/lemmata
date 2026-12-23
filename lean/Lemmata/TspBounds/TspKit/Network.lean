module

public import Lemmata.TspBounds.Weave.Charge

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior roads may connect unlike arms. Each device has two rails,
one for each end of its first arm. The two exterior road types distinguish
short links, charged first by parity, and check edges, charged in full. -/
noncomputable section
namespace TspKit
open Finset TspCount TspCount.Road
open Weave (End Point Segment Street tip steps bars counts centerPt tip_inj tip_ne
  center_ne degree_tip degree_center bar_u bar_v)
variable {J E F : Type} {k : ℕ}

abbrev Pin (J : Type) := End (J × Bool)

def endpoint (k : ℕ) (x : Pin J) : Point k J := tip k x.1.2 (x.1.1,x.2)

lemma endpoint_inj (k : ℕ) : Function.Injective (endpoint (J := J) k) := by
  rintro ⟨⟨i,b⟩,x⟩ ⟨⟨j,d⟩,y⟩ h
  have he : b = d := congrArg (fun z => z.1.2) h
  subst d
  have hf : (i,x) = (j,y) := tip_inj k b h
  simp at hf
  simp [hf]

def net (k : ℕ) (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool) :
    Road (Point k J) (Street k J E F) :=
  (steps k J).join ((bars k t).join ((G.change (endpoint k)).join (H.change (endpoint k))))

def railEnd (t : J → Bool) (x : Pin J) : End J :=
  (x.1.1, if x.1.2 then x.2 ^^ t x.1.1 else x.2)

variable [DecidableEq J] [Fintype J] [Fintype E] [Fintype F]
  (G : Road (Pin J) E) (H : Road (Pin J) F) (t : J → Bool)
  (a : Segment k J → ℕ) (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ)

omit [Fintype J] in
lemma at_endpoint (x : Pin J) :
    (G.change (endpoint k)).deg m (endpoint k x) = G.deg m x := by
  simp only [deg,inc,change,Function.comp_apply,mark,(endpoint_inj k).eq_iff]

lemma degree (x : Pin J) :
    (net k G H t).deg (counts a r m p) (endpoint k x) =
    a (x.1, if x.2 then Fin.last k else 0) +
      (r (railEnd t x) + (G.deg m x + H.deg p x)) := by
  rw [net,deg_join,deg_join,deg_join]
  change (steps k J).deg a _ + ((bars k t).deg r _ +
    ((G.change _).deg m _ + (H.change _).deg p _)) = _
  rw [at_endpoint,at_endpoint,endpoint,degree_tip]
  rcases x with ⟨⟨i,b⟩,d⟩
  cases b
  · rw [bar_u]; rfl
  · rw [bar_v]; rfl

lemma middle (i : J × Bool) (j : Fin k) :
    (net k G H t).deg (counts a r m p) (centerPt i j) =
      a (i,j.castSucc) + a (i,j.succ) := by
  have he (b) (x : End J) : mark (centerPt i j) (tip k b x) = 0 := ite_eq_right (center_ne _ _ _ _)
  rw [net,deg_join,deg_join,deg_join]
  change (steps k J).deg a _ + _ = _
  rw [degree_center]
  simp only [deg,inc,bars,change,Function.comp_apply,endpoint,he,add_zero,mul_zero,sum_const_zero]

end TspKit
