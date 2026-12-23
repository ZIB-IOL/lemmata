module

public import Lemmata.TspBounds.TspKit.TypicalPorts

@[expose] public section

namespace Lemmata.TspBounds

/-! Exterior degree rules for arbitrary multiplicities, including
connectivity credits along the short matching. -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {k n : ℕ} (σ : Route k n) (w : Wiring k n)
  (m : Link k n → ℕ) (p : Slot k n → ℕ)

lemma up_link (j e) : (links σ).deg m (upPin j e) = m (j,e) :=
  Ports.link_degree (ports σ) m (j,e) false
lemma up_check (j e) : (checks σ w).deg p (upPin j e) = 0 :=
  Ports.no_check (ports σ) (triangle w) p (j,e) false
lemma down_link (x) : (links σ).deg m (downPin x) = 0 :=
  Ports.no_link (ports σ) m x
lemma down_check (x) : (checks σ w).deg p (downPin x) = (triangle w).deg p x :=
  Ports.check_degree (ports σ) _ p x

lemma joint_link (v i a e) :
    (links σ).deg m (jointPin (v,i) a e) = m (outgoing σ v i a e) := by
  have he : ports σ (.inl (outgoing σ v i a e,true)) = jointPin (v,i) a e :=
    attached _ _ _ _ _
  rw [← he]
  exact Ports.link_degree _ _ _ _

lemma joint_check (v i a e) :
    (checks σ w).deg p (jointPin (v,i) a e) = 0 := by
  have he : ports σ (.inl (outgoing σ v i a e,true)) = jointPin (v,i) a e :=
    attached _ _ _ _ _
  rw [← he]
  exact Ports.no_check _ _ _ _ _

lemma triangle_deg (i c) :
    (triangle w).deg p (w (i,c)) = p (i,c) + p (i,c-1) := by
  have he (z : Slot k n) : w (i,c) = w (z.1,z.2+1) ↔ z = (i,c-1) := by
    rcases z with ⟨j,a⟩
    simp [eq_comm,eq_sub_iff_add_eq]
  have hf (z : Slot k n) : w (i,c) = w z ↔ z = (i,c) := by simp [eq_comm]
  simp only [deg,inc,mark,triangle,he,hf,mul_add,sum_add_distrib]
  simp [mul_ite]

theorem typed : Typed (links σ) (checks σ w) device := by
  constructor
  · rintro p (j|⟨v,i⟩) e
    · exact up_check σ w p j e
    exact joint_check σ w p v i false e
  · rintro m p (⟨v,j⟩|⟨v,i⟩) e
    · exact down_link σ m (v,j,e)
    exact joint_check σ w p v i true e

def owner (i : Node k n) : Name n := i.elim Prod.fst Prod.fst

lemma lists : Links (links σ) := by
  apply Ports.split_links
  intro i
  let f (z : Node k n) := (owner z).1 = (owner i).1
  refine ⟨f,rfl,?_,?_⟩
  · cases i with
    | inl z =>
      rcases z with ⟨⟨c,j⟩,a⟩
      exact ⟨.inl ((c+1,j),a),by change c+1 ≠ c; simp⟩
    | inr z =>
      rcases z with ⟨⟨c,j⟩,a⟩
      exact ⟨.inr ((c+1,j),a),by change c+1 ≠ c; simp⟩
  rintro ⟨⟨v,j⟩,e⟩
  exact Iff.rfl

end Typical
