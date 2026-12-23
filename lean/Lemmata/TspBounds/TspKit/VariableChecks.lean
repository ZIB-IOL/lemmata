module

public import Lemmata.TspBounds.TspKit.VariableRow

@[expose] public section

namespace Lemmata.TspBounds

/-! Transfer the empty-triangle rule to an arbitrary triangle wiring. -/
noncomputable section
namespace TspKit.Tariff
open Finset TspCount TspCount.Road
open Weave (Color)
variable {J L : Type} [DecidableEq J] [Fintype L]
  {H : Road (Pin J) (L × Color)} {P : J → Tariff}
  {p : L × Color → ℕ} {u v : ℕ}

def support (p : L × Color → ℕ) (e : L × Color) :=
  Row.retained (fun c => p (e.1,c)) e.2

structure Rows (H : Road (Pin J) (L × Color)) (p : L × Color → ℕ)
    (z : Pin J → ℕ) : Prop where
  next : ∀ i c, H.dst (i,c) = H.src (i,c+1)
  distinct : Function.Injective H.src
  degree : ∀ i c, H.deg p (H.src (i,c)) = Row.degree (fun d => p (i,d)) c
  assigned : ∀ i c, z (H.src (i,c)) = Row.assigned (fun d => p (i,d)) c
  outside : ∀ x, (∀ e, H.src e ≠ x) → z x = 0

variable {z : Pin J → ℕ}

lemma Rows.cuts (h : Rows H p z) : Preserves H p (support p) z := by
  intro f hz hs
  rintro ⟨i,c⟩ hc
  rw [h.next]
  apply Row.stable (fun e => p (i,e)) (fun e => f (H.src (i,e))) _ _ c hc
  · intro d hd
    rw [← h.assigned]
    exact hz _ hd
  · intro d hd
    rw [← h.next]
    exact hs (i,d) hd

variable [Fintype J]

lemma Rows.sum (h : Rows H p z) {w : Pin J → ℕ} (a : Pin J → ℕ)
    (ha : ∀ x, (∀ e, H.src e ≠ x) → a x = 0) :
    (∑ x, a x*w x) = ∑ i, ∑ c, a (H.src (i,c))*w (H.src (i,c)) := by
  classical
  rw [← Fintype.sum_prod_type']
  let r : (L × Color) ↪ Pin J := ⟨H.src,h.distinct⟩
  have he : (∑ x, a x*w x) = ∑ x ∈ univ.map r, a x*w x := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro x _ hx
    rw [ha x (fun e he => hx (mem_map.mpr ⟨e,mem_univ _,he⟩)),zero_mul]
  rw [he,sum_map]
  rfl

omit [Fintype J] in
lemma Rows.missing (h : Rows H p z) (x : Pin J) (hx : ∀ e, H.src e ≠ x) :
    H.deg p x = 0 := by
  refine sum_eq_zero ?_
  rintro ⟨i,c⟩ _
  simp [inc,mark,h.next,Ne.symm (hx (i,c)),Ne.symm (hx (i,c+1))]

theorem Rows.budget (h : Rows H p z) (hm : 4*u ≤ 3*v)
    (hw : ∀ e, v ≤ rate P (H.src e)) : Budget u H P p (support p) z := by
  refine ⟨h.cuts,?_⟩
  simp only [edgePrice]
  rw [← H.deg_test,h.sum _ h.outside,h.sum _ h.missing,Fintype.sum_prod_type,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [h.degree,h.assigned,support]
  exact Row.budget (fun c => p (i,c)) hm (fun c => rate P (H.src (i,c))) (fun c => hw (i,c))

end TspKit.Tariff
