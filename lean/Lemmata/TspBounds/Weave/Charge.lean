module

public import Lemmata.TspBounds.Weave.Claims

@[expose] public section

namespace Lemmata.TspBounds

/-! Sum the switch tolls on an arbitrary spanning even multiset. The
calculation uses all actual check traversals and charges every list
edge at most its actual price. -/
noncomputable section
namespace Weave
open Finset TspCount TspCount.Road
open TspWeighted (Reading valid odd odd_false odd_add)
variable {J E F : Type} [DecidableEq J] [Fintype J] [Fintype E] [Fintype F] {k : ℕ}
variable {G : Road (End J) E} {H : Road (End J) F} {t : J → Bool}
  {a : Segment k J → ℕ} {r : End J → ℕ} {m : E → ℕ} {p : F → ℕ}

def read (G : Road (End J) E) (H : Road (End J) F) (m : E → ℕ) (p : F → ℕ) (i : J) : Reading :=
  view (G.deg m (i,false)) (G.deg m (i,true)) (H.deg p (i,false)) (H.deg p (i,true))

def cost (G : Road (End J) E) (H : Road (End J) F) (a : Segment k J → ℕ)
    (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ) (i : J) :=
  charge (a ((i,false),0)) (a ((i,true),0)) (total r i)
    (G.deg m (i,false)) (G.deg m (i,true)) (total (H.deg p) i)

lemma local_charge (h : (assembly k G H t).Spanning (counts a r m p)) (i : J) :
    valid (read G H m p i) ∧ base + unitCost*toll (t i) (read G H m p i) ≤ cost G H a r m p i := by
  have hu (b) : odd (G.deg m (i,b)) = (odd (a ((i,false),0)) ^^ odd (r (i,b))) := by
    have hh := h.even (tip k false (i,b))
    rw [assembly_u,← add_assoc] at hh
    exact (odd_split hh).trans (by rw [parity h])
  have hv (b) : odd (H.deg p (i,b ^^ t i)) = (odd (a ((i,true),0)) ^^ odd (r (i,b))) := by
    have hh := h.even (tip k true (i,b ^^ t i))
    rw [assembly_v,← add_assoc] at hh
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at hh
    exact (odd_split hh).trans (by rw [parity h])
  have h₀ := hv false
  have h₁ := hv true
  rw [Bool.false_xor] at h₀
  rw [Bool.true_xor] at h₁
  exact assess (v := fun b => H.deg p (i,b)) (t i) (hu false) (hu true) h₀ h₁ (exits h.linked i)

omit [DecidableEq J] in
lemma total_sum (u : End J → ℕ) : ∑ i, total u i = ∑ x, u x := by
  rw [Fintype.sum_prod_type]
  simp only [total,Fintype.sum_bool,add_comm]

lemma outlay (h : (assembly k G H t).Linked (counts a r m p)) (hg : Lists G) :
    (∑ i, link/2*(G.deg m (i,false)%2 + G.deg m (i,true)%2)) +
    (∑ i, if claim (G.deg m (i,false)) (G.deg m (i,true)) (total r i) (total (H.deg p) i)
      then 2*link else 0) ≤ link * ∑ e, m e := by
  let : DecidablePred (marked G H r m p) := fun _ => by unfold marked; infer_instance
  let L : Finset J := univ.filter (marked G H r m p)
  have he := funded h hg L (fun _ hi => (mem_filter.mp hi).2)
  have hd : (∑ i, (G.deg m (i,false)%2 + G.deg m (i,true)%2)) = 2 * ∑ e, m e % 2 := by
    rw [← sum_deg G,← total_sum]
    simp only [total,hg.parity]
  rw [← mul_sum,hd,← sum_filter,sum_const,smul_eq_mul]
  change link/2 * (2 * ∑ e, m e % 2) + L.card * (2*link) ≤ _
  unfold link
  omega

lemma path_outlay (hk : k+1 = arm) (h : (assembly k G H t).Spanning (counts a r m p)) :
    (∑ i, armFloor (a ((i,false),0))) + (∑ i, armFloor (a ((i,true),0))) ≤ ∑ e, a e := by
  rw [← sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool,add_comm]
  exact Nat.add_le_add (path_cost hk h _) (path_cost hk h _)

omit [DecidableEq J] in
lemma price_eq (a : Segment k J → ℕ) (r : End J → ℕ) (m : E → ℕ) (p : F → ℕ) :
    prices (counts a r m p) fare =
      (∑ e, a e) + (rail * ∑ e, r e) + (link * ∑ e, m e) + (side * ∑ e, p e) := by
  simp only [prices,Fintype.sum_sum_type,counts,fare,Sum.elim_inl,Sum.elim_inr,mul_one,
    ← sum_mul]
  ring

theorem spanning_charge (hk : k+1 = arm) (hg : Lists G)
    (h : (assembly k G H t).Spanning (counts a r m p)) :
    (∀ i, valid (read G H m p i)) ∧
    (∑ i, (base + unitCost*toll (t i) (read G H m p i))) ≤ prices (counts a r m p) fare := by
  refine ⟨fun i => (local_charge h i).1, (sum_le_sum (s := univ)
    (fun i _ => (local_charge h i).2)).trans ?_⟩
  have hl := outlay h.linked hg
  have ha := path_outlay hk h
  simp only [cost,charge,sum_add_distrib]
  rw [← mul_sum,total_sum,← mul_sum (a := side/2),total_sum,sum_deg,price_eq]
  unfold side
  omega

end Weave
