module

public import Lemmata.TspBounds.TspKit.PrismExpand

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Cancellation for small cuts takes place inside each packet. Count
a position once if and only if exactly one selected row uses it. The
resulting list character contradicts sparsity for any nonempty cut. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open Typical (Row Slot Switch Contact Wiring join source names endOf marks border
  support boundary evenLists)
open FixedHost.Rank (chi sign Cube)
open Weave (Color Name)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n t d K : ℕ} {D : Draw l n} {S : Finset (Row (5*l) n)}

def frontier (S : Finset (Row (5*l) n)) :=
  univ.filter fun p : Row l n × Role => active (brush S p.1) p.2

lemma frontier_sub (S : Finset (Row (5*l) n)) :
    frontier S ⊆ Packet.slots Role (touched S) := by
  rintro ⟨i,p⟩ h
  refine mem_product.mpr ⟨in_touched.mpr ?_,mem_univ _⟩
  have hh : active (brush S i) p = true := (mem_filter.mp h).2
  by_contra! h'
  have he (r) : brush S i r = false := by simpa using h' r
  cases p <;> simp [active,he] at hh

lemma frontier_le (S : Finset (Row (5*l) n)) : 3*#(touched S) ≤ #(frontier S) := by
  rw [← total_slices]
  calc
    _ = ∑ _i ∈ touched S, 3 := by simp [mul_comm]
    _ ≤ ∑ i ∈ touched S, #(TspCount.slice (frontier S) i) := by
      refine sum_le_sum fun i hi => ?_
      simpa [TspCount.slice,frontier] using three (brush S i) (in_touched.mp hi)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

lemma pin_pay (D : Draw l n) (S : Finset (Row (5*l) n)) (v : Cube (Name n)) :
    chi S (Typical.linear (wire D) fun j => v j.1) =
      ∏ p ∈ frontier S, sign (v (label D p)) := by
  rw [Typical.slot_order,← Equiv.prod_comp (fan l n),Fintype.prod_sum_type,
    Fintype.prod_prod_type,frontier,prod_filter,
    ← Equiv.prod_comp (Equiv.prodSumDistrib (Row l n) (Fin 6) Color).symm,Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun p _ => ?_
    have he (b) : (source (wire D) (fan l n (.inl (p,b)))).1 = (D.1 p).1 := by
      change ((wire D) (pin l n (p.1,.inl (p.2,b)))).1 = _
      rw [inner_pin]
      rfl
    rw [Fintype.prod_bool,he,he]
    exact Typical.edge_factor (brush S p.1 (leg p.2 false)) (brush S p.1 (leg p.2 true))
      (v (D.1 p).1)
  refine prod_congr rfl fun z _ => ?_
  have he : (source (wire D) (fan l n (.inr z))).1 = names D.2 z := by
    change ((wire D) (pin l n (z.1,.inr z.2))).1 = _
    rw [outer_pin]
    rfl
  rw [he]
  rfl

lemma quiet {D : Draw l n} (he : evenLists (wire D) S) (v : Name n) :
    ¬ Odd ((frontier S).filter fun z => label D z = v).card := by
  have hh := he (fun a => decide (a = v))
  rw [pin_pay D S (fun a => decide (a = v))] at hh
  have hb (j : Row l n × Role) : sign (decide (label D j = v)) =
      (if label D j = v then -1 else 1 : ℝ) := by
    by_cases h : label D j = v <;> simp [sign,h]
  simp only [hb,← prod_filter,prod_const] at hh
  intro ho
  have ht := ho.neg_one_pow (α := ℝ)
  linarith

lemma Regular.empty (r : Regular D d t K) (hs : 2*S.card ≤ 4*(5*l)*n)
    (hu : support (wire D) S ≤ d) (he : evenLists (wire D) S) : S = ∅ := by
  by_contra hb
  have hn : (touched S).Nonempty := (nonempty_iff_ne_empty.mpr hb).image _
  obtain ⟨v,hv⟩ := r.sparse (touched S) hn (card_image_le.trans (r.short hs hu))
    (frontier S) (frontier_sub S) (frontier_le S)
  exact quiet he v hv

lemma Regular.extreme (r : Regular D d t K) (hu : support (wire D) S ≤ d)
    (he : evenLists (wire D) S) : S = ∅ ∨ S = univ := by
  rcases le_total (2*S.card) (4*(5*l)*n) with hl|hl
  · exact Or.inl (r.empty hl hu he)
  have hc : 2*Sᶜ.card ≤ 4*(5*l)*n := by rw [card_compl,Fintype.card_fin]; omega
  have hh := r.empty hc ((Typical.support_compl _ _).trans_le hu) he.compl
  exact Or.inr (by simpa using congrArg (fun x : Finset (Row (5*l) n) => xᶜ) hh)

theorem Regular.linked (r : Regular D d t K) : Typical.Connected (wire D) := by
  intro S h
  have hz : support (wire D) S = 0 := card_eq_zero.mpr h
  refine r.extreme (by rw [hz]; exact Nat.zero_le _) ?_
  intro v
  rw [Typical.on_boundary,h,FixedHost.Rank.chi_empty]

theorem Regular.uniform [NeZero l] [NeZero n] (r : Regular D d t K) :
    Nonempty (Typical.Clean (wire D)) ∧
    FixedHost.Rank.UniformTo (fun y : Typical.Clean (wire D) => Typical.twist y.val) d := by
  apply TspWeighted.conditional Typical.twist_shift (Typical.eq_shift (wire D))
  intro A U ha h
  simp_rw [Typical.project_chi] at h
  obtain ⟨rfl,he⟩ := Typical.joint_char A (Typical.project U) h
  have hp := (r.extreme (S := Typical.project U) ha he).resolve_right (Typical.proper U)
  have hs : U = ∅ := by simpa [Typical.project] using hp
  rw [hp]
  exact ⟨by ext; simp [boundary,border,Cut.split,Typical.mask_at],hs⟩

end Prism
