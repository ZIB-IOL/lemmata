module

public import Lemmata.PerfectComm.Iterated.Boundary

/-! A short weighted dominating list. We permit uncovered high vertices
of total mass at most q, so no logarithm of the graph order is needed. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V X S : Finset α} {q : ℝ} {m : ℕ}

def hot (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) :=
  V.filter fun x => q < deg G w V x

lemma hot_sub (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q : ℝ) :
    hot G w V q ⊆ V := filter_subset ..

private lemma pick_vertex (nn : NN w) (pq : 0 < q) (pr : 0 < m)
    (cap : Weighted.mass w V ≤ m*q) (xh : X ⊆ hot G w V q)
    (big : q < Weighted.mass w X) :
    ∃ a ∈ V, q/m ≤ deg G w X a := by
  by_contra! no
  have low (x) (hx : x ∈ X) : q ≤ deg G w V x := (mem_filter.mp (xh hx)).2.le
  have h := (nn.cross low (fun v hv => (no v hv).le)).trans
    (mul_le_mul_of_nonneg_right cap (by positivity))
  have eq : (m:ℝ)*q*(q/m) = q*q := by field_simp
  exact (mul_lt_mul_of_pos_right big pq).not_ge (h.trans_eq eq)

lemma dominate (G : SimpleGraph α) (nn : NN w) (pq : 0 < q) (pr : 0 < m)
    (cap : Weighted.mass w V ≤ m*q) :
    ∃ S ⊆ V, S.card ≤ m^2 ∧
      Weighted.mass w (hot G w V q \ shadow G V S) ≤ q := by
  let H := hot G w V q
  let left (A : Finset α) := H \ shadow G V A
  have make (i : ℕ) : ∃ A ⊆ V, A.card ≤ i ∧
      (Weighted.mass w (left A) ≤ q ∨ Weighted.mass w (left A) + i*(q/m) ≤ m*q) := by
    induction i with
    | zero =>
      refine ⟨∅,empty_subset _,le_rfl,.inr ?_⟩
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact (nn.mono (sdiff_subset.trans (hot_sub ..))).trans cap
    | succ i ih =>
      obtain ⟨A,av,ac,budget⟩ := ih
      by_cases enough : Weighted.mass w (left A) ≤ q
      · exact ⟨A,av,by omega,.inl enough⟩
      obtain ⟨a,ha,hits⟩ := pick_vertex nn pq pr cap
        (show left A ⊆ hot G w V q from sdiff_subset) (lt_of_not_ge enough)
      refine ⟨insert a A,insert_subset ha av,(card_insert_le ..).trans (by omega),.inr ?_⟩
      have eq : left (insert a A) = left A \ nbr G (left A) a := by
        ext u
        have hu : u ∈ H → u ∈ V := fun h => (mem_filter.mp h).1
        simp [left]
        tauto
      have h : Weighted.mass w (left A \ nbr G (left A) a) +
          deg G w (left A) a = Weighted.mass w (left A) :=
        sum_sdiff (nbr_sub ..)
      rw [eq,Nat.cast_succ]
      linarith only [budget.resolve_left enough,h,hits]
  obtain ⟨A,av,ac,budget⟩ := make (m^2)
  refine ⟨A,av,ac,?_⟩
  rcases budget with h | h
  · exact h
  have eq : ((m^2:ℕ):ℝ)*(q/m) = m*q := by push_cast; field_simp
  change Weighted.mass w (left A) ≤ q
  linarith only [h,eq,pq]

end Lemmata.PerfectComm.Iterated
