module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Select

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Elementary counts on the chain and its branches. Interior edges
are indexed by their child, so even at a tip each incidence is unique.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} [NeZero k] {p q : Pos k} {J : Finset (Pos k)}

def nextC (i : Fin k) : Fin k := if h : i.val+1 < k then ⟨i.val+1,h⟩ else i

lemma inc_small (p : Pos k) : (inc p).card ≤ 3 := by
  rcases p with i | (i | i)
  · have hh : inc (c i) ⊆ {c i,c (nextC i),y i} := by
      intro q hq
      obtain ⟨he,hm⟩ := mem_filter.mp hq
      rcases mem_insert.mp hm with h | h
      · exact mem_insert.mpr (Or.inl h.symm)
      have hp := mem_singleton.mp h
      rcases q with j | (j | j)
      · have hi : i = back j := Sum.inl.inj hp
        have hj : j ≠ 0 := by simpa [center,c] using he
        have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have h₁ : i.val+1 = j.val := by rw [hi,back]; dsimp; omega
        have h₂ : nextC i = j := by
          unfold nextC
          rw [dite_eq_left (show i.val+1 < k by omega)]
          exact Fin.ext h₁
        exact mem_insert_of_mem (mem_insert.mpr (Or.inl (by rw [h₂])))
      · have hi : i = j := Sum.inl.inj hp
        subst j
        simp [y]
      · simp [c,parent,y] at hp
    refine (card_le_card hh).trans ((card_insert_le _ _).trans ?_)
    have ht : (insert (c (nextC i)) {y i} : Finset (Pos k)).card ≤ 2 := by simp [c,y]
    omega
  · have hh : inc (y i) ⊆ {y i,x i} := by
      intro q hq
      have hm := (mem_filter.mp hq).2
      rcases mem_insert.mp hm with h | h
      · exact mem_insert.mpr (Or.inl h.symm)
      have hp := mem_singleton.mp h
      rcases q with j | (j | j)
      · simp [y,parent,c] at hp
      · simp [y,parent,c] at hp
      · have hi : i = j := Sum.inl.inj (Sum.inr.inj hp)
        subst j
        simp [x]
    exact (card_le_card hh).trans (by simp [y,x])
  · change (inc (x i)).card ≤ 3
    simp [inc_x]

def coeff (p : Pos k) := ((inc p).card:ℝ) + test (Tip p) - 1

@[simp] lemma coeff_x (i : Fin k) : coeff (x i) = 1 := by
  simp [coeff,inc_x,test]

lemma coeff_nn (p : Pos k) : 0 ≤ coeff p := by
  have hv : 1 ≤ ((inc p).card:ℝ) := by exact_mod_cast card_pos.mpr (inc_nonempty p)
  unfold coeff
  linarith [test_nn (Tip p)]

lemma coeff_le (p : Pos k) : coeff p ≤ 3 := by
  have hv : ((inc p).card:ℝ) ≤ 3 := by exact_mod_cast inc_small p
  unfold coeff
  linarith [test_le (Tip p)]

lemma inc_sum (f : Pos k → Pos k → ℝ) :
    (∑ p, ∑ q ∈ inc p, f p q) =
      ∑ q ∈ edges k, (f q q + f (parent q) q) := by
  simp only [inc,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,ends,
    sum_insert (by simpa using distinct hq),sum_singleton]

lemma sum_tip (k : ℕ) [NeZero k] : (∑ p : Pos k, test (Tip p)) = k := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [test,Tip,x]

lemma card_edges_real (k : ℕ) [NeZero k] : ((edges k).card:ℝ) = 3*k-1 := by
  have hk : 0 < k := NeZero.pos k
  rw [edges_card,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]

lemma degree_sum (k : ℕ) [NeZero k] : (∑ p : Pos k, ((inc p).card:ℝ)) = 2*(3*k-1) := by
  have hh := inc_sum (k := k) (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_edges_real] at hh
  linarith

lemma coeff_sum (k : ℕ) [NeZero k] : (∑ p : Pos k, coeff p) = 4*k-2 := by
  unfold coeff
  rw [sum_sub_distrib,sum_add_distrib,degree_sum,sum_tip,sum_const,nsmul_eq_mul,card_univ,
    card_interior,Nat.cast_mul,Nat.cast_ofNat]
  ring

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
