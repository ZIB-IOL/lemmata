module

public import Lemmata.PerfectComm.Iterated.Nine

/-! The weak perfect graph theorem from integer weighted coloring.
A clique meets every maximum stable set, so removing it lowers the
number of colors needed in the complement by one. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Colored
open Finset Classical Weighted
variable {α : Type} [Fintype α] {G : SimpleGraph α} {V : Finset α} {k : ℕ}

private lemma meet (pg : Perfect G)
    (bound : ∀ S : Finset α, S ⊆ V → G.IsIndepSet (S : Set α) → S.card ≤ k+1) :
    ∃ K : Finset α, G.IsClique (K : Set α) ∧
      ∀ S : Finset α, S ⊆ V → G.IsIndepSet (S : Set α) → Disjoint S K → S.card ≤ k := by
  let F := V.powerset.filter fun (S : Finset α) => G.IsIndepSet (S : Set α) ∧ S.card = k+1
  have inside (S) (hs : S ∈ F) : S ⊆ V := mem_powerset.mp (mem_filter.mp hs).1
  let w (x : α) := ∑ S ∈ F, bit (x ∈ S)
  by_contra no
  have misses (K : Finset α) (kh : G.IsClique (K : Set α)) :
      ∃ S ∈ F, Disjoint S K := by
    by_contra bad
    apply no
    refine ⟨K,kh,?_⟩
    intro S sv sh dis
    have := bound S sv sh
    by_contra sk
    exact bad ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sv,sh,by omega⟩,dis⟩
  have load : Load G w (F.card-1) := by
    intro K kh
    obtain ⟨S,sf,sk⟩ := misses K kh
    have low : ∑ x ∈ K, w x < F.card := by
      unfold w
      rw [sum_comm]
      apply lt_of_lt_of_eq (b:=∑ _ ∈ F, (1:ℕ)) _ (by simp)
      apply sum_lt_sum
      · exact fun T tf => one_common kh (mem_filter.mp tf).2.1
      · refine ⟨S,sf,?_⟩
        change num K (fun x => x ∈ S) < 1
        rw [num_inter,disjoint_iff_inter_eq_empty.mp sk.symm]
        simp
    omega
  have pf : 0 < F.card :=
    card_pos.mpr (by obtain ⟨S,h,_⟩ := misses ∅ (by simp); exact ⟨S,h⟩)
  obtain ⟨D,stable,eq⟩ := pg.weighted load
  have dv (i) (hi : i ∈ range (F.card-1)) : D i ⊆ V := by
    intro x hx
    by_contra xv
    have z : w x = 0 := by
      apply sum_eq_zero
      intro S hs
      have : x ∉ S := fun e => xv (inside S hs e)
      simp [bit,this]
    have lt : 0 < w x := by
      rw [eq]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by simp [bit,hx]⟩
    omega
  have big : ∑ x, w x = F.card*(k+1) := by
    unfold w
    rw [sum_comm]
    apply sum_const_nat
    intro S sf
    change num univ (fun x => x ∈ S) = k+1
    rw [num_inter,univ_inter]
    exact (mem_filter.mp sf).2.2
  have small : ∑ x, w x ≤ (F.card-1)*(k+1) := by
    simp only [eq]
    rw [sum_comm]
    apply le_trans (b:=∑ _ ∈ range (F.card-1), (k+1)) _ (by simp)
    apply sum_le_sum
    intro i hi
    change num univ (fun x => x ∈ D i) ≤ k+1
    rw [num_inter,univ_inter]
    exact bound _ (dv i hi) (stable i hi)
  rw [big] at small
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos k))) small

theorem dual (pg : Perfect G) : Perfect Gᶜ := by
  intro V k bound
  induction k generalizing V with
  | zero =>
    have no (x) (hx : x ∈ V) : False := by
      have h := bound {x} (singleton_subset_iff.mpr hx) (by simp)
      simp at h
    exact ⟨fun _ => 0,fun x hx => (no x hx).elim,fun x hx => (no x hx).elim⟩
  | succ k ih =>
    obtain ⟨K,kh,hit⟩ := meet pg (fun S sv sh => bound S sv (G.isClique_compl.mpr sh))
    have less (S : Finset α) (sub : S ⊆ V \ K) (sl : Gᶜ.IsClique (S : Set α)) :
        S.card ≤ k := hit _ (sub.trans sdiff_subset) (G.isClique_compl.mp sl)
      (disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sub h)).2))
    obtain ⟨f,fl,proper⟩ := ih (V \ K) less
    refine ⟨fun x => if x ∈ K then k else f x,?_,?_⟩
    · intro x hx
      dsimp only
      split
      · omega
      · rename_i no
        exact (fl _ (mem_sdiff.mpr ⟨hx,no⟩)).trans (Nat.lt_succ_self _)
    · intro x hx y hy adj
      have ne := adj.ne
      dsimp only
      split <;> split
      · rename_i xk yk
        exact (other adj (kh xk yk ne)).elim
      · rename_i _ yk
        exact (fl _ (mem_sdiff.mpr ⟨hy,yk⟩)).ne'
      · rename_i xk _
        exact (fl _ (mem_sdiff.mpr ⟨hx,xk⟩)).ne
      · rename_i xk yk
        exact proper _ (mem_sdiff.mpr ⟨hx,xk⟩) _ (mem_sdiff.mpr ⟨hy,yk⟩) adj

theorem perfect_color (pg : Perfect G) (f : Bool) : Perfect (color G f) := by
  cases f
  · exact dual pg
  · exact pg

end Lemmata.PerfectComm.Colored
