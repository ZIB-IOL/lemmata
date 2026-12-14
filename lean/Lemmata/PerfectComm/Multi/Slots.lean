module

public import Lemmata.PerfectComm.Multi.Sample

/-! Record counts by orientation. Halving them gives valid integer
demands on every sample that avoids marked edges. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V S X : Finset α}
  {b D : ℕ} {p q : ℝ} {f : Bool} {l r : Logbook α}

def slots (f : Bool) : Logbook α → ℕ
  | [] => 0
  | (g,_)::L => (if f = g then 1 else 0) + slots f L

lemma slot_len (l : Logbook α) (f : Bool) : slots f l ≤ l.length := by
  induction l with
  | nil => simp [slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    rw [slots,List.length_cons]
    split <;> omega

lemma slot_append (f : Bool) (l r : Logbook α) : slots f (l ++ r) = slots f l + slots f r := by
  induction l with
  | nil => simp [slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    rw [List.cons_append,slots,slots,ih,add_assoc]

lemma slot_total (l : Logbook α) : l.length = slots true l + slots false l := by
  induction l with
  | nil => simp [slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    cases g <;> simp only [List.length_cons,slots] <;> simp <;> omega

lemma tally (ok : Clear G l S) {K : Finset α} (ks : K ⊆ S)
    (clique : (color G f).IsClique (K : Set α)) :
    ∑ x ∈ K, hits f x l ≤ slots f l := by
  induction l with
  | nil => simp [hits]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    have bound := ih ok.tail
    simp only [hits,slots,sum_add_distrib]
    by_cases eq : f = g
    · subst g
      simp only [true_and]
      have small : num K (fun x => x ∈ T) ≤ 1 := by
        rw [num_inter,card_le_one]
        intro x hx y hy
        obtain ⟨xk,xt⟩ := mem_inter.mp hx
        obtain ⟨yk,yt⟩ := mem_inter.mp hy
        exact by_contra fun ne =>
          ok f T (by simp) x (ks xk) xt y (ks yk) yt (clique xk yk ne)
      apply Nat.add_le_add _ bound
      simpa [num_inter] using small
    · simpa [eq] using bound

def demand (f : Bool) (l : Logbook α) (x : α) := hits f x l / 2

lemma supply [Fintype α] (ok : Clear G l S) (pg : Perfect (color G f))
    (len : slots f l ≤ 2*b) :
    feasible (color G f) (demand f l) X (fun _ : Fin b => X) S := by
  apply feasible_of_cliques pg
  intro K sub clique
  have le := (tally ok (sub.trans inter_subset_left) clique).trans len
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_sum]
  exact (sum_le_sum (fun x _ => Nat.mul_div_le (hits f x l) 2)).trans le

lemma cover_of_log [Fintype α] (nn : NN w) (pw : 0 < Weighted.mass w V) (pd : 1 ≤ D)
    (eq : Weighted.mass w V = D*p) (xv : X ⊆ V) (pg : Perfect (color G f))
    (len : slots f l ≤ 2*b)
    (pq : 0 ≤ q) (logs : Logged G w q l)
    (size : (trials b D : ℝ)*(l.length*q) ≤ p/4) :
    Enough (demand f l) (color G f) w p b X := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast pd
  have pp := pos_of_mul_pos_right (eq ▸ pw : 0 < (D:ℝ)*p) (by positivity)
  have le : p ≤ Weighted.mass w V := by nlinarith
  apply cover_of_samples nn pw pd eq xv
  apply draws_lower (M:=trials b D) (ok:=Clear G l) nn (by linarith)
    (fun _ ok => supply ok pg len) _ (by simp [Clear]) (by simp)
  intro S sm ok
  obtain ⟨E,em,all⟩ := block nn pq logs S
  have bound := em.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm.le)
    (by positivity : 0 ≤ (l.length:ℝ)*q)).trans size)
  refine ⟨V \ E,sdiff_subset,?_,?_⟩
  · linarith only [nn.diff V E,bound]
  · intro x hx g T h a ha at' y hy yt adj
    have xe := (mem_sdiff.mp hx).2
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hy with hxy | hy
    · exact adj.ne hxy.symm
    · exact xe (all y hy g T h yt _ at' adj.symm)
    · subst y
      exact xe (all a ha g T h at' _ yt adj)
    · exact ok g T h a ha at' y hy yt adj

end Lemmata.PerfectComm.Multi
