module

public import Lemmata.PerfectComm.Labels

/-! Counting directed templates on five ordered vertices, with repetitions. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type}

def tally (V : Finset α) (F : α → α → α → α → α → Prop) : ℕ :=
  ∑ a ∈ V, ∑ b ∈ V, ∑ c ∈ V, ∑ d ∈ V, ∑ e ∈ V, bit (F a b c d e)

def pattern (ab ac ad ae bc bd be cd ce de : RelationOn α) (a b c d e : α) : Prop :=
  ab a b ∧ ac a c ∧ ad a d ∧ ae a e ∧ bc b c ∧ bd b d ∧ be b e ∧ cd c d ∧ ce c e ∧ de d e

def cycles (E N : RelationOn α) := pattern E N N E E N N E N E

private lemma rect5 {A : RelationOn α} {V : Finset α} {r D : ℕ} (L : Labels V A r D)
    (X Y : α → α → α → α → Prop) :
    tally V (fun a b c x y => X a b c x ∧ Y a b c y ∧ L.pred x y) ≤
    r * tally V (fun a b c x y => X a b c x ∧ Y a b c y ∧ A x y) +
      V.card ^ 3 * (V.card ^ 2 / D) := by
  let k := V.card ^ 2 / D
  have hh : V.card ^ 3 * k = ∑ _a ∈ V, ∑ _b ∈ V, ∑ _c ∈ V, k := by
    simp [mul_assoc, pow_succ]
  unfold tally
  rw [hh]
  iterate 3
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro _ _
  exact L.rect _ _

private lemma swap0 (V : Finset α) (f : α → α → α → α → α → Prop) :
    tally V f = tally V (fun a b c d e => f b a c d e) := by
  unfold tally
  exact sum_comm

private lemma swap1 (V : Finset α) (f : α → α → α → α → α → Prop) :
    tally V f = tally V (fun a b c d e => f a c b d e) := by
  unfold tally
  apply sum_congr rfl
  intro _ _
  exact sum_comm

private lemma swap2 (V : Finset α) (f : α → α → α → α → α → Prop) :
    tally V f = tally V (fun a b c d e => f a b d c e) := by
  unfold tally
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  exact sum_comm

private lemma swap3 (V : Finset α) (f : α → α → α → α → α → Prop) :
    tally V f = tally V (fun a b c d e => f a b c e d) := by
  unfold tally
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  exact sum_comm

-- Each comparison fixes the other three coordinates. The remaining conditions
-- split into a row test and a column test. No adjacency symmetry is used.

set_option maxHeartbeats 1500000 in
private lemma change_ab {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ac ad ae bc bd be cd ce de : RelationOn α) :
    tally V (pattern L.pred ac ad ae bc bd be cd ce de) ≤
    r * tally V (pattern A ac ad ae bc bd be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap1, swap2, swap3, swap0, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap1, swap2, swap3, swap0, swap1, swap2]
  have h := rect5 L
    (fun c d e a => ac a c ∧ ad a d ∧ ae a e ∧ cd c d ∧ ce c e ∧ de d e)
    (fun c d e b => bc b c ∧ bd b d ∧ be b e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_ac {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ad ae bc bd be cd ce de : RelationOn α) :
    tally V (pattern ab L.pred ad ae bc bd be cd ce de) ≤
    r * tally V (pattern ab A ad ae bc bd be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap2, swap3, swap0, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap2, swap3, swap0, swap1, swap2]
  have h := rect5 L
    (fun b d e a => ab a b ∧ ad a d ∧ ae a e ∧ bd b d ∧ be b e ∧ de d e)
    (fun b d e c => bc b c ∧ cd c d ∧ ce c e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_ad {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ae bc bd be cd ce de : RelationOn α) :
    tally V (pattern ab ac L.pred ae bc bd be cd ce de) ≤
    r * tally V (pattern ab ac A ae bc bd be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap3, swap0, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap3, swap0, swap1, swap2]
  have h := rect5 L
    (fun b c e a => ab a b ∧ ac a c ∧ ae a e ∧ bc b c ∧ be b e ∧ ce c e)
    (fun b c e d => bd b d ∧ cd c d ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_ae {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad bc bd be cd ce de : RelationOn α) :
    tally V (pattern ab ac ad L.pred bc bd be cd ce de) ≤
    r * tally V (pattern ab ac ad A bc bd be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap0, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap0, swap1, swap2]
  have h := rect5 L
    (fun b c d a => ab a b ∧ ac a c ∧ ad a d ∧ bc b c ∧ bd b d ∧ cd c d)
    (fun b c d e => be b e ∧ ce c e ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_bc {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bd be cd ce de : RelationOn α) :
    tally V (pattern ab ac ad ae L.pred bd be cd ce de) ≤
    r * tally V (pattern ab ac ad ae A bd be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap2, swap3, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap2, swap3, swap1, swap2]
  have h := rect5 L
    (fun a d e b => ab a b ∧ ad a d ∧ ae a e ∧ bd b d ∧ be b e ∧ de d e)
    (fun a d e c => ac a c ∧ cd c d ∧ ce c e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_bd {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bc be cd ce de : RelationOn α) :
    tally V (pattern ab ac ad ae bc L.pred be cd ce de) ≤
    r * tally V (pattern ab ac ad ae bc A be cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap3, swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap3, swap1, swap2]
  have h := rect5 L
    (fun a c e b => ab a b ∧ ac a c ∧ ae a e ∧ bc b c ∧ be b e ∧ ce c e)
    (fun a c e d => ad a d ∧ cd c d ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_be {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bc bd cd ce de : RelationOn α) :
    tally V (pattern ab ac ad ae bc bd L.pred cd ce de) ≤
    r * tally V (pattern ab ac ad ae bc bd A cd ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap1, swap2]
  conv => rhs; lhs; rhs; rw [swap1, swap2]
  have h := rect5 L
    (fun a c d b => ab a b ∧ ac a c ∧ ad a d ∧ bc b c ∧ bd b d ∧ cd c d)
    (fun a c d e => ae a e ∧ ce c e ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_cd {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bc bd be ce de : RelationOn α) :
    tally V (pattern ab ac ad ae bc bd be L.pred ce de) ≤
    r * tally V (pattern ab ac ad ae bc bd be A ce de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap3, swap2]
  conv => rhs; lhs; rhs; rw [swap3, swap2]
  have h := rect5 L
    (fun a b e c => ab a b ∧ ac a c ∧ ae a e ∧ bc b c ∧ be b e ∧ ce c e)
    (fun a b e d => ad a d ∧ bd b d ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_ce {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bc bd be cd de : RelationOn α) :
    tally V (pattern ab ac ad ae bc bd be cd L.pred de) ≤
    r * tally V (pattern ab ac ad ae bc bd be cd A de) + V.card ^ 3 * (V.card ^ 2 / D) := by
  conv => lhs; rw [swap2]
  conv => rhs; lhs; rhs; rw [swap2]
  have h := rect5 L
    (fun a b d c => ab a b ∧ ac a c ∧ ad a d ∧ bc b c ∧ bd b d ∧ cd c d)
    (fun a b d e => ae a e ∧ be b e ∧ de d e)
  simpa only [pattern, and_assoc, and_left_comm, and_comm] using h

set_option maxHeartbeats 1500000 in
private lemma change_de {V : Finset α} {A : RelationOn α} {r D : ℕ} (L : Labels V A r D)
    (ab ac ad ae bc bd be cd ce : RelationOn α) :
    tally V (pattern ab ac ad ae bc bd be cd ce L.pred) ≤
    r * tally V (pattern ab ac ad ae bc bd be cd ce A) + V.card ^ 3 * (V.card ^ 2 / D) := by
  have h := rect5 L
    (fun a b c d => ab a b ∧ ac a c ∧ ad a d ∧ bc b c ∧ bd b d ∧ cd c d)
    (fun a b c e => ae a e ∧ be b e ∧ ce c e)
  simpa only [tally, pattern, and_assoc, and_left_comm, and_comm] using h

private lemma accumulate {u v e r k : ℕ} (hr : 0 < r)
    (hu : u ≤ r * v + e) (hv : v ≤ k * r^k * e) :
    u ≤ (k+1) * r^(k+1) * e := by
  calc
    u ≤ r * (k*r^k*e) + e := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left r hv) _)
    _ ≤ r * (k*r^k*e) + r^(k+1) * e := by
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left e (by positivity)) _
    _ = _ := by ring

/-- Transferring one pair at a time costs at most ten additive errors,
each magnified by at most ten factors of r. -/
theorem cycles_upper {V : Finset α} {E N : RelationOn α} {r D : ℕ}
    (L : Labels V E r D) (M : Labels V N r D) (hr : 0 < r)
    (free : ∀ a b c d e, ¬cycles E N a b c d e) :
    tally V (cycles L.pred M.pred) ≤ 10 * r^10 * (V.card ^ 3 * (V.card ^ 2 / D)) := by
  have z : tally V (cycles E N) ≤ 0 * r^0 * (V.card ^ 3 * (V.card ^ 2 / D)) := by
    simp [tally,bit,free]
  have z := accumulate hr (change_de L E N N E E N N E N) z
  have z := accumulate hr (change_ce M E N N E E N N E L.pred) z
  have z := accumulate hr (change_cd L E N N E E N N M.pred L.pred) z
  have z := accumulate hr (change_be M E N N E E N L.pred M.pred L.pred) z
  have z := accumulate hr (change_bd M E N N E E M.pred L.pred M.pred L.pred) z
  have z := accumulate hr (change_bc L E N N E M.pred M.pred L.pred M.pred L.pred) z
  have z := accumulate hr (change_ae L E N N L.pred M.pred M.pred L.pred M.pred L.pred) z
  have z := accumulate hr (change_ad M E N L.pred L.pred M.pred M.pred L.pred M.pred L.pred) z
  have z := accumulate hr (change_ac M E M.pred L.pred L.pred M.pred M.pred L.pred M.pred L.pred) z
  have z := accumulate hr (change_ab L M.pred M.pred L.pred L.pred M.pred M.pred L.pred M.pred L.pred) z
  exact z

theorem cycles_sparse {V : Finset α} {E N : RelationOn α} {r : ℕ}
    (L : Labels V E r (r^20)) (M : Labels V N r (r^20)) (hr : 4 ≤ r) (hm : 0 < V.card)
    (free : ∀ a b c d e, ¬cycles E N a b c d e) :
    (2*r)^5 * tally V (cycles L.pred M.pred) < V.card ^5 := by
  have rp : 0 < r := by omega
  have h := cycles_upper L M rp free
  have H : 320 < r ^ 5 := lt_of_lt_of_le (by decide : 320 < 4^5) (Nat.pow_le_pow_left hr _)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r^20))
  calc
    _ ≤ r^20 * ((2*r)^5 * (10 * r^10 * (V.card ^ 3 * (V.card ^ 2 / r^20)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = 320 * r^15 * V.card^3 * (V.card^2 / r^20 * r^20) := by ring
    _ ≤ 320 * r^15 * V.card^3 * V.card^2 :=
        Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ < r^5 * r^15 * V.card^3 * V.card^2 := by gcongr
    _ = _ := by ring
end Lemmata.PerfectComm
