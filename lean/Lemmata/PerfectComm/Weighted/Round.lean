module

public import Lemmata.PerfectComm.Weighted.Moves

/-! A round has two budgets. A bounded number of large steps controls
the number of batches. Within a batch the small steps consume positions
until a large deletion, a record, or the end of the round. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {P : Promise α} {l : Logbook α}
  {V : Finset α} {k C e j i n t : ℕ} {c r m : ℝ}

private structure State (G : SimpleGraph α) (c r m : ℝ) (k C j : ℕ)
    (P : Promise α) (V : Finset α) (l : Logbook α) : Prop where
  legal : P ≤ game G
  inside : Inside P V
  vm : (V.card : ℝ) ≤ m
  bound : Bounded G (allowance c r m) l
  len : l.length + j ≤ C*k
  budget : mass (weight l) V * shrink c ^ j ≤ target k m

private def Resume (G : SimpleGraph α) (m : ℝ) (k t : ℕ) :=
  ∀ Q : Promise α, Q ≤ game G → ∀ Y : Finset α,
    (2:ℝ)^k * Y.card ≤ m → Inside Q Y → Can Q t

private lemma batch (p : Rates c r k C e) (alt : Alternative G c) (pm : 0 < m)
    (done : ∀ {Q X h}, State G c r m k C j Q X h → Can Q t)
    (st : State G c r m k C (j+1) P V l)
    (paid : mass (weight l) V * 2^e ≤ (i:ℝ) * m) :
    Batch P (i+1) t := by
  induction i generalizing V P with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at paid
    have le := nonpos_of_mul_nonpos_left paid (by positivity : (0:ℝ) < 2^e)
    have h := mul_nonpos_of_nonpos_of_nonneg le (pow_nonneg p.ps.le j)
    exact Batch.stop (done (X:=V) (h:=l) ⟨st.legal,st.inside,st.vm,st.bound,
      by have := st.len; omega,h.trans (by unfold target; positivity)⟩)
  | succ i ih =>
    by_cases light : mass (weight l) V ≤ target k m
    · have decay : mass (weight l) V * shrink c ^ j ≤ target k m := by
        have little : shrink c ≤ 1 := by unfold shrink; linarith [p.pc]
        apply le_trans _ light
        exact mul_le_of_le_one_right ((weight_nn l).pos V)
          (pow_le_one₀ p.ps.le little)
      exact Batch.stop (done (X:=V) (h:=l)
        ⟨st.legal,st.inside,st.vm,st.bound,by have := st.len; omega,decay⟩)
    have large := lt_of_not_ge light
    have pw : 0 < mass (weight l) V := lt_trans (by unfold target; positivity) large
    obtain ⟨b,hole | spot⟩ := alt (weight l) V r (weight_nn l) pw p.lr
    · obtain ⟨A,av,B,bv,am,bm,anti⟩ := hole
      apply Batch.prepend b (fun I => Disjoint I A)
      · apply done (X:=V \ A) (h:=l)
        exact ⟨fun K S h => st.legal K S h.1,delete_left st.inside b A,
          subset_card sdiff_subset st.vm,st.bound,by have := st.len; omega,
          p.pay st.budget (big_move av am)⟩
      · apply ih (V:=V \ B) _ (small_move p pm.le bv large paid bm)
        have dec : mass (weight l) (V \ B) ≤ mass (weight l) V :=
          (weight_nn l).mono sdiff_subset
        exact ⟨fun K S h => st.legal K S h.1,delete_right st.inside st.legal anti,
          subset_card sdiff_subset st.vm,st.bound,st.len,
          (mul_le_mul_of_nonneg_right dec (pow_nonneg p.ps.le _)).trans st.budget⟩
    · obtain ⟨D,ok,drop⟩ := record_move p pm st.vm pw st.bound spot
      apply Batch.stop
      exact done (X:=V) (h:=(b,D)::l) ⟨st.legal,st.inside,st.vm,ok,by
        rw [List.length_cons]; have := st.len; omega,p.pay st.budget drop⟩

private lemma phase [Fintype α] (p : Rates c r k C e) (alt : Alternative G c)
    (hn : Fintype.card α ≤ 2^n) (pm : 0 < m)
    (cont : Resume G m k t) (st : State G c r m k C j P V l) :
    Can P (j*(2*(e+1)) + (listCost C n + t)) := by
  induction j generalizing P V l with
  | zero =>
    rw [zero_mul,zero_add]
    have light := st.budget
    rw [pow_zero,mul_one] at light
    apply localize p hn pm.le st.legal st.inside st.bound (by simpa using st.len) light
    exact fun Q hq => cont Q (hq.trans st.legal)
  | succ j ih =>
    rw [Nat.succ_mul]
    have paid : mass (weight l) V * 2^e ≤ ((2^e:ℕ):ℝ) * m := by
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((mass_card l V).trans st.vm) (by positivity)
    have slots : (2:ℕ)^e + 1 ≤ 2^(e+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^e := by positivity
      omega
    exact ((batch p alt pm (fun h => ih h) st paid).send slots).pad (by omega)

def roundCost (k C e n : ℕ) := (C*k)*(2*(e+1)) + listCost C n

/-- One communication round. All possible matches survive in the smaller
set, unless their existence has already been certified. -/
theorem round [Fintype α] (p : Rates c r k C e) (alt : Alternative G c)
    (hn : Fintype.card α ≤ 2^n) (legal : P ≤ game G) (inside : Inside P V)
    (cont : ∀ Q : Promise α, Q ≤ game G → ∀ Y : Finset α,
      2^k * Y.card ≤ V.card → Inside Q Y → Can Q t) :
    Can P (roundCost k C e n + t) := by
  by_cases zero : V.card = 0
  · exact (inside_empty inside zero).pad (Nat.zero_le _)
  have pos : 0 < (V.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
  rw [roundCost,add_assoc]
  have res : Resume G V.card k t :=
    fun Q hq Y sm => cont Q hq Y (by exact_mod_cast sm)
  refine phase p alt hn pos res (V:=V) (l:=[]) ?_
  exact ⟨legal,inside,le_rfl,by simp [Bounded],by simp,p.budget pos.le (mass_card [] V)⟩

end Lemmata.PerfectComm.Weighted
