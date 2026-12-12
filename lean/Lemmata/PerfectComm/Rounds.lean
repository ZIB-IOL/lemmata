module

public import Lemmata.PerfectComm.Protocol

@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical
variable {α : Type} [Fintype α]

def cost (s q D r N : ℕ) := s*(N+1) + (q*r*r) * (s*(D+1))

def HasScripts (A : Bool → RelationOn α) (s q D r : ℕ) :=
  ∀ W : Finset α, 0 < W.card → ∀ L : ∀ b, Labels W (A b) r D,
    ∃ bs : List Bool, bs.length ≤ s ∧ ForceAt q W (fun b => (L b).pred) r bs (fun _ => True)

/-- One round on a domain of initial size m, with a continuation of cost c
for all subproblems on at most (s+1)m/r candidates. -/
private theorem round {A : Bool → RelationOn α}
    {r N s q D : ℕ} (scripts : HasScripts A s q D r)
    (hq : 0 < q) (hD : 0 < D) (hr : 0 < r) (hN : Fintype.card α ≤ 2^N)
    {P : Promise α} {V : Finset α} (legal : Legal P A) (inside : Inside P V)
    {c : ℕ}
    (next : ∀ Q : Promise α, Q ≤ P → ∀ U : Finset α,
      r * U.card ≤ (s+1) * V.card → Inside Q U → Can Q c) :
    Can P (cost s q D r N + c) := by
  let m := V.card
  let B := s * (D+1)
  have loop : ∀ (k : ℕ) (W : Finset α) (H : Promise α), H ≤ P →
      W.card ≤ m → q*r*r*W.card ≤ k*m → Inside H W →
      Can H (k*B + (s*(N+1)+c)) := by
    intro k
    induction k with
    | zero =>
      intro W H sub _ fuel hw
      have empty : W.card = 0 := by
        by_contra h
        have hp : 0 < W.card := Nat.pos_of_ne_zero h
        have : 0 < q*r*r*W.card := by positivity
        omega
      exact (inside_empty hw empty).pad (Nat.zero_le _)
    | succ k ih =>
      intro W H sub hsize fuel hw
      by_cases small : r * W.card ≤ (s+1)*m
      · exact (next H sub W small hw).pad (by omega)
      have pos : 0 < W.card := Nat.pos_of_ne_zero (by intro h; simp [h] at small)
      let L := fun b => Classical.choice (labels_exist W (A b) r D hD)
      obtain ⟨bs,len,win⟩ := scripts W pos L
      have nm := Nat.mul_le_mul_right (N+1) len
      have lm : bs.length * (D+1) ≤ B := Nat.mul_le_mul_right _ len
      apply Can.pad (a:=bs.length*(D+1)+(k*B+(s*(N+1)+c))) _ (by rw [Nat.succ_mul k B]; omega)
      refine attempt (q:=q) L hN (fun K S h => legal K S (sub K S h)) hw win (by omega) ?_ ?_
      · intro Q hQ T ht big cap
        have del : m ≤ q*r*r*T.card := by
          have hh := Nat.mul_le_mul_left r big
          have hb : m ≤ (s+1)*m := Nat.le_mul_of_pos_left m (Nat.succ_pos s)
          rw [show r*(q*r*T.card) = q*r*r*T.card by ring] at hh
          omega
        have diff := card_sdiff_add_card_eq_card ht
        apply ih _ Q (hQ.trans sub) (by omega) _ cap
        rw [← diff,mul_add,Nat.succ_mul k m] at fuel
        omega
      · intro Q hQ U hu hy
        have le := Nat.mul_le_mul (show bs.length+1 ≤ s+1 by omega) hsize
        exact (next Q (hQ.trans sub) U (hu.trans le)
          (fun K S h y hyK hyS => hy K S h y hyK hyS trivial)).pad (by omega)
  apply (loop (q*r*r) V P le_rfl le_rfl le_rfl inside).pad
  unfold cost B
  omega

theorem repeat_rounds {A : Bool → RelationOn α}
    {r N s q D : ℕ} (scripts : HasScripts A s q D r)
    (hq : 0 < q) (hD : 0 < D) (hr : 0 < r) (hN : Fintype.card α ≤ 2^N)
    (t : ℕ) {P : Promise α} {V : Finset α} (legal : Legal P A) (inside : Inside P V)
    (size : V.card * (s+1)^t < r^t) :
    Can P (t * cost s q D r N) := by
  induction t generalizing P V with
  | zero =>
    simp only [pow_zero,mul_one,Nat.lt_one_iff] at size
    rw [zero_mul]
    exact inside_empty inside size
  | succ t ih =>
    rw [Nat.succ_mul, add_comm]
    apply round scripts hq hD hr hN legal inside
    intro Q sub U small cap
    apply ih (fun K S h => legal K S (sub K S h)) cap
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
    calc
      _ = r*U.card*(s+1)^t := by ring
      _ ≤ (s+1)*V.card*(s+1)^t := Nat.mul_le_mul_right _ small
      _ = V.card * (s+1)^(t+1) := by ring
      _ < r^(t+1) := size
      _ = r * r^t := by ring
def roundCost (r N : ℕ) := cost 4 8 (r^20) r N

theorem iterate {A : Bool → RelationOn α}
    (free : ∀ a b c d e, ¬cycles (A true) (A false) a b c d e)
    {r N : ℕ} (hr : 6 ≤ r) (hN : Fintype.card α ≤ 2^N)
    (t : ℕ) {P : Promise α} {V : Finset α} (legal : Legal P A) (inside : Inside P V)
    (size : V.card * 5^t < r^t) :
    Can P (t * roundCost r N) := by
  have rp : 0 < r := by omega
  apply repeat_rounds (A:=A) _ (by decide) (by positivity) rp hN t legal inside size
  intro W pos L
  exact choice_tree (R:=fun b => (L b).pred) (by omega) pos
    (cycles_sparse (L true) (L false) (by omega) pos free)

end Lemmata.PerfectComm
