module

public import Lemmata.PerfectComm.Rounds

/-! Explicit integers in place of asymptotic notation. No lower size threshold. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm
open Finset Classical

def digits (n : ℕ) := Nat.log 2 n + 1
def constant : ℕ := 44 * (8 + 64 * 10^22)
def bits (n : ℕ) := constant * digits n ^ 2 / digits (digits n)

private lemma parameters (n : ℕ) :
    ∃ r t : ℕ, 6 ≤ r ∧ n * 5^t < r^t ∧ t * roundCost r (digits n) ≤ bits n := by
  let L := digits n
  let k := Nat.log 2 L / 22
  let r := 10 * 2^k
  let t := L/(k+1)+1
  have pos : 0 < L := Nat.succ_pos _
  have hr : 6 ≤ r := by
    have := Nat.one_le_pow k 2 (by decide)
    unfold r
    omega
  have hk : k * 22 ≤ Nat.log 2 L := Nat.div_mul_le_self ..
  have hk' : k+1 ≤ L := by
    have := Nat.log_lt_self 2 pos.ne'
    omega
  have hp : (2^k)^22 ≤ L := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_log_le_self _ pos.ne')
  have ht : L < t*(k+1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp (Nat.lt_succ_self _)
  have ht' : t * digits L ≤ 44 * L := by
    have hu : digits L ≤ 22*(k+1) := by unfold digits k; omega
    have hx : t*(k+1) ≤ 2*L := by
      unfold t
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self L (k+1)
      omega
    calc
      _ ≤ t*(22*(k+1)) := Nat.mul_le_mul_left _ hu
      _ = 22*(t*(k+1)) := by ring
      _ ≤ 22*(2*L) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring
  refine ⟨r,t,hr,?_,?_⟩
  · have hn : n < 2^L := Nat.lt_pow_succ_log_self (by decide) _
    calc
      _ < 2^L * 5^t := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ ≤ 2^((k+1)*t) * 5^t := by
        rw [mul_comm (k+1)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht.le)
      _ = r^t := by rw [Nat.pow_mul, ← Nat.mul_pow, pow_succ]; unfold r; ring
  · have hcost : roundCost r L ≤ (8+64*10^22)*L := by
      have h1 : 1 ≤ r^20 := Nat.one_le_pow _ _ (by omega)
      have h2 : r^22 ≤ 10^22*L := by
        unfold r
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_left _ hp
      calc
        _ ≤ 8*L + 8*r*r*(4*(r^20 + r^20)) := by
          unfold roundCost cost
          have h4 : 4*(L+1) ≤ 8*L := by omega
          gcongr
        _ = 8*L + 64*r^22 := by ring
        _ ≤ 8*L + 64*(10^22*L) := by gcongr
        _ = _ := by ring
    apply (Nat.le_div_iff_mul_le (by unfold digits; omega : 0 < digits L)).mpr
    calc
      _ = (t * digits L) * roundCost r L := by unfold L; ring
      _ ≤ (44 * L) * ((8+64*10^22)*L) := Nat.mul_le_mul ht' hcost
      _ = _ := by unfold constant L; ring

variable {α : Type} [Fintype α]

theorem communication {A : Bool → RelationOn α} {P : Promise α}
    (free : ∀ a b c d e, ¬cycles (A true) (A false) a b c d e)
    (legal : Legal P A) : Can P (bits (Fintype.card α)) := by
  obtain ⟨r,t,hr,ht,hb⟩ := parameters (Fintype.card α)
  have hn : Fintype.card α ≤ 2 ^ digits (Fintype.card α) :=
    (Nat.lt_pow_succ_log_self (by decide) _).le
  have inside : Inside P univ := fun _ _ _ _ _ _ => mem_univ _
  exact (iterate free hr hn t legal inside (by rw [card_univ]; exact ht)).pad hb

def game (G : SimpleGraph α) : Promise α := fun K S =>
  G.IsClique (K : Set α) ∧ G.IsIndepSet (S : Set α)

def test (G : SimpleGraph α) (b : Bool) : RelationOn α :=
  if b then G.Adj else fun x y => ¬G.Adj x y

omit [Fintype α] in
lemma game_legal (G : SimpleGraph α) : Legal (game G) (test G) := by
  rintro K S ⟨hk,hs⟩ b x hx y hyk hys ne
  cases b
  · intro adj
    exact hs hx hys adj.ne adj
  · exact hk hx hyk ne

def NoPentagon (G : SimpleGraph α) : Prop :=
  ∀ a b c d e, a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj a e →
    ¬G.Adj a c → ¬G.Adj a d → ¬G.Adj b d → ¬G.Adj b e → ¬G.Adj c e → False

omit [Fintype α] in
lemma test_free {G : SimpleGraph α} (g : NoPentagon G) :
    ∀ a b c d e, ¬cycles (test G true) (test G false) a b c d e := by
  rintro a b c d e ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  simp only [test,ite_true,Bool.false_eq_true,ite_false] at *
  apply g a b c d e ab.ne _ _ ae.ne bc.ne _ _ cd.ne _ de.ne ab bc cd de ae ac ad bd be ce
  · rintro rfl; exact ce ae
  · rintro rfl; exact bd ab.symm
  · rintro rfl; exact ad ab
  · rintro rfl; exact ce bc.symm
  · rintro rfl; exact be bc

theorem induced_five_cycle_free {G : SimpleGraph α} (g : NoPentagon G) :
    Can (game G) (bits (Fintype.card α)) :=
  communication (test_free g) (game_legal G)

end Lemmata.PerfectComm
