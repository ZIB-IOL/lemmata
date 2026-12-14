module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! A one-sided rectangle estimate with short row labels. All counts are integers. -/
@[expose] public section
noncomputable section
open Finset Classical
namespace Lemmata.PerfectComm

variable {α : Type}
def bit (p : Prop) : ℕ := if p then 1 else 0
def num (V : Finset α) (P : α → Prop) : ℕ := ∑ x ∈ V, bit (P x)

lemma num_eq (V : Finset α) (P : α → Prop) : num V P = (V.filter P).card := by
  simp only [num, bit, card_filter]

lemma num_le (V : Finset α) (P : α → Prop) : num V P ≤ V.card := by
  rw [num_eq]
  exact card_filter_le _ _

lemma num_mono {V : Finset α} {P Q : α → Prop}
    (h : ∀ x ∈ V, P x → Q x) : num V P ≤ num V Q := by
  rw [num_eq, num_eq]
  apply card_le_card
  simp only [subset_iff, mem_filter]
  exact fun x hx => ⟨hx.1, h x hx.1 hx.2⟩

lemma num_split (V : Finset α) (P Q : α → Prop) :
    num V (fun y => P y ∧ ¬ Q y) + num V (fun y => P y ∧ Q y) = num V P := by
  unfold num
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : Q y <;> simp [bit,h]

abbrev RelationOn (α : Type) := α → α → Prop

def Count (V : Finset α) (A : RelationOn α) (X Y : α → Prop) : ℕ :=
  ∑ x ∈ V, ∑ y ∈ V, bit (X x ∧ Y y ∧ A x y)

def mass (V : Finset α) (P : RelationOn α) : ℕ := ∑ x ∈ V, num V (P x)

structure Labels (V : Finset α) (A : RelationOn α) (r d : ℕ) where
  pred : RelationOn α
  code : α → ℕ
  bound : ∀ x, code x < 2 ^ d
  same : ∀ x z, code x = code z → pred x = pred z
  errors : ∀ x, r * num V (fun y => A x y ∧ ¬pred x y) ≤ V.card
  rect : ∀ X Y, Count V pred X Y ≤ r * Count V A X Y + V.card ^ 2 / d

private lemma trim {V : Finset α} {P A : RelationOn α} {r : ℕ}
    (X Y : α → Prop) :
    ∃ (T : α → Prop) (Q : RelationOn α),
    (∀ x y, Q x y ↔ P x y ∧ ¬(T x ∧ Y y)) ∧
    (∀ x, r * num V (fun y => A x y ∧ ¬Q x y) + num V (Q x)
        ≤ r * num V (fun y => A x y ∧ ¬P x y) + num V (P x)) ∧
    mass V Q + Count V P X Y ≤ mass V P + r * Count V A X Y := by
  let T (x : α) := X x ∧ r * num V (fun y => A x y ∧ Y y) < num V (fun y => P x y ∧ Y y)
  let Q : RelationOn α := fun x y => P x y ∧ ¬(T x ∧ Y y)
  have cut (x : α) (h : T x) :
      num V (Q x) + num V (fun y => P x y ∧ Y y) = num V (P x) := by
    simpa [Q,h] using num_split V (P x) Y
  refine ⟨T, Q, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro x
    by_cases h : T x
    · have h1 : num V (fun y => A x y ∧ ¬ Q x y) ≤
          num V (fun y => A x y ∧ ¬P x y) + num V (fun y => A x y ∧ Y y) := by
        unfold num
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro y _
        by_cases hy : Y y <;> by_cases hp : P x y <;> by_cases ha : A x y <;>
          simp [bit, Q, h, hy, hp, ha]
      have h2 := Nat.mul_le_mul_left r h1
      rw [Nat.left_distrib] at h2
      have := cut x h
      have := h.2
      omega
    · simp [Q,h]
  · unfold mass Count
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases h : T x
    · have hh := cut x h
      have hx := h.1
      simp only [hx, true_and, show ∀ z (p : Prop), Y z ∧ p ↔ p ∧ Y z from fun _ _ => and_comm]
      exact hh.le.trans (Nat.le_add_right ..)
    · by_cases hx : X x
      · have hb := le_of_not_gt (fun hn => h ⟨hx,hn⟩)
        simp only [Q, h, false_and, not_false_eq_true, and_true, hx, true_and, show ∀ z (p : Prop), Y z ∧ p ↔ p ∧ Y z from fun _ _ => and_comm]
        exact Nat.add_le_add_left hb _
      · simp [bit,Q,h,hx]

theorem labels_exist (V : Finset α) (A : RelationOn α) (r d : ℕ) (hd : 0 < d) :
    Nonempty (Labels V A r d) := by
  let e := V.card ^ 2 / d
  have build : ∀ (k : ℕ) (P : RelationOn α) (c : α → ℕ),
      k ≤ d → mass V P < (k+1) * (e+1) →
      (∀ x, c x < 2 ^ (d-k)) →
      (∀ x z, c x = c z → P x = P z) →
      (∀ x, r * num V (fun y => A x y ∧ ¬ P x y) + num V (P x) ≤ V.card) →
      Nonempty (Labels V A r d) := by
    intro k
    induction k with
    | zero =>
      intro P c _ hm hb hs he
      refine ⟨⟨P,c,by simpa using hb,hs,fun x => le_trans (Nat.le_add_right ..) (he x),?_⟩⟩
      intro X Y
      have hle : Count V P X Y ≤ mass V P := by
        apply sum_le_sum
        intro x _
        exact num_mono (P := fun y => X x ∧ Y y ∧ P x y) (Q := P x) fun _ _ h => h.2.2
      change _ ≤ _ + e
      omega
    | succ k ih =>
      intro P c hk hm hb hs he
      by_cases good : ∀ X Y, Count V P X Y ≤ r * Count V A X Y + e
      · exact ⟨⟨P,c,fun x => (hb x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)),
          hs,fun x => le_trans (Nat.le_add_right ..) (he x),good⟩⟩
      push Not at good
      obtain ⟨X,Y,hxy⟩ := good
      obtain ⟨T,Q,hQ,hrow,hgain⟩ := trim (V := V) (P := P) (A := A) (r := r) X Y
      apply ih Q (fun x => 2 * c x + bit (T x)) (by omega)
      · rw [Nat.succ_mul] at hm
        omega
      · intro x
        rw [show d-k = d-(k+1)+1 by omega, pow_succ]
        have := hb x
        unfold bit
        split <;> omega
      · intro x z hh
        funext y
        apply propext
        rw [hQ, hQ]
        unfold bit at hh
        by_cases tx : T x <;> by_cases tz : T z <;> simp [tx,tz] at hh ⊢
        all_goals first | omega | simp [hs x z (by omega)]
      · exact fun x => (hrow x).trans (he x)
  apply build d (fun _ _ => True) (fun _ => 0) le_rfl
  · have hh : V.card ^ 2 < (e+1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self e)
    have hmass : mass V (fun _ _ => True) = V.card ^ 2 := by
      simp [mass,num,bit,pow_two]
    rw [hmass, Nat.succ_mul, mul_comm d (e+1)]
    exact hh.trans_le (Nat.le_add_right ..)
  · simp
  · intros; rfl
  · simp [num,bit]

end Lemmata.PerfectComm
