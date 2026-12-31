module

public import Lemmata.RollingBallRegret.Unknown.Unseen
public import Lemmata.RollingBallRegret.Unknown.Exceptions
public import Mathlib.Tactic

/-! The remaining input is a finite family of coherent frames with a
one-tag tail estimate. It does not mention a learner, game or regret. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Minimax Real
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C η : ℝ} {U : LowerUnits T m C} {I : Type} [Fintype I]

def tests (U : LowerUnits T m C) := Fintype.card (Call T m × Name U)

/-- The vector may depend on every other name. Only a single test is
used here. Time and the number of names enter through the tail threshold. -/
def TailAt (B : ℕ) (F : I → Frame U n η) : Prop :=
  ∀ (b : Name U) (v : I → Space n), (∀ j, ‖v j‖ ≤ 1) →
    (∀ j l, (F j).AgreeOff (F l) b → v j = v l) →
    (univ.filter fun j => η < |⟪v j, (F j).tag b.val⟫|).card * B * tests U ≤ Fintype.card I

def Tail (F : I → Frame U n η) : Prop := TailAt (slots T m) F

theorem TailAt.hidden {B : ℕ} {F : I → Frame U n η} (tail : TailAt B F)
    (P : Strategy (Space n) m) (g : Guess (slots T m)) :
    ∃ bad : Finset I, bad.card * B ≤ Fintype.card I ∧
      ∀ j ∉ bad, (Run.mk (F j) g P).Safe := by
  let v (p : Call T m × Name U) (j : I) :=
    -unitDirection (((F j).cut g p.2).env.query P p.1.1 p.1.2)
  let A (p : Call T m × Name U) := univ.filter fun j => η < |⟪v p j, (F j).tag p.2.val⟫|
  have each (p) : (A p).card * B * tests U ≤ Fintype.card I := by
    apply tail p.2 (v p)
    · intro j
      unfold v
      rw [norm_neg]
      by_cases h : ((F j).cut g p.2).env.query P p.1.1 p.1.2 = 0
      · simp [h, unitDirection]
      rw [norm_unitDirection h]
    intro j l he
    unfold v
    rw [he.constant g P p.1]
  refine ⟨univ.biUnion A, ?_, ?_⟩
  · have hn : 0 < tests U := by
      have : Nonempty (Name U) := ⟨⟨Node.first g 0, Node.first_legal U g 0⟩⟩
      have : NeZero T := ⟨U.ht.ne'⟩
      have : NeZero m := ⟨U.hm.ne'⟩
      exact Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)).trans
    rw [sum_mul, sum_mul]
    apply (sum_le_sum (fun p _ => each p)).trans_eq
    rw [sum_const, smul_eq_mul, card_univ, mul_comm]
    rfl
  · intro j hj
    apply Run.safe_of_cut
    intro c b
    exact le_of_not_gt (fun h => hj (mem_biUnion.mpr
      ⟨(c,b), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩))

namespace Tail
variable {F : I → Frame U n η} (tail : Tail F)
include tail

theorem hidden (P : Strategy (Space n) m) (g : Guess (slots T m)) :
    ∃ bad : Finset I, bad.card * (slots T m) ≤ Fintype.card I ∧
      ∀ j ∉ bad, (Run.mk (F j) g P).Safe :=
  TailAt.hidden tail P g

theorem few : Experiment.FewFailures
    (fun p : I × Guess (slots T m) => (F p.1).game p.2) 4098 := by
  intro P
  choose bad size ok using tail.hidden P
  let A := univ.biUnion (fun g => (bad g).image (fun j => (j, g)))
  let B := univ.biUnion (fun j => ((F j).leaks P).image (fun g => (j, g)))
  refine ⟨A ∪ B, ?_, ?_⟩
  · have ha : A.card * (slots T m) ≤ Fintype.card (Guess (slots T m)) * Fintype.card I := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul]
      exact (sum_le_sum (fun g _ => (Nat.mul_le_mul_right _ card_image_le).trans
        (size g))).trans_eq (by simp)
    have hb : B.card * (slots T m) ≤ Fintype.card I * (Fintype.card (Guess (slots T m)) * 4097) := by
      apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
      rw [sum_mul]
      exact (sum_le_sum (fun j _ => (Nat.mul_le_mul_right _ card_image_le).trans
        ((F j).leaks_size P))).trans_eq (by simp)
    apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul, Fintype.card_prod]
    exact (Nat.add_le_add ha hb).trans_eq (by ring)
  · rintro ⟨j,g⟩ h
    apply (Run.mk (F j) g P).good
    · exact ok g j fun hj => h (mem_union_left _ (mem_biUnion.mpr
        ⟨g, mem_univ _, mem_image.mpr ⟨j, hj, rfl⟩⟩))
    exact (F j).unseen P fun hg => h (mem_union_right _ (mem_biUnion.mpr
      ⟨j, mem_univ _, mem_image.mpr ⟨g, hg, rfl⟩⟩))

end Tail

def FrameConstruction : Prop :=
  ∃ C : ℝ, 3 ≤ C ∧ 10000000 ≤ 1 + 2 * log C ∧ ∃ N₀ K : ℕ,
    ∀ T m : ℕ, m < T → N₀ ≤ (slots T m) → ∀ U : LowerUnits T m C,
      ∃ n : ℕ, 0 < n ∧ n ≤ K * (slots T m) ^ 5 ∧
        ∃ (η : ℝ) (I : Type) (_ : Fintype I) (_ : Nonempty I) (F : I → Frame U n η), Tail F

theorem tagged_of_frame (h : FrameConstruction) : TaggedConstruction := by
  obtain ⟨C, hc, hj, N₀, K, law⟩ := h
  refine ⟨C, hc, hj, N₀, K, 4098, ?_⟩
  intro T m hmt hn U
  obtain ⟨n, hp, hd, η, I, fi, ne, F, tail⟩ := law T m hmt hn U
  have : NeZero ((slots T m) ^ 4) := ⟨(pow_pos (slots_pos U.ht U.hm) _).ne'⟩
  exact ⟨n, hp, hd, I × Guess (slots T m), inferInstance, inferInstance, _, tail.few⟩

theorem lower_of_frame (h : FrameConstruction) : DistributionalLower :=
  lower_of_construction (tagged_of_frame h)

end Lemmata.RollingBallRegret.Unknown.Tree
