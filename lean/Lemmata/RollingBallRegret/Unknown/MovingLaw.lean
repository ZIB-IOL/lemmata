module

public import Lemmata.RollingBallRegret.Unknown.MovingUnseen
public import Lemmata.RollingBallRegret.Unknown.Conditioning
public import Mathlib.Tactic

/-! The three hiding events for one finite product law. The frame law
is conditioned only on coherence. Heights and signals are independent. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Unknown.Tree
open Finset Classical LowerUnits Private
open scoped RealInnerProductSpace
variable {n T m : ℕ} {C : ℝ} {U : LowerUnits T m C} {I : Type} [Fintype I]
  {F : I → Frame U n (tolerance T m)}

variable {α : Type} [HeightSource U α]

theorem TailAt.moving_hidden {B : ℕ} (tail : TailAt B F) (P : Strategy (Space n) m)
    (w : Name U → α) (g : Guess (slots T m)) :
    ∃ bad : Finset I, bad.card * B ≤ Fintype.card I ∧
      ∀ j ∉ bad, (MovingRun.mk (F j) w g P).Safe := by
  let v (p : Call T m × Name U) (j : I) := -(F j).replayDir w g P p.2 p.1
  let A (p : Call T m × Name U) := univ.filter fun j =>
    tolerance T m < |⟪v p j,(F j).tag p.2.val⟫|
  have each (p) : (A p).card * B * tests U ≤ Fintype.card I := by
    apply tail p.2 (v p)
    · exact fun _ => Ellipsoid.unit_le _
    intro j l he
    exact congrArg Neg.neg ((F j).cut_constant (F l) w w g P p.2 he (fun _ _ => rfl) p.1)
  refine ⟨univ.biUnion A, ?_, ?_⟩
  · have hn : 0 < tests U := by
      have : Nonempty (Name U) := ⟨top U⟩
      have : NeZero T := ⟨U.ht.ne'⟩
      have : NeZero m := ⟨U.hm.ne'⟩
      exact Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ hn
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)).trans
    rw [sum_mul, sum_mul]
    apply (sum_le_sum (fun p _ => each p)).trans_eq
    rw [sum_const, smul_eq_mul, card_univ, mul_comm]
    rfl
  intro j hj c b
  exact le_of_not_gt (fun h => hj (mem_biUnion.mpr
    ⟨(c,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩))

theorem Tail.moving_hidden (tail : Tail F) (P : Strategy (Space n) m)
    (w : Name U → α) (g : Guess (slots T m)) :
    ∃ bad : Finset I, bad.card * slots T m ≤ Fintype.card I ∧
      ∀ j ∉ bad, (MovingRun.mk (F j) w g P).Safe :=
  TailAt.moving_hidden tail P w g

namespace MovingRun

def Good (R : MovingRun U n α) : Prop :=
  R.Safe ∧ R.F.Gap R.w R.g R.P ∧ R.Unseen

private theorem lift_count {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
    {N B : ℕ} (f : α → β → γ) (s : α → Finset β)
    (h : ∀ i, (s i).card * N ≤ Fintype.card β * B)
    (hc : Fintype.card α * Fintype.card β = Fintype.card γ) :
    (univ.biUnion fun i => (s i).image (f i)).card * N ≤ Fintype.card γ * B := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  apply (sum_le_sum (fun i _ => (Nat.mul_le_mul_right N card_image_le).trans (h i))).trans_eq
  rw [sum_const, smul_eq_mul, card_univ, ← mul_assoc, hc]

private theorem product_good {W G : Type} [Fintype W] [Fintype G] {N : ℕ} (hn : 0 < N)
    (S D L : I → W → G → Prop)
    (hs' : ∀ p : W × G, ∃ s : Finset I, s.card * N ≤ Fintype.card I ∧
      ∀ i ∉ s, S i p.1 p.2)
    (hd' : ∀ p : I × G, ∃ d : Finset W, d.card * N ^ 4 ≤ Fintype.card W ∧
      ∀ w ∉ d, D p.1 w p.2)
    (hl' : ∀ p : I × W, ∃ l : Finset G, l.card * N ≤ Fintype.card G * 4097 ∧
      ∀ g ∉ l, S p.1 p.2 g → D p.1 p.2 g → L p.1 p.2 g) :
    ∃ bad : Finset (I × W × G), bad.card * N ≤ Fintype.card (I × W × G) * 4099 ∧
      ∀ p ∉ bad, S p.1 p.2.1 p.2.2 ∧ D p.1 p.2.1 p.2.2 ∧ L p.1 p.2.1 p.2.2 := by
  choose s hs ok using hs'
  choose d hd gap using hd'
  choose l hl seen using hl'
  let A := univ.biUnion fun p => (s p).image (fun i => (i,p))
  let B := univ.biUnion fun p => (d p).image (fun w => (p.1,w,p.2))
  let E := univ.biUnion fun p => (l p).image (fun g => (p.1,p.2,g))
  let Q := Fintype.card (I × W × G)
  have ha : A.card * N ≤ Q * 1 := lift_count (N := N) (B := 1) (fun p i => (i,p)) s
    (by simpa using hs) (by rw [Fintype.card_prod (α := I), mul_comm])
  have hb : B.card * N ≤ Q * 1 := by
    refine lift_count (α := I × G) (β := W) (γ := I × W × G) (N := N) (B := 1)
      (fun p w => (p.1,w,p.2)) d ?_ (by simp only [Fintype.card_prod]; ring)
    intro p
    rw [mul_one]
    exact (Nat.mul_le_mul_left _ (le_self_pow₀ (show 1 ≤ N from hn) (by decide : (4 : ℕ) ≠ 0))).trans (hd p)
  have he : E.card * N ≤ Q * 4097 :=
    lift_count (α := I × W) (β := G) (γ := I × W × G) (N := N) (B := 4097)
      (fun p g => (p.1,p.2,g)) l hl (by simp only [Fintype.card_prod]; ring)
  refine ⟨A ∪ B ∪ E, ?_, ?_⟩
  · apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul]
    have h := Nat.mul_le_mul_right N (card_union_le A B)
    rw [add_mul] at h
    change _ ≤ Q * 4099
    omega
  rintro ⟨j,w,g⟩ h
  have safe := ok (w,g) j (fun hj => h (mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨(w,g), mem_univ _,mem_image.mpr ⟨j,hj,rfl⟩⟩))))
  have hg := gap (j,g) w (fun hw => h (mem_union_left _ (mem_union_right _
    (mem_biUnion.mpr ⟨(j,g),mem_univ _,mem_image.mpr ⟨w,hw,rfl⟩⟩))))
  exact ⟨safe,hg,seen (j,w) g (fun h' => h (mem_union_right _
    (mem_biUnion.mpr ⟨(j,w),mem_univ _,mem_image.mpr ⟨g,h',rfl⟩⟩))) safe hg⟩

/-- The probability statement concerns the actual adaptive trace. The
bad set can depend on the deterministic policy, including all its queries. -/
theorem few (hC : 10000000 ^ 2 ≤ C) (tail : Tail F) (P : Strategy (Space n) m) :
    ∃ bad : Finset (I × Draw U × Guess (slots T m)),
      bad.card * slots T m ≤ Fintype.card (I × Draw U × Guess (slots T m)) * 4099 ∧
      ∀ p ∉ bad, (MovingRun.mk (F p.1) p.2.1 p.2.2 P).Good := by
  exact product_good (slots_pos U.ht U.hm)
    (fun j w g => (MovingRun.mk (F j) w g P).Safe)
    (fun j w g => (F j).Gap w g P)
    (fun j w g => (MovingRun.mk (F j) w g P).Unseen)
    (fun p => tail.moving_hidden P p.1 p.2)
    (fun p => (F p.1).few_gaps p.2 P)
    (fun p => few_leaks (F p.1) p.2 P hC)

end MovingRun

/-- All input laws instantiated. The remaining analysis is deterministic
on good paths, with no learner-dependent sampling assumption. -/
theorem moving_law (U : LowerUnits T m C) (hC : 10000000 ^ 2 ≤ C) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J)
      (F : J → Frame U (Layout.dim (slots T m)) (tolerance T m))
      (w : J → Draw U) (g : J → Guess (slots T m)),
      (∀ j, ((F j).movingGame (w j) (g j)).env.Exact ∧
        UniqueMin ((F j).movingGame (w j) (g j)).env.body ∧
        ((F j).movingGame (w j) (g j)).Comparator ((F j).benchmark (g j))) ∧
      ∀ P, ∃ bad : Finset J, bad.card * slots T m ≤ Fintype.card J * 4099 ∧
        ∀ j ∉ bad, (MovingRun.mk (F j) (w j) (g j) P).Good := by
  let J := ↥(Layout.assignments U (tolerance T m)) × Draw U × Guess (slots T m)
  have := Layout.inhabited U hC
  have : NeZero (size U) := ⟨(size_pos U).ne'⟩
  have : NeZero (slots T m ^ 4) := ⟨(pow_pos (slots_pos U.ht U.hm) _).ne'⟩
  refine ⟨J, inferInstance, inferInstance, fun j => Layout.frame (tolerance_accurate U hC) j.1,
    fun j => j.2.1, fun j => j.2.2, ?_, MovingRun.few hC (Layout.tail U hC)⟩
  intro j
  let G := Layout.frame (tolerance_accurate U hC) j.1
  have he := G.moving_exact j.2.1 j.2.2
  exact ⟨he.1, he.2, G.moving_comparator j.2.1 j.2.2⟩

end Lemmata.RollingBallRegret.Unknown.Tree
end
