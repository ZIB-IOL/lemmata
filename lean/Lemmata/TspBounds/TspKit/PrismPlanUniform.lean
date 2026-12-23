module

public import Lemmata.TspBounds.TspKit.PrismPlan

@[expose] public section

namespace Lemmata.TspBounds

/-! Move the conditioning on a central label through a uniform packet
average. The extra uniform name is exchanged with one internal slot. -/
noncomputable section
namespace Prism.Strata
open Tensor Finset TspCount
open Scalar (Label)
open scoped BigOperators
set_option maxHeartbeats 1300000
variable {L : Type}

def trade (i : Fin 6) : Equiv.Perm (L × Core L) :=
  Function.Involutive.toPerm
    (fun x => (x.2 i,Function.update x.2 i x.1)) (by
      rintro ⟨k,a⟩
      simp)

lemma pin_eq (w : L → Label) (k : L) (i : Fin 6) (a : Core L) :
    w ∘ Function.update a i k = pin w (w k) i a := by
  funext j
  by_cases h : j = i
  · subst j;simp [pin]
  simp [pin,h]

variable [Fintype L] [Nonempty L]

lemma resample (i : Fin 6) (F : L → Core L → ℝ) :
    (𝔼 a : Core L, F (a i) a) = 𝔼 k, 𝔼 a : Core L, F k (Function.update a i k) := by
  let G (x : L × Core L) := F (x.2 i) x.2
  let H (x : L × Core L) := F x.1 (Function.update x.2 i x.1)
  have he : (𝔼 x, H x) = 𝔼 x, G x := Fintype.expect_equiv (trade i) H G (by
    intro x;change _ = F (Function.update x.2 i x.1 i) _
    rw [Function.update_self]
    rfl)
  simpa only [mean_pair,H,G,Fintype.expect_const] using he.symm

lemma condition (w : L → Label) (F : Fin 6 → Core Label → Rim Label → Signs → ℝ) :
    (𝔼 a : Core L, 𝔼 b : Rim L, 𝔼 d, ∑ i, F i (w ∘ a) (w ∘ b) d) =
      6 * (𝔼 k, 𝔼 i, 𝔼 a : Core L, 𝔼 b : Rim L, 𝔼 d, F i (pin w (w k) i a) (w ∘ b) d) := by
  have he (i) := resample i (fun _ a => 𝔼 b : Rim L, 𝔼 d, F i (w ∘ a) (w ∘ b) d)
  simp only [pin_eq] at he
  simp only [expect_sum_comm,he]
  rw [← expect_sum_comm,mul_expect]
  refine expect_congr rfl fun k _ => ?_
  rw [Fintype.expect_eq_sum_div_card (ι := Fin 6),Fintype.card_fin]
  push_cast
  ring

end Prism.Strata
