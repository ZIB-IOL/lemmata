module

public import Lemmata.TspBounds.TspKit.PairedChord

@[expose] public section

namespace Lemmata.TspBounds

/-! Product integration and substitution of one coordinate. Applies to
different laws at each position. No sign requirement on the integrand. -/
noncomputable section
namespace TspKit
open Finset
open scoped BigOperators
set_option maxHeartbeats 600000
structure Law (A : Type) [Fintype A] where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1

namespace Law
variable {I A : Type} [DecidableEq I] [Fintype I] [Fintype A]

def mass (f : I → Law A) (a : I → A) := ∏ i, (f i).p (a i)
def eval (f : I → Law A) (F : (I → A) → ℝ) := ∑ a, mass f a * F a

omit [DecidableEq I] in
lemma mass_nn (f : I → Law A) (a) : 0 ≤ mass f a := prod_nonneg fun _ _ => Law.nn _ _

lemma mass_total (f : I → Law A) : ∑ a, mass f a = 1 := by
  rw [show (∑ a, mass f a) = ∏ i, ∑ j, (f i).p j from (Fintype.prod_sum
    (fun i j => (f i).p j)).symm]
  simp [Law.total]

lemma eval_const (f : I → Law A) (c : ℝ) : eval f (fun _ => c) = c := by
  rw [eval,← sum_mul,mass_total,one_mul]

lemma mono (f : I → Law A) {F G : (I → A) → ℝ} (h : ∀ a, F a ≤ G a) :
    eval f F ≤ eval f G :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (mass_nn _ _)

def exchange (i : I) (z : (I → A) × A) := (Function.update z.1 i z.2,z.1 i)

def swap (i : I) : Equiv.Perm ((I → A) × A) :=
  Function.Involutive.toPerm (exchange i) (by intro z; simp [exchange])

lemma mass_swap (f : I → Law A) (i : I) (a : I → A) (b : A) :
    mass f a * (f i).p b = mass f (Function.update a i b) * (f i).p (a i) := by
  have he : (∏ j ∈ univ.erase i, (f j).p (Function.update a i b j)) =
      ∏ j ∈ univ.erase i, (f j).p (a j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (f j).p (Function.update a i b j))
    (mem_univ i),Function.update_self,he]
  ring

lemma resample (f : I → Law A) (i : I) (F : (I → A) → ℝ) :
    eval f (fun a => ∑ b, (f i).p b * F (Function.update a i b)) = eval f F := by
  let G (z : (I → A) × A) := mass f z.1 * (f i).p z.2 * F z.1
  have hs := Equiv.sum_comp (swap i) G
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  have he (a : I → A) (b) : G (swap i (a,b)) =
      mass f a * ((f i).p b * F (Function.update a i b)) := by
    change mass f (Function.update a i b) * (f i).p (a i) * _ = _
    rw [← mass_swap,mul_assoc]
    rfl
  simp only [he,← mul_sum,G,← sum_mul,Law.total,mul_one] at hs
  exact hs

end Law
end TspKit
