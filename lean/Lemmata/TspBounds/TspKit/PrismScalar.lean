module

public import Lemmata.TspBounds.TspKit.PrismNormalizer

@[expose] public section

namespace Lemmata.TspBounds

/-! The exact remaining analytic inequality. It refers only to
two scalar labels, independent sampling and one five-row packet.
All reductions from general metric TSP are proved above this point. -/
noncomputable section
namespace Prism.Scalar
open TspKit Finset TspCount Real
open scoped BigOperators
open Typical (Bits)
open Weave (Color)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {l : ℕ}

structure Label where
  x : ℝ
  h : ℝ
  valid : Pair.Feasible x h

def label (a : Kind l) : Label := ⟨a.x,a.bias,a.feasible⟩
def fee (a : Label) :=
  log (gross a.x)/2 + 4/5*log (1+Saddle.y a.x^2) + 1/5*log (Pair.value a.x a.h)
def u (a : Label) (s : Bits) := ratePair a.x s / (1+Saddle.y a.x^2)
def v (a : Label) (c : Letter) := Pair.lawAt a.x a.h c
def Z (a : Core Label) (b : Rim Label) (d : Signs) :=
  4^5*(∑ w : Face, 𝔼 t : Core Bool, ∑ s : Core Bits,
    if LocalTest.stamp t w = d then
      (∏ i, v (b i) (w i))*((∏ i, u (a i) (s i))*LocalTest.best t s w)
    else 0)
def logMass (a : Core Label) (b : Rim Label) (d : Signs) :=
  log (LocalTest.tiny + Z a b d)
def mean {I : Type} [Fintype I] (w : I → Label) :=
  𝔼 a : Core I, 𝔼 b : Rim I, 𝔼 d, logMass (w ∘ a) (w ∘ b) d

def Inequality : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (w : I → Label),
    (𝔼 i, fee (w i)) + 2/15*mean w ≤ 2/3*log 2 - τ - RowTest.tol

lemma fee_label (a : Kind l) : fee (label a) = localTerm a := by
  rw [localTerm,Kind.capacity_eq];rfl
lemma v_label (a : Kind l) (c : Letter) : v (label a) c = a.law c :=
  (Kind.law_eq _ _).symm
lemma u_label (a : Kind l) (s : Bits) : u (label a) s = LocalTest.coef a s := rfl
lemma Z_label (a : Core (Kind l)) (b : Rim (Kind l)) (d : Signs) :
    Z (label ∘ a) (label ∘ b) d = LocalTest.Z a b d := by
  simp only [Z,Function.comp_apply,v_label,u_label,LocalTest.Z,LocalTest.slice,LocalTest.outerLaw,
    LocalTest.innerLaw]
lemma mean_label {n : ℕ} (z : Kinds l n) :
    mean (label ∘ z) = Test.center LocalTest.probe z := by
  unfold mean Test.center
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => expect_congr rfl fun d _ => ?_
  exact congrArg (fun x => log (LocalTest.tiny+x)) (Z_label (z ∘ a) (z ∘ b) d)

lemma saving (h : Inequality) (l : ℕ) : Saving (LocalTest.probe (l := l)) := by
  intro n hn z
  have he := h (label ∘ z)
  rw [mean_label] at he
  simpa only [Function.comp_apply,fee_label] using he

/-- This is a conditional theorem. The scalar inequality is a
separate problem, with a computer-assisted paper certificate. -/
theorem of_inequality (h : Inequality) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 :=
  of_tests (Filter.Eventually.of_forall fun l => ⟨_,LocalTest.sound,saving h l⟩)

end Prism.Scalar
