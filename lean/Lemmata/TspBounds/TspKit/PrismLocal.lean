module

public import Lemmata.TspBounds.TspKit.PrismCoordinates
public import Lemmata.TspBounds.TspKit.PrismTest

@[expose] public section

namespace Lemmata.TspBounds

/-! Local minimum-toll representatives. For each fixed short reading,
twists and exterior letters we maximize weight over the six internal
physical pairs. The two empty-row flags are evaluated afresh for
every possible choice. Ties contribute once. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Real
open scoped BigOperators Classical
open Typical (Bits parity)
open Weave (Color)
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

abbrev Core (A : Type) := Fin 6 → A
abbrev Rim (A : Type) := Color → A
abbrev Face := Rim Letter

namespace LocalTest

def pinbit (p : Core Bits) (u : Face) : Pin → Bool :=
  Sum.elim (fun a => Typical.value (p a.1) a.2) (fun c => (u c).2)
def signbit (t : Core Bool) (u : Face) : Pin → Bool :=
  Sum.elim (fun a => t a.1 ^^ a.2) (fun c => signal (u c))
def stamp (t : Core Bool) (u : Face) : Signs :=
  fun i => parity (fun c => signbit t u (seat.symm (i,c)))
def accepts (p : Core Bits) (u : Face) :=
  ∀ i : Fin 5, parity (fun c => pinbit p u (seat.symm (i,c))) = false
def empty (p : Core Bits) (u : Face) (i : Fin 5) : Bool :=
  decide (∀ c, pinbit p u (seat.symm (i,c)) = false)
def flag (p : Core Bits) (u : Face) (a : Fin 6) :=
  empty p u (leg a false) && empty p u (leg a true)
def weightAt (t : Core Bool) (s : Core Bits) (u : Face) (p : Core Bits) :=
  ∏ a, weight (inner (flag p u a)) (t a) (read (s a) (p a))
def candidate (t : Core Bool) (s : Core Bits) (u : Face) (p : Core Bits) :=
  if accepts p u then weightAt t s u p else 0
def best (t : Core Bool) (s : Core Bits) (u : Face) :=
  univ.sup' univ_nonempty (candidate t s u)

lemma weightAt_nn (t s u p) : 0 ≤ weightAt t s u p := prod_nonneg fun _ _ => weight_nn _ _ _
lemma candidate_nn (t s u p) : 0 ≤ candidate t s u p := by
  unfold candidate; split; exact weightAt_nn _ _ _ _;exact le_rfl
lemma dominates (t s u p) : candidate t s u p ≤ best t s u :=
  le_sup' (candidate t s u) (mem_univ p)
lemma best_nn (t s u) : 0 ≤ best t s u :=
  (candidate_nn t s u (fun _ => (false,false))).trans (dominates _ _ _ _)
lemma included (t s u p) (h : accepts p u) : weightAt t s u p ≤ best t s u := by
  simpa [candidate,h] using dominates t s u p

variable {l : ℕ}

def divisor (a : Kind l) := 1+a.y^2
def coef (a : Kind l) (s : Bits) := ratePair a.x s / divisor a
def innerLaw (a : Core (Kind l)) (s : Core Bits) := ∏ i, coef (a i) (s i)
def outerLaw (b : Rim (Kind l)) (u : Face) := ∏ i, (b i).law (u i)
def reduced (f : Question (Kind l)) (a : Core (Kind l)) (b : Rim (Kind l))
    (t : Core Bool) (s : Core Bits) (u : Face) :=
  best t s u * exp (-f a b (stamp t u))
def paid (f : Question (Kind l)) (a : Core (Kind l)) (b : Rim (Kind l)) (u : Face) :=
  𝔼 t, ∑ s, innerLaw a s * reduced f a b t s u

structure Sound (f : Question (Kind l)) : Prop where
  bounded : Test.bounded f
  mean : ∀ a b, (∑ u, outerLaw b u * paid f a b u) ≤ 1/32

lemma divisor_pos (a : Kind l) : 0 < divisor a := by unfold divisor; positivity
lemma coef_nn (a : Kind l) (s : Bits) : 0 ≤ coef a s :=
  div_nonneg (ratePair_nn (Kind.limit a).1 _) (divisor_pos _).le
lemma innerLaw_nn (a : Core (Kind l)) (s) : 0 ≤ innerLaw a s :=
  prod_nonneg fun _ _ => coef_nn _ _
lemma outerLaw_nn (b : Rim (Kind l)) (u) : 0 ≤ outerLaw b u :=
  prod_nonneg fun _ _ => Kind.law_nn _ _
lemma reduced_nn (f : Question (Kind l)) (a b t s u) : 0 ≤ reduced f a b t s u :=
  mul_nonneg (best_nn _ _ _) (exp_pos _).le
lemma paid_nn (f : Question (Kind l)) (a b u) : 0 ≤ paid f a b u :=
  expect_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (innerLaw_nn _ _) (reduced_nn _ _ _ _ _ _)

end LocalTest
end Prism
