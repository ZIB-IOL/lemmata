module

public import Lemmata.TspBounds.TspKit.PrismGram
public import Lemmata.TspBounds.TspKit.Coupling

@[expose] public section

namespace Lemmata.TspBounds

/-! The positive columns use a joint price. The negative columns
incur no charge. -/
noncomputable section
namespace Prism.Tensor.Pack.Quad
open TspKit Finset Bernstein FiniteCheck
open scoped BigOperators
set_option maxHeartbeats 1300000
def due (i : A) (j : C) := (surcharge i j:ℝ)/(180*gamma)
def adjustment : ℝ := 13/2000000
def leftV (z : ℕ) (l : Col) (i : A) := component z i.val l
def rightV (z : ℕ) (l : Col) (j : C) := component z (8+j.val) l
def coupled (z : ℕ) (l : Col) (v : A × C) := leftV z l v.1 + rightV z l v.2
def charge (z : ℕ) (v : A × C) :=
  ∑ l : Col, if positive z l then coupled z l v ^ 2 else 0

lemma square_eq (u : ℕ) : (square u:ℝ) = ((u:ℝ)-2*center)^2 := by
  have he : 4*center*u ≤ u*u+4*center^2 := by
    have hh := sq_nonneg ((u:ℤ)-2*center)
    have hc : 4*(center:ℤ)*u ≤ (u:ℤ)*u+4*center^2 := by linarith only [hh]
    exact_mod_cast hc
  change (↑(u*u+4*center^2-4*center*u : ℕ):ℝ) = _
  rw [Nat.cast_sub he]
  push_cast
  ring

lemma bill_eq (z : ℕ) (v : A × C) :
    (S:ℝ)^2 * charge z v = bill z v.1.val v.2.val := by
  rw [charge,mul_sum,bill,FiniteCheck.add_eq,Nat.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  cases positive z l
  · simp
  simp only [ite_true,Bool.cond_true,Nat.add_eq,square_eq,Nat.cast_add,coupled,leftV,rightV,component]
  have hs : (S:ℝ) ≠ 0 := by norm_num [S]
  field_simp
  ring

lemma bill_le {z} (v : A × C) (h : billTest z v.1 v.2 = true) :
    charge z v ≤ 2*(due v.1 v.2 + adjustment) := by
  have hh : 90*gamma*1000000 * bill z v.1 v.2 ≤
      (surcharge v.1 v.2 * 1000000 + 13*90*gamma) * (S*S) := Nat.ble_eq.mp h
  have he := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at he
  rw [← bill_eq z v] at he
  norm_num only [due,adjustment,S,gamma,Nat.cast_ofNat] at he ⊢
  linarith only [he]

end Prism.Tensor.Pack.Quad
