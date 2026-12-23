module

public import Lemmata.TspBounds.TspKit.RadixCompare

@[expose] public section

namespace Lemmata.TspBounds

/-! A packed evaluation certifies a real linear combination of
nonnegative basis functions. Addition, scalar multiplication and
summing a finite family preserve the representation. -/
noncomputable section
namespace TspKit.Radix
open Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {I J : Type} [Fintype I] [Fintype J] {u : I → ℕ} {f : I → ℝ}
  {w B m n x y : ℕ} {a b : ℝ}

def Rep (u : I → ℕ) (f : I → ℝ) (B m x : ℕ) (a : ℝ) :=
  ∃ c : I → ℕ, (∀ i, c i ≤ m) ∧ collect B u c = x ∧ (∑ i, (c i:ℝ)*f i) = a

lemma Rep.nil (m) : Rep u f B m 0 0 := by
  exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp [collect],by simp⟩

lemma Rep.term (i : I) (z : ℕ) : Rep u f B z (z*B^u i) (z*f i) := by
  classical
  refine ⟨fun j => if j = i then z else 0,fun j => ?_,?_,?_⟩
  · by_cases hh : j = i <;> simp [hh]
  · simp [collect,ite_mul]
  simp [ite_mul]

lemma Rep.bound (h : Rep u f B m x a) (hm : m ≤ n) : Rep u f B n x a := by
  obtain ⟨c,hc,hx,he⟩ := h
  exact ⟨c,fun i => (hc i).trans hm,hx,he⟩

lemma Rep.add (h : Rep u f B m x a) (g : Rep u f B n y b) :
    Rep u f B (m+n) (x+y) (a+b) := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  obtain ⟨d,hd,rfl,rfl⟩ := g
  exact ⟨fun i => c i+d i,fun i => Nat.add_le_add (hc i) (hd i),
    by simp [collect,add_mul,sum_add_distrib],by simp [add_mul,sum_add_distrib]⟩

lemma Rep.mul (z : ℕ) (h : Rep u f B m x a) : Rep u f B (z*m) (z*x) (z*a) := by
  obtain ⟨c,hc,rfl,rfl⟩ := h
  exact ⟨fun i => z*c i,fun i => Nat.mul_le_mul_left _ (hc i),
    by simp [collect,mul_assoc,mul_sum],by simp [mul_assoc,mul_sum]⟩

lemma Rep.sum {M X : J → ℕ} {A : J → ℝ} (h : ∀ j, Rep u f B (M j) (X j) (A j)) :
    Rep u f B (∑ j, M j) (∑ j, X j) (∑ j, A j) := by
  unfold Rep at h
  choose c hc hx ha using h
  refine ⟨fun i => ∑ j, c j i,fun i => sum_le_sum fun j _ => hc j i,?_,?_⟩
  · simp only [← hx,collect,sum_mul]; rw [sum_comm]
  simp only [← ha,Nat.cast_sum,sum_mul]; rw [sum_comm]

theorem Rep.le {k : ℕ} (h : Rep u f (2^w) m x a) (g : Rep u f (2^w) n y b)
    (hu : Function.Injective u) (hf : ∀ i, 0 ≤ f i) (hk : k < w)
    (hc : Fintype.card I * (2^k+2^k) < 2^w) (hm : m ≤ 2^k) (hn : n ≤ 2^k)
    (ht : test (control u k w) y x = true) : a ≤ b := by
  obtain ⟨c,hh,rfl,rfl⟩ := h
  obtain ⟨d,hg,rfl,rfl⟩ := g
  have he := compare hk hu hc (a := d) (z := c) (fun i => (hg i).trans hn)
    (fun i => (hh i).trans hm) ht
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he i)) (hf i)

end TspKit.Radix
