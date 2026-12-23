module

public import Lemmata.TspBounds.TspKit.PairedChord

@[expose] public section

namespace Lemmata.TspBounds

/-! The two sign-pair identities are stable under nonnegative
linear combinations, including the addition of a regularizer. -/
noncomputable section
namespace TspKit.LogChord
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 600000
variable {F G H K : ℝ → ℝ} {a : ℝ} {I : Type}

def Reciprocal (F G : ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    ∀ x, F x = (a+b*x+c*x^2)/(1+x^2) ∧ G x = (c+b*x+a*x^2)/(1+x^2)

def Opposite (F G : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a+b ∧ 0 ≤ a-b ∧ ∀ x, F x = a+b*x ∧ G x = a-b*x

lemma Reciprocal.const (h : 0 ≤ a) : Reciprocal (fun _ => a) (fun _ => a) := by
  refine ⟨a,0,a,h,le_rfl,h,fun x => ?_⟩
  have hx : 0 < 1+x^2 := by positivity
  constructor <;> field_simp <;> ring

lemma Reciprocal.add (p : Reciprocal F G) (q : Reciprocal H K) :
    Reciprocal (fun x => F x + H x) (fun x => G x + K x) := by
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := p
  obtain ⟨d,k,f,hd,hk,hf,g⟩ := q
  exact ⟨_,_,_,add_nonneg ha hd,add_nonneg hb hk,add_nonneg hc hf,fun x => by
    simp only [(e x).1,(g x).1,(e x).2,(g x).2];constructor <;> ring⟩

lemma Reciprocal.mul (ha : 0 ≤ a) (p : Reciprocal F G) :
    Reciprocal (fun x => a*F x) (fun x => a*G x) := by
  obtain ⟨u,v,w,hu,hv,hw,e⟩ := p
  exact ⟨_,_,_,mul_nonneg ha hu,mul_nonneg ha hv,mul_nonneg ha hw,fun x => by
    simp only [(e x).1,(e x).2]; constructor <;> ring⟩

lemma Reciprocal.sum {P Q : I → ℝ → ℝ} (s : Finset I) (h : ∀ i, Reciprocal (P i) (Q i)) :
    Reciprocal (fun x => ∑ i ∈ s, P i x) (fun x => ∑ i ∈ s, Q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (a := 0) le_rfl
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).add ih

lemma Opposite.const (h : 0 ≤ a) : Opposite (fun _ => a) (fun _ => a) := by
  exact ⟨a,0,by simpa,by simpa,fun x => by simp⟩

lemma Opposite.add (p : Opposite F G) (q : Opposite H K) :
    Opposite (fun x => F x + H x) (fun x => G x + K x) := by
  obtain ⟨a,b,ha,hb,e⟩ := p
  obtain ⟨d,c,hd,hc,g⟩ := q
  exact ⟨a+d,b+c,by linarith,by linarith,fun x => by
    simp only [(e x).1,(g x).1,(e x).2,(g x).2];constructor <;> ring⟩

lemma Opposite.mul (ha : 0 ≤ a) (p : Opposite F G) :
    Opposite (fun x => a*F x) (fun x => a*G x) := by
  obtain ⟨u,v,hu,hv,e⟩ := p
  exact ⟨a*u,a*v,by rw [← mul_add];exact mul_nonneg ha hu,by rw [← mul_sub];exact mul_nonneg ha hv,
    fun x => by simp only [(e x).1,(e x).2]; constructor <;> ring⟩

lemma Opposite.sum {P Q : I → ℝ → ℝ} (s : Finset I) (h : ∀ i, Opposite (P i) (Q i)) :
    Opposite (fun x => ∑ i ∈ s, P i x) (fun x => ∑ i ∈ s, Q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (a := 0) le_rfl
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).add ih

end TspKit.LogChord
