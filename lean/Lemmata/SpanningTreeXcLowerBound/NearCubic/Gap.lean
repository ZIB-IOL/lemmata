module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Degree

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The exact difference between the weighted singleton and adjacent
pair costs is one for every chain length.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {k : ℕ} [NeZero k] {p q : Pos k} {J : Finset (Pos k)}

def pairValue (q : Pos k) := coeff q + coeff (parent q) - 1
def pairSum (k : ℕ) [NeZero k] := ∑ q ∈ edges k, pairValue q

lemma coeff_identity (p : Pos k) :
    coeff p ^ 2 = (inc p).card * coeff p - coeff p + test (Tip p) := by
  by_cases ht : Tip p
  · obtain ⟨i,rfl⟩ := ht
    rw [coeff_x,inc_x,card_singleton,yes (tip_x i)]
    norm_num
  · unfold coeff
    rw [no ht]
    ring

lemma coeff_gap (k : ℕ) [NeZero k] :
    (∑ p : Pos k, coeff p ^ 2) = pairSum k + 1 := by
  have h := inc_sum (k := k) (fun p _ => coeff p)
  simp only [sum_const,nsmul_eq_mul] at h
  simp only [coeff_identity,sum_add_distrib,sum_sub_distrib,coeff_sum,sum_tip,pairSum,pairValue,
    sum_const,nsmul_eq_mul,card_edges_real] at h ⊢
  linarith

lemma pairSum_bound (k : ℕ) [NeZero k] : pairSum k ≤ 15*k := by
  have hv (q : Pos k) (_ : q ∈ edges k) : pairValue q ≤ 5 := by
    unfold pairValue
    linarith [coeff_le q,coeff_le (parent q)]
  have hh := sum_le_sum hv
  rw [sum_const,nsmul_eq_mul,card_edges_real] at hh
  unfold pairSum
  linarith

lemma pairSum_nn (k : ℕ) [NeZero k] : 0 ≤ pairSum k := by
  have hh := single_le_sum (s := univ) (f := fun p => coeff p^2)
    (fun p _ => sq_nonneg _) (mem_univ (x (0 : Fin k)))
  rw [coeff_x,one_pow,coeff_gap] at hh
  linarith

def lost (q : Pos k) (J : Finset (Pos k)) := q ∈ J ∨ parent q ∈ J
def omitted (J : Finset (Pos k)) :=
  (∑ q ∈ edges k, test (lost q J)) + (∑ i, test (x i ∈ J)) - (J.card:ℝ)

omit [NeZero k] in
lemma lost_one (q p : Pos k) : lost q {p} ↔ p ∈ ends q := by simp [lost,ends,eq_comm]

lemma tip_sum (p : Pos k) : (∑ i, test (x i ∈ ({p} : Finset (Pos k)))) = test (Tip p) := by
  rcases p with i | (i | i) <;> simp [test,Tip,x]

lemma omitted_one (p : Pos k) : omitted {p} = coeff p := by
  rw [omitted,tip_sum,card_singleton,Nat.cast_one]
  simp_rw [lost_one]
  rw [test_count]
  rfl

lemma lost_two (hq : q ∈ edges k) (hp : p ∈ edges k) :
    test (lost p (ends q)) =
    test (lost p {q}) + test (lost p {parent q}) - test (p = q) := by
  have hh : p = q ↔ lost p {q} ∧ lost p {parent q} := by
    rw [lost_one,lost_one]
    constructor
    · rintro rfl
      simp [ends]
    · rintro ⟨h₁,h₂⟩
      exact (ends_inj hq hp (insert_subset h₁ (singleton_subset_iff.mpr h₂))).symm
  have he : lost p (ends q) ↔ lost p {q} ∨ lost p {parent q} := by
    simp [lost,ends,or_assoc,or_left_comm,or_comm]
  rw [he,hh]
  by_cases h : lost p {q} <;> by_cases h' : lost p {parent q} <;> norm_num [test,h,h']

lemma tip_two (hq : q ∈ edges k) (i : Fin k) :
    test (x i ∈ ends q) = test (x i ∈ ({q} : Finset (Pos k))) +
      test (x i ∈ ({parent q} : Finset (Pos k))) := by
  by_cases h : x i = q
  · simp [ends,h,test,distinct hq]
  · simp [ends,h,test]

lemma omitted_pair (hq : q ∈ edges k) : omitted (ends q) = pairValue q := by
  rw [pairValue,← omitted_one,← omitted_one]
  have hh := sum_congr rfl fun p hp => lost_two hq hp
  have he : (∑ p ∈ edges k, test (p = q)) = 1 := by
    rw [sum_eq_single_of_mem q hq (fun _ _ hn => no hn),yes rfl]
  simp only [omitted,hh,tip_two hq,sum_sub_distrib,sum_add_distrib,he,ends_card hq,
    card_singleton,Nat.cast_ofNat,Nat.cast_one]
  ring

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
