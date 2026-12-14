module
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Tensor
@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
namespace TwoLevelAux
open Finset
variable {V : Type} [Fintype V]

lemma sum_singletons (f : Finset V → ℝ) :
    (∑ A, if A.card = 1 then f A else 0) = ∑ i, f {i} := by
  rw [← Finset.sum_filter]
  have he : (univ.filter fun A : Finset V => A.card = 1) = univ.image (fun i : V => ({i} : Finset V)) := by
    ext A
    simp [Finset.card_eq_one, eq_comm]
  rw [he, Finset.sum_image]
  exact fun _ _ _ _ h => Finset.singleton_injective h

lemma sum_split (i : V) (f : Finset V → ℝ) :
    (∑ s, f s) = (∑ s ∈ (univ.erase i).powerset, f s) +
      ∑ s ∈ (univ.erase i).powerset, f (insert i s) := by
  simpa using (Finset.sum_powerset_insert (Finset.notMem_erase i univ) f)

lemma bias_insert_balance (p : ℝ) (i : V) (s : Finset V) (hi : i ∉ s) :
    (1-p) * Cap.bias p (insert i s) = p * Cap.bias p s := by
  have hn := Finset.card_le_univ (insert i s)
  rw [Finset.card_insert_of_notMem hi] at hn
  have he : Fintype.card V - s.card = (Fintype.card V - (s.card+1)) + 1 := by omega
  simp only [Cap.bias, Finset.card_insert_of_notMem hi, he, pow_succ]
  ring

lemma forced_bit_mean (p : ℝ) (f : Finset V → ℝ) (i : V) :
    avg p (fun s => f (insert i s) * bit p i s) = 0 := by
  unfold avg
  rw [sum_split i, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro s hs
  have hi : i ∉ s := by
    have hsub := Finset.mem_powerset.mp hs
    exact fun h => Finset.notMem_erase i univ (hsub h)
  have hb := bias_insert_balance p i s hi
  simp only [bit, hi, ite_false, zero_sub, Finset.mem_insert_self, ite_true,
    Finset.insert_idem]
  linear_combination f (insert i s) * hb

lemma forced_identity (p : ℝ) (f : Finset V → ℝ) (i : V) :
    avg p (fun s => f s * bit p i s) =
      p * (avg p (fun s => f (insert i s)) - avg p f) := by
  have hf := forced_bit_mean p f i
  have he (s : Finset V) : f s * bit p i s =
      f (insert i s) * bit p i s + p * f (insert i s) - p * f s := by
    by_cases hi : i ∈ s
    · simp only [Finset.insert_eq_of_mem hi]; ring
    · simp only [bit, hi, ite_false]; ring
  simp_rw [he, avg_sub, avg_add, avg_mul, hf]
  ring

lemma indicator_bit_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t) (i : V) :
    0 ≤ avg p (fun s => (if F s then 1 else 0) * bit p i s) := by
  rw [forced_identity]
  apply mul_nonneg hp
  apply sub_nonneg.mpr
  apply avg_mono hp hp1
  intro s
  by_cases hs : F s
  · simp [hs, hF (Finset.subset_insert i s) hs]
  · simp only [hs, ite_false]; split_ifs <;> norm_num

lemma indicator_bit_upper {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset V → Prop) (i : V) :
    avg p (fun s => (if F s then 1 else 0) * bit p i s) ≤
      variance p * avg p (fun s => if F (insert i s) then 1 else 0) := by
  have hpoint (s : Finset V) :
      (if F s then (1 : ℝ) else 0) * (if i ∈ s then 1 else 0) ≤ if F s then 1 else 0 := by
    split_ifs <;> norm_num
  have hid (s : Finset V) :
      (if F s then (1 : ℝ) else 0) * (if i ∈ s then 1 else 0) =
      (if F s then 1 else 0) * bit p i s + p * (if F s then 1 else 0) := by
    unfold bit; ring
  have hh := avg_mono hp hp1 hpoint
  simp_rw [hid, avg_add, avg_mul, forced_identity] at hh
  rw [forced_identity]
  dsimp [variance]
  nlinarith

def coeff (z : ℝ) (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  avg z (fun s => f s * basis z A s)

def noise (p z : ℝ) (f : Finset V → ℝ) (s : Finset V) : ℝ :=
  ∑ A, coeff z f A * (1 / (z * (1-p)))^A.card * basis p A s

def linear (p : ℝ) (c : V → ℝ) (s : Finset V) : ℝ := ∑ i, c i * bit p i s

def remainder (p z : ℝ) (f : Finset V → ℝ) (s : Finset V) : ℝ :=
  ∑ A, (if 2 ≤ A.card then coeff z f A * (1 / (z * (1-p)))^A.card else 0) * basis p A s

lemma noise_split (p z : ℝ) (f : Finset V → ℝ) (s : Finset V) :
    noise p z f s = avg z f +
      linear p (fun i => coeff z f {i} / (z*(1-p))) s + remainder p z f s := by
  have he (A : Finset V) :
      coeff z f A * (1 / (z * (1-p)))^A.card * basis p A s =
      (if A = ∅ then avg z f else 0) +
      (if A.card = 1 then coeff z f A * (1 / (z * (1-p)))^A.card * basis p A s else 0) +
      (if 2 ≤ A.card then coeff z f A * (1 / (z * (1-p)))^A.card else 0) * basis p A s := by
    by_cases ha : A = ∅
    · subst A; simp [coeff, basis_empty]
    · have hc : A.card ≠ 0 := by simpa using ha
      by_cases h1 : A.card = 1
      · simp [ha, h1]
      · have h2 : 2 ≤ A.card := by omega
        simp [ha, h1, h2]
  unfold noise
  conv_lhs => arg 2; ext A; rw [he A]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_singletons]
  simp [linear, remainder, basis_singleton, div_eq_mul_inv]

lemma noise_kernel (p z : ℝ) (f : Finset V → ℝ) (s : Finset V) :
    noise p z f s = avg z (fun t => f t *
      ∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) := by
  have he (t : Finset V) :
      (∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) =
      ∑ A : Finset V, (1 / (z*(1-p)))^A.card * basis z A t * basis p A s := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add_one]
    simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro A _
    simp only [basis, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const]
    ring
  simp_rw [he, Finset.mul_sum, avg_sum]
  unfold noise coeff
  apply Finset.sum_congr rfl
  intro A _
  rw [show (fun t => f t * ((1/(z*(1-p)))^A.card * basis z A t * basis p A s)) =
    (fun t => ((1/(z*(1-p)))^A.card * basis p A s) * (f t * basis z A t)) by funext t; ring,
    avg_mul]
  ring

lemma kernel_mean (p z : ℝ) (s : Finset V) :
    avg z (fun t => ∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) = 1 := by
  have he (t : Finset V) :
      (∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) =
      ∏ i, if i ∈ t then (1 + (1-z) * bit p i s / (z*(1-p)))
        else (1 + (-z) * bit p i s / (z*(1-p))) := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ t <;> simp [bit, hi]
  simp_rw [he]
  rw [avg_prod]
  have hh (i : V) : z * (1 + (1-z) * bit p i s / (z*(1-p))) +
      (1-z) * (1 + (-z) * bit p i s / (z*(1-p))) = 1 := by ring
  simp_rw [hh]
  simp

lemma noise_on_family {p z : ℝ} (hz : z ≠ 0) (hp : p ≠ 1)
    (F : Finset V → Prop) (hF : ∀ ⦃s t⦄, s ⊆ t → F s → F t)
    {s : Finset V} (hs : F s) : noise p z (fun t => if F t then 1 else 0) s = 1 := by
  rw [noise_kernel]
  have he (t : Finset V) :
      (if F t then (1 : ℝ) else 0) * (∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) =
      ∏ i, (1 + bit z i t * bit p i s / (z*(1-p))) := by
    by_cases ht : F t
    · simp [ht]
    · have hsub : ¬s ⊆ t := fun h => ht (hF h hs)
      obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hsub
      have hzero : (∏ i, (1 + bit z i t * bit p i s / (z*(1-p)))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [bit, hi, hit, ite_true, ite_false, zero_sub]
        have hp' : 1-p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
        field_simp
        ring
      simp [hzero]
  simp_rw [he]
  exact kernel_mean p z s

end TwoLevelAux
end
end Lemmata.SpanningTreeXcLowerBound.Sharp
