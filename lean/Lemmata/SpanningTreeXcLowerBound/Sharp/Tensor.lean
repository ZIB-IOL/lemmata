module
public import Lemmata.SpanningTreeXcLowerBound.Cap.Bias
@[expose] public section
namespace Lemmata.SpanningTreeXcLowerBound.Sharp
open scoped Classical
noncomputable section
namespace TwoLevelAux
open Finset
variable {V : Type} [Fintype V]

def avg (p : ℝ) (f : Finset V → ℝ) : ℝ := ∑ s, Cap.bias p s * f s

def bit (p : ℝ) (i : V) (s : Finset V) : ℝ := (if i ∈ s then 1 else 0) - p

def basis (p : ℝ) (A s : Finset V) : ℝ := ∏ i ∈ A, bit p i s

def variance (p : ℝ) : ℝ := p * (1-p)

lemma avg_const (p c : ℝ) : avg (V := V) p (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, Cap.bias_sum]

lemma avg_add (p : ℝ) (f g : Finset V → ℝ) :
    avg p (fun s => f s + g s) = avg p f + avg p g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

lemma avg_sub (p : ℝ) (f g : Finset V → ℝ) :
    avg p (fun s => f s - g s) = avg p f - avg p g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_mul (p c : ℝ) (f : Finset V → ℝ) :
    avg p (fun s => c * f s) = c * avg p f := by
  simp [avg, ← Finset.mul_sum, mul_left_comm]

lemma avg_sum {I : Type*} (p : ℝ) (a : Finset I) (f : I → Finset V → ℝ) :
    avg p (fun s => ∑ i ∈ a, f i s) = ∑ i ∈ a, avg p (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

lemma avg_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {f : Finset V → ℝ}
    (hf : ∀ s, 0 ≤ f s) : 0 ≤ avg p f :=
  Finset.sum_nonneg fun s _ => mul_nonneg (Cap.bias_nonneg hp hp1 s) (hf s)

lemma avg_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ s, f s ≤ g s) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (Cap.bias_nonneg hp hp1 s)

lemma avg_cauchy {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (f g : Finset V → ℝ) :
    (avg p (fun s => f s * g s))^2 ≤
      avg p (fun s => (f s)^2) * avg p (fun s => (g s)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro s _; exact mul_nonneg (Cap.bias_nonneg hp hp1 s) (sq_nonneg _)
  · intro s _; exact mul_nonneg (Cap.bias_nonneg hp hp1 s) (sq_nonneg _)
  · intro s _; exact le_of_eq (by ring)

lemma prod_select (a b : V → ℝ) (s : Finset V) :
    (∏ i, if i ∈ s then a i else b i) = (∏ i ∈ s, a i) * ∏ i ∈ sᶜ, b i := by
  rw [Finset.prod_ite]
  congr 1 <;> congr 1 <;> ext i <;> simp

lemma sum_prod_select (a b : V → ℝ) :
    (∑ s : Finset V, ∏ i, if i ∈ s then a i else b i) = ∏ i, (a i + b i) := by
  simp_rw [prod_select]
  exact (Fintype.prod_add a b).symm

lemma bias_prod (p : ℝ) (s : Finset V) :
    Cap.bias p s = ∏ i, if i ∈ s then p else 1-p := by
  rw [prod_select]
  simp [Cap.bias, Finset.card_compl]

lemma avg_prod (p : ℝ) (a b : V → ℝ) :
    avg p (fun s => ∏ i, if i ∈ s then a i else b i) =
      ∏ i, (p * a i + (1-p) * b i) := by
  unfold avg
  simp_rw [bias_prod, ← Finset.prod_mul_distrib]
  convert sum_prod_select (fun i => p * a i) (fun i => (1-p) * b i) using 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> rfl

lemma basis_prod (p : ℝ) (A s : Finset V) :
    basis p A s = ∏ i, if i ∈ A then bit p i s else 1 := by
  simp [basis]

omit [Fintype V] in
lemma basis_empty (p : ℝ) (s : Finset V) : basis p ∅ s = 1 := by simp [basis]
omit [Fintype V] in
lemma basis_singleton (p : ℝ) (i : V) (s : Finset V) : basis p {i} s = bit p i s := by
  simp [basis]

lemma basis_orthogonal (p : ℝ) (A B : Finset V) :
    avg p (fun s => basis p A s * basis p B s) =
      if A = B then (variance p)^A.card else 0 := by
  have h : avg p (fun s => basis p A s * basis p B s) =
      ∏ i, if i ∈ A then (if i ∈ B then variance p else 0)
        else (if i ∈ B then 0 else 1) := by
    simp_rw [basis_prod, ← Finset.prod_mul_distrib]
    have he (s : Finset V) :
        (∏ i, (if i ∈ A then bit p i s else 1) * (if i ∈ B then bit p i s else 1)) =
        ∏ i, if i ∈ s then
          (if i ∈ A then 1-p else 1) * (if i ∈ B then 1-p else 1)
        else (if i ∈ A then -p else 1) * (if i ∈ B then -p else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [bit, hi]
    simp_rw [he]
    rw [avg_prod]
    apply Finset.prod_congr rfl
    intro i _
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb, variance] <;> ring
  rw [h]
  by_cases hab : A = B
  · subst B
    simp only [ite_true]
    have he : (∏ i : V, if i ∈ A then (if i ∈ A then variance p else 0)
        else (if i ∈ A then 0 else 1)) = ∏ i : V, if i ∈ A then variance p else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A <;> simp [hi]
    rw [he]
    simp
  · simp only [hab, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra hn
      push Not at hn
      exact hab (Finset.ext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all

lemma basis_mean (p : ℝ) (A : Finset V) :
    avg p (basis p A) = if A = ∅ then 1 else 0 := by
  have h := basis_orthogonal p A ∅
  by_cases ha : A = ∅
  · subst A
    change avg p (fun s => basis p ∅ s) = _
    simp only [basis_empty, avg_const, ite_true]
  · simpa [basis_empty, ha] using h

lemma bit_mean (p : ℝ) (i : V) : avg p (bit p i) = 0 := by
  simpa only [show basis p ({i} : Finset V) = bit p i by funext s; exact basis_singleton p i s,
    Finset.singleton_ne_empty, ite_false] using basis_mean p ({i} : Finset V)

lemma expansion_inner (p : ℝ) (a b : Finset V → ℝ) :
    avg p (fun s => (∑ A, a A * basis p A s) * (∑ B, b B * basis p B s)) =
      ∑ A, a A * b A * (variance p)^A.card := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, avg_sum]
  simp_rw [show ∀ A B s, a A * basis p A s * (b B * basis p B s) =
      (a A * b B) * (basis p A s * basis p B s) by intros; ring]
  simp_rw [avg_mul, basis_orthogonal]
  simp

lemma expansion_sq (p : ℝ) (a : Finset V → ℝ) :
    avg p (fun s => (∑ A, a A * basis p A s)^2) =
      ∑ A, (a A)^2 * (variance p)^A.card := by
  simpa [pow_two] using expansion_inner p a a

lemma bessel {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (f : Finset V → ℝ) :
    (∑ A, (avg p (fun s => f s * basis p A s))^2 / (variance p)^A.card) ≤
      avg p (fun s => (f s)^2) := by
  let b (A : Finset V) := avg p (fun s => f s * basis p A s)
  let a (A : Finset V) := b A / (variance p)^A.card
  have hv : 0 < variance p := mul_pos hp (sub_pos.mpr hp1)
  have ha (A : Finset V) : a A * b A = (b A)^2 / (variance p)^A.card := by
    dsimp [a]; ring
  have ha' (A : Finset V) : (a A)^2 * (variance p)^A.card =
      (b A)^2 / (variance p)^A.card := by
    dsimp [a]; field_simp
  have hcross : avg p (fun s => f s * (∑ A, a A * basis p A s)) =
      ∑ A, (b A)^2 / (variance p)^A.card := by
    simp_rw [Finset.mul_sum, avg_sum]
    simp_rw [show ∀ A s, f s * (a A * basis p A s) = a A * (f s * basis p A s)
      by intros; ring, avg_mul]
    exact Finset.sum_congr rfl (fun A _ => ha A)
  have hs := avg_nonneg hp.le hp1.le (fun s => sq_nonneg (f s - ∑ A, a A * basis p A s))
  have he (s : Finset V) : (f s - ∑ A, a A * basis p A s)^2 =
      (f s)^2 - 2 * (f s * (∑ A, a A * basis p A s)) + (∑ A, a A * basis p A s)^2 := by ring
  simp_rw [he, avg_add, avg_sub, avg_mul, hcross, expansion_sq, ha'] at hs
  dsimp [b] at hs
  linarith

end TwoLevelAux
end
end Lemmata.SpanningTreeXcLowerBound.Sharp
