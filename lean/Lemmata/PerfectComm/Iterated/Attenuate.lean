module

public import Lemmata.PerfectComm.Iterated.Sends

/-! Multiplicative updates based solely on the public log. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V D : Finset α}
  {l : Logbook α} {k a t : ℕ} {m : ℝ}

lemma freq_len (l : Logbook α) (x : α) : freq l x ≤ l.length := by
  induction l with
  | nil => simp [freq,hits]
  | cons i l ih =>
    rcases i with ⟨b,S⟩
    rw [freq_add,List.length_cons]
    split <;> omega

lemma freq_append (l r : Logbook α) (x : α) : freq (l ++ r) x = freq l x + freq r x := by
  induction l with
  | nil => simp [freq,hits]
  | cons i l ih =>
    rcases i with ⟨b,S⟩
    rw [List.cons_append,freq_add,freq_add,ih]
    omega

lemma freq_pos {x : α} {b : Bool} (mem : (b,D) ∈ l) (xd : x ∈ D) : 1 ≤ freq l x := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rcases i with ⟨c,E⟩
    rw [freq_add]
    rcases List.mem_cons.mp mem with he | h
    · cases he
      simp [xd]
    · exact (ih h).trans (Nat.le_add_right ..)

/-- Each additional hit multiplies the weight by 2^(-a). -/
def damp (w : α → ℝ) (a : ℕ) (l : Logbook α) (x : α) :=
  w x / (2:ℝ)^(a*freq l x)

@[simp] lemma damp_nil (w : α → ℝ) (a : ℕ) : damp w a [] = w := by
  funext x
  simp [damp,freq,hits]

lemma damp_nn (nn : NN w) (a : ℕ) (l : Logbook α) : NN (damp w a l) :=
  fun x => div_nonneg (nn x) (by positivity)

lemma damp_le (nn : NN w) (a : ℕ) (l : Logbook α) (x : α) : damp w a l x ≤ w x :=
  div_le_self (nn x) (one_le_pow₀ (by norm_num))

lemma damp_total (nn : NN w) (a : ℕ) (l : Logbook α) (V : Finset α) :
    Weighted.mass (damp w a l) V ≤ Weighted.mass w V :=
  sum_le_sum (fun x _ => damp_le nn a l x)

lemma damp_append (w : α → ℝ) (a : ℕ) (l r : Logbook α) :
    damp w a (l ++ r) = damp (damp w a r) a l := by
  funext x
  unfold damp
  rw [freq_append,mul_add,pow_add,mul_comm ((2:ℝ)^_),div_div]

lemma damp_mass (nn : NN w) (low : ∀ x ∈ V, a*freq l x ≤ t) :
    Weighted.mass w V / 2^t ≤ Weighted.mass (damp w a l) V := by
  unfold Weighted.mass
  rw [sum_div]
  exact sum_le_sum fun x hx => div_le_div_of_nonneg_left (nn x) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (low x hx))

lemma damp_rare (nn : NN w)
    (light : Weighted.mass (damp w a l) V ≤ m / 2^(a*(2*k)+t)) :
    Weighted.mass w (V.filter fun x => freq l x < 2*k) ≤ m / 2^t := by
  have h := (damp_mass (a:=a) (l:=l) nn
    (V:=V.filter fun x => freq l x < 2*k) (t:=a*(2*k))
    (fun _ hx => Nat.mul_le_mul_left _ (mem_filter.mp hx).2.le)).trans
      (((damp_nn nn a l).mono (filter_subset ..)).trans light)
  rw [pow_add,mul_comm ((2:ℝ)^_),← div_div] at h
  exact (div_le_div_iff_of_pos_right (by positivity)).mp h

lemma damp_half (w : α → ℝ) (l : Logbook α) (b : Bool) (dv : D ⊆ V) :
    Weighted.mass (damp w 1 ((b,D)::l)) V =
      Weighted.mass (damp w 1 l) V - Weighted.mass (damp w 1 l) D / 2 := by
  have filt : (V.filter fun x => x ∈ D) = D := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => dv h
  have update (x : α) : damp w 1 ((b,D)::l) x =
      damp w 1 l x - if x ∈ D then damp w 1 l x / 2 else 0 := by
    simp only [damp,one_mul,freq_add]
    by_cases h : x ∈ D
    · simp only [ite_eq_left h,pow_succ]
      field_simp
      ring
    · simp [h]
  unfold Weighted.mass
  simp only [update,sum_sub_distrib,← sum_filter,filt,sum_div]

end Lemmata.PerfectComm.Iterated
