module

public import Lemmata.TspBounds.TspKit.PrismContract

@[expose] public section

namespace Lemmata.TspBounds

/-! Evaluation of a positive ternary tensor along the internal axes.
Its final 32 fields majorize the full signed table at a grid word. -/
noncomputable section
namespace Prism.Tensor.Pack
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev WordT (n : ℕ) := Fin n → A
variable {n : ℕ}

def lane (g : Signs → ℕ) := collect radix address g
def run : (n : ℕ) → WordT n → ℕ → ℕ
  | 0,_,v => v
  | n+1,x,v => run n (Fin.tail x) (mix n (x 0) v)
def mon (x : WordT n) (s : Tri n) := ∏ j, times (s j) (T (x j))
def eval (x : WordT n) (f : Cell n → ℕ) (d : Signs) :=
  ∑ s : Tri n, mon x s * f (s,d)

lemma mon_nn (x : WordT n) (s) : 0 ≤ mon x s :=
  prod_nonneg fun j _ => div_nonneg (pow_nonneg (T_ok _).1 _) (by positivity)

lemma input (i : A) (f : Cell (n+1) → ℕ) (z) :
    ∑ j : Fin 3, times j (T i)*(f (putFirst j z):ℝ) ≤ combine i f z := by
  apply le_of_mul_le_mul_left _ (by norm_num [inner] : 0 < (inner:ℝ))
  have hg (j : Fin 3) : (inner:ℝ)*(times j (T i)*f (putFirst j z)) ≤
      ((factor i j * f (putFirst j z) : ℕ):ℝ) := by
    rw [← mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (factor_bound i j) (by positivity)
  rw [mul_sum]
  refine (sum_le_sum (s := univ) (fun j _ => hg j)).trans ?_
  rw [← Nat.cast_sum,Fin.sum_univ_three,mul_comm (inner:ℝ),← Nat.cast_mul]
  exact Nat.cast_le.mpr (combine_up i f z)

lemma decrease (x : WordT (n+1)) (f : Cell (n+1) → ℕ) (d : Signs) :
    eval x f d ≤ eval (Fin.tail x) (combine (x 0) f) d := by
  rw [eval,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)),
    Fintype.sum_prod_type,sum_comm,eval]
  refine sum_le_sum fun s _ => le_trans ?_
    (mul_le_mul_of_nonneg_left (input (x 0) f (s,d)) (mon_nn _ _))
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  change mon x (Fin.cons j s) * (f (putFirst j (s,d)):ℝ) = _
  rw [mon,Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ,Fin.tail,mon]
  ring

lemma sum_empty_word {M : Type} [AddCommMonoid M] (f : Tri 0 → M) :
    ∑ i, f i = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

lemma encoded_zero (f : Cell 0 → ℕ) :
    pack f = lane (fun d => f (Fin.elim0,d)) := by
  rw [pack,collect,Fintype.sum_prod_type,sum_empty_word]
  rfl

theorem eliminate (hn : n ≤ 6) (x : WordT n) {f : Cell n → ℕ} (h : Raw f) :
    ∃ g : Signs → ℕ, run n x (pack f) = lane g ∧
      (∀ d, g d ≤ 2^48) ∧ ∀ d, eval x f d ≤ g d := by
  induction n with
  | zero =>
    refine ⟨_,encoded_zero f,fun d => h _,fun d => ?_⟩
    rw [eval,sum_empty_word]
    simp [mon]
  | succ n ih =>
    obtain ⟨g,he,hu,hl⟩ := ih (by omega) (Fin.tail x) (combine_raw hn h (x 0))
    refine ⟨g,?_,hu,fun d => (decrease x f d).trans (hl d)⟩
    rw [run,mix_eq hn h,he]

end Prism.Tensor.Pack
