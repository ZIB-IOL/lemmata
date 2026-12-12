module

public import Lemmata.PerfectComm.Weighted.Rates

/-! Non-frequent survivors and the lists named by the two players. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {P : Promise α} {l : Logbook α}
  {V : Finset α} {k C n t e : ℕ} {c r m : ℝ}

def rare (l : Logbook α) (V : Finset α) (k : ℕ) :=
  V.filter fun x => freq l x < 2*k

lemma small_rare (pk : 0 < k) (light : mass (weight l) V ≤ target k m) :
    (2:ℝ)^k * (rare l V k).card ≤ m / 2 := by
  let R := rare l V k
  have low (x) (hx : x ∈ R) : 1 / (2:ℝ)^(2*k) ≤ weight l x :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hx).2.le)
  have h := (sum_le_sum low).trans ((weight_nn l).mono (filter_subset ..) |>.trans light)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h
  unfold target at h
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show 4*k = 2*k + 2*k by omega,pow_add,← mul_assoc] at h
  have g := le_of_mul_le_mul_right h (by positivity : 0 < (2:ℝ)^(2*k))
  have s : (2:ℝ)^k * 2 ≤ 2^(2*k) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  change (2:ℝ)^k * R.card ≤ m/2
  linarith only [g,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg R.card : (0:ℝ) ≤ _) ]

def listCost (C n : ℕ) := C*(n+2) + C*(n+2)

theorem localize [Fintype α] (p : Rates c r k C e) (hn : Fintype.card α ≤ 2^n)
    (pm : 0 ≤ m) (legal : P ≤ game G) (hin : Inside P V)
    (bound : Bounded G (allowance c r m) l) (len : l.length ≤ C*k)
    (light : mass (weight l) V ≤ target k m)
    (cont : ∀ Q : Promise α, Q ≤ P → ∀ Y : Finset α, (2:ℝ)^k * Y.card ≤ m →
      Inside Q Y → Can Q t) :
    Can P (listCost C n + t) := by
  rw [listCost,add_assoc]
  apply names hn true p.pk (p.nonneg pm) legal bound len
  intro Q hq Y hy cy
  apply names hn false p.pk (p.nonneg pm) (hq.trans legal) bound len
  intro Q' hq' Z hz cz
  let R := rare l V k
  apply cont Q' (hq'.trans hq) (R ∪ (Y ∪ Z))
  · have len' : (l.length:ℝ) ≤ (C:ℝ)*k := by exact_mod_cast len
    have boundYZ : ((Y ∪ Z).card : ℝ) ≤ 2*((C:ℝ)*k)*allowance c r m := by
      linarith only [hy,hz,real_union Y Z,mul_le_mul_of_nonneg_right len' (p.nonneg pm)]
    have sub : ((R ∪ (Y ∪ Z)).card : ℝ) ≤ R.card + 2*((C:ℝ)*k)*allowance c r m :=
      (real_union R _).trans (add_le_add le_rfl boundYZ)
    have rl : (2:ℝ)^k * R.card ≤ m / 2 := small_rare p.pk light
    linarith only [mul_le_mul_of_nonneg_left sub (by positivity : 0 ≤ (2:ℝ)^k),rl,
      p.names_cost pm]
  · intro K S h y yk ys
    by_cases ht : k ≤ hits true y l
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (cy K S (hq' K S h) y yk ys ht))))
    by_cases hf : k ≤ hits false y l
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (cz K S h y yk ys hf))))
    · have yv := hin K S (hq K S (hq' K S h)) y yk ys
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨yv,by unfold freq; omega⟩))

end Lemmata.PerfectComm.Weighted
