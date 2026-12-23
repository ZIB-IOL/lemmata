module

public import Lemmata.TspBounds.TspKit.PrismIndex
public import Lemmata.TspBounds.TspKit.RadixValue
public import Lemmata.TspBounds.TspKit.PrismFair

@[expose] public section

namespace Lemmata.TspBounds

/-! Homogeneous basis in y and 1-y. The six ternary digits number
the 729 basis functions. Use one natural number with a 400-bit
block per coefficient. -/
noncomputable section
namespace Prism.Tensor.Cube
open TspKit Finset Radix
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Index := Core (Fin 3)
def width : ℕ := 400
def guard : ℕ := 384
def B : ℕ := 2^width
def rank (s : Index) := ∑ i : Fin 6, 3^i.val*(s i).val
def slot (i : Fin 6) := B^(3^i.val)
def atom (x : ℝ) (i : Fin 3) := x^i.val*(1-x)^(2-i.val)
def basis (y : Core ℝ) (s : Index) := ∏ i, atom (y i) (s i)
def Enc (y : Core ℝ) := Rep rank (basis y) B

lemma rank_eq (s : Index) : rank s =
    (s 0).val+3*(s 1).val+9*(s 2).val+27*(s 3).val+81*(s 4).val+243*(s 5).val := by
  simp only [rank,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  norm_num
  ring

lemma distinct : Function.Injective rank := by
  intro s t h
  rw [rank_eq,rank_eq] at h
  have he : s 0 = t 0 := by omega
  have hf : s 1 = t 1 := by omega
  have hg : s 2 = t 2 := by omega
  have hh : s 3 = t 3 := by omega
  have hi : s 4 = t 4 := by omega
  have hj : s 5 = t 5 := by omega
  funext k;fin_cases k <;> assumption

lemma basis_nn {y} (h : ∀ i, allowed (y i)) (s) : 0 ≤ basis y s := by
  exact prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (h i).1 _) (pow_nonneg (sub_nonneg.mpr (h i).2) _)

lemma rep_le {y} (hy : ∀ i, allowed (y i)) {a b : ℝ} {m n x z : ℕ}
    (h : Enc y m x a) (g : Enc y n z b) (hm : m ≤ 2^guard) (hn : n ≤ 2^guard)
    (ht : Radix.test (control rank guard width) z x = true) : a ≤ b := by
  have hc : Fintype.card Index * (2^guard + 2^guard) < 2^width := by
    rw [show Fintype.card Index = 729 by simp [Index,Core]]
    decide +kernel
  exact Rep.le h g distinct (basis_nn hy) (by decide) hc hm hn ht

lemma digit_pow (s : Index) : B^(rank s) = ∏ i, (slot i)^(s i).val := by
  rw [rank,← Finset.prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => pow_mul _ _ _

def flags (i : Fin 6) := 1+slot i+(slot i)^2
def sentry := 2^guard * (flags 0 * flags 1 * flags 2 * flags 3 * flags 4 * flags 5)

lemma sentry_eq : sentry = control rank guard width := by
  change _ = ∑ s, 2^guard * B^(rank s)
  rw [← mul_sum,sentry,← prod6 flags]
  have he (i) : flags i = ∑ j : Fin 3, slot i ^ j.val := by
    rw [Fin.sum_univ_three]
    norm_num [flags]
  simp_rw [he,digit_pow]
  exact congrArg ((2^guard:ℕ) * ·) (Fintype.prod_sum (fun i (j : Fin 3) => slot i ^j.val))

end Prism.Tensor.Cube
