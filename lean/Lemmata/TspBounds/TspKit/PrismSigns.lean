module

public import Lemmata.TspBounds.TspKit.PrismAverage
public import Lemmata.TspBounds.TspKit.RowAverage

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! On every connected wiring the complete row-sign law is dominated
by twice the independent law, for arbitrary nonnegative statistics.
The statistics may couple all the signs of a packet. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open FixedHost.Rank (chi sign Cube chi_add chi_empty)
open Typical (Row Slot Switch Contact Wiring Twists affine Connected)
open TspWeighted (plus)
set_option synthInstance.maxSize 4096
variable {k l n : ℕ} {w : Wiring k n}

lemma vanish (h : Connected w) {S : Finset (Row k n)}
    (hs : S ≠ ∅) (hu : S ≠ univ) : (𝔼 y, chi S (affine w y)) = 0 := by
  have he : ∑ y, chi S (affine w y) = 0 := by
    by_contra hb
    have hh := TspWeighted.only_constant (Typical.affine_shift w) (Typical.affine_shift w) ∅ S
      (by simpa only [chi_empty,one_mul] using hb)
    have hz : Typical.boundary w S = ∅ := by
      apply Typical.distinguish
      intro y
      rw [← Typical.on_boundary,← hh,chi_empty,chi_empty]
    exact hu ((h _ hz).resolve_left hs)
  rw [Fintype.expect_eq_sum_div_card,he,zero_div]

lemma point_mass {I : Type} [Fintype I] (x z : Cube I) :
    (∑ S ∈ (univ : Finset I).powerset, chi S x * chi S z) =
    if x = z then (2:ℝ)^(Fintype.card I) else 0 := by
  classical
  have he : (∀ i, (x i ^^ z i) = false) ↔ x = z := by simp [funext_iff]
  simp only [← chi_add]
  simp only [chi,← prod_one_add,TspWeighted.all_zero,he]

lemma sign_mass (h : Connected w) (z : Cube (Row k n)) :
    (𝔼 y, if affine w y = z then (2:ℝ)^(Fintype.card (Row k n)) else 0) ≤ 2 := by
  have hu (S : Finset (Row k n)) :
      (𝔼 y, chi S (affine w y)) * chi S z ≤
        (if S = ∅ then (1:ℝ) else 0) + (if S = univ then 1 else 0) := by
    by_cases hs : S = ∅
    · simp [hs]; split <;> norm_num
    by_cases ha : S = univ
    · rw [ite_eq_right hs,ite_eq_left ha,ha]
      simp only [Typical.total_affine,Fintype.expect_const]
      nlinarith [FixedHost.Rank.chi_sq univ z]
    rw [vanish h hs ha,ite_eq_right hs,ite_eq_right ha,zero_mul,zero_add]
  simp_rw [← point_mass]
  rw [expect_sum_comm]
  simp_rw [← expect_mul]
  exact (sum_le_sum (fun S _ => hu S)).trans (by norm_num [sum_add_distrib])

theorem independent_signs (h : Connected w) (F : Cube (Row k n) → ℝ) (hf : ∀ z, 0 ≤ F z) :
    (𝔼 y, F (affine w y)) ≤ 2*(𝔼 z, F z) := by
  let c := (2:ℝ)^(Fintype.card (Row k n))
  have hc : (Fintype.card (Cube (Row k n)):ℝ) = c := by simp [Cube,c]
  have he (y) : F (affine w y)*c =
      ∑ z, (if affine w y = z then c else 0)*F z := by simp [mul_comm]
  rw [Fintype.expect_eq_sum_div_card F,hc,← mul_div_assoc,le_div_iff₀ (by unfold c;positivity),
    expect_mul]
  simp_rw [he]
  rw [expect_sum_comm,mul_sum]
  exact sum_le_sum fun z _ => by
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (sign_mass h z) (hf z)

abbrev Signs := Fin 5 → Bool
def grouped (l n : ℕ) : Cube (Row (5*l) n) ≃ (Row l n → Signs) :=
  (Equiv.arrowCongr (row l n).symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

lemma independent_packets {D : Draw l n} (h : Connected (wire D))
    (F : Row l n → Signs → ℝ) (hf : ∀ i z, 0 ≤ F i z) :
    (𝔼 y, ∏ i, F i (grouped l n (affine (wire D) y) i)) ≤
      2 * ∏ i, 𝔼 z, F i z := by
  refine (independent_signs h (fun u => ∏ i, F i (grouped l n u i))
    (fun u => prod_nonneg fun _ _ => hf _ _)).trans_eq ?_
  rw [← mean_prod F]
  exact congrArg (fun x : ℝ => 2*x)
    (Fintype.expect_equiv (grouped l n) _ _ fun _ => rfl)

end Prism
