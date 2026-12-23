module

public import Lemmata.TspBounds.TspKit.DirectedForm

@[expose] public section

namespace Lemmata.TspBounds

/-! Obtain two-sided bounds from the existing 128 logarithm ordinates.
The other side uses a polynomial lower bound for the exponential
of the complementary logarithm. -/
noncomputable section
namespace TspKit.Directed
open PacketLog Real Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

lemma complement : ∀ i : Fin 128, height i.val ≤ 693147183 ∧
    256*base (32*unit)^32 ≤ (128+i.val)*part (32*unit) (693147183-height i.val)^32 := by
  decide +kernel

lemma reverse_ordinate (i : ℕ) (hi : i < 128) :
    (height i:ℝ)-3 ≤ (unit:ℝ)*log ((128+(i:ℝ))/128) := by
  let d := 32*unit
  let n := 693147183-height i
  have hd : 0 < (d:ℝ) := by norm_num [d,unit]
  have ht := exp_part d n hd
  obtain ⟨hl,hu⟩ := complement ⟨i,hi⟩
  have hh : 256/(128+(i:ℝ)) ≤ ((part d n:ℝ)/(base d:ℝ))^32 := by
    have hp : 0 < (base d:ℝ) := by unfold base; push_cast; positivity
    rw [div_pow,div_le_div_iff₀ (by positivity) (pow_pos hp _),mul_comm _ (128+(i:ℝ))]
    have h := (Nat.cast_le (α := ℝ)).mpr hu
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have he : (unit:ℝ)*log (256/(128+(i:ℝ))) ≤ n := by
    rw [mul_comm,← le_div_iff₀ pos,Real.log_le_iff_le_exp (by positivity)]
    refine hh.trans ((pow_le_pow_left₀ (by positivity) ht 32).trans_eq ?_)
    rw [← Real.exp_nat_mul]
    have := pos
    congr 1
    unfold d
    push_cast
    field_simp
  have hx : 256/(128+(i:ℝ)) = 2/((128+(i:ℝ))/128) := by field_simp; ring
  dsimp only [n] at he
  rw [hx,Real.log_div (by norm_num) (by positivity),Nat.cast_sub hl,Nat.cast_ofNat] at he
  linarith only [ln2_lower,he]

lemma mant_range {m : ℕ} (hm : 0 < m) : 128 ≤ mant m ∧ mant m < 256 := by
  have he := Nat.log2_self_le hm.ne'
  have hu := Nat.lt_log2_self (n := m)
  rw [pow_succ] at hu
  rw [mant,Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity)]
  omega

lemma residual_range {m : ℕ} (hm : 0 < m) :
    0 < shift m ∧ shift m ≤ 128*m ∧ 128*(128*m - shift m) ≤ shift m := by
  have ha := (mant_range hm).1
  have hp : 128*2^m.log2 ≤ shift m := Nat.mul_le_mul_right _ ha
  have hh : shift m ≤ 128*m := Nat.div_mul_le_self (128*m) _
  have hx : 128*m < shift m + 2^m.log2 := Nat.lt_div_mul_add (by positivity)
  have ht : 0 < 2^m.log2 := by positivity
  omega

lemma coarse_bound {m : ℕ} (hm : 0 < m) :
    |(unit:ℝ)*(log ((mant m:ℝ)/128) + ((m.log2:ℝ)-42)*log 2) - coarse m| ≤
      (m.log2:ℝ)+45 := by
  obtain ⟨hl,hu⟩ := mant_range hm
  have h := ordinate (mant m - 128) (by omega)
  have k := reverse_ordinate (mant m - 128) (by omega)
  rw [Nat.cast_sub hl,Nat.cast_ofNat,add_sub_cancel] at h k
  unfold coarse
  push_cast
  have he := mul_le_mul_of_nonneg_left ln2_upper (Nat.cast_nonneg (α := ℝ) m.log2)
  have hf := mul_le_mul_of_nonneg_left ln2_lower (Nat.cast_nonneg (α := ℝ) m.log2)
  rw [abs_le]
  constructor <;> linarith only [ln2_upper,ln2_lower,he,hf,h,k,Nat.cast_nonneg (α := ℝ) m.log2]

end TspKit.Directed
