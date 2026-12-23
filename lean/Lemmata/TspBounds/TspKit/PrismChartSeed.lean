module

public import Lemmata.TspBounds.TspKit.DirectedLog
public import Lemmata.TspBounds.TspKit.PrismChart
public import Lemmata.TspBounds.TspKit.PrismRounding

@[expose] public section

namespace Lemmata.TspBounds

/-! The seven exponential tolls, with both endpoints in the
same binary units as the affine calculator. -/
noncomputable section
namespace Prism.Chart
open TspKit.Directed TspKit.Directed.Form Real
open Tensor (approx approx_exp)
set_option maxHeartbeats 1500000

lemma interval {t l u : ℝ} (ht : |t| ≤ 128) (hl : 0 ≤ l)
    (hu : Q * approx (-t) ≤ u) (hv : l * approx t ≤ Q) :
    l ≤ Q * exp (-t) ∧ Q * exp (-t) ≤ u := by
  refine ⟨?_,(mul_le_mul_of_nonneg_left (approx_exp (by rwa [abs_neg])) Qpos.le).trans hu⟩
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (approx_exp ht) hl).trans hv

lemma toll3212 : 177135636419 ≤ Q * exp (-3.212) ∧ Q * exp (-3.212) ≤ 177135636422 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll2466 : 373499156636 ≤ Q * exp (-2.466) ∧ Q * exp (-2.466) ≤ 373499156638 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll2761 : 278081920007 ≤ Q * exp (-2.761) ∧ Q * exp (-2.761) ≤ 278081920010 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll2140 : 517451471866 ≤ Q * exp (-2.140) ∧ Q * exp (-2.140) ≤ 517451471867 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll2886 : 245406433071 ≤ Q * exp (-2.886) ∧ Q * exp (-2.886) ≤ 245406433074 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll5352 : 20840865493 ≤ Q * exp (-5.352) ∧ Q * exp (-5.352) ≤ 20840865501 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma toll2792 : 269593628761 ≤ Q * exp (-2.792) ∧ Q * exp (-2.792) ≤ 269593628764 := by
  apply interval <;> norm_num [Q,approx,Typical.taylor]

lemma sigma_ok (p : Point) : sigma.Fits p Pair.s := by
  simp only [Fits,Close,near,lin,sigma,wide,Pair.s,Int.cast_ofNat,Int.cast_zero,zero_mul,add_zero,abs_le]
  constructor <;> linarith only [toll3212]

lemma alpha_ok (p : Point) : alpha.Fits p Saddle.c := by
  simp only [Fits,Close,near,lin,alpha,wide,Saddle.c,Saddle.a,Saddle.b,Int.cast_ofNat,
    Int.cast_zero,zero_mul,add_zero,abs_le]
  constructor <;> linarith only [toll2466,toll2761]

lemma kappa_ok (p : Point) : kappa.Fits p Pair.k := by
  simp only [Fits,Close,near,lin,kappa,wide,Pair.k,Pair.plus,Pair.minus,Int.cast_ofNat,
    Int.cast_zero,zero_mul,add_zero,abs_le]
  constructor <;> linarith only [toll2140,toll2886,toll5352,toll2792]

lemma zeta_ok (p : Point) : zeta.Fits p Pair.z := by
  simp only [Fits,Close,near,lin,zeta,wide,Pair.z,Pair.plus,Pair.minus,Int.cast_ofNat,
    Int.cast_zero,zero_mul,add_zero,abs_le]
  constructor <;> linarith only [toll2140,toll2886,toll5352,toll2792]

lemma rate_ok (p : Point) : rate.Fits p (67/1000) := by
  norm_num [Fits,Close,near,lin,rate,wide,Q,abs_le]

end Prism.Chart
