module

public import Lemmata.FWSharpRates.Anisotropic
public import Lemmata.FWCurvatureLB.Rate

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology Finset

/-- Scalar transfer theorem for both step rules and arbitrary real objective powers.
Only the normalized radial decrement and the two tracking limits enter. -/
theorem anisotropic_rate_of_tracking {a m K C : ℝ} {u y : ℕ → ℝ}
    (hm : 0 < m) (hK : 0 < K) (up : ∀ n, 0 < u n) (down : ∀ n, u (n+1)<u n)
    (ul : Tendsto u atTop (𝓝 0)) (yl : Tendsto y atTop (𝓝 C))
    (law : Tendsto (fun n => (u n-u (n+1))/(u n*(u n)^m)) atTop (𝓝 K)) :
    Tendsto (fun n : ℕ => (u n)^a*(2/a+(y n)^2*(u n)^m)*(n:ℝ)^(a/m))
      atTop (𝓝 ((2/a)*(m*K)^(-(a/m)))) := by
  let r (n : ℕ) := (u n-u (n+1))/(u n*(u n)^m)
  let d (n : ℕ) := (u n-u (n+1))/u n
  have um := ul.rpow_const_nhds_zero hm
  have rp (n : ℕ) : 0 < r n := div_pos (sub_pos.mpr (down n)) (mul_pos (up n) (Real.rpow_pos_of_pos (up n) _))
  have dp (n : ℕ) : 0 < d n := div_pos (sub_pos.mpr (down n)) (up n)
  have de (n : ℕ) : d n = (u n)^m*r n := by
    dsimp [d,r]
    have hn := up n
    have hp := Real.rpow_pos_of_pos hn m
    field_simp
  have dl : Tendsto d atTop (𝓝 0) := by
    have h := um.mul law
    rw [zero_mul] at h
    exact h.congr' (Eventually.of_forall fun n => (de n).symm)
  have dneg : Tendsto (fun n => -d n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using dl.neg,Eventually.of_forall fun n => (neg_lt_zero.mpr (dp n)).ne⟩
  have sl : Tendsto (fun n => ((1-d n)^(-m)-1)/d n) atTop (𝓝 m) := by
    have h := ((tendsto_slope_rpow (-m)).comp dneg).neg
    rw [neg_neg] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    rw [show 1 + -d n = 1-d n by ring, div_neg, neg_neg]
  let v (n : ℕ) := (u n)^(-m)
  have inc : Tendsto (fun n => v (n+1)-v n) atTop (𝓝 (m*K)) := by
    apply (sl.mul law).congr' (Eventually.of_forall fun n => ?_)
    have hn := up n
    have hp := Real.rpow_pos_of_pos hn m
    have eq1 : 1-d n = u (n+1)/u n := by dsimp [d]; field_simp; ring
    have hn1 := up (n+1)
    change ((1-d n)^(-m)-1)/d n*r n = (u (n+1))^(-m)-(u n)^(-m)
    rw [eq1,Real.div_rpow hn1.le hn.le,Real.rpow_neg hn.le,Real.rpow_neg hn1.le]
    have hz : u n-u (n+1) ≠ 0 := (sub_pos.mpr (down n)).ne'
    have hz1 := Real.rpow_pos_of_pos hn1 m
    dsimp [d,r]
    field_simp
  have vt : Tendsto (fun n : ℕ => v n/n) atTop (𝓝 (m*K)) := by
    have sum := inc.cesaro
    have tail := tendsto_const_div_atTop_nhds_zero_nat (v 0)
    have h := sum.add tail
    rw [add_zero] at h
    refine h.congr' (eventually_atTop.mpr ⟨1,fun n hn => ?_⟩)
    rw [Finset.sum_range_sub]
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    field_simp
    ring
  have val : Tendsto (fun n : ℕ => (u n)^a*(n:ℝ)^(a/m)) atTop (𝓝 ((m*K)^(-(a/m)))) := by
    refine (vt.rpow_const (p := -(a/m)) (Or.inl (mul_pos hm hK).ne')).congr'
      (eventually_atTop.mpr ⟨1,fun n hn => ?_⟩)
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    dsimp [v]
    rw [Real.div_rpow (Real.rpow_nonneg (up n).le _) hn'.le,← Real.rpow_mul (up n).le,
      show -m * -(a/m)=a by field_simp,Real.rpow_neg hn'.le,div_inv_eq_mul]
  have hfactor := (tendsto_const_nhds (x := 2/a)).add ((yl.pow 2).mul um)
  simp only [mul_zero,add_zero] at hfactor
  exact (hfactor.mul val).congr' (Eventually.of_forall fun n => by ring)

end Lemmata.FWSharpRates
