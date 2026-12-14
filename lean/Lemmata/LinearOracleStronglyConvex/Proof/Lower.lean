module

public import Lemmata.LinearOracleStronglyConvex.Proof.Defs
public import Mathlib.Tactic

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
/-- The hidden horizontal block requires no new weights after a query adds
vertical components. A smaller inverse squared multiplier can only delete
active indices. `v₀` is the horizontal answer, `v` the lifted one. -/
theorem restrict_water {d : ℕ} (p w : Fin d → ℝ) {a v v₀ : ℝ} (hv : v ≤ v₀) :
    water p w a v = ∑ i ∈ Finset.univ.filter (fun i => a^2*w i^2 < p i^2*v₀),
      max (p i^2*v-a^2*w i^2) 0 := by
  classical
  unfold water
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rfl
  · exact max_eq_right (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
      (le_of_not_gt h)))

/-- Adding nonnegative vertical contributions at a *positive* water level
can only decrease the inverse squared multiplier. Strictness of the horizontal
profile on its positive part is derived here, not an oracle hypothesis. -/
theorem water_level_order {d : ℕ} (p w : Fin d → ℝ) {a v v₀ extra : ℝ}
    (hpos : 0 < water p w a v₀) (hex : 0 ≤ extra)
    (heq : water p w a v+extra = water p w a v₀) : v ≤ v₀ := by
  by_contra! hlt
  have hi : ∃ i, 0 < p i^2*v₀-a^2*w i^2 := by
    by_contra! h
    have : water p w a v₀ = 0 := by simp [water, fun i => max_eq_right (h i)]
    linarith
  obtain ⟨i,hi⟩ := hi
  have hp : 0 < p i^2 := by
    by_contra! hn
    have hh := le_antisymm hn (sq_nonneg _)
    rw [hh,zero_mul,zero_sub] at hi
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (w i))]
  have hstrict : water p w a v₀ < water p w a v := by
    apply Finset.sum_lt_sum
    · intro j _; exact max_le_max_right _ (sub_le_sub_right
        (mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)) _)
    · refine ⟨i,Finset.mem_univ _,?_⟩
      have h := sub_lt_sub_right (mul_lt_mul_of_pos_left hlt hp) (a^2*w i^2)
      rw [max_eq_left hi.le, max_eq_left (hi.trans h).le]; exact h
  linarith

/-- Sharp horizontal loss transfer (eq:loss) from first-order optimality of
the lifted quadratic. `vertical` is the squared vertical displacement. -/
theorem block_loss {loss first horizontal vertical L μ : ℝ} (hμ : 0 ≤ μ)
    (hv : 0 ≤ vertical) (hopt : 0 ≤ first)
    (hex : loss = first + L/2*horizontal + μ/2*vertical) : L/2*horizontal ≤ loss := by
  nlinarith [mul_nonneg hμ hv]

/-- Case split after (scaled-lower): a positive uniform scale for fixed m,
or the shrinking-diameter term. `c` denotes √2 C. -/
theorem lift_scale {R m c b a : ℝ} (hR : 0 < R) (hm : 0 < m) (hm' : m < 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hab : a^2+b^2=1)
    (hshape : let η := min (1-m) (m/c) / 2; η*c*a + (1-η)*b=m) :
    let η := min (1-m) (m/c) / 2
    min (R^2*(1-m)^3/4) (R^2*m^2/(8*c^2)) ≤ (R*η*a)^2 := by
  let η := min (1-m) (m/c)/2
  change η*c*a + (1-η)*b=m at hshape
  change _ ≤ (R*η*a)^2
  have hη : 0 ≤ η := by dsimp [η]; positivity [sub_pos.mpr hm']
  have hη' : η ≤ (1-m)/2 := by dsimp [η]; gcongr; exact min_le_left ..
  have hbm : (1+m)*b ≤ 2*m := by
    nlinarith [mul_nonneg (mul_nonneg hη hc.le) ha, mul_le_mul_of_nonneg_right hη' hb]
  have htmp := (sq_le_sq₀ (mul_nonneg (by linarith) hb) (by positivity)).2 hbm
  have hcoef : 4*m ≤ (1+m)^2 := by nlinarith [sq_nonneg (1-m)]
  have hb2 : b^2 ≤ m := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1+m)^2)).mp
    nlinarith only [htmp,mul_le_mul_of_nonneg_right hcoef hm.le]
  have ha2 : 1-m ≤ a^2 := by linarith
  by_cases h : 1-m ≤ m/c
  · apply (min_le_left ..).trans
    dsimp [η]; rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left ha2 (sq_nonneg (R*(1-m)))]
  · apply (min_le_right ..).trans
    have hmc : m < (1-m)*c := (div_lt_iff₀ hc).1 (lt_of_not_ge h)
    have hh : 1/2 ≤ a^2 := by nlinarith [mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr hm'.le)]
    dsimp [η]; rw [min_eq_right (le_of_not_ge h)]
    field_simp
    linarith only [hh]
end Lemmata.LinearOracleStronglyConvex.Proof
