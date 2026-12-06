module

public import Lemmata.FWSharpRates.Transfer

@[expose] public section

namespace Lemmata.FWSharpRates

/-- Squared Euclidean distance to the first coordinate unit vector. -/
def tipGap (x y : ℝ) : ℝ := (x - 1)^2 + y^2

/-- The exact objective on a line, decomposed into its minimum and displacement
from the perpendicular projection. This applies to a capped pairwise segment. -/
theorem tip_line_profile (x y dx dy t : ℝ) (hd : 0 < dx^2 + dy^2) :
    tipGap (x+t*dx) (y+t*dy) =
      ((x-1)*dy-y*dx)^2 / (dx^2+dy^2) +
      (dx^2+dy^2)*(t+((x-1)*dx+y*dy)/(dx^2+dy^2))^2 := by
  unfold tipGap
  field_simp [ne_of_gt hd]
  ring

/-- For any minimizing parameter on a nonempty capped segment, its value lies
between the exact infinite-line bound and the value at the full transfer. -/
theorem pairwise_tip_squeeze {x y dx dy t cap : ℝ} (hd : 0 < dx^2+dy^2)
    (hcap : 0 ≤ cap)
    (hmin : ∀ s ∈ Set.Icc (0:ℝ) cap,
        tipGap (x+t*dx) (y+t*dy) ≤ tipGap (x+s*dx) (y+s*dy)) :
    ((x-1)*dy-y*dx)^2/(dx^2+dy^2) ≤ tipGap (x+t*dx) (y+t*dy) ∧
      tipGap (x+t*dx) (y+t*dy) ≤ tipGap (x+cap*dx) (y+cap*dy) := by
  constructor
  · rw [tip_line_profile x y dx dy t hd]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  · exact hmin cap ⟨hcap,le_rfl⟩

/-- Along the radial away segment [rho*z,z], the projection is feasible when
the radial derivative is initially nonpositive and the projection scale is
at most one. Its objective is the explicit squared perpendicular distance. -/
theorem radial_away_exact {rho a b : ℝ} (hd : 0 < a^2+b^2)
    (hstart : rho*(a^2+b^2) ≤ a) (hend : a ≤ a^2+b^2) :
    let s := a/(a^2+b^2)
    s ∈ Set.Icc rho 1 ∧ tipGap (s*a) (s*b) = b^2/(a^2+b^2) ∧
      ∀ t : ℝ, tipGap (s*a) (s*b) ≤ tipGap (t*a) (t*b) := by
  dsimp only
  have hval : tipGap (a/(a^2+b^2)*a) (a/(a^2+b^2)*b) = b^2/(a^2+b^2) := by
    unfold tipGap
    field_simp [ne_of_gt hd]
    ring
  refine ⟨⟨(le_div_iff₀ hd).mpr hstart,(div_le_one hd).mpr hend⟩,hval,?_⟩
  intro t
  rw [hval]
  have hl := tip_line_profile 0 0 a b t hd
  simp only [zero_add, zero_sub, neg_mul, one_mul, zero_mul, sub_zero, add_zero, neg_sq] at hl
  rw [hl]
  exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))

/-- A selected planar direction with normalized decrease at least 1/3 and
squared length at most 8 contracts the objective by at least 1/72, provided
its perpendicular projection is feasible. -/
theorem tip_unclipped_contraction {x y dx dy : ℝ} (hd : 0 < dx^2+dy^2)
    (hdiam : dx^2+dy^2 ≤ 8)
    (hangle : tipGap x y ≤ 9*((x-1)*dx+y*dy)^2) :
    let t := -((x-1)*dx+y*dy)/(dx^2+dy^2)
    tipGap (x+t*dx) (y+t*dy) ≤ (71/72)*tipGap x y := by
  dsimp only
  have hval : tipGap (x+(-((x-1)*dx+y*dy)/(dx^2+dy^2))*dx)
                     (y+(-((x-1)*dx+y*dy)/(dx^2+dy^2))*dy) =
       tipGap x y - ((x-1)*dx+y*dy)^2/(dx^2+dy^2) := by
    unfold tipGap
    field_simp [ne_of_gt hd]
    ring
  have hn : 0 ≤ tipGap x y := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : tipGap x y/72 ≤ ((x-1)*dx+y*dy)^2/(dx^2+dy^2) := by
    apply (le_div_iff₀ hd).mpr
    calc
      tipGap x y / 72 * (dx^2+dy^2) ≤ tipGap x y / 72 * 8 :=
        mul_le_mul_of_nonneg_left hdiam (by positivity)
      _ ≤ _ := by linarith
  rw [hval]
  linarith

/-- Iterate the uniform contraction, allowing the two branches to alternate
arbitrarily. Both rates refer to the squared primal gap. -/
theorem radial_away_iterate {e : ℕ → ℝ} (hn : ∀ n, 0 ≤ e n)
    (step : ∀ n, e (n+1) ≤ (71/72:ℝ)*e n ∨ e (n+1) ≤ (127/128:ℝ)*e n) (n : ℕ) :
    e n ≤ (127/128:ℝ)^n * e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : e (n+1) ≤ (127/128:ℝ)*e n := by
      rcases step n with h | h
      · exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (hn n))
      · exact h
    calc
      e (n+1) ≤ (127/128:ℝ)*e n := hs
      _ ≤ (127/128:ℝ)*((127/128:ℝ)^n * e 0) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring


/-- The feasible axial cap reaches the target along every available direction.
Below the stated threshold the short-step displacement is independent of the
direction length. Here c=2/L and m=a-2 for the anisotropic objective. -/
theorem axial_short_displacement {d c u m : ℝ} (hd : 0 < d) (hu : 0 < u)
    (hsmall : c*u^m < 1) :
    min (u/d) (c*u*u^m*d/d^2) * d = c*u*u^m := by
  have hstep : c*u*u^m*d/d^2 = (c*u*u^m)/d := by field_simp
  rw [hstep,min_eq_right]
  · field_simp
  · apply (div_le_div_iff_of_pos_right hd).mpr
    nlinarith [mul_lt_mul_of_pos_left hsmall hu]

/-- The true axial scalar orbit. -/
noncomputable def axialFlow (u₀ c m : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n+1 => axialFlow u₀ c m n * (1-c*(axialFlow u₀ c m n)^m)

/-- Exact leading objective constant on the axial orbit for every a>2 and
c=2/L satisfying the initial unclipping condition. -/
theorem axial_short_limit {u₀ c a : ℝ} (ha : 2 < a) (hc : 0 < c) (hu : 0 < u₀)
    (hs : c*u₀^(a-2) < 1) :
    Filter.Tendsto
      (fun n : ℕ => (2/a)*(axialFlow u₀ c (a-2) n)^a * (n:ℝ)^(a/(a-2)))
      Filter.atTop (nhds ((2/a)*((a-2)*c)^(-(a/(a-2))))) := by
  let m := a-2
  let u := axialFlow u₀ c m
  have hm : 0 < m := by dsimp [m]; linarith
  have hrec (n : ℕ) : u (n+1) = u n*(1-c*(u n)^m) := rfl
  have base (n : ℕ) : 0 < u n ∧ u n ≤ u₀ := by
    induction n with
    | zero => exact ⟨hu,le_rfl⟩
    | succ n ih =>
      have hp := Real.rpow_le_rpow ih.1.le ih.2 hm.le
      have h1 : c*(u n)^m < 1 :=
        (mul_le_mul_of_nonneg_left hp hc.le).trans_lt hs
      have h0 : 0 < c*(u n)^m := mul_pos hc (Real.rpow_pos_of_pos ih.1 _)
      rw [hrec]
      exact ⟨mul_pos ih.1 (by linarith),le_trans (mul_le_of_le_one_right ih.1.le (by linarith)) ih.2⟩
  have dec (n : ℕ) : u (n+1)<u n := by
    rw [hrec]
    have hp := mul_pos hc (Real.rpow_pos_of_pos (base n).1 m)
    nlinarith [mul_pos (base n).1 hp]
  have anti : Antitone u := antitone_nat_of_succ_le fun n => (dec n).le
  have bdd : BddBelow (Set.range u) := ⟨0,fun _ ⟨n,h⟩ => h ▸ (base n).1.le⟩
  let v := ⨅ n, u n
  have ul : Filter.Tendsto u Filter.atTop (nhds v) := tendsto_atTop_ciInf anti bdd
  have vl : 0 ≤ v := le_ciInf fun n => (base n).1.le
  have prodlim := ul.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub
    ((tendsto_const_nhds (x := c)).mul (ul.rpow_const (p := m) (Or.inr hm.le))))
  have eqv : v = v*(1-c*v^m) := tendsto_nhds_unique
      (ul.comp (Filter.tendsto_add_atTop_nat 1))
      (prodlim.congr' (Filter.Eventually.of_forall fun n => (hrec n).symm))
  have hz : v=0 := by
    by_contra h
    have hpos : 0 < v := lt_of_le_of_ne vl (Ne.symm h)
    have := mul_pos hpos (mul_pos hc (Real.rpow_pos_of_pos hpos m))
    nlinarith
  have zero : Filter.Tendsto u Filter.atTop (nhds 0) := hz ▸ ul
  have law : Filter.Tendsto (fun n => (u n-u (n+1))/(u n*(u n)^m)) Filter.atTop (nhds c) := by
    apply tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
    rw [hrec]
    have h0 := (base n).1
    have hp := Real.rpow_pos_of_pos h0 m
    field_simp
    ring
  have hh := anisotropic_rate_of_tracking (a:=a) (y:=fun _=>0) (C:=0)
    hm hc (fun n => (base n).1) dec zero tendsto_const_nhds law
  simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,mul_comm (2/a) _] using hh


/-- Compare any interior atom to the chord endpoint chosen by the sign of
the transverse gradient. The strict horizontal separation suffices for a
strict oracle comparison, also when the transverse gradient vanishes. -/
theorem chord_away_max {h R z₁ z₂ k w : ℝ} (hk : 0 < k)
    (href : 1-h < z₁) (hz : |z₂| ≤ R) :
    -k*z₁+w*z₂ < -k*(1-h)+|w| *R := by
  have ht : w*z₂ ≤ |w| *R := calc
    w*z₂ ≤ |w*z₂| := le_abs_self _
    _ = |w| *|z₂| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg w)
  linarith [mul_lt_mul_of_pos_left href hk]

/-- Exact pairwise transverse short-step formula before the active-weight cap.
k denotes the normal gradient magnitude after division by 2. -/
theorem chord_pairwise_blend {w k dx dy β : ℝ} (hy : dy ≠ 0) :
    let γ := β*(k*dx-w*dy)/(dx^2+dy^2)
    let μ := β*dy^2/(dx^2+dy^2)
    w+γ*dy = (1-μ)*w + μ*(k*dx/dy) := by
  dsimp only
  field_simp [hy]
  ring

/-- The convex blend in the pairwise short step gains a strict transverse
margin on the enlarged wedge, uniformly whenever its blend factor exceeds l. -/
theorem chord_blend_margin {w target B R v μ l : ℝ} (hB : 1 ≤ B)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hμ : μ ∈ Set.Icc (0:ℝ) 1) (hl : l ≤ μ)
    (hw : |w| ≤ B*R*v) (ht : |target| ≤ R*v) :
    |(1-μ)*w + μ*target| ≤ (B-l*(B-1))*R*v := by
  have heq : (1-μ)*(B*R*v) + μ*(R*v) = (B-μ*(B-1))*R*v := by ring
  calc
    |(1-μ)*w + μ*target| ≤ |(1-μ)*w| + |μ*target| := abs_add_le _ _
    _ = (1-μ)*|w| + μ*|target| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hμ.2),abs_of_nonneg hμ.1]
    _ ≤ (1-μ)*(B*R*v) + μ*(R*v) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hμ.2))
        (mul_le_mul_of_nonneg_left ht hμ.1)
    _ = _ := heq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hv
      apply mul_le_mul_of_nonneg_right _ hR
      linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hB)]

/-- Finite-prefix radial and active-weight budgets using the same transfer cap. -/
theorem chord_transfer_budget {h δ : ℝ} (hh : 0 ≤ h) {u α : ℕ → ℝ}
    (hbase : u 0 = h) (abase : α 0 = 1/2) {N : ℕ}
    (step : ∀ k < N, h*δ ≥ u k-u (k+1) ∧ δ ≥ α k-α (k+1))
    (budget : (N:ℝ)*δ ≤ 1/4) :
    3*h/4 ≤ u N ∧ 1/4 ≤ α N := by
  have hi (k : ℕ) (hk : k ≤ N) :
      h*(1-(k:ℝ)*δ) ≤ u k ∧ (1/2:ℝ)-(k:ℝ)*δ ≤ α k := by
    induction k with
    | zero => simp [hbase,abase]
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep := step k (by omega)
      rw [Nat.cast_succ]
      constructor <;> nlinarith [hprev.1,hprev.2,hstep.1,hstep.2]
  have hbound := hi N le_rfl
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left budget hh,hbound.1,hbound.2]

end Lemmata.FWSharpRates
