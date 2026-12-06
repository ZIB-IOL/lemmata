module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

namespace Lemmata.FWSharpRates
open Filter Topology Set

/-- The normal derivative on the positive side determines the leading objective constant. -/
theorem inverse_integrate_power {φ D : ℝ → ℝ} {a B : ℝ} (ha : 0 < a)
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (D x) x)
    (hD : Tendsto (fun x : ℝ => D x / x^(a-1)) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun x : ℝ => φ x / x^a) (𝓝[>] 0) (𝓝 (B/a)) := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b := (1:ℝ)) (by norm_num) hd
    (g' := fun x : ℝ => a*x^(a-1))
  · intro x hx
    simpa using (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.1.ne'))
  · intro x hx
    exact mul_ne_zero ha.ne' (Real.rpow_pos_of_pos hx.1 _).ne'
  · exact hφ
  · exact hz.rpow_const_nhds_zero ha
  · apply (hD.div_const a).congr' (Eventually.of_forall fun x => ?_)
    ring

/-- For a prescribed orbit this evaluates the normal plus the quadratic tangent term. -/
theorem inverse_objective_rate {φ D : ℝ → ℝ} {u g : ℕ → ℝ} {a B U j h d : ℝ}
    (ha : 0 < a) (hU : 0 < U) (hg : ∀ n, 0 < g n) (hu : ∀ n, 0 < u n)
    (gl : Tendsto g atTop (𝓝 0)) (ul : Tendsto u atTop (𝓝 0))
    (nodes : Tendsto (fun n => u n / (g n)^j) atTop (𝓝 U))
    (scale : 2*(1+h) = j*a+1)
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0))
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (D x) x)
    (hD : Tendsto (fun x : ℝ => D x / x^(a-1)) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun n => (φ (u n) + (d*(g n)^(1+h))^2)/(g n)^(j*a))
      atTop (𝓝 ((B/a)*U^a)) := by
  have up : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ul,Eventually.of_forall hu⟩
  have Z := (inverse_integrate_power ha hφ hd hD).comp up
  have W := nodes.rpow_const (p := a) (Or.inl hU.ne')
  have V := (tendsto_const_nhds (x := d^2)).mul gl
  have T := (Z.mul W).add V
  simp only [mul_zero, add_zero] at T
  apply T.congr' (Eventually.of_forall fun n => ?_)
  change φ (u n)/(u n)^a * (u n / (g n)^j)^a + d^2*g n =
    (φ (u n) + (d*(g n)^(1+h))^2)/(g n)^(j*a)
  have g0 := (hg n).le
  have r0 := Real.rpow_nonneg g0 j
  rw [Real.div_rpow (hu n).le r0, ← Real.rpow_mul g0]
  have hz : ((g n)^(1+h))^2 = (g n)^(j*a) * g n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul g0, ← Real.rpow_add_one (hg n).ne']
    congr 1
    push_cast
    linarith
  rw [mul_pow,hz]
  field_simp [(Real.rpow_pos_of_pos (hu n) a).ne',(Real.rpow_pos_of_pos (hg n) (j*a)).ne']



/-- A monotone derivative between positive knots inherits its limiting power law.
Only the asymptotic ratio of consecutive knots enters the interpolation bound. -/
theorem inverse_node_squeeze {u : ℕ → ℝ} {D : ℝ → ℝ} {s B : ℝ}
    (hu : ∀ n, 0 < u n) (down : Antitone u) (hs : 0 ≤ s)
    (ul : Tendsto u atTop (𝓝 0))
    (mesh : Tendsto (fun n => u (n+1)/u n) atTop (𝓝 1))
    (mono : MonotoneOn D (Ioi 0)) (nonneg : ∀ n, 0 ≤ D (u n))
    (nodes : Tendsto (fun n => D (u n)/(u n)^s) atTop (𝓝 B)) :
    Tendsto (fun x : ℝ => D x / x^s) (𝓝[>] 0) (𝓝 B) := by
  classical
  have hit (x : ℝ) (hx : 0 < x) : ∃ n : ℕ, u (n+1) ≤ x := by
    obtain ⟨n,hn⟩ := (ul.eventually_lt_const hx).exists
    exact ⟨n,(down (Nat.le_succ n)).trans hn.le⟩
  let k (x : ℝ) := if h : 0 < x then Nat.find (hit x h) else 0
  have low (x : ℝ) (hx : 0 < x) : u (k x + 1) ≤ x := by
    simpa only [k,dite_eq_left hx] using Nat.find_spec (hit x hx)
  have high (x : ℝ) (hx : 0 < x) (hx0 : x ≤ u 0) : x ≤ u (k x) := by
    rcases hk : k x with _|n
    · exact hx0
    · by_contra! hn
      have hlt : n < Nat.find (hit x hx) := by
        simpa only [k,dite_eq_left hx] using (show n < k x by omega)
      exact Nat.find_min (hit x hx) hlt hn.le
  have kt : Tendsto k (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hu n) : Iio (u n) ∈ 𝓝 (0:ℝ))] with x hx hxn
    by_contra! h
    have hh := down (show k x + 1 ≤ n by omega)
    exact (not_le_of_gt hxn) (hh.trans (low x hx))
  have succ : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have rat := mesh.rpow_const (p := s) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at rat
  have L := ((nodes.comp succ).mul rat).comp kt
  have H := (nodes.div rat one_ne_zero).comp kt
  simp only [mul_one,div_one] at L H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L H
  all_goals
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hu 0) : Iio (u 0) ∈ 𝓝 (0:ℝ))] with x hx hxu
    let n := k x
    have lo : u (n+1) ≤ x := low x hx
    have hi : x ≤ u n := high x hx (show x < u 0 from hxu).le
    have ulo := Real.rpow_pos_of_pos (hu (n+1)) s
    have uhi := Real.rpow_pos_of_pos (hu n) s
    have xx := Real.rpow_pos_of_pos hx s
    have plo := Real.rpow_le_rpow (hu (n+1)).le lo hs
    have phi := Real.rpow_le_rpow hx.le hi hs
    have dlo := mono (hu (n+1)) hx lo
    have dhi := mono hx (hu n) hi
    have dx := (nonneg (n+1)).trans dlo
  · change D (u (n+1))/(u (n+1))^s * (u (n+1)/u n)^s ≤ D x / x^s
    rw [Real.div_rpow (hu _).le (hu _).le]
    calc
      _ = D (u (n+1))/(u n)^s := by field_simp
      _ ≤ _ := div_le_div₀ dx dlo xx phi
  · change D x/x^s ≤ (D (u n)/(u n)^s)/(u (n+1)/u n)^s
    rw [Real.div_rpow (hu _).le (hu _).le]
    calc
      _ ≤ D (u n)/(u (n+1))^s := div_le_div₀ (nonneg n) dhi ulo plo
      _ = _ := by field_simp

/-- End-to-end objective transfer from the radial and derivative data at the knots.
The node derivative scale is measured in the schedule units used by the construction. -/
theorem inverse_rate_from_nodes {φ D : ℝ → ℝ} {u g : ℕ → ℝ} {a G U j h d : ℝ}
    (ha : 1 ≤ a) (hU : 0 < U) (hg : ∀ n, 0 < g n) (hu : ∀ n, 0 < u n)
    (down : Antitone u) (gl : Tendsto g atTop (𝓝 0)) (ul : Tendsto u atTop (𝓝 0))
    (mesh : Tendsto (fun n => u (n+1)/u n) atTop (𝓝 1))
    (rad : Tendsto (fun n => u n/(g n)^j) atTop (𝓝 U))
    (grad : Tendsto (fun n => D (u n)/(g n)^(j*(a-1))) atTop (𝓝 G))
    (mono : MonotoneOn D (Ioi 0)) (nonneg : ∀ n, 0 ≤ D (u n))
    (scale : 2*(1+h) = j*a+1)
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (D x) x) :
    Tendsto (fun n => (φ (u n) + (d*(g n)^(1+h))^2)/(g n)^(j*a))
      atTop (𝓝 (G*U/a)) := by
  have u0 := Real.rpow_pos_of_pos hU (a-1)
  have hrad := rad.rpow_const (p := a-1) (Or.inl hU.ne')
  have dg := grad.div hrad u0.ne'
  have dnodes : Tendsto (fun n => D (u n)/(u n)^(a-1)) atTop (𝓝 (G/U^(a-1))) := by
    apply dg.congr' (Eventually.of_forall fun n => ?_)
    change (D (u n)/(g n)^(j*(a-1)))/(u n/(g n)^j)^(a-1) = _
    rw [Real.div_rpow (hu n).le (Real.rpow_nonneg (hg n).le _),← Real.rpow_mul (hg n).le]
    field_simp [(Real.rpow_pos_of_pos (hg n) (j*(a-1))).ne']
  have hD := inverse_node_squeeze hu down (sub_nonneg.mpr ha) ul mesh mono nonneg dnodes
  have eqn : G/U^(a-1)/a*U^a = G*U/a := by
    have p : U^a = U^(a-1)*U := by
      rw [← Real.rpow_add_one hU.ne',sub_add_cancel]
    rw [p]
    field_simp
  rw [← eqn]
  exact inverse_objective_rate (zero_lt_one.trans_le ha) hU hg hu gl ul rad scale hφ hd hD


end Lemmata.FWSharpRates
