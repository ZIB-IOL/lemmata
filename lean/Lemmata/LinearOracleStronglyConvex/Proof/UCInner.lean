module

public import Lemmata.LinearOracleStronglyConvex.Proof.GenSolver
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Stage constants of Algorithm 2 for `(α, q)`-uniformly convex sets and the resulting inner
work `N(e) ≤ ucInnerK · (D/e)^{2(q-1)/(q+2)}`. At height `h` the split radius is
`ρ = min(k₁h^{1/q}, k₂h^{3/(q+2)})`, the dual is `B`-smooth up to `δ` with
`B = 1+1/(2αhρ^{q-2})`, `δ = αhρ^q`, and `⌈32√B⌉δ ≤ h²/2`. -/

@[expose] public section
namespace Lemmata.LinearOracleStronglyConvex.Proof
/-! Stage constants for `(α, q)`-uniformly convex sets. At height `h` the split radius is
`ρ = min(k₁ h^{1/q}, k₂ h^{3/(q+2)})`, the smoothness constant `B = 1 + 1/(2αhρ^{q-2})` and the
model error `δ = αhρ^q`; then `⌈32√B⌉ δ ≤ h²/2`. -/


section
variable {q α h : ℝ}

lemma ucK1_pos (ha : 0 < α) : 0 < ucK1 q α := Real.rpow_pos_of_pos (by positivity) _
lemma ucK2_pos (ha : 0 < α) : 0 < ucK2 q α :=
  Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 (by norm_num)) (by positivity)) _

lemma ucRho_pos (ha : 0 < α) (hh : 0 < h) : 0 < ucRho q α h :=
  lt_min (mul_pos (ucK1_pos ha) (Real.rpow_pos_of_pos hh _))
    (mul_pos (ucK2_pos ha) (Real.rpow_pos_of_pos hh _))

lemma ucB_ge_one (ha : 0 < α) (hh : 0 < h) : 1 ≤ ucB q α h := by
  have := Real.rpow_pos_of_pos (ucRho_pos (q := q) ha hh) (q-2)
  unfold ucB; have : 0 ≤ 1/(2*α*h*(ucRho q α h)^(q-2)) := by positivity
  linarith

lemma ucB_pos (ha : 0 < α) (hh : 0 < h) : 0 < ucB q α h :=
  lt_of_lt_of_le one_pos (ucB_ge_one ha hh)

lemma ucDelta_nonneg (ha : 0 < α) (hh : 0 < h) : 0 ≤ ucDelta q α h := by
  have := Real.rpow_pos_of_pos (ucRho_pos (q := q) ha hh) q
  unfold ucDelta; positivity

/-- `k₁^q = 1/(132α)` and `k₂^{(q+2)} = 2/(132² α)`. -/
lemma ucK1_pow (ha : 0 < α) (hq : 0 < q) : ucK1 q α ^ q = 1/(132*α) := by
  unfold ucK1; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]

lemma ucK2_pow (ha : 0 < α) (hq : 0 < q) : ucK2 q α ^ (q+2) = 2/(132^2*α) := by
  unfold ucK2
  rw [← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg _) (by positivity)),
    show 2/(q+2)*(q+2) = (2:ℝ) by field_simp, Real.rpow_two, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt ha.le]

/-- The per-stage error budget: `ucLength (ucB) · ucDelta ≤ h²/2`. -/
lemma uc_stage_error (ha : 0 < α) (hq : 2 ≤ q) (hh : 0 < h) :
    (ucLength (ucB q α h) : ℝ) * ucDelta q α h ≤ h^2/2 := by
  set ρ := ucRho q α h with hρdef
  have hρ : 0 < ρ := ucRho_pos ha hh
  set B := ucB q α h
  set δ := ucDelta q α h
  have hB1 : 1 ≤ B := ucB_ge_one ha hh
  have hN := ucLength_le hB1
  have hδ0 : 0 ≤ δ := ucDelta_nonneg ha hh
  set Y := 2*α*h*ρ^(q-2) with hY
  have hYpos : 0 < Y := by have := Real.rpow_pos_of_pos hρ (q-2); positivity
  set T := Real.sqrt (1/Y)
  have hBT : Real.sqrt B ≤ 1 + T := by
    have hBe : B = 1 + 1/Y := rfl
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [hBe, add_sq, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg (1/Y)]
  -- first part: δ ≤ h²/132 from ρ ≤ k₁ h^{1/q}
  have hρ1 : ρ ≤ ucK1 q α * h^(1/q) := min_le_left _ _
  have hq0 : 0 < q := by linarith
  have hd1 : δ ≤ h^2/132 := by
    have hmono : ρ^q ≤ (ucK1 q α * h^(1/q))^q := Real.rpow_le_rpow hρ.le hρ1 hq0.le
    rw [Real.mul_rpow (ucK1_pos ha).le (Real.rpow_nonneg hh.le _), ucK1_pow ha hq0,
      ← Real.rpow_mul hh.le, one_div_mul_cancel hq0.ne', Real.rpow_one] at hmono
    have : δ = α*h*ρ^q := rfl
    rw [this]
    calc α*h*ρ^q ≤ α*h*(1/(132*α)*h) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = h^2/132 := by field_simp
  -- second part: δ T ≤ h²/132 from ρ ≤ k₂ h^{3/(q+2)}
  have hρ2 : ρ ≤ ucK2 q α * h^(3/(q+2)) := min_le_right _ _
  have hdT : δ * T ≤ h^2/132 := by
    have hmono : ρ^(q+2) ≤ (ucK2 q α * h^(3/(q+2)))^(q+2) :=
      Real.rpow_le_rpow hρ.le hρ2 (by linarith)
    rw [Real.mul_rpow (ucK2_pos ha).le (Real.rpow_nonneg hh.le _), ucK2_pow ha hq0,
      ← Real.rpow_mul hh.le, show 3/(q+2)*(q+2) = (3:ℝ) by field_simp] at hmono
    have h3 : h^(3:ℝ) = h^3 := by norm_cast
    rw [h3] at hmono
    -- (δ T)^2 = α h ρ^{q+2}/2
    have hsq : (δ*T)^2 = α*h*ρ^(q+2)/2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have e1 : ρ^q = ρ^(q-2) * ρ^(2:ℝ) := by rw [← Real.rpow_add hρ]; ring_nf
      have e2 : ρ^(q+2) = ρ^(q-2) * ρ^(4:ℝ) := by rw [← Real.rpow_add hρ]; ring_nf
      have e3 : ρ^(4:ℝ) = (ρ^(2:ℝ))^2 := by
        rw [← Real.rpow_natCast (ρ^(2:ℝ)) 2, ← Real.rpow_mul hρ.le]; norm_num
      have hpos := Real.rpow_pos_of_pos hρ (q-2)
      simp only [δ, ucDelta, Y, ← hρdef]
      rw [e1, e2, e3]; field_simp
    have hbound : (δ*T)^2 ≤ (h^2/132)^2 := by
      rw [hsq]
      calc α*h*ρ^(q+2)/2 ≤ α*h*(2/(132^2*α)*h^3)/2 := by gcongr
        _ = (h^2/132)^2 := by field_simp
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 hbound
  calc (ucLength B : ℝ) * δ ≤ 33*Real.sqrt B*δ := mul_le_mul_of_nonneg_right hN hδ0
    _ ≤ 33*(1+T)*δ := by gcongr
    _ = 33*δ + 33*(δ*T) := by ring
    _ ≤ 33*(h^2/132) + 33*(h^2/132) := by gcongr
    _ ≤ h^2/2 := by nlinarith [sq_nonneg h]

end


section
variable {q α : ℝ}

lemma ucBeta_le (hq : 2 ≤ q) : ucBeta1 q ≤ ucBeta2 q := by
  unfold ucBeta1 ucBeta2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma ucBeta2_pos (hq : 2 ≤ q) : 0 < ucBeta2 q := by unfold ucBeta2; apply div_pos <;> linarith

lemma ucBeta1_nonneg (hq : 2 ≤ q) : 0 ≤ ucBeta1 q := by unfold ucBeta1; apply div_nonneg <;> linarith

/-- Closed form: `√(1/(2αh(k h^a)^{q-2})) = √(1/(2αk^{q-2})) h^{-β}` when `1+a(q-2) = 2β`. -/
lemma sqrt_closed {k h a β : ℝ} (hk : 0 < k) (hh : 0 < h) (ha : 0 < α)
    (hexp : 1 + a*(q-2) = 2*β) :
    Real.sqrt (1/(2*α*h*(k*h^a)^(q-2))) = Real.sqrt (1/(2*α*k^(q-2))) * h^(-β) := by
  have hka : (k*h^a)^(q-2) = k^(q-2) * h^(a*(q-2)) := by
    rw [Real.mul_rpow hk.le (Real.rpow_nonneg hh.le _), ← Real.rpow_mul hh.le]
  have hpow : h * h^(a*(q-2)) = (h^β)^2 := by
    have e : h^(1 + a*(q-2)) = h * h^(a*(q-2)) := by rw [Real.rpow_add hh, Real.rpow_one]
    rw [← e, hexp, ← Real.rpow_natCast (h^β) 2, ← Real.rpow_mul hh.le]
    congr 1; push_cast; ring
  have hc : 0 < 2*α*k^(q-2) := by have := Real.rpow_pos_of_pos hk (q-2); positivity
  have hb : 0 < h^β := Real.rpow_pos_of_pos hh β
  have hden : 2*α*h*(k*h^a)^(q-2) = (2*α*k^(q-2))*(h^β)^2 := by
    rw [hka, ← hpow]; ring
  rw [hden, Real.rpow_neg hh.le, one_div, mul_inv, Real.sqrt_mul (inv_nonneg.2 hc.le),
    ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hb.le), one_div]

lemma ucLength_ucB_le (ha : 0 < α) (hq : 2 ≤ q) {h : ℝ} (hh : 0 < h) :
    (ucLength (ucB q α h) : ℝ) ≤ 33*(1 + ucC1 q α * h^(-ucBeta1 q) + ucC2 q α * h^(-ucBeta2 q)) := by
  have hq0 : 0 < q := by linarith
  have hB1 := ucB_ge_one (q := q) ha hh
  have hN := ucLength_le hB1
  set ρ := ucRho q α h
  have hρ : 0 < ρ := ucRho_pos ha hh
  set Y := 2*α*h*ρ^(q-2)
  have hYpos : 0 < Y := by have := Real.rpow_pos_of_pos hρ (q-2); positivity
  have hBT : Real.sqrt (ucB q α h) ≤ 1 + Real.sqrt (1/Y) := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    rw [show ucB q α h = 1 + 1/Y from rfl, add_sq, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg (1/Y)]
  have hT1 : Real.sqrt (1/(2*α*h*(ucK1 q α * h^(1/q))^(q-2))) = ucC1 q α * h^(-ucBeta1 q) :=
    sqrt_closed (ucK1_pos ha) hh ha (by unfold ucBeta1; field_simp; ring)
  have hT2 : Real.sqrt (1/(2*α*h*(ucK2 q α * h^(3/(q+2)))^(q-2))) = ucC2 q α * h^(-ucBeta2 q) :=
    sqrt_closed (ucK2_pos ha) hh ha (by unfold ucBeta2; field_simp; ring)
  have hc1 : 0 ≤ ucC1 q α * h^(-ucBeta1 q) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _)
  have hc2 : 0 ≤ ucC2 q α * h^(-ucBeta2 q) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _)
  have hT : Real.sqrt (1/Y) ≤ ucC1 q α * h^(-ucBeta1 q) + ucC2 q α * h^(-ucBeta2 q) := by
    rcases min_choice (ucK1 q α * h^(1/q)) (ucK2 q α * h^(3/(q+2))) with hm | hm
    · have : Real.sqrt (1/Y) = ucC1 q α * h^(-ucBeta1 q) := by
        rw [← hT1]; simp only [Y, ρ, ucRho, hm]
      linarith
    · have : Real.sqrt (1/Y) = ucC2 q α * h^(-ucBeta2 q) := by
        rw [← hT2]; simp only [Y, ρ, ucRho, hm]
      linarith
  calc (ucLength (ucB q α h) : ℝ) ≤ 33*Real.sqrt (ucB q α h) := hN
    _ ≤ 33*(1 + Real.sqrt (1/Y)) := by gcongr
    _ ≤ _ := by nlinarith [hT]

lemma two_pow_rpow (j : ℕ) (β : ℝ) : ((2:ℝ)^j)^β = ((2:ℝ)^β)^j := by
  rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_natCast ((2:ℝ)^β) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

lemma height_rpow_neg {D : ℝ} (hD : 0 < D) (j : ℕ) (β : ℝ) :
    (height D j)^(-β) = D^(-β) * ((2:ℝ)^β)^j := by
  unfold height
  rw [Real.div_rpow hD.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2^j),
    two_pow_rpow, div_inv_eq_mul]

/-- The total stage length through level `J`, bounded by a geometric sum in `2^{β₂}`. -/
lemma uc_levels_cost (ha : 0 < α) (hq : 2 ≤ q) {D : ℝ} (hD : 0 < D) (J : ℕ) :
    (∑ j ∈ Finset.range (J+1), (ucLength (ucB q α (height D j)) : ℝ)) ≤
      33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-ucBeta2 q)) *
        ∑ j ∈ Finset.range (J+1), ((2:ℝ)^(ucBeta2 q))^j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hh := height_pos hD j
  have h1 := ucLength_ucB_le (q := q) ha hq hh
  rw [height_rpow_neg hD, height_rpow_neg hD] at h1
  have hr1 : (1:ℝ) ≤ ((2:ℝ)^(ucBeta2 q))^j :=
    one_le_pow₀ (Real.one_le_rpow (by norm_num) (ucBeta2_pos hq).le)
  have hr2 : ((2:ℝ)^(ucBeta1 q))^j ≤ ((2:ℝ)^(ucBeta2 q))^j :=
    pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (ucBeta_le hq)) j
  have hc1 : 0 ≤ ucC1 q α*D^(-ucBeta1 q) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hD.le _)
  have hc2 : 0 ≤ ucC2 q α*D^(-ucBeta2 q) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hD.le _)
  calc _ ≤ 33*(1 + ucC1 q α*(D^(-ucBeta1 q)*((2:ℝ)^(ucBeta1 q))^j) +
          ucC2 q α*(D^(-ucBeta2 q)*((2:ℝ)^(ucBeta2 q))^j)) := h1
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hr2 hc1, mul_le_mul_of_nonneg_left hr1 hc1]

lemma geom_le {r : ℝ} (hr : 1 < r) (J : ℕ) :
    (∑ j ∈ Finset.range (J+1), r^j) ≤ r^J * (r/(r-1)) := by
  rw [geom_sum_eq hr.ne', div_le_iff₀ (by linarith), mul_assoc, div_mul_cancel₀ _ (by linarith : r-1 ≠ 0)]
  rw [pow_succ]; linarith [pow_pos (by linarith : (0:ℝ) < r) J]

/-- The inner work of Algorithm 2 with the uniformly convex stage constants:
`N(e) ≤ ucInnerK · (D/e)^{β₂}`, `β₂ = 2(q-1)/(q+2)`. -/
lemma uc_inner_cost (ha : 0 < α) (hq : 2 ≤ q) {D e χ : ℝ} (hD : 0 < D) (he : 0 < e) (heD : e ≤ D)
    (hχ : 2 ≤ χ) :
    (∑ j ∈ Finset.range (lastLevel D (e/(χ*(χ+2)))+1), (ucLength (ucB q α (height D j)) : ℝ)) ≤
      ucInnerK q α D χ * (D/e)^(ucBeta2 q) := by
  set J := lastLevel D (e/(χ*(χ+2)))
  set β := ucBeta2 q
  have hβ : 0 < β := ucBeta2_pos hq
  have hr : 1 < (2:ℝ)^β := Real.one_lt_rpow (by norm_num) hβ
  have hden : 1 ≤ χ*(χ+2) := by nlinarith
  have hcut : 0 < e/(χ*(χ+2)) := by positivity
  have hJ := (last_level_spec hD hcut ((div_le_self he.le hden).trans heD)).2
  change e/(χ*(χ+2))/2 < height D J at hJ
  -- 2^J ≤ 2Dχ(χ+2)/e
  have h2J : (2:ℝ)^J ≤ 2*χ*(χ+2)*(D/e) := by
    unfold height at hJ
    have hpos : (0:ℝ) < 2^J := by positivity
    rw [div_div, lt_div_iff₀ hpos] at hJ
    rw [show 2*χ*(χ+2)*(D/e) = D/(e/(χ*(χ+2))/2) by field_simp]
    rw [le_div_iff₀ (by positivity), div_div, mul_comm]
    exact hJ.le
  have hpowJ : ((2:ℝ)^β)^J ≤ (2*χ*(χ+2))^β * (D/e)^β := by
    rw [← two_pow_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h2J hβ.le
  have hlev := uc_levels_cost ha hq hD J
  have hgeo := geom_le hr J
  have hK0 : 0 ≤ 33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-β)) := by
    have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK1 q α^(q-2)))) (Real.rpow_nonneg hD.le (-ucBeta1 q))
    have := mul_nonneg (Real.sqrt_nonneg (1/(2*α*ucK2 q α^(q-2)))) (Real.rpow_nonneg hD.le (-β))
    unfold ucC1 ucC2 at *; positivity
  have hfrac : 0 ≤ (2:ℝ)^β/((2:ℝ)^β - 1) := div_nonneg (by positivity) (by linarith)
  calc _ ≤ _ := hlev
    _ ≤ 33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-β)) * (((2:ℝ)^β)^J * ((2:ℝ)^β/((2:ℝ)^β-1))) :=
        mul_le_mul_of_nonneg_left hgeo hK0
    _ ≤ 33*(1 + ucC1 q α*D^(-ucBeta1 q) + ucC2 q α*D^(-β)) *
          (((2*χ*(χ+2))^β * (D/e)^β) * ((2:ℝ)^β/((2:ℝ)^β-1))) := by gcongr
    _ = ucInnerK q α D χ * (D/e)^β := by unfold ucInnerK; ring

end
end Lemmata.LinearOracleStronglyConvex.Proof
