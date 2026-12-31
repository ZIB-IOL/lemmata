module

public import Lemmata.RollingBallRegret.Model
public import Mathlib.Tactic

/-! A rational lower bound on the dimensionless radius suffices. Distances
and gradients can be normalized online using their exact public scales. -/

@[expose] public section
namespace Lemmata.RollingBallRegret
open Finset
open scoped RealInnerProductSpace
variable {n m : ℕ} {D L r b : ℝ}

noncomputable def Body.smaller {a : Space n} (C : Body a D r) (hb : b ≤ r) : Body a D b where
  carrier := C.carrier
  compact := C.compact
  convex := C.convex
  anchor_mem := C.anchor_mem
  diameter := C.diameter
  rolling z hz q hq hmax v hv := by
    have hh : ‖(r-b) • q+v‖ ≤ r := by
      have := norm_add_le ((r-b) • q) v
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb),hq,mul_one] at this
      linarith
    have he := C.rolling z hz q hq hmax _ hh
    rwa [sub_smul,show z-r • q+(r • q-b • q+v) = z-b • q+v by abel] at he

noncomputable def Body.unitBody (C : Body (0 : Space n) D r) (hD : 0 < D) (hb : D*b ≤ r) :
    Body (0 : Space n) 1 b where
  carrier := (fun x => D • x) ⁻¹' C.carrier
  compact := by
    have he : (fun x => D • x) ⁻¹' C.carrier = (D⁻¹ • ·) '' C.carrier := by
      ext x; constructor
      · intro hx; exact ⟨D • x,hx,by simp [smul_smul,hD.ne']⟩
      · rintro ⟨y,hy,rfl⟩; simpa [smul_smul,hD.ne'] using hy
    rw [he]; exact C.compact.image (continuous_const_smul _)
  convex := by
    intro x hx y hy s t hs ht hst
    change D • (s • x+t • y) ∈ C.carrier
    rw [smul_add,smul_comm D s,smul_comm D t]
    exact C.convex hx hy hs ht hst
  anchor_mem := by simpa using C.anchor_mem
  diameter x hx y hy := by
    have hh := C.diameter (D • x) hx (D • y) hy
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hD] at hh
    exact (mul_le_mul_iff_right₀ hD).mp (hh.trans_eq (mul_one D).symm)
  rolling z hz q hq hmax v hv := by
    let B := C.smaller hb
    have hmax' (x : Space n) (hx : x ∈ B.carrier) : ⟪q,x⟫ ≤ ⟪q,D • z⟫ := by
      change x ∈ C.carrier at hx
      have hm : D • (D⁻¹ • x) ∈ C.carrier := by simpa [smul_smul,hD.ne'] using hx
      have h := mul_le_mul_of_nonneg_left (hmax (D⁻¹ • x) hm) hD.le
      rwa [← real_inner_smul_right, ← real_inner_smul_right,smul_smul,mul_inv_cancel₀ hD.ne',one_smul] at h
    have hh := B.rolling (D • z) hz q hq hmax' (D • v) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hD]; exact mul_le_mul_of_nonneg_left hv hD.le)
    change D • (z-b • q+v) ∈ C.carrier
    change D • z - (D*b) • q + D • v ∈ C.carrier at hh
    simpa only [smul_add,smul_sub,smul_smul] using hh

noncomputable def Oracle.unitOracle {C : Body (0 : Space n) D r} (O : Oracle C) (hD : 0 < D)
    (hb : D*b ≤ r) : Oracle (C.unitBody hD hb) where
  answer q := D⁻¹ • O.answer q
  feasible q := by change D • (D⁻¹ • O.answer q) ∈ C.carrier; simpa [smul_smul,hD.ne'] using O.feasible q
  minimizes q u hu := by
    have he := mul_le_mul_of_nonneg_left (O.minimizes q (D • u) hu) (inv_nonneg.mpr hD.le)
    simpa [real_inner_smul_right,← mul_assoc,hD.ne'] using he
  at_zero := by simp [O.at_zero]

noncomputable def unitRound (D L : ℝ) (row : Round (Space n) m) : Round (Space n) m :=
  (fun j => D⁻¹ • row.1 j,L⁻¹ • row.2)

@[fun_prop] theorem measurable_unitRound : Measurable (@unitRound n m D L) := by unfold unitRound; fun_prop

noncomputable def Strategy.rescale (A : Strategy (Space n) m) (D L : ℝ) : Strategy (Space n) m where
  query t j x := A.query t j (fun s => unitRound D L (x.1 s),fun i => D⁻¹ • x.2 i)
  play t x := D • A.play t (fun s => unitRound D L (x.1 s),fun j => D⁻¹ • x.2 j)
  measurable_query t j := (A.measurable_query t j).comp (by fun_prop)
  measurable_play t := (continuous_const_smul D).measurable.comp ((A.measurable_play t).comp (by fun_prop))

theorem Strategy.consistent_rescale {A : Strategy (Space n) m} {C : Body (0 : Space n) D r}
    {O : Oracle C} {ω : ℕ → Round (Space n) m} {k : ℕ} (hD : 0 < D) (hb : D*b ≤ r)
    (hc : (A.rescale D L).Consistent O ω k) :
    A.Consistent (O.unitOracle hD hb) (unitRound D L ∘ ω) k := by
  intro t ht j
  have he := congrArg (D⁻¹ • ·) (hc t ht j)
  by_cases h : t=0 <;> simpa [Function.comp_apply,unitRound,rescale,Oracle.unitOracle,h] using he

theorem Strategy.position_rescale (A : Strategy (Space n) m) (ω : ℕ → Round (Space n) m) (t : ℕ) :
    (A.rescale D L).position 0 ω t = D • A.position 0 (unitRound D L ∘ ω) t := by
  by_cases h : t=0 <;> simp [position,rescale,h,Function.comp_apply,unitRound]

theorem Strategy.certified_rescale {A : Strategy (Space n) m} (hD : 0 < D) (hb : D*b ≤ r)
    (hc : A.Certified 0 1 b) : (A.rescale D L).Certified 0 D r := by
  intro C O ω t hω
  rw [position_rescale]
  exact hc (C.unitBody hD hb) (O.unitOracle hD hb) _ t (consistent_rescale hD hb hω)

theorem Strategy.bound_rescale {A : Strategy (Space n) m} (hD : 0 < D) (hL : 0 < L)
    (hb : D*b ≤ r) {T : ℕ} {bound : ℝ} (h : A.LinearBound 0 1 1 b T bound) :
    (A.rescale D L).LinearBound 0 D L r T ((D*L)*bound) := by
  intro C O ω hc hg u hu
  have hum : D⁻¹ • u ∈ (C.unitBody hD hb).carrier := by
    change D • (D⁻¹ • u) ∈ C.carrier; simpa [smul_smul,hD.ne'] using hu
  have hgg (t : ℕ) (ht : t < T) : ‖((unitRound D L ∘ ω) t).2‖ ≤ 1 := by
    change ‖L⁻¹ • (ω t).2‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),inv_mul_le_iff₀ hL, mul_one]
    exact hg t ht
  have hh := mul_le_mul_of_nonneg_left (h (C.unitBody hD hb) (O.unitOracle hD hb) _ (consistent_rescale hD hb hc) hgg _ hum)
    (mul_nonneg hD.le hL.le)
  refine le_trans (le_of_eq ?_) hh
  rw [mul_sum]; apply sum_congr rfl; intro t _
  rw [position_rescale]
  change ⟪(ω t).2,D • _-u⟫ = D*L*⟪L⁻¹ • (ω t).2,_-D⁻¹ • u⟫
  simp only [inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  field_simp [hD.ne',hL.ne']

end Lemmata.RollingBallRegret
