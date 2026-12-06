module

public import Lemmata.FWSharpRates.HEBLink
public import Lemmata.FWSharpRates.HEBRoot

@[expose] public section

namespace Lemmata.FWSharpRates
open Lemmata.FWCurvatureLB Set Filter Topology

/-- The true oracle displacement in signed scaled coordinates. -/
theorem heb_direction {p a u y σ : ℝ} (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hs : σ = 1 ∨ σ = -1) :
    let w := σ*y*u^(a-1/p)
    let v := hebAtom p a u w
    let x := hebPoint u w
    (v-x) 0 = u*dD p u y ∧
    (v-x) 1 = -σ*u^(1/p)*hebD p (a-2/p) u y := by
  let w := σ*y*u^(a-1/p)
  let v := hebAtom p a u w
  have hσ : |σ| = 1 := hs.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
  have U (q : ℝ) := Real.rpow_pos_of_pos hu q
  have hw : |w| = y*u^(a-1/p) := by simp [w,abs_mul,hσ,abs_of_pos hy,abs_of_pos (U _)]
  obtain ⟨v0,v1⟩ := anisotropic_scaled_atom hp hu hy hw
  have z0 : v 0-(1-u) = u*dD p u y := by
    rw [show v 0 = bB p u y from v0]
    unfold dD gOne bB
    have hn := (Real.rpow_pos_of_pos hy (conj p)).ne'
    field_simp
    ring
  have absV : v 1 = -σ*|v 1| := by
    have hM := mQ_pos hp hu (w/u^(a-2))
    have non : 0 ≤ |w/u^(a-2)|^(conj p-1)/(mQ p u (w/u^(a-2)))^(conj p-1) := by positivity
    have vexp : v 1 = vTwo p u (w/u^(a-2)) := by simp [v,hebAtom,e1_apply,e2_apply]
    rw [vexp,vTwo]
    rcases hs with h|h
    · have po : 0 < w/u^(a-2) := by dsimp [w]; rw [h]; positivity
      rw [Real.sign_of_pos po,h]
      simp [abs_of_nonneg non]
    · have ne : w/u^(a-2) < 0 := by
        dsimp [w]
        rw [h]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (U _)) (U _)
      rw [Real.sign_of_neg ne,h]
      simp [abs_of_nonneg non]
  have powers : u^(a-1/p) = u^(1/p)*u^(a-2/p) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  change v 0 - (hebPoint u w) 0 = _ ∧ v 1 - (hebPoint u w) 1 = _
  simp only [hebPoint,pt_apply0,pt_apply1]
  refine ⟨z0,?_⟩
  rw [absV,show |v 1| = _ from v1]
  dsimp [w,hebD]
  rw [powers]
  ring

/-- The exact FW segment coordinates for gamma = u^(a-2/p)*g. -/
theorem heb_segment {p a u y σ g : ℝ} (hp : 1 < p) (hu : 0 < u) (hy : 0 < y)
    (hs : σ = 1 ∨ σ = -1) :
    let w := σ*y*u^(a-1/p)
    let v := hebAtom p a u w
    let x := hebPoint u w
    let γ := u^(a-2/p)*g
    let A := dD p u y
    let D := hebD p (a-2/p) u y
    1-(x+γ • (v-x)) 0 = u*(1-γ*A) ∧
      (x+γ • (v-x)) 1 = σ*u^(a-1/p)*(y-g*D) := by
  obtain ⟨d0,d1⟩ := heb_direction (a := a) hp hu hy hs
  dsimp only
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,d0,d1]
  simp only [hebPoint,pt_apply0,pt_apply1]
  have ex : u^(a-2/p)*u^(1/p) = u^(a-1/p) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  constructor
  · ring
  · linear_combination -σ*g*hebD p (a-2/p) u y*ex

/-- A regular positive normalized root gives a true, unclipped exact line-search step. -/
theorem heb_exact_step {p a u y σ : ℝ} (hp : 1 < p) (ha : 2 ≤ a) (hu : 0 < u) (hy : 0 < y)
    (hs : σ = 1 ∨ σ = -1) :
    let w := σ*y*u^(a-1/p)
    let v := hebAtom p a u w
    let x := hebPoint u w
    let t := u^(a-2/p)
    let A := dD p u y
    let D := hebD p (a-2/p) u y
    let g := hebRoot a t y A D
    0 < A → t*rootTop y A D*A < 1 → t*rootTop y A D < 1 →
      t*g ∈ Ioo 0 1 ∧ ∀ s : ℝ, anisotropic a (x+(t*g) • (v-x)) ≤ anisotropic a (x+s • (v-x)) := by
  let t := u^(a-2/p)
  let A := dD p u y
  let D := hebD p (a-2/p) u y
  let g := hebRoot a t y A D
  change 0 < A → t*rootTop y A D*A < 1 → t*rootTop y A D < 1 → _
  intro hA hsmall hcap
  have ht : 0 < t := Real.rpow_pos_of_pos hu _
  have hD : 0 < D := by dsimp [D,hebD,bB]; positivity
  have H := hebRoot_spec (by linarith : 1 ≤ a) ht hy hA hD hsmall
  have hr : D^2*g-y*D-A*(1-t*g*A)^(a-1) = 0 := H.2
  have hg : 0 < g := by
    refine lt_of_le_of_ne H.1.1 ?_
    intro he
    rw [← he] at hr
    simp at hr
    linarith [mul_pos hy hD]
  have upper := mul_le_mul_of_nonneg_left H.1.2 ht.le
  have hnorm : 0 < 1-t*g*A := by linarith [mul_le_mul_of_nonneg_right upper hA.le]
  refine ⟨⟨mul_pos ht hg,lt_of_le_of_lt upper hcap⟩,?_⟩
  obtain ⟨d0,d1⟩ := heb_direction (a := a) hp hu hy hs
  obtain ⟨x0,x1⟩ := heb_segment (a := a) (g := g) hp hu hy hs
  apply anisotropic_stationary_line ha
  · rw [x0]
    exact mul_pos hu hnorm
  · rw [x0,x1,d0,d1,Real.mul_rpow hu.le hnorm.le]
    change -(u^(a-1)*(1-t*g*A)^(a-1))*(u*A) +
      σ*u^(a-1/p)*(y-g*D)*(-σ*u^(1/p)*D) = 0
    have nPow : u^(a-1)*u = u^a := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
    have vPow : u^(a-1/p)*u^(1/p) = u^a := by rw [← Real.rpow_add hu]; congr 1; ring
    have n : σ^2 = 1 := hs.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
    calc _ = -(u^(a-1)*u)*A*(1-t*g*A)^(a-1) +
                (u^(a-1/p)*u^(1/p))*σ^2*(g*D^2-y*D) := by ring
         _ = _ := by rw [nPow,vPow,n]; linear_combination u^a*hr

/-- The clipped short step for the true objective has the exact normalized multiplier. -/
theorem heb_short_step {p a L u y σ : ℝ} (hp : 1 < p) (ha : 0 < a) (hu : 0 < u) (hy : 0 < y)
    (hs : σ = 1 ∨ σ = -1) :
    let w := σ*y*u^(a-1/p)
    let v := hebAtom p a u w
    let x := hebPoint u w
    let A := dD p u y
    let D := hebD p (a-2/p) u y
    min 1 (fderiv ℝ (anisotropic a) x (x-v)/(L*‖x-v‖^2)) =
      min 1 (u^(a-2/p)*((2/L)*(A+y*D)/(D^2+u^(2-2/p)*A^2))) := by
  let w := σ*y*u^(a-1/p)
  let v := hebAtom p a u w
  let A := dD p u y
  let D := hebD p (a-2/p) u y
  obtain ⟨d0,d1⟩ := heb_direction (a := a) hp hu hy hs
  change v 0-(hebPoint u w) 0=u*A at d0
  change v 1-(hebPoint u w) 1=-σ*u^(1/p)*D at d1
  simp only [hebPoint,pt_apply0,pt_apply1] at d0 d1
  dsimp only
  rw [anisotropic_short_rule ha hu]
  change min 1 (2*(u^(a-1)*(v 0-(1-u))-w*(v 1-w)) /
    (L*((v 0-(1-u))^2+(v 1-w)^2))) = _
  rw [d0,d1]
  change min 1 (2*(u^(a-1)*(u*A)-w*(-σ*u^(1/p)*D)) /
    (L*((u*A)^2+(-σ*u^(1/p)*D)^2))) = min 1 (u^(a-2/p)*((2/L)*(A+y*D)/(D^2+u^(2-2/p)*A^2)))
  have nPow : u^(a-1)*u = u^a := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
  have vPow : u^(a-1/p)*u^(1/p) = u^a := by rw [← Real.rpow_add hu]; congr 1; ring
  have σ2 : σ^2 = 1 := hs.elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
  have num : u^(a-1)*(u*A)-w*(-σ*u^(1/p)*D) = u^a*(A+y*D) := by
    calc _ = (u^(a-1)*u)*A+σ^2*(u^(a-1/p)*u^(1/p))*y*D := by dsimp [w]; ring
         _ = _ := by rw [nPow,σ2,vPow]; ring
  have sq : (u^(1/p))^2 = u^(2/p) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hu.le]; congr 1; push_cast; ring
  have n : u^(2/p)*u^(2-2/p) = u^2 := by rw [← Real.rpow_add hu,add_sub_cancel,Real.rpow_two]
  have den : (u*A)^2+(-σ*u^(1/p)*D)^2 = u^(2/p)*(D^2+u^(2-2/p)*A^2) := by
    calc _ = u^2*A^2+σ^2*(u^(1/p))^2*D^2 := by ring
         _ = _ := by rw [σ2,sq,← n]; ring
  rw [num,den,Real.rpow_sub hu a (2/p)]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Lemmata.FWSharpRates
