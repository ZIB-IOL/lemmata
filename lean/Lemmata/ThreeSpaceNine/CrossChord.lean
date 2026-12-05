module

public import Lemmata.ThreeSpaceNine.ChordObstruction

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set

private theorem cos_interval {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) : cos x ∈ Ioo (-1:ℝ) 1 := by
  constructor
  · rw [← cos_pi]
    exact strictAntiOn_cos ⟨hx.1.le,hx.2.le⟩ ⟨pi_pos.le,le_rfl⟩ hx.2
  · rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hx.1.le,hx.2.le⟩ hx.1

private theorem near_corner {θ α u : ℝ} (hθ : 0 < θ) (hα : θ < α) (hπ : α < π-θ)
    (hu : u ∈ Ioo 0 (α-θ)) (hc : cos θ = 1/3) : 0 < commonChordGap u α (α+θ) := by
  let h := θ/2
  let z := α+h-u
  have hh : 0 < h := by dsimp [h]; linarith
  have h₃ : 3*h < z := by dsimp [h,z]; linarith [hu.2]
  have hz : z < π := by dsimp [z,h]; linarith [hu.1]
  have hs : cos h ^ 2 = 2/3 := by
    rw [show θ = 2*h by dsimp [h]; ring,cos_two_mul] at hc; linarith
  have hch : 1/2 < cos h := by
    rw [← cos_pi_div_three]
    apply strictAntiOn_cos (a := h) (b := π/3)
    all_goals try dsimp [h]
    all_goals first | constructor <;> linarith [pi_pos] | linarith
  have cy : cos (3*h) = -cos h / 3 := by rw [cos_three_mul]; linear_combination 4*cos h*hs
  have hcy := strictAntiOn_cos (a := 3*h) (b := z) (by constructor <;> linarith) (by constructor <;> linarith) h₃
  rw [cy] at hcy
  have hprod := mul_neg_of_neg_of_pos (show cos z+cos h/3 < 0 by linarith)
    (show 0 < cos z+3*cos h by linarith [neg_one_le_cos z])
  have pair : cos (z-h)*cos (z+h) = cos z^2+cos h^2-1 := by
    rw [cos_sub,cos_add]
    linear_combination -(sin z^2)*(sin_sq_add_cos_sq h) + (cos h^2-1)*(sin_sq_add_cos_sq z)
  have summ : cos (z-h)+cos (z+h) = 2*cos z*cos h := by rw [cos_sub,cos_add]; ring
  have fac : (5+3*cos (z-h))*(5+3*cos (z+h))-16 = 9*(cos z+cos h/3)*(cos z+3*cos h) := by
    linear_combination 15*summ + 9*pair
  have h₁ : cos (u-α) = cos (z-h) := by rw [← cos_neg (u-α)]; congr 1; dsimp [z]; ring
  have h₂ : cos (u-(α+θ)) = cos (z+h) := by rw [← cos_neg (u-(α+θ))]; congr 1; dsimp [z,h]; ring
  unfold commonChordGap chordFactor
  rw [show α+θ-α=θ by ring,hc,h₁,h₂]
  linarith only [fac,hprod]

private theorem far_corner {θ α u : ℝ} (hα : θ < α) (hπ : α < π-θ)
    (hu : u ∈ Ioo 0 (α-θ)) (hc : cos θ = 1/3) (ht : π < 3*θ) :
    commonChordGap u (π-θ) (2*θ) < 0 := by
  have hb : u < π-θ := by linarith [hu.2]
  have hd : u < 2*θ := by linarith [hu.2]
  have h₂π : 2*θ < π := by linarith
  have h₁ := chordFactor_strictAntiOn (a := π-θ-u) (b := π-θ)
    (by constructor <;> linarith [hu.1]) (by constructor <;> linarith) (by linarith [hu.1])
  have h₂ := chordFactor_strictAntiOn (a := 2*θ-u) (b := 2*θ)
    (by constructor <;> linarith [hu.1]) (by constructor <;> linarith) (by linarith [hu.1])
  have base : chordFactor (π-θ)*chordFactor (2*θ) = 2/3 := by
    norm_num [chordFactor,cos_pi_sub,cos_two_mul,hc]
  have he (x : ℝ) : chordFactor (u-x) = chordFactor (x-u) := by
    unfold chordFactor; rw [← neg_sub x u,cos_neg]
  have hn : cos (2*θ-(π-θ)) = 23/27 := by
    rw [show 2*θ-(π-θ) = -(π-3*θ) by ring,cos_neg,cos_pi_sub,cos_three_mul,hc]; norm_num
  rw [commonChordGap,he,he (2*θ),hn]
  linarith only [base,mul_lt_mul_of_pos_right h₁ (chordFactor_pos (2*θ)),
    mul_lt_mul_of_pos_left h₂ (chordFactor_pos (π-θ-u))]

/-- In the exact-cross configuration the two opposite-diagonal intervals
sweep common-neighbor distances across one. -/
theorem SquareTraces.no_cross_pure_arcs {C V} (D : SquareTraces C V) (i : Bool)
    (p : AngularAxis) {α : ℝ} (hα : neighborAngle < α) (hβ : α < π-neighborAngle)
    (h₀ : ∀ u ∈ Ioo (0:ℝ) (α-neighborAngle), p.point u ∈ D.pureState i)
    (h₁ : ∀ b ∈ Ioo α (π-neighborAngle), p.point b ∈ D.pureState (!i))
    (h₂ : ∀ d ∈ Ioo (2*neighborAngle) (α+neighborAngle), p.point d ∈ D.pureState (!i)) : False := by
  let θ := neighborAngle
  have hc : cos θ = 1/3 := cos_neighborAngle
  have ht : 0 < θ := by dsimp [θ]; rw [← arccos_one_third]; exact arccos_pos.mpr (by norm_num)
  change θ < α at hα
  change α < π-θ at hβ
  have hπ : π < 3*θ := by
    have H : cos θ < cos (π/3) := by rw [cos_pi_div_three,hc]; norm_num
    by_contra! h
    exact H.not_ge (strictAntiOn_cos.antitoneOn (show θ ∈ Icc (0:ℝ) π by constructor <;> linarith)
      (show π/3 ∈ Icc (0:ℝ) π by constructor <;> linarith [pi_pos]) (by linarith))
  obtain ⟨u,hu,hu'⟩ := exists_between (sub_pos.mpr hα)
  let b (t : ℝ) := α+t*((π-θ)-α)
  let d (t : ℝ) := (α+θ)-t*(α-θ)
  let f (t : ℝ) := commonChordGap u (b t) (d t)
  have hf : Continuous f := by unfold f commonChordGap chordFactor b d; fun_prop
  have hpos : 0 < f 0 := by simpa [f,b,d] using near_corner ht hα hβ ⟨hu,hu'⟩ hc
  have hneg : f 1 < 0 := by
    change commonChordGap u (α+1*((π-θ)-α)) ((α+θ)-1*(α-θ)) < 0
    convert far_corner hα hβ ⟨hu,hu'⟩ hc hπ using 2 <;> ring
  obtain ⟨t,htt,hzero⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨hneg.le,hpos.le⟩
  have ht₀ := lt_of_le_of_ne htt.1 (fun e => hpos.ne' (e ▸ hzero))
  have ht₁ := lt_of_le_of_ne htt.2 (fun e => hneg.ne (e ▸ hzero))
  have hb : b t ∈ Ioo α (π-θ) := by
    dsimp [b]; constructor <;> nlinarith [mul_pos ht₀ (sub_pos.mpr hβ),mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hβ)]
  have hd : d t ∈ Ioo (2*θ) (α+θ) := by
    dsimp [d]; constructor <;> nlinarith [mul_pos ht₀ (sub_pos.mpr hα),mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hα)]
  exact D.oriented_gap_ne_zero i p (h₀ _ ⟨hu,hu'⟩) (h₁ _ hb) (h₂ _ hd)
    (cos_interval ⟨by linarith [hb.1],by linarith [hb.2]⟩)
    (cos_interval ⟨by linarith [hd.1],by linarith [hd.2]⟩) hzero

end Lemmata.ThreeSpaceNine
