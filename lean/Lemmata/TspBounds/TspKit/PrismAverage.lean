module

public import Lemmata.TspBounds.TspKit.PrismSelect

@[expose] public section

namespace Lemmata.TspBounds

/-! All structural, coding, geometric and formulation steps for
the prism. A single scalar probability estimate remains a hypothesis. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Filter
open scoped BigOperators
open Typical (Wiring)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {l n m t d K : ℕ}

def sheets (l t : ℕ) := 45*width l*t

lemma scaling (l : ℕ) : ∃ t : ℕ, 0 < t ∧ 2*(48*l*sheets l t) ≤ 2^t := by
  have hh := absorb_poly ((4320*l*width l:ℕ):ℝ) (by positivity) 1 (by norm_num : (1:ℝ) < 2)
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0:ℕ)).and hh).exists
  rw [pow_one] at he
  refine ⟨t,ht,?_⟩
  have h : 4320*l*width l*t ≤ 2^t := by
    exact_mod_cast (le_add_of_nonneg_right zero_le_one).trans he
  unfold sheets
  exact le_trans (le_of_eq (by ring)) h

lemma scale_le (ht : 0 < t) (l m : ℕ) :
    width l*(5*(2*(t*(4*m))+m)) ≤ sheets l t*(4*m) := by
  have h := Nat.le_mul_of_pos_left m ht
  calc
    _ ≤ width l * (45*(t*m)) := by
      apply Nat.mul_le_mul_left
      rw [show t*(4*m) = 4*(t*m) by ring]
      omega
    _ ≤ _ := by unfold sheets; nlinarith [show 0 ≤ width l*t*m from Nat.zero_le _]

lemma layouts (hl : 0 < l) (ht : 0 < t) (hs : 2*(48*l*sheets l t) ≤ 2^t)
    (h : ∀ᶠ n : ℕ in atTop, Average l n) (K : ℕ) (hk : cutoff ≤ K) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 2*d ≤ m →
      Nonempty (Layout (5*l) (sheets l t*4*m) d) := by
  have hw : 0 < sheets l t := by unfold sheets width; positivity
  have hg : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide : 0 < 4)) tendsto_id
  have hx : Tendsto (fun m : ℕ => sheets l t*(4*m)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ hw) hg
  filter_upwards [hg.eventually (Typical.exposure_eventually hl hw hs),hx.eventually h,
    hx.eventually (eventually_ge_atTop (8*K)),
    hx.eventually (eventually_ge_atTop (K*K*Packet.allowance 9 (4*l) K)),
    eventually_gt_atTop (0:ℕ)] with m he ha hK hb hm d hd
  have : NeZero l := ⟨hl.ne'⟩
  have : NeZero (sheets l t*(4*m)) := ⟨(by positivity : 0 < sheets l t*(4*m)).ne'⟩
  rw [Nat.mul_assoc]
  exact layout hd (scale_le ht l m) (hK.trans (by omega)) hk (by exact_mod_cast hb) he ha

/-- Conditional only on the probability of a cheap parity record
on a connected draw, for one fixed positive list parameter. -/
theorem of_average (hl : 0 < l) (h : ∀ᶠ n : ℕ in atTop, Average l n) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 := by
  obtain ⟨t,ht,hs⟩ := scaling l
  have hw : 0 < sheets l t := by unfold sheets width; positivity
  exact of_layouts (by positivity : 0 < 5*l) (by decide : 0 < 2) (by positivity)
    (layouts hl ht hs h cutoff le_rfl)

end Prism
