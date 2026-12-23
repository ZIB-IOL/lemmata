module

public import Lemmata.TspBounds.TspKit.PrismGain
public import Lemmata.TspBounds.TspKit.PrismAverage

@[expose] public section

namespace Lemmata.TspBounds

/-! Selection and joining with a common constant cutoff. All
independence and connectivity facts are those of the prism. -/
noncomputable section
namespace Prism.Gain
open TspKit Finset TspCount Filter
open scoped BigOperators Classical
open Typical (Wiring Route Twists switch_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n m t d : ℕ} {a g : ℝ}

def flag (a : ℝ) (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) : ℝ :=
  if Typical.Connected (wire D) ∧ ¬ HardAt a (tags l n) σ (wire D) y then 1 else 0
def failure (a : ℝ) (D : Draw l n) (σ : Route (5*l) n) := 2^(3*n)*(𝔼 y, flag a D σ y)
def Rare (a : ℝ) (l n : ℕ) := 2^(3*n)*(𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, flag a D σ y) < 1/8

lemma flag_nn (a : ℝ) (D : Draw l n) (σ y) : 0 ≤ flag a D σ y := by
  unfold flag;split <;> norm_num

lemma sparse {D : Draw l n} (r : Regular D m t limit) (hl : 0 < l)
    (hk : 8*limit ≤ 3*n) (hb : limit*limit*(Packet.allowance 9 (4*l) limit:ℝ) ≤ n)
    (σ : Route (5*l) n) : Sparse σ (wire D) := by
  intro y
  have ha := cycle_bound D σ y hk
  have hs : (limit:ℝ)*limit*Packet.small 9 (label D) limit ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left r.few (by positivity)) hb
  have he : (n:ℝ) ≤ (l:ℝ)*n := by exact_mod_cast Nat.le_mul_of_pos_left _ hl
  rw [le_div_iff₀ (by norm_num [limit] : (0:ℝ) < limit)]
  unfold mass
  push_cast
  linarith only [ha,hs,he,show (0:ℝ) ≤ n by positivity]

lemma assemble [NeZero l] [NeZero n] (hd : 2*d ≤ m) (ht : width l*(5*(2*t+m)) ≤ n)
    (hk : 8*limit ≤ 3*n) (hb : limit*limit*(Packet.allowance 9 (4*l) limit:ℝ) ≤ n)
    (he : (𝔼 w : Wiring l n, Typical.exposure w (4*m) t) < 1/8)
    (h : Rare a l n) : Nonempty (Assembly a (5*l) n d) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  have ha : (𝔼 D : Draw l n, 𝔼 σ, failure a D σ) < 1/8 := by
    simp only [failure,← mul_expect];exact h
  have hg (b : ℕ) (u : b ≤ width l) := (Nat.mul_le_mul_right (5*(2*t+m)) u).trans ht
  have hw : 9 ≤ width l := by unfold width;omega
  have nn (D : Draw l n) (σ) : 0 ≤ failure a D σ :=
    mul_nonneg (by positivity) (expect_nonneg fun _ _ => flag_nn _ _ _ _)
  obtain ⟨D,hD,r⟩ := supply hl hn (hg _ (by unfold width;omega))
    ((hg 9 hw).trans (by omega)) (fun D => expect_nonneg fun _ _ => nn D _) ha he limit
  obtain ⟨σ,hσ⟩ := have_small hD
  have hc : d ≤ n := by have := hg 9 hw;omega
  have hc' : TspCount.multiplier (6*(5*l))*d ≤ n :=
    (Nat.mul_le_mul_left _ (by omega : d ≤ 5*(2*t+m))).trans (hg _ (by unfold width;omega))
  obtain ⟨S,hS⟩ := TspKit.codes hn (switch_card (5*l) n) hc' hc
  obtain ⟨φ,hφ,hx⟩ := hard_translate S hS (flag a D σ) (flag_nn a D σ) hσ
  obtain ⟨h₁,h₂⟩ := r.uniform
  refine ⟨tags l n,wire D,σ,φ,balance l n,r.linked,h₁,
    fun A ha h => h₂ A ha (h.trans hd),hφ,sparse r hl hk hb σ,?_⟩
  intro x
  by_contra ht
  have hy := hx x
  simp [flag,r.linked,ht] at hy

theorem of_rare (h : Budget a g) (hl : 0 < l) (hr : ∀ᶠ n : ℕ in atTop, Rare a l n) :
    Both g := by
  obtain ⟨t,ht,hs⟩ := scaling l
  have hw : 0 < sheets l t := by unfold sheets width;positivity
  apply of_assemblies (t := sheets l t*4) h (by positivity : 0 < 5*l) (by decide : 0 < 2)
    (by positivity)
  have hg : Tendsto (fun m : ℕ => 4*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide : 0 < 4)) tendsto_id
  have hx : Tendsto (fun m : ℕ => sheets l t*(4*m)) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left _ hw) hg
  filter_upwards [hg.eventually (Typical.exposure_eventually hl hw hs),hx.eventually hr,
    hx.eventually (eventually_ge_atTop (8*limit)),
    hx.eventually (eventually_ge_atTop (limit*limit*Packet.allowance 9 (4*l) limit)),
    eventually_gt_atTop (0:ℕ)] with m he ha hK hb hm d hd
  have : NeZero l := ⟨hl.ne'⟩
  have : NeZero (sheets l t*(4*m)) := ⟨(by positivity : 0 < sheets l t*(4*m)).ne'⟩
  rw [Nat.mul_assoc]
  exact assemble hd (scale_le ht l m) (hK.trans (by omega)) (by exact_mod_cast hb) he ha

end Prism.Gain
