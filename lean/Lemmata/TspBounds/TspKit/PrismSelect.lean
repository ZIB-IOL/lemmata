module

public import Lemmata.TspBounds.TspKit.PrismOdd
public import Lemmata.TspBounds.TspKit.PrismCycles

@[expose] public section

namespace Lemmata.TspBounds

/-! A connected draw is discarded if it admits a cheap parity
record. A first-moment bound with the full code cardinality then
gives one layout simultaneously good on all translated codewords. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount Filter
open scoped BigOperators Classical
open Typical (Row Slot Switch Contact Wiring Route Twists switch_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable {l n m t d K : ℕ}

def bad (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) : ℝ :=
  if Typical.Connected (wire D) ∧ ¬ Hard (tags l n) σ (wire D) y then 1 else 0
def loss (D : Draw l n) (σ : Route (5*l) n) := 2^(3*n)*(𝔼 y, bad D σ y)
def Average (l n : ℕ) : Prop :=
  2^(3*n)*(𝔼 D : Draw l n, 𝔼 σ, 𝔼 y, bad D σ y) < 1/8

lemma bad_nn (D : Draw l n) (σ : Route (5*l) n) (y : Twists (5*l) n) :
    0 ≤ bad D σ y := by unfold bad; split <;> norm_num

lemma loss_nn (D : Draw l n) (σ : Route (5*l) n) : 0 ≤ loss D σ :=
  mul_nonneg (by positivity) (expect_nonneg fun _ _ => bad_nn _ _ _)

lemma select [NeZero l] [NeZero n] {D : Draw l n} {σ : Route (5*l) n}
    (hd : 2*d ≤ m) (hc : d ≤ n) (hc' : TspCount.multiplier (6*(5*l))*d ≤ n)
    (hk : 8*K ≤ 3*n) (hk' : cutoff ≤ K)
    (hb : K*K*(Packet.allowance 9 (4*l) K:ℝ) ≤ n)
    (r : Regular D m t K) (hp : loss D σ < 1) : Nonempty (Layout (5*l) n d) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  obtain ⟨S,hS⟩ := TspKit.codes hn (switch_card (5*l) n) hc' hc
  obtain ⟨φ,hφ,hx⟩ := hard_translate S hS (bad D σ) (bad_nn D σ) hp
  obtain ⟨h₁,h₂⟩ := r.uniform
  refine ⟨tags l n,wire D,σ,φ,balance l n,r.linked,h₁,
    fun A ha h => h₂ A ha (h.trans hd),hφ,r.pieces hl hk hk' hb σ,?_⟩
  intro x
  by_contra he
  have h := hx x
  simp [bad,r.linked,he] at h

def width (l : ℕ) :=
  Packet.multiplier 9 (4*l) + TspCount.multiplier (6*(5*l)) + 9

lemma layout [NeZero l] [NeZero n] (hd : 2*d ≤ m) (ht : width l*(5*(2*t+m)) ≤ n)
    (hk : 8*K ≤ 3*n) (hk' : cutoff ≤ K)
    (hb : K*K*(Packet.allowance 9 (4*l) K:ℝ) ≤ n)
    (he : (𝔼 w : Wiring l n, Typical.exposure w (4*m) t) < 1/8)
    (h : Average l n) : Nonempty (Layout (5*l) n d) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  have ha : (𝔼 D : Draw l n, 𝔼 σ, loss D σ) < 1/8 := by
    simp only [loss,← mul_expect]
    exact h
  have hg (b : ℕ) (u : b ≤ width l) := (Nat.mul_le_mul_right (5*(2*t+m)) u).trans ht
  have hw : 9 ≤ width l := by unfold width; omega
  obtain ⟨D,hD,hr⟩ := supply hl hn (hg _ (by unfold width; omega))
    ((hg 9 hw).trans (by omega)) (fun D => expect_nonneg fun _ _ => loss_nn D _) ha he K
  obtain ⟨σ,hσ⟩ := have_small hD
  have hc : d ≤ n := by have := hg 9 hw; omega
  exact select hd hc ((Nat.mul_le_mul_left _ (by omega : d ≤ 5*(2*t+m))).trans
    (hg _ (by unfold width; omega))) hk hk' hb hr hσ

end Prism
