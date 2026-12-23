module

public import Lemmata.TspBounds.TspKit.TypicalExpansion
public import Lemmata.TspBounds.TspKit.Translate

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Obtain short cycles, the small-set condition and the large-cut
estimate on one wiring while reserving an arbitrary nonnegative
budget for the weighted count. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit
open scoped BigOperators
open FixedHost.Rank (Cube)
open Weave (Color Name name_card)
variable {k n d t K : ℕ}

theorem exposes (hk : 0 < k) (hn : 0 < n) :
    Exposes n (names (k := k) (n := n)) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Wiring k n))
  let a := Equiv.equivCongr e (Equiv.refl (Contact k n))
  have hc : 0 < Fintype.card (Contact k n) := by rw [contact_card]; positivity
  have hp := (TspCount.perm hc le_rfl (Function.Embedding.refl (Contact k n))).map e.toEmbedding
  intro S B
  have he : (𝔼 w : Wiring k n, hit S B (names w)) =
      𝔼 π : Equiv.Perm (Contact k n), hit S (B ×ˢ univ) (fun u => π (e u)) := by
    refine Fintype.expect_equiv a _ _ fun w => ?_
    have ht (u) : a w (e u) = w u := by
      change w (e.symm (e u)) = w u
      rw [Equiv.symm_apply_apply]
    simp [hit,ht,names]
  rw [he]
  refine le_trans (hp S (B ×ˢ univ)) ?_
  rw [card_product,card_univ,seats,contact_card]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (B.card:ℝ)*k*n by positivity]

structure Regular (w : Wiring k n) (d t K : ℕ) : Prop where
  sparse : Packet.Sparse (names w) (2*t)
  expand : Expands w d t
  few : Packet.small 3 (names w) K ≤ Packet.allowance 3 (4*k) K

lemma supply {P : Wiring k n → ℝ} (hk : 0 < k) (hn : 0 < n)
    (ht : factor k * (2*t) ≤ n) (hp : ∀ w, 0 ≤ P w)
    (he : (𝔼 w, P w) < 1/8) (hb : (𝔼 w : Wiring k n, exposure w d t) < 1/8)
    (K : ℕ) : ∃ w, P w < 1 ∧ Regular w d t K := by
  let f (w) := P w + exposure w d t
  have hf : (𝔼 w, f w) < 1/4 := by unfold f; rw [expect_add_distrib]; linarith
  have hz : 2*t ≤ n := (Nat.le_mul_of_pos_left _ (factor_pos k)).trans ht
  have hs : Packet.multiplier 3 (4*k) * (2*t) ≤ n :=
    (Nat.mul_le_mul_right _ (by unfold factor; omega : Packet.multiplier 3 (4*k) ≤ factor k)).trans ht
  obtain ⟨w,hw,hi,hg⟩ := Packet.supply (exposes hk hn)
    (by simp [Color] : Fintype.card Color = 3) (by decide)
    (by positivity : 0 < 4*k) hn (Fintype.card_fin _) (name_card _) hs (by omega)
    f (fun w => add_nonneg (hp _) (exposure_nn _ _ _)) hf K
  unfold f at hw
  exact ⟨w,by linarith [exposure_nn w d t],hi,expands (by linarith [hp w]),hg⟩

end Typical
