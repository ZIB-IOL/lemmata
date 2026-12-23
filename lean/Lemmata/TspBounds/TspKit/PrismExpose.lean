module

public import Lemmata.TspBounds.TspKit.PrismWire

@[expose] public section

namespace Lemmata.TspBounds

/-! The two shuffles jointly obey the packet sampling bound, even
when several roles of a packet happen to receive the same list. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open Typical (Row Slot Switch Contact Wiring Arc join switch_card source names endOf)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
variable {l n m t d K : ℕ}

lemma exposes_inside (hl : 0 < l) (hn : 0 < n) :
    Exposes n (fun u : Shuffle l n => fun p => (u p).1) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (Shuffle l n))
  let a := Equiv.equivCongr e (Equiv.refl (Switch (4*l) n))
  have hc : 0 < Fintype.card (Switch (4*l) n) := by rw [switch_card]; positivity
  have hp := (TspCount.perm hc le_rfl (Function.Embedding.refl (Switch (4*l) n))).map e.toEmbedding
  intro S B
  have he : (𝔼 u : Shuffle l n, hit S B fun p => (u p).1) =
      𝔼 π : Equiv.Perm (Switch (4*l) n), hit S (B ×ˢ univ) (fun u => π (e u)) := by
    refine Fintype.expect_equiv a _ _ fun w => ?_
    have ht (u) : a w (e u) = w u := by
      change w (e.symm (e u)) = w u
      rw [Equiv.symm_apply_apply]
    simp [hit,ht]
  rw [he]
  refine le_trans (hp S (B ×ˢ univ)) ?_
  rw [card_product,card_univ,Fintype.card_fin,switch_card]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ (B.card:ℝ)*l*n by positivity]

theorem exposes (hl : 0 < l) (hn : 0 < n) :
    Exposes n (label (l := l) (n := n)) :=
  (TspCount.conditional (exposes_inside hl hn) (fun _ => Typical.exposes hl hn)).map
    (Equiv.prodSumDistrib (Row l n) (Fin 6) Color).toEmbedding

structure Regular (D : Draw l n) (d t K : ℕ) : Prop where
  sparse : Packet.Sparse (label D) (5*(2*t+d))
  expand : Typical.Expands D.2 (4*d) t
  few : Packet.small 9 (label D) K ≤ Packet.allowance 9 (4*l) K

lemma supply {P : Draw l n → ℝ} (hl : 0 < l) (hn : 0 < n)
    (ht : Packet.multiplier 9 (4*l)*(5*(2*t+d)) ≤ n) (ht' : 9*(5*(2*t+d)) ≤ 3*n)
    (hp : ∀ D, 0 ≤ P D) (he : (𝔼 D, P D) < 1/8)
    (hb : (𝔼 w : Wiring l n, Typical.exposure w (4*d) t) < 1/8)
    (K : ℕ) : ∃ D, P D < 1 ∧ Regular D d t K := by
  let f (D) := P D + Typical.exposure D.2 (4*d) t
  have hf : (𝔼 D, f D) < 1/4 := by
    unfold f
    rw [expect_add_distrib,mean_pair (fun D : Draw l n => Typical.exposure D.2 (4*d) t)]
    simp only [Fintype.expect_const]
    linarith
  obtain ⟨D,hD,hi,hg⟩ := Packet.supply (exposes hl hn)
    roles (by decide) (by positivity : 0 < 4*l) hn (Fintype.card_fin _) (name_card _) ht ht'
    f (fun D => add_nonneg (hp _) (Typical.exposure_nn _ _ _)) hf K
  unfold f at hD
  exact ⟨D,by linarith [Typical.exposure_nn D.2 (4*d) t],hi,
    Typical.expands (by linarith [hp D]),hg⟩

end Prism
