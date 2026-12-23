module

public import Lemmata.TspBounds.TspKit.PacketSupply

@[expose] public section

namespace Lemmata.TspBounds

/-! Distinct clean cycles can visit the same packet. Their assignment
slots are disjoint, so it suffices to charge at most P K cycles to each
exceptional set of at most K packets. -/
noncomputable section
namespace TspKit.Packet
open Finset TspCount
variable {I A V C : Type} [Fintype I] [Fintype A] [DecidableEq V] [Fintype V]
  {P K : ℕ}

omit [Fintype I] in
lemma dense {w : I × A → V} {S : Finset I} {U : Finset (I × A)}
    (hP : Fintype.card A = P) (hu : U ⊆ slots A S)
    (hs : 2*S.card ≤ U.card) (hr : 2*#(U.image w) ≤ U.card)
    (hv : (P-1)*S.card ≤ Fintype.card V) :
    1 ≤ event w ((P-1)*S.card) S := by
  refine detected ?_ hv
  have he := missing hP hu hr
  rw [Nat.sub_mul,one_mul]
  omega

variable [DecidableEq I]

omit [DecidableEq I] in
lemma total_small (P : ℕ) (w : I × A → V) (K : ℕ) :
    small P w K = ∑ S ∈ (univ : Finset I).powerset with S.card ≤ K,
      event w ((P-1)*S.card) S := by
  unfold small tally
  rw [← sum_fiberwise_of_maps_to (g := fun S : Finset I => S.card)
    (s := ((univ : Finset I).powerset.filter fun S => S.card ≤ K)) (t := range (K+1))
    (fun S h => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2))]
  apply sum_congr rfl
  intro k hk
  apply sum_congr
  · ext S
    simp only [mem_powersetCard,mem_filter,mem_powerset,subset_univ,true_and]
    have := mem_range.mp hk
    omega
  intro S hs
  rw [(mem_filter.mp hs).2]

variable [Fintype C]

theorem cycles (w : I × A → V) (hP : Fintype.card A = P)
    (S : C → Finset I) (U : C → Finset (I × A))
    (hn : ∀ c, (U c).Nonempty) (hu : ∀ c, U c ⊆ slots A (S c))
    (hd : ∀ c e x, x ∈ U c → x ∈ U e → c = e)
    (hs : ∀ c, 2*(S c).card ≤ (U c).card) (hr : ∀ c, 2*#((U c).image w) ≤ (U c).card)
    (hv : (P-1)*K ≤ Fintype.card V) :
    (K:ℝ)*Fintype.card C ≤ (P:ℝ)*Fintype.card I + K*(P*K*small P w K) := by
  classical
  let R := univ.filter fun c => (S c).card ≤ K
  choose pick hpick using hn
  have hi : Function.Injective pick := fun x y he => hd x y _ (hpick x) (he.symm ▸ hpick y)
  have he (s) (hz : s ∈ R.image S) :
      #((R.filter fun c => S c = s)) ≤ P*K := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    refine le_trans ?_ (Nat.mul_le_mul_left P (mem_filter.mp hj).2)
    rw [← card_slots hP]
    exact card_le_card_of_injOn pick (fun c hc => by
      rw [← (mem_filter.mp hc).2]; exact hu c (hpick c)) hi.injOn
  have hR : (R.card:ℝ) ≤ P*K*small P w K := by
    have hu' : R.card ≤ #(R.image S) * (P*K) := by
      have hh := sum_le_sum he
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr
        (fun i hi => mem_image_of_mem S hi),sum_const,smul_eq_mul] at hh
      exact hh
    have ht : (#(R.image S):ℝ) ≤ small P w K := by
      rw [total_small]
      calc
        _ = ∑ _s ∈ R.image S, (1:ℝ) := by simp
        _ ≤ ∑ s ∈ R.image S, event w ((P-1)*s.card) s := by
          refine sum_le_sum fun s h => ?_
          obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact dense hP (hu j) (hs j) (hr j)
            ((Nat.mul_le_mul_left _ (mem_filter.mp hj).2).trans hv)
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => event_nn _ _ _)
          intro s h
          obtain ⟨j,hj,rfl⟩ := mem_image.mp h
          exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(mem_filter.mp hj).2⟩
    rw [mul_comm] at hu'
    exact le_trans (by exact_mod_cast hu' : (R.card:ℝ) ≤ P*K*#(R.image S)) (by gcongr)
  have hJ : K*Fintype.card C ≤ P*Fintype.card I + K*R.card := by
    calc
      _ = ∑ _j : C, K := by simp [mul_comm]
      _ ≤ ∑ c, ((U c).card + if (S c).card ≤ K then K else 0) := by
        exact sum_le_sum fun c _ => by have := hs c; split <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ K]
        have hit := sum_disjoint U hd
        rw [Fintype.card_prod,hP,mul_comm] at hit
        exact Nat.add_le_add_right hit _
  exact le_trans (by exact_mod_cast hJ :
    (K:ℝ)*Fintype.card C ≤ (P:ℝ)*Fintype.card I + (K:ℝ)*R.card) (by gcongr)

end TspKit.Packet
