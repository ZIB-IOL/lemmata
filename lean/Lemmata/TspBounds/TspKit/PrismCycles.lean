module

public import Lemmata.TspBounds.TspKit.PrismExpose

@[expose] public section

namespace Lemmata.TspBounds

/-! A trace of a clean component injects into packet roles. Exactly
one of the two ends of an internal switch is live. This estimate holds
simultaneously for all clean seeds and all short matchings. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount TspCount.Road
open Typical (Row Slot Switch Contact Wiring Arc join switch_card source names endOf
  Clean Route Node chosen used links checks all_rows seen lit phase twist input phases
  selected lift)
open Weave (Color Name name_card)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n d t K : ℕ} {D : Draw l n} {σ : Route (5*l) n} {y : Clean (wire D)}
  {C : Type} [DecidableEq C] {f : Node (5*l) n → C}

lemma single_role {a b : C} {x z : Slot (5*l) n}
    (hx : x ∈ seen y f a) (hz : z ∈ seen y f b) (he : project l n x = project l n z) :
    x = z := by
  have hs : source (wire D) x = source (wire D) z := by rw [source_project,he,← source_project]
  have h := (mem_filter.mp hx).2.1
  have g := (mem_filter.mp hz).2.1
  change (phase y.val (source (wire D) x) ^^ endOf (wire D) x) = true at h
  change (phase y.val (source (wire D) z) ^^ endOf (wire D) z) = true at g
  rw [hs] at h
  have hb : endOf (wire D) x = endOf (wire D) z :=
    (by decide : ∀ a b c : Bool, (a ^^ b) = true → (a ^^ c) = true → b = c) _ _ _ h g
  apply (wire D).injective
  change join (5*l) n (source (wire D) x,endOf (wire D) x) =
    join (5*l) n (source (wire D) z,endOf (wire D) z)
  rw [hs,hb]

lemma projected_count (h : Holds (links σ) (chosen y.val) f)
    (hc : Holds (checks σ (wire D)) (used (wire D) y.val) f) (hk : 8*K ≤ 3*n) :
    (K:ℝ) * #(univ.image f) ≤
      9*(4*(l:ℝ)*n) + K*(9*(K:ℝ)*Packet.small 9 (label D) K) := by
  let L := univ.image f
  let U (a : L) := (seen y f a.val).image (project l n)
  let S (a : L) := (U a).image Prod.fst
  have hn (a : L) : (U a).Nonempty := by
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    obtain ⟨j,hj⟩ := Typical.to_ordinary h i
    obtain ⟨z,hz,_⟩ := Typical.see y (hj.trans hi)
    exact ⟨_,mem_image_of_mem _ hz⟩
  have hu (a : L) : U a ⊆ Packet.slots Role (S a) :=
    fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
  have hd (a b : L) (z) (ha : z ∈ U a) (hb : z ∈ U b) : a = b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,he⟩ := mem_image.mp hb
    obtain rfl := single_role hw hx he
    exact Subtype.ext ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hw).2.2)
  have he (a : L) : (U a).card = (seen y f a.val).card :=
    card_image_of_injOn fun _ hx _ hz => single_role hx hz
  have hr (a : L) : 2*(S a).card ≤ (U a).card := by
    rw [he]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Typical.rows_twice hc a.val)
    have hsub : S a ⊆ ((seen y f a.val).image Prod.fst).image
        (fun i => ((row l n).symm i).1) := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,mem_image_of_mem _ hx,(packet_row x).symm⟩
    exact (card_le_card hsub).trans card_image_le
  have hl (a : L) : 2*#((U a).image (label D)) ≤ (U a).card := by
    rw [he]
    have hn : label D ∘ project l n = names (wire D) := funext fun z => (name_project D z).symm
    rw [show (U a).image (label D) = (seen y f a.val).image (names (wire D)) by
      unfold U; rw [image_image,hn]]
    exact Typical.lists_twice h _
  have hb := Packet.cycles (label D) roles S U hn hu hd hr hl (K := K) (by rw [name_card];exact hk)
  rw [Fintype.card_coe,Fintype.card_fin] at hb
  push_cast at hb
  exact hb

theorem cycle_bound (D : Draw l n) (σ : Route (5*l) n) (y : Clean (wire D))
    (hk : 8*K ≤ 3*n) :
    (K:ℝ) * #(pieces (input σ y) (selected y)) ≤
      9*(4*(l:ℝ)*n) + K*(9*(K:ℝ)*Packet.small 9 (label D) K) := by
  let f := TspKit.cell Typical.inner (links σ) (checks σ (wire D)) (lift (twist y.val))
      (phases y.val) (chosen y.val) (used (wire D) y.val)
  have he : Holds (links σ) (chosen y.val) f := cell_link _ _ _ _ _ _ _
  have hc : Holds (checks σ (wire D)) (used (wire D) y.val) f := cell_check _ _ _ _ _ _ _
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (Nat.cast_nonneg K)) (projected_count he hc hk)
  intro c hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨x.1.1,mem_univ _,(part_cell _ _ _ _ _ _ _ x).symm⟩

theorem Regular.pieces (r : Regular D d t K) (hl : 0 < l)
    (hk : 8*K ≤ 3*n) (hk' : cutoff ≤ K)
    (hb : K*K*(Packet.allowance 9 (4*l) K:ℝ) ≤ n) (σ : Route (5*l) n) :
    Few σ (wire D) := by
  intro y
  have ha := cycle_bound D σ y hk
  have hs : (K:ℝ)*K*Packet.small 9 (label D) K ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left r.few (by positivity)) hb
  have he : (n:ℝ) ≤ (l:ℝ)*n := by exact_mod_cast Nat.le_mul_of_pos_left _ hl
  rw [le_div_iff₀ (by norm_num [cutoff] : (0:ℝ) < cutoff),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk') (by positivity)) ?_
  unfold mass
  push_cast
  linarith only [ha,hs,he,show (0:ℝ) ≤ n by positivity]

end Prism
