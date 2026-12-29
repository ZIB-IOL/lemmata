module

public import Lemmata.PolyhedralPPAD.Coding.ParityDecay

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The bounded-degree obstruction of prop:cone. For fixed check size and
degree caps, one exponent and one constant work for every nonempty block.
A check is a separate occurrence, even if its support is repeated. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Coding.Parity

variable {I K : Type} [DecidableEq I] [Fintype K]

/-- Every check has a joint law supported on words with even parity,
with the specified site marginals. -/
def region (S : K → Finset I) : Set (Fam I (ZMod 2)) :=
  {p | (∀ i, IsProb (p i)) ∧ ∀ k, (fun i : S k => p i.val) ∈
    hull {w : S k → ZMod 2 | ∑ i, w i = 0}}

def neighbours (S : K → Finset I) (i : I) :=
  insert i ((univ.filter fun k => i ∈ S k).biUnion S)

lemma neighbour_card {S : K → Finset I} {b D : ℕ}
    (hb : ∀ k, (S k).card ≤ b) (hd : ∀ i, (univ.filter fun k => i ∈ S k).card ≤ D)
    (i : I) : (neighbours S i).card ≤ D * b + 1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right ((card_biUnion_le_card_mul _ S b (fun k _ => hb k)).trans
    (Nat.mul_le_mul_right _ (hd i))) _

lemma profile_mem {S : K → Finset I} {b : ℕ} (hb : 3 ≤ b)
    (h : ∀ k, 3 ≤ (S k).card ∧ (S k).card ≤ b) (r : I) (d : ℕ) :
    (fun i => bitLaw (profile (neighbours S) r d i / b)) ∈ region S := by
  let a := profile (neighbours S) r d
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he (i) : 0 ≤ a i ∧ a i ≤ 1 := by
    obtain ⟨hl,hu⟩ := profile_bounds (neighbours S) r d i
    exact ⟨(by positivity : 0 ≤ (2 ^ d : ℝ)⁻¹).trans hl,hu⟩
  constructor
  · intro i
    apply bitLaw_prob (div_nonneg (he i).1 hb'.le)
    rw [div_le_one hb']
    exact (he i).2.trans (by exact_mod_cast (show 1 ≤ b by omega))
  intro k
  have hm : 3 ≤ Fintype.card (S k) := by simpa using (h k).1
  apply local_law (fun i : S k => a i.val / b) hm
  · rw [← sum_div,div_le_one hb']
    apply (sum_le_sum (s := univ) (fun i : S k => fun _ => (he i.val).2)).trans
    simp [(h k).2]
  · intro i j
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (profile_edge (neighbours S) r (i := i.val) (j := j.val)
        (mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,i.property⟩,j.property⟩)) d)
      hb'.le

/-- Uniform power law for *every* valid distance constant. In particular
this bounds the optimum in eq:mfd. The proof chooses c = 1/(2(Db+1)). -/
theorem cone (b D : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K]
      (S : K → Finset I), (∀ k, 3 ≤ (S k).card ∧ (S k).card ≤ b) →
      (∀ i, (univ.filter fun k => i ∈ S k).card ≤ D) →
      ∀ Δ, DistConst (fun _ => (1 : ℝ) / Fintype.card I) (region S) Δ →
        Δ ≤ 4 * (Fintype.card I : ℝ) ^ (-c) := by
  let B := D * b + 1
  have hB : 0 < B := Nat.succ_pos _
  refine ⟨(↑(2*B : ℕ) : ℝ)⁻¹,by positivity,?_⟩
  intro I K _ _ hi _ S h hd Δ hΔ
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨r⟩ := hi
  obtain ⟨d,hdec⟩ := decay hB hn
  have hs (i : I) : i ∈ neighbours S i := mem_insert_self _ _
  let a := profile (neighbours S) r d
  have hx : a r = 1 := profile_root _ _ (hs r) d
  have ha := hΔ _ (profile_mem hb h r d) r
  have he (i) : dz (bitLaw (a i / b)) = a i / b := by simp [dz,bitLaw]
  change Δ * dz (bitLaw (a r / b)) ≤ ∑ i, (1 / (n : ℝ)) * dz (bitLaw (a i / b)) at ha
  rw [he,hx] at ha
  simp only [he,← mul_sum,← sum_div] at ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht : Δ ≤ (∑ i, a i) / (n : ℝ) := by
    have hn' : (0 : ℝ) < n := by positivity
    field_simp at ha ⊢
    linarith
  apply ht.trans
  apply le_trans _ hdec
  exact div_le_div_of_nonneg_right
    (profile_sum (neighbours S) r (neighbour_card (fun k => (h k).2) hd) hs d)
    (Nat.cast_nonneg _)

/-- The distance of the local-law polytope in the notation of eq:mfd. -/
theorem cone_mfd (b D : ℕ) (hb : 3 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K]
      (S : K → Finset I), (∀ k, 3 ≤ (S k).card ∧ (S k).card ≤ b) →
      (∀ i, (univ.filter fun k => i ∈ S k).card ≤ D) →
      mfd (fun _ => (1 : ℝ) / Fintype.card I) (region S) ≤ 4 * (Fintype.card I : ℝ) ^ (-c) := by
  obtain ⟨c,hc,e⟩ := cone b D hb
  refine ⟨c,hc,?_⟩
  intro I K _ _ _ _ S h hd
  refine csSup_le ⟨0,?_⟩ (fun d ht => e S h hd d ht)
  intro p hp i
  rw [zero_mul]
  exact sum_nonneg fun j _ => mul_nonneg (by positivity)
    (sub_nonneg.mpr ((hp.1 j).le_one 0))

end Lemmata.PolyhedralPPAD.Coding.Parity
