module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Rules

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
A stored rule and one alternative per omission. Only alternatives
indexed by actual additions count towards the expected load of a label.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
variable {D : Rule V} {β : ℝ} {z : V}

def risk (N G : Finset V) (a : ℕ) (B : Family V) (D : Rule V) :=
  ∑ C ∈ G.powersetCard a, ber N (7/8) (fun R => test (Miss B (R ∪ D R) C))

lemma risk_eq (N G : Finset V) {a : ℕ} (ha : a ≤ G.card) (B : Family V) (D : Rule V) :
    risk N G a B D =
      (G.card.choose a:ℝ) * ber N (7/8) (fun R => riskAt G a B (R ∪ D R)) := by
  unfold risk
  rw [← ber_sum,← ber_scale]
  have he (R : Finset V) : (G.card.choose a:ℝ)*riskAt G a B (R ∪ D R) =
      ∑ C ∈ G.powersetCard a, test (Miss B (R ∪ D R) C) := by
    rw [riskAt,layer,mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos ha).ne')]
  simp only [he]

lemma risk_mono {B' : Family V} (hg : H ⊆ G) (hb : B ⊆ B') (N : Finset V) (D : Rule V) (a : ℕ) :
    risk N H a B' D ≤ risk N G a B D := by
  refine le_trans (sum_le_sum fun _ _ => ?_)
    (sum_le_sum_of_subset_of_nonneg (powersetCard_mono hg)
      fun _ _ _ => ber_nonneg (by norm_num) (by norm_num) fun _ _ => test_nn _)
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  apply test_mono
  rintro hn ⟨W,hw,h₁,h₂⟩
  exact hn ⟨W,hb hw,h₁,h₂⟩

structure Good (N G : Finset V) (a K : ℕ) (β : ℝ) (B : Family V) (D : Rule V) : Prop where
  fits : RuleFits K B D
  error : risk N G a B D ≤ β

lemma Good.mono {B' : Family V} (h : Good N G a K β B D) (hg : H ⊆ G) (hb : B ⊆ B') :
    Good N H a K β B' D := by
  refine ⟨fun R => ⟨(h.fits R).1,?_⟩,(risk_mono hg hb N D a).trans h.error⟩
  intro x hx
  obtain ⟨U,hu,hm⟩ := mem_biUnion.mp ((h.fits R).2 hx)
  exact mem_biUnion.mpr ⟨U,hb hu,hm⟩

lemma Good.omit (h : Good N G a K β (omitLabel B z) D) (R : Finset V) :
    z ∉ D R := by
  intro hz
  obtain ⟨W,hw,hm⟩ := mem_biUnion.mp ((h.fits R).2 hz)
  exact (mem_filter.mp hw).2 hm

structure Bank (V : Type) where
  active : Finset V
  lead : Rule V
  alt : V → Rule V

namespace Bank
variable {w : Bank V}

def empty (V : Type) : Bank V := ⟨∅,fun _ => ∅,fun _ _ => ∅⟩
def use (w : Bank V) (R : Finset V) : Finset V :=
  if w.active = ∅ then ∅ else
    w.lead R ∪ ((w.lead R) ∩ w.active).biUnion (fun x => w.alt x R)

def get (w : Bank V) (z : V) (R : Finset V) :=
  if z ∈ w.lead R then w.alt z R else w.lead R

def add (w : Bank V) (z : V) (D : Rule V) : Bank V :=
  ⟨insert z w.active,if w.active = ∅ then D else w.lead,
    fun x => if x = z then D else w.alt x⟩

structure Valid (w : Bank V) (N G : Finset V) (a K : ℕ) (β : ℝ) (B : Family V) : Prop where
  main : w.active ≠ ∅ → Good N G a K β B w.lead
  other : ∀ x ∈ w.active, Good N G a K β (omitLabel B x) (w.alt x)

lemma empty_valid (N G : Finset V) (a K : ℕ) (β : ℝ) (B : Family V) :
    (empty V).Valid N G a K β B := by constructor <;> simp [empty]

lemma Valid.shrink (h : w.Valid N G a K β B) (hg : H ⊆ G) :
    w.Valid N H a K β B :=
  ⟨fun hn => (h.main hn).mono hg (Subset.refl _),
    fun _ hx => (h.other _ hx).mono hg (Subset.refl _)⟩

lemma Valid.add (h : w.Valid N G a K β B) (hd : Good N G a K β (omitLabel B z) D) :
    (w.add z D).Valid N G a K β B := by
  constructor
  · intro _
    by_cases he : w.active = ∅
    · simpa only [Bank.add,ite_eq_left he] using
        hd.mono (Subset.refl _) (show omitLabel B z ⊆ B from filter_subset _ _)
    · simpa only [Bank.add,ite_eq_right he] using h.main he
  · intro x hx
    by_cases he : x = z
    · subst x
      simpa only [Bank.add,ite_true] using hd
    · simpa only [Bank.add,ite_eq_right he] using h.other x ((mem_insert.mp hx).resolve_left he)

lemma use_le (w : Bank V) (z : V) (D : Rule V) (R : Finset V) (hz : z ∉ w.active) :
    w.use R ⊆ (w.add z D).use R := by
  by_cases he : w.active = ∅
  · simp [use,he]
  simp only [use,add,ite_eq_right he,ite_eq_right (insert_nonempty z w.active).ne_empty]
  intro x hx
  rcases mem_union.mp hx with hl|ha
  · exact mem_union_left _ hl
  obtain ⟨y,hy,hm⟩ := mem_biUnion.mp ha
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  have hn : y ≠ z := by rintro rfl; contradiction
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨hy₁,mem_insert_of_mem hy₂⟩,
    by simpa [hn] using hm⟩)

lemma get_used (hz : z ∈ w.active) (R : Finset V) : w.get z R ⊆ w.use R := by
  rw [use,ite_eq_right (Nonempty.ne_empty ⟨z,hz⟩),get]
  split
  next h =>
    exact fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨h,hz⟩,hx⟩)
  next => exact subset_union_left

lemma Valid.get_card (h : w.Valid N G a K β B) (hz : z ∈ w.active) (R : Finset V) :
    (w.get z R).card ≤ K := by
  rw [get]
  split
  · exact ((h.other z hz).fits R).1
  · exact ((h.main (Nonempty.ne_empty ⟨z,hz⟩)).fits R).1

lemma Valid.get_omit (h : w.Valid N G a K β B) (hz : z ∈ w.active) (R : Finset V) :
    z ∉ w.get z R := by
  rw [get]
  split
  · exact (h.other z hz).omit R
  · assumption

lemma Valid.use_card (h : w.Valid N G a K β B) (R : Finset V) :
    (w.use R).card ≤ K*(K+1) := by
  rw [use]
  split
  · simp
  next hn =>
    have hc := ((h.main hn).fits R).1
    have he := (card_le_card (inter_subset_left (s₂ := w.active))).trans hc
    refine (card_union_le _ _).trans ((Nat.add_le_add hc
      (card_biUnion_le.trans (sum_le_sum fun x hx => ((h.other x (mem_inter.mp hx).2).fits R).1))).trans ?_)
    rw [sum_const,smul_eq_mul,Nat.mul_add,Nat.mul_one,Nat.add_comm K]
    exact Nat.add_le_add (Nat.mul_le_mul_right K he) le_rfl

lemma Valid.get_risk (h : w.Valid N G a K β B) (hz : z ∈ w.active) :
    risk N G a B (w.get z) ≤ 2*β := by
  have h₁ := (h.main (Nonempty.ne_empty ⟨z,hz⟩)).error
  have h₂ := ((h.other z hz).mono (Subset.refl _) (show omitLabel B z ⊆ B from filter_subset _ _)).error
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  unfold risk
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro C _
  unfold ber
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro R _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg (by norm_num) (by norm_num) _)
  simp only [get]
  split
  · exact le_add_of_nonneg_left (test_nn _)
  · exact le_add_of_nonneg_right (test_nn _)

end Bank
end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
