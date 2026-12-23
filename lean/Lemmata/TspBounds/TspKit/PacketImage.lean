module

public import Lemmata.TspBounds.TspKit.PacketCensus
public import Lemmata.TspBounds.Common.Supply

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Bound the exceptional sets by looking at all the slots of each
packet. The same exceptional sets work for every activity pattern. -/
noncomputable section
namespace TspKit.Packet
open Finset TspCount FixedHost.Rank
open scoped BigOperators
variable {I A V Ω : Type} [Fintype I] [Fintype A] [DecidableEq V] [Fintype V]
  [Fintype Ω] {P L n a b d K : ℕ}

def slots (A : Type) [Fintype A] (S : Finset I) := S ×ˢ (univ : Finset A)

omit [Fintype I] in
lemma card_slots (hP : Fintype.card A = P) (S : Finset I) : #(slots A S) = P*S.card := by
  rw [slots,card_product,card_univ,hP,mul_comm]

def event (w : I × A → V) (b : ℕ) (S : Finset I) :=
  ∑ B ∈ (univ : Finset V).powersetCard b, hit (slots A S) B w

def tally (w : I × A → V) (a b : ℕ) :=
  ∑ S ∈ (univ : Finset I).powersetCard a, event w b S

omit [Fintype I] in
lemma event_nn (w : I × A → V) (b) (S) : 0 ≤ event w b S :=
  sum_nonneg fun _ _ => hit_pos _ _ _

lemma tally_nn (w : I × A → V) (a b) : 0 ≤ tally w a b :=
  sum_nonneg fun _ _ => event_nn _ _ _

omit [Fintype I] in
lemma detected {w : I × A → V} {S : Finset I}
    (h : #((slots A S).image w) ≤ b) (hb : b ≤ Fintype.card V) :
    1 ≤ event w b S := by
  obtain ⟨B,hB,_,hc⟩ := exists_subsuperset_card_eq (subset_univ ((slots A S).image w)) h
    (by simpa using hb)
  have he : hit (slots A S) B w = 1 := ite_eq_left fun i hi => hB (mem_image_of_mem _ hi)
  exact he.ge.trans (single_le_sum (f := fun b => hit (slots A S) b w)
    (fun _ _ => hit_pos _ _ _) (mem_powersetCard.mpr ⟨subset_univ B,hc⟩))

lemma expected {w : Ω → I × A → V} (h : Exposes n w) (hP : Fintype.card A = P)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n) (a b : ℕ) :
    (𝔼 x, tally (w x) a b) ≤ ((L*n).choose a:ℝ) * ((3*n).choose b * ((b:ℝ)/n)^(P*a)) := by
  simp only [tally,event,expect_sum_comm]
  rw [← hi,← hv,← card_univ (α := I),← card_univ (α := V),
    ← card_powersetCard,← card_powersetCard]
  refine upperSum _ _ ?_
  intro S hs
  refine upperSum _ _ ?_
  intro B hb
  refine (h _ _).trans_eq ?_
  rw [(mem_powersetCard.mp hb).2,card_slots hP,(mem_powersetCard.mp hs).2]

def cutoff (P a : ℕ) := (P-1)*a-(a+1)/2
def risk (P : ℕ) (w : I × A → V) (d : ℕ) := ∑ j ∈ range d, tally w (j+1) (cutoff P (j+1))
def small (P : ℕ) (w : I × A → V) (K : ℕ) := ∑ a ∈ range (K+1), tally w a ((P-1)*a)
def reserve (P L K : ℕ) := ∑ a ∈ range (K+1), growth P L ^ a

lemma risk_nn (P : ℕ) (w : I × A → V) (d : ℕ) : 0 ≤ risk P w d :=
  sum_nonneg fun _ _ => tally_nn _ _ _

lemma small_nn (P : ℕ) (w : I × A → V) (K : ℕ) : 0 ≤ small P w K :=
  sum_nonneg fun _ _ => tally_nn _ _ _

lemma cutoff_eq (hp : 2 ≤ P) (a : ℕ) : a + cutoff P a + (a+1)/2 = P*a := by
  have he := Nat.mul_le_mul_right a hp
  rw [cutoff,Nat.sub_mul,one_mul]
  omega

lemma risk_estimate {w : Ω → I × A → V} (h : Exposes n w) (hP : Fintype.card A = P)
    (hp : 2 ≤ P) (hl : 0 < L) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n) (hd : multiplier P L*d ≤ n) :
    (𝔼 x, risk P (w x) d) ≤ 1/15 := by
  simp only [risk,expect_sum_comm]
  refine le_trans (sum_le_sum ?_) (series d)
  intro j hj
  exact (expected h hP hi hv _ _).trans (census (by omega) hl hn (cutoff_eq hp (j+1))
    (by omega) ((Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hd))

lemma small_bound {w : Ω → I × A → V} (h : Exposes n w) (hP : Fintype.card A = P)
    (hp : 2 ≤ P) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n) (K : ℕ) :
    (𝔼 x, small P (w x) K) ≤ reserve P L K := by
  simp only [small,expect_sum_comm,reserve,Nat.cast_sum,Nat.cast_pow]
  refine sum_le_sum fun a _ => (expected h hP hi hv _ _).trans ?_
  have he : a+(P-1)*a=P*a := by
    rw [← one_mul a,← mul_assoc,← add_mul]
    simp [show 1+(P-1)=P by omega]
  exact_mod_cast dense_count (by omega) hn he L

end TspKit.Packet
