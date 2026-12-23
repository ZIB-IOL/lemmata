module

public import Lemmata.TspBounds.TspKit.PrismJunctionIdeal

@[expose] public section

namespace Lemmata.TspBounds

/-! A fixed finite discretization used only to test typical wiring.
The weighted count keeps the original unrounded marks. Rounding toward
zero preserves the sign symmetry and decreases the second moment. -/
noncomputable section
namespace Prism.Strata.Link
open Real Finset
open scoped BigOperators
set_option maxHeartbeats 1300000

def resolution : ℕ := 1000000000
abbrev Grid := Bool × Fin (resolution+1)
def bin (x : ℝ) : Grid :=
  (decide (x < 0),⟨min ⌊resolution * |x|⌋₊ resolution,
    Nat.lt_succ_iff.mpr (min_le_right _ _)⟩)
def read (g : Grid) : ℝ :=
  if g.1 then -(g.2.val:ℝ)/resolution else (g.2.val:ℝ)/resolution
def round (x : ℝ) := read (bin x)
def eps : ℝ := 0.000000001
lemma eps_pos : 0 < eps := by norm_num [eps]
lemma res_pos : 0 < (resolution:ℝ) := by norm_num [resolution]
lemma read_abs (g) : |read g| ≤ 1 := by
  have he : (g.2.val:ℝ) ≤ resolution := by exact_mod_cast Nat.lt_succ_iff.mp g.2.isLt
  have hh := (div_le_one res_pos).mpr he
  unfold read
  split
  · rw [neg_div,abs_neg,abs_of_nonneg (by positivity)]
    exact hh
  rwa [abs_of_nonneg (by positivity)]
lemma round_neg (x) : round (-x) = -round x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [round,bin,read,neg_div,h,not_lt.mpr (neg_nonneg.mpr h.le)]
  · subst x;simp [round,read,bin]
  simp [round,bin,read,neg_div,h,not_lt.mpr h.le]
lemma grid (x : ℝ) (hx : |x| ≤ 1) : |round x| ≤ |x| ∧ |x-round x| ≤ eps := by
  let k := ⌊(resolution:ℝ) * |x|⌋₊
  have h0 := Nat.floor_le (by positivity : 0 ≤ (resolution:ℝ)*|x|)
  have h1 := Nat.lt_floor_add_one ((resolution:ℝ)*|x|)
  have hk : k ≤ resolution := by
    exact_mod_cast h0.trans (mul_le_of_le_one_right res_pos.le hx)
  have he : round x = if x < 0 then -(k:ℝ)/resolution else (k:ℝ)/resolution := by
    dsimp [k] at hk ⊢
    simp only [round,read,bin,decide_eq_true_eq,min_eq_left hk]
  have hl : (k:ℝ)/resolution ≤ |x| := (div_le_iff₀ res_pos).mpr (by rw [mul_comm];exact h0)
  have hu : |x| ≤ (k:ℝ)/resolution+eps := by
    rw [← sub_le_iff_le_add,le_div_iff₀ res_pos]
    have ht : eps * (resolution:ℝ) = 1 := by norm_num [eps,resolution]
    change resolution*|x| < (k:ℝ)+1 at h1
    linarith only [h1,ht]
  have hn : 0 ≤ (k:ℝ)/resolution := by positivity
  rw [he]
  split
  next h =>
    rw [neg_div,abs_neg,abs_of_nonneg hn,abs_of_neg h,abs_le]
    rw [abs_of_neg h] at hl hu
    exact ⟨hl,by constructor <;> linarith only [hl,hu,eps_pos]⟩
  next h =>
    rw [abs_of_nonneg hn,abs_of_nonneg (not_lt.mp h),abs_le]
    rw [abs_of_nonneg (not_lt.mp h)] at hl hu
    exact ⟨hl,by constructor <;> linarith only [hl,hu,eps_pos]⟩



lemma pair_error {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b-round a*round b| ≤ 2*eps := by
  have he := mul_le_mul (grid a ha).2 hb (abs_nonneg _) eps_pos.le
  have hf := mul_le_mul ((grid a ha).1.trans ha) (grid b hb).2 (abs_nonneg _) zero_le_one
  rw [← abs_mul,abs_le] at he hf
  rw [abs_le]
  constructor <;> linarith only [he,hf]

lemma loss_round {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    loss a b c d ≤ loss (round a) (round b) (round c) (round d) + 3*eps := by
  have he := log_step (bounds ((grid a ha).1.trans ha) ((grid b hb).1.trans hb)
    ((grid c hc).1.trans hc) ((grid d hd).1.trans hd)).1 (bounds ha hb hc hd).1
  have hh : |price (round a) (round b) (round c) (round d)-price a b c d| ≤ 1.2*eps := by
    unfold price pair
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (pair_error ha hb),abs_le.mp (pair_error hc hd)]
  unfold loss
  linarith only [hh,he]

end Prism.Strata.Link
