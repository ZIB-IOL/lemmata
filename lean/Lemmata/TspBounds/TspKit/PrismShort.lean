module

public import Lemmata.TspBounds.TspKit.PrismPool

@[expose] public section

namespace Lemmata.TspBounds

/-! The two short matchings are controlled at a price chosen from
the total aligned count alone. This includes the all-zero case. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount
open scoped BigOperators
open Typical (Bits Arc Short Inner panel align index spread)
open Histogram (pairing power freq)
open Saddle (p q y W J)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k : ℕ}

abbrev Level (k : ℕ) := Fin (2*k+1)
def level (s : Short k) : Level k :=
  ⟨min (hits s false + hits s true) (2*k), by omega⟩

lemma fit_level (b : Level k) : ∃ x ∈ Set.Icc (0:ℝ) 1, p x = (b.val:ℝ)/(4*k) := by
  refine Saddle.cover (by positivity) ?_
  by_cases h : k = 0
  · simp [h]
  have hk : 0 < k := Nat.pos_of_ne_zero h
  rw [div_le_iff₀ (by positivity)]
  have he : (b.val:ℝ) ≤ 2*k := by exact_mod_cast Nat.lt_succ_iff.mp b.isLt
  linarith

def root (b : Level k) := Classical.choose (fit_level b)
lemma root_mem (b : Level k) : root b ∈ Set.Icc (0:ℝ) 1 := (Classical.choose_spec (fit_level b)).1
lemma root_eq (b : Level k) : p (root b) = (b.val:ℝ)/(4*k) := (Classical.choose_spec (fit_level b)).2

variable [NeZero k]

lemma pair_freq (s : Short k) (h : low s) :
    freq (s false) true + freq (s true) true = 2*p (root (level s)) := by
  have he (b) : freq (s b) true = (hits s b:ℝ)/(2*k) := by
    rw [freq,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]; rfl
  simp only [he,root_eq,level,min_eq_left h,Nat.cast_add]
  have hk := Nat.pos_of_ne_zero (NeZero.ne k)
  field_simp
  ring

lemma complement_freq (z : Arc k → Bool) : freq z false + freq z true = 1 := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun j => z j = true)
  simp only [Bool.not_eq_true,card_univ] at hh
  have he : Histogram.hist z false + Histogram.hist z true = Fintype.card (Arc k) := by
    rw [add_comm]; exact hh
  rw [freq,freq,← add_div,← Nat.cast_add,he]
  exact div_self (by positivity)

lemma weights (s : Short k) (h : low s) :
    ∃ u v : Bool → ℝ, (∀ a, 0 ≤ u a) ∧ (∀ a, 0 ≤ v a) ∧
    (∀ a, freq (s false) a = bitRate (root (level s)) a * u a) ∧
    (∀ a, freq (s true) a = bitRate (root (level s)) a * v a) ∧
    J (u false) (v false) (u true) (v true) ≤ gross (root (level s)) := by
  let x := root (level s)
  let m := freq (s false) true
  let n := freq (s true) true
  have hm : 0 ≤ m := Histogram.freq_nn _ _
  have hn : 0 ≤ n := Histogram.freq_nn _ _
  have hm' : 0 ≤ 1-m := by
    have := complement_freq (s false)
    unfold m; linarith [Histogram.freq_nn (s false) false]
  have hn' : 0 ≤ 1-n := by
    have := complement_freq (s true)
    unfold n; linarith [Histogram.freq_nn (s true) false]
  have hg : m+n = y x*(2*(x*q x)) := by rw [mul_left_comm,Saddle.py];exact pair_freq s h
  have hx := root_mem (level s)
  have hy : 0 ≤ y x := Saddle.y_nn hx.1
  obtain ⟨r,t,hr,ht,hr',ht',he⟩ :
      ∃ r t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ m = y x*r ∧ n = y x*t ∧ r+t = 2*(x*q x) := by
    by_cases hz : y x = 0
    · rw [hz,zero_mul] at hg
      have hh := Saddle.q_pos x
      have hp : 0 ≤ x := hx.1
      exact ⟨0,2*(x*q x),le_rfl,by positivity,by rw [mul_zero];linarith,
        by rw [hz,zero_mul];linarith,zero_add _⟩
    exact ⟨m/y x,n/y x,by positivity,by positivity,(mul_div_cancel₀ _ hz).symm,
      (mul_div_cancel₀ _ hz).symm,by rw [← add_div,hg,mul_div_cancel_left₀ _ hz]⟩
  refine ⟨fun b => if b then r else 1-m,fun b => if b then t else 1-n,
    fun b => by cases b <;> assumption,fun b => by cases b <;> assumption,?_,?_,?_⟩
  · intro a; cases a
    · simp [bitRate,m]; linarith [complement_freq (s false)]
    exact hr'
  · intro a; cases a
    · simp [bitRate,n]; linarith [complement_freq (s true)]
    exact ht'
  simp only [Bool.false_eq_true,ite_false,ite_true,hr',ht']
  exact Saddle.balanced hx.1 hx.2 hr ht he

theorem short_bound (s : Short k) (h : low s) :
    (𝔼 π : Inner k, bank (Shuffle.move π s)) ≤
      shortCost k (root (level s))*shortBill (root (level s)) s := by
  obtain ⟨u,v,hu,hv,he,hg,hh⟩ := weights s h
  have hf := Histogram.pair_factor (F := fun a b => bank (stitch (a,b)))
    (fun _ _ => bank_nn _) (s false) (s true) (bitRate_nn (root_mem (level s)).1) hu hv he hg
  rw [bank_pair,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hf
  let M := Equiv.Perm (Arc k)
  let g (z : M × M) := bank (stitch (s false ∘ z.1,s true ∘ z.2))
  have hi : (𝔼 π : Inner k, bank (Shuffle.move π s)) = 𝔼 z, g z := by
    refine Fintype.expect_equiv stitch.symm _ _ fun π => congrArg bank ?_
    funext b; cases b <;> rfl
  rw [hi,mean_pair g]
  refine hf.trans ?_
  have hJ : 0 ≤ J (u false) (v false) (u true) (v true) := by
    have := Saddle.a_pos
    have := Saddle.b_pos
    have := hu true
    have := hu false
    have := hv true
    have := hv false
    unfold J; positivity
  conv_rhs => rw [shortCost,mul_assoc,mul_comm (gross _ ^ k)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ hh _)
      (shortBill_nn (root_mem (level s)).1 s)) (by positivity)

end Prism
