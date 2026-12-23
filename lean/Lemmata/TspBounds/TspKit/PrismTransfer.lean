module

public import Lemmata.TspBounds.TspKit.PrismMetric

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Reduction from a supply of weighted parity layouts to both
common-formulation bounds. Existence of the supply is an explicit
hypothesis here. -/
noncomputable section
namespace Prism
open TspKit Finset TspCount TspCount.Road Filter
open Typical (Switch Node Route Wiring Slot Twists Link Contact Longs Shorts links checks
  Edge City physical lift Connected Clean selected twist input city_card two pass decode)
open FixedHost.Rank (Cube UniformTo)
open Weave (Name)
open TspWeighted (valid)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {k n d q : ℕ}

def Hard (v : Profile k n) (σ : Route k n) (w : Wiring k n) (y : Twists k n) : Prop :=
  ∀ (x : Shorts k n) (p : Longs k n), pass w p → (∀ i, valid (decode σ x p i)) →
    1000*(mass k n:ℝ)*τ ≤ points v σ w y x p

def Few (σ : Route k n) (w : Wiring k n) : Prop :=
  ∀ y : Clean w, (#(pieces (input σ y) (selected y)):ℝ) ≤ 3*(mass k n:ℝ)/cutoff

structure Layout (k n d : ℕ) where
  v : Profile k n
  w : Wiring k n
  σ : Route k n
  φ : Cube (Name n) → Twists k n
  balanced : Balanced v
  linked : Connected w
  clean : Nonempty (Clean w)
  low : UniformTo (fun y : Clean w => twist y.val) (2*d)
  high : UniformTo φ (2*d)
  few : Few σ w
  hard : ∀ x, Hard v σ w (φ x)

def factor : ℝ := 10^22
def lower : ℝ := no/(ratio*factor)
def upper : ℝ := yes/factor
def norm (k n : ℕ) : ℝ := factor*mass k n
def chunk (k : ℕ) : ℕ := 18*k*(Typical.inner+2)

lemma separated : upper < lower := by
  apply (div_lt_div_iff₀ (by norm_num [factor] : 0 < factor)
    (by norm_num [factor,ratio] : 0 < ratio*factor)).mpr
  linarith only [mul_lt_mul_of_pos_right budgets (by norm_num [factor] : 0 < factor)]

lemma normalized_high (k n : ℕ) : ratio*(norm k n * lower) = (mass k n:ℝ)*no := by
  unfold norm lower
  have ha : ratio ≠ 0 := by norm_num [ratio]
  have hb : factor ≠ 0 := by norm_num [factor]
  field_simp

lemma normalized_low (k n : ℕ) : norm k n * upper = (mass k n:ℝ)*yes := by
  unfold norm upper
  have hb : factor ≠ 0 := by norm_num [factor]
  field_simp

lemma norm_bound (hq : q ≤ mass k n) :
    (Fintype.card (City k n):ℝ) * radius 4 side + 2*q ≤ norm k n := by
  rw [city_card]
  have he : (q:ℝ) ≤ mass k n := by exact_mod_cast hq
  norm_num [norm,factor,Typical.inner,Typical.unit,side,size,radius,mass] at he ⊢
  linarith [show 0 ≤ (k:ℝ)*n by positivity]

lemma lower_cost {v : Profile k n} {σ : Route k n} {w : Wiring k n} {y : Twists k n}
    (hB : Balanced v) (hm : 10^7 ≤ mass k n) (hh : Hard v σ w y)
    (f : Edge k n → ℕ) (hf : (physical w σ y).Spanning f) :
    ratio * (norm k n * lower) ≤ prices f (cost v σ w) := by
  obtain ⟨x,p,hp,hv,hc⟩ := record v σ w y hf
  have he := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,totalPrice hB] at he
  rw [normalized_high,no]
  have h₁ := mul_le_mul_of_nonneg_left (hh x p hp hv) (Nat.cast_nonneg (α := ℝ) size)
  have h₂ : (10:ℝ)^7 ≤ mass k n := by exact_mod_cast hm
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) side)
  linarith only [he,h₁,h₃]

lemma upper_cost {v : Profile k n} {σ : Route k n} {w : Wiring k n}
    (hB : Balanced v) (hq : q ≤ mass k n) (hf : Few σ w) (y : Clean w) :
    (prices (selected y) (cost v σ w):ℝ) + 2*side*#(pieces (input σ y) (selected y)) +
        2*q ≤ norm k n * upper := by
  have ht : ((3*k*n:ℕ):ℝ) = mass k n/2 := by unfold mass; push_cast; ring
  rw [clean_cost,Nat.cast_add,totalPrice hB,ht,normalized_low,yes]
  have he := mul_le_mul_of_nonneg_left (hf y) (Nat.cast_nonneg (α := ℝ) side)
  have ha : (q:ℝ) ≤ mass k n := by exact_mod_cast hq
  norm_num [cutoff] at he ⊢
  linarith only [he,ha]

theorem sample [NeZero k] [NeZero n] (L : Layout k n d)
    (hm : 10^7 ≤ mass k n) (hq : q ≤ mass k n) :
    Sample (chunk k*n+q) d (arity 4 side) ratio lower upper := by
  let : Nonempty (Clean L.w) := L.clean
  let R := family L.v L.σ L.linked
  refine R.sample (φ := L.φ) (ψ := fun y : Clean L.w => twist y.val)
    (q := q) (A := norm k n) ?_ ?_ ?_ (norm_bound hq) L.high L.low ?_ ?_
  · rw [city_card]; rfl
  · have hh : 0 < mass k n := by omega
    unfold norm factor
    positivity
  · norm_num [lower,no,ratio,factor,τ,size,F,side]
  · intro x
    exact lower_cost L.balanced hm (L.hard x)
  intro y
  exact ⟨selected y,two L.σ y,upper_cost L.balanced hq L.few y⟩

theorem of_layouts {b a : ℕ} (hk : 0 < k) (hb : 0 < b) (ha : 0 < a)
    (H : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, b*d ≤ m → Nonempty (Layout k (a*m) d)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      TspKit.Output N c 1.035011 := by
  apply conclude (h := chunk k*a) (b := b) (k := arity 4 side)
    (g := ratio) (by unfold chunk; positivity) hb separated
  filter_upwards [H,eventually_ge_atTop (10^7:ℕ)] with m h hm d q hd hq
  have hmn : m ≤ mass k (a*m) :=
    (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (a*m) := ⟨(Nat.mul_pos ha (by omega : 0 < m)).ne'⟩
  obtain ⟨L⟩ := h d hd
  rw [Nat.mul_assoc]
  exact sample L (hm.trans hmn) (hq.trans hmn)

end Prism
