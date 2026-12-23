module

public import Lemmata.TspBounds.TspKit.PrismTransfer

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A parametric logarithmic saving for the prism. The construction,
metric and rank argument are fixed. The cutoff and the minimum mass
can be very large constants in an eventual size bound. -/
noncomputable section
namespace Prism.Gain
open TspKit Finset TspCount TspCount.Road Filter
open Typical (Route Wiring Twists Edge City physical Connected Clean selected twist input city_card
  two pass decode Shorts Longs)
open FixedHost.Rank (Cube UniformTo)
open Weave (Name)
open TspWeighted (valid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {k n d q : ℕ} {a g : ℝ}

def limit : ℕ := 10^12
def cheapSide : ℝ := F + 1/2 + 6*side/(limit:ℝ) + 2
def dearSide (a : ℝ) : ℝ := F + 1000*size*a - side/(limit:ℝ)
def high (a g : ℝ) : ℝ := dearSide a/(g*factor)
def lowPrice : ℝ := cheapSide/factor
def Budget (a g : ℝ) := 0 < g ∧ g*cheapSide < dearSide a

def HardAt (a : ℝ) (v : Profile k n) (σ : Route k n) (w : Wiring k n) (y : Twists k n) :=
  ∀ (x : Shorts k n) (p : Longs k n), pass w p → (∀ i, valid (decode σ x p i)) →
    1000*(mass k n:ℝ)*a ≤ points v σ w y x p

def Sparse (σ : Route k n) (w : Wiring k n) :=
  ∀ y : Clean w, (#(pieces (input σ y) (selected y)):ℝ) ≤ 3*(mass k n:ℝ)/limit

structure Assembly (a : ℝ) (k n d : ℕ) where
  v : Profile k n
  w : Wiring k n
  σ : Route k n
  φ : Cube (Name n) → Twists k n
  balanced : Balanced v
  linked : Connected w
  clean : Nonempty (Clean w)
  low : UniformTo (fun y : Clean w => twist y.val) (2*d)
  high : UniformTo φ (2*d)
  sparse : Sparse σ w
  hard : ∀ x, HardAt a v σ w (φ x)

lemma factor_pos : 0 < factor := by norm_num [factor]
lemma low_pos : 0 < lowPrice := by norm_num [lowPrice,cheapSide,F,factor,side,size,limit]
lemma Budget.separated (h : Budget a g) : lowPrice < high a g := by
  apply (div_lt_div_iff₀ factor_pos (mul_pos h.1 factor_pos)).mpr
  linarith only [mul_lt_mul_of_pos_right h.2 factor_pos]

lemma lower_cost {v : Profile k n} {σ : Route k n} {w : Wiring k n} {y : Twists k n}
    (h : Budget a g) (hB : Balanced v) (hm : limit ≤ mass k n) (hh : HardAt a v σ w y)
    (f : Edge k n → ℕ) (hf : (physical w σ y).Spanning f) :
    g * (norm k n * high a g) ≤ prices f (cost v σ w) := by
  obtain ⟨x,p,hp,hv,hc⟩ := record v σ w y hf
  have he := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,totalPrice hB] at he
  have hg := h.1
  have hf' := factor_pos
  rw [show g*(norm k n*high a g) = (mass k n:ℝ)*dearSide a by unfold norm high;field_simp]
  have h₁ := mul_le_mul_of_nonneg_left (hh x p hp hv) (Nat.cast_nonneg (α := ℝ) size)
  have h₂ : (limit:ℝ) ≤ mass k n := by exact_mod_cast hm
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) side)
  norm_num only [dearSide,limit,Nat.cast_pow,Nat.cast_ofNat] at h₃ ⊢
  linarith only [he,h₁,h₃]

lemma upper_cost {v : Profile k n} {σ : Route k n} {w : Wiring k n}
    (hB : Balanced v) (hq : q ≤ mass k n) (hf : Sparse σ w) (y : Clean w) :
    (prices (selected y) (cost v σ w):ℝ) + 2*side*#(pieces (input σ y) (selected y)) +
        2*q ≤ norm k n * lowPrice := by
  have ht : ((3*k*n:ℕ):ℝ) = mass k n/2 := by unfold mass;push_cast;ring
  have hp := factor_pos
  rw [clean_cost,Nat.cast_add,totalPrice hB,ht,
    show norm k n*lowPrice = (mass k n:ℝ)*cheapSide by unfold norm lowPrice;field_simp]
  have he := mul_le_mul_of_nonneg_left (hf y) (Nat.cast_nonneg (α := ℝ) side)
  have ha : (q:ℝ) ≤ mass k n := by exact_mod_cast hq
  norm_num only [cheapSide,limit,Nat.cast_pow,Nat.cast_ofNat] at he ⊢
  linarith only [he,ha]

theorem sample [NeZero k] [NeZero n] (h : Budget a g) (L : Assembly a k n d)
    (hm : limit ≤ mass k n) (hq : q ≤ mass k n) :
    Sample (chunk k*n+q) d (arity 4 side) g (high a g) lowPrice := by
  let : Nonempty (Clean L.w) := L.clean
  let R := family L.v L.σ L.linked
  refine R.sample (φ := L.φ) (ψ := fun y : Clean L.w => twist y.val)
    (q := q) (A := norm k n) ?_ ?_ ?_ (norm_bound hq) L.high L.low ?_ ?_
  · rw [city_card]; rfl
  · have hh := lt_of_lt_of_le (by decide : 0 < limit) hm
    unfold norm factor
    positivity
  · exact (low_pos.trans h.separated).le
  · intro x
    exact lower_cost h L.balanced hm (L.hard x)
  intro y
  exact ⟨selected y,two L.σ y,upper_cost L.balanced hq L.sparse y⟩

def Both (g : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    TspKit.Output N c g

theorem of_assemblies {b t : ℕ} (h : Budget a g) (hk : 0 < k) (hb : 0 < b) (ht : 0 < t)
    (H : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, b*d ≤ m → Nonempty (Assembly a k (t*m) d)) : Both g := by
  apply conclude (h := chunk k*t) (b := b) (k := arity 4 side)
    (g := g) (by unfold chunk; positivity) hb h.separated
  filter_upwards [H,eventually_ge_atTop limit] with m hh hm d q hd hq
  have hmn : m ≤ mass k (t*m) :=
    (Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : NeZero k := ⟨hk.ne'⟩
  have hp := lt_of_lt_of_le (by decide : 0 < limit) hm
  have : NeZero (t*m) := ⟨(Nat.mul_pos ht hp).ne'⟩
  obtain ⟨L⟩ := hh d hd
  rw [Nat.mul_assoc]
  exact sample h L (hm.trans hmn) (hq.trans hmn)

end Prism.Gain
