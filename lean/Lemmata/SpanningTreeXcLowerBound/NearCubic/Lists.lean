module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Score

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Lists prepared on the comparison pool alone, before drawing any
of the core labels.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
open BranchingLists
variable {k r q : ℕ} [NeZero k] {F : Finset V} {w : Draw (Role k) F}
  {f : Finset V → ℝ} {τ : ℝ} {D X : Finset V} {J : Finset (Pos k)}

def width (k : ℕ) : ℝ := 1/(8*k)
def fine (k : ℕ) : ℝ := 10*k
def thin (k : ℕ) (τ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  extra F f (4*k) τ 1 (fine k)
def wide (k : ℕ) (τ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  thin k τ F f ∪ extra F f (4*k) τ (width k) (fine k)
def base (q : ℕ) := theta q 1
def radius (q k : ℕ) := theta q (width k)
def budget (k : ℕ) := price (fine k)

lemma width_pos (k : ℕ) [NeZero k] : 0 < width k := by
  have hk := NeZero.pos k
  unfold width
  positivity

lemma width_le (k : ℕ) [NeZero k] : width k ≤ 1 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  exact (div_le_one (by linarith : 0 < (8:ℝ)*k)).mpr (by linarith)

lemma width_mul (k : ℕ) [NeZero k] : ((4*k:ℕ):ℝ)*width k ≤ 1/2 := by
  have hk := NeZero.pos k
  unfold width
  push_cast
  apply le_of_eq
  field_simp
  ring

lemma fine_one (k : ℕ) [NeZero k] : 1 ≤ fine k := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  unfold fine
  linarith

lemma base_pos (hq : 0 < q) : 0 < base q := theta_pos hq zero_lt_one
lemma radius_pos (hq : 0 < q) (k : ℕ) [NeZero k] : 0 < radius q k := theta_pos hq (width_pos _)

lemma radius_base (hq : 0 < q) (k : ℕ) [NeZero k] : radius q k ≤ base q := by
  unfold base radius theta
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (width_pos _).le (width_le _) _)
    (by unfold BranchingMoment.rho; positivity)

lemma base_le (hq : 0 < q) : base q ≤ 1 := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  simp only [base,theta,BranchingMoment.rho,one_pow,mul_one]
  exact (div_le_one (by linarith)).mpr (by linarith)

lemma budget_nn (k : ℕ) : 0 ≤ budget k := by
  unfold budget price rate
  positivity

theorem counts (f : Fin r → Finset V → ℝ) (hq : 0 < q)
    (hsmall : 3 ≤ F.card*base q) (hfit : 4*(k:ℝ) ≤ F.card*radius q k)
    (hf : ∀ j W, 0 ≤ f j W) (hf' : ∀ j W, f j W ≤ 1)
    (hτ : (2:ℝ)^(4*k) * (1/4)^q ≤ τ) :
    Counts (fun j => thin k τ F (f j)) (fun j => wide k τ F (f j)) k F.card
      (budget k) (2*budget k) (base q) (radius q k) := by
  have hc j : bill (thin k τ F (f j)) (base q) ≤ budget k :=
    extra_bill F _ hq zero_lt_one le_rfl (hf j) (hf' j) hτ
  have hh := radius_pos hq k
  refine ⟨base_pos hq,hh,(radius_base hq k).trans (base_le hq),budget_nn k,hsmall,hfit,
    hc,?_,fun _ => subset_union_left⟩
  intro j
  rw [two_mul]
  refine (bill_union _ _ hh.le).trans (add_le_add (le_trans ?_ (hc j))
    (extra_bill F _ hq (width_pos k) (width_le k) (hf j) (hf' j) hτ))
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ hh.le (radius_base hq k) _

omit [NeZero k] in
lemma core_size (hw : Function.Injective (value w)) : (core w).card = 4*k := by
  rw [core,block,card_image_of_injective _ hw,card_univ,card_role]

lemma choose_set (h : Regular (thin k τ F f) (wide k τ F f) w) :
    ∃ D X, Chosen F (core w) X D f (4*k) τ (width k) (fine k) := by
  obtain ⟨X,hx,hc⟩ := h.limited
  obtain ⟨D,hd,hs,hm⟩ := strong_choice (core w) f (4*k) τ F
  exact ⟨D,X,block_sub _ _,core_size h.inj,⟨hx,fun E he => hc E (mem_union_right _ he)⟩,hd,hs,hm⟩

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
