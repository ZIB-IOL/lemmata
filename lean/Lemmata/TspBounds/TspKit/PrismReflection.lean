module

public import Lemmata.TspBounds.TspKit.PrismStart

@[expose] public section

namespace Lemmata.TspBounds

/-! Reflection before rounding. The kernel checks the 23,328 entries of
the seed once. The rounded intermediate contractions may be asymmetric. -/
namespace Prism.Tensor.Pack.Mirror
open TspKit Finset
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def edges : Equiv.Perm (Fin 6) where
  toFun := ![0,2,1,4,3,5]
  invFun := ![0,2,1,4,3,5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def contacts : Equiv.Perm Weave.Color where
  toFun := ![1,0,2]
  invFun := ![1,0,2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def rows : Equiv.Perm (Fin 5) where
  toFun := ![1,0,2,4,3]
  invFun := ![1,0,2,4,3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def mirror {D Z : Type} (e : Equiv.Perm D) : Equiv.Perm (D → Z) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

def permT : Equiv.Perm (WordT 6) := mirror edges
def permC : Equiv.Perm WordC := mirror contacts
def permD : Equiv.Perm Signs := mirror rows
def permH : Equiv.Perm Mask := mirror contacts
def permP : Equiv.Perm Powers := mirror edges

theorem flipT (x) : permT (permT x) = x := by funext i; fin_cases i <;> rfl
theorem flipC (y) : permC (permC y) = y := by funext i; fin_cases i <;> rfl
theorem flipD (d) : permD (permD d) = d := by funext i; fin_cases i <;> rfl

def passesSeed (d : Signs) (s : Powers) :=
  Nat.beq (extract (initial d) s) (extract (initial (permD d)) (permP s))

def checkAll (d : Signs) := sumP fun s => if passesSeed d s then 0 else 1

set_option maxHeartbeats 150000000 in
theorem seed_comparison : ∀ a : Five, checkAll (signs a) = 0 := by decide +kernel

theorem seed_symmetry (d : Signs) (s : Powers) :
    seed initial (s,d) = seed initial (permP s,permD d) := by
  have he := seed_comparison (signs.symm d)
  rw [signs.apply_symm_apply,checkAll,sumP_eq] at he
  have hh := ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he) s (mem_univ s)
  by_cases hb : passesSeed d s = true
  · exact Nat.beq_eq.mp hb
  simp [hb] at hh

theorem eval_symmetry (x : WordT 6) (d : Signs) :
    eval (permT x) (seed initial) (permD d) = eval x (seed initial) d := by
  rw [eval,eval,← Equiv.sum_comp permP]
  refine sum_congr rfl fun s _ => ?_
  rw [← seed_symmetry,mon,mon]
  have h : (∏ i : Fin 6, times (permP s i) (T (permT x i))) =
      ∏ i : Fin 6, times (s i) (T (x i)) :=
    Equiv.prod_comp edges (fun i => times (s i) (T (x i)))
  rw [h]

theorem ext_symmetry (y : WordC) (h : Mask) :
    ext (permC y) (permH h) = ext y h :=
  Equiv.prod_comp contacts (fun i => weight (y i) (h i))

theorem toggle_symmetry (d : Signs) (h : Mask) :
    shift (offset (permH h)) (permD d) = permD (shift (offset h) d) := by
  funext i; fin_cases i <;> rfl

theorem outer_symmetry (y : WordC) (g : Signs → ℕ) (d : Signs) :
    value (permC y) (g ∘ permD) (permD d) = value y g d := by
  rw [value_eq,value_eq,← Equiv.sum_comp permH]
  simp only [ext_symmetry,toggle_symmetry,Function.comp_apply,flipD]

end Prism.Tensor.Pack.Mirror
