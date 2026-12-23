module

public import Lemmata.TspBounds.TspKit.PrismLevels
public import Lemmata.TspBounds.TspKit.PrismTableEstimate

@[expose] public section

namespace Lemmata.TspBounds

/-! All deletion maps are balanced. Only small finite integer
identities are checked here, independently of the large grid sweep. -/
namespace Prism.Tensor.Pack
open TspKit Bernstein
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
lemma xe5_ok : xe5.Good x4 x5 := by constructor <;> decide +kernel
lemma xe6_ok : xe6.Good x5 x6 := by constructor <;> decide +kernel
lemma ye2_ok : ye2.Good y1 y2 := by constructor <;> decide +kernel
lemma ye3_ok : ye3.Good y2 y3 := by constructor <;> decide +kernel

lemma x6_inj : Function.Injective (fun i : I => x6.code i.val) := by
  have hh : FiniteCheck.every 1715 (fun i => Nat.ble (Nat.add (x6.code i) 1) (x6.code (Nat.add i 1))) = true := by
    decide +kernel
  apply StrictMono.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact Nat.ble_eq.mp (FiniteCheck.atFin hh i)
lemma y3_codes : ∀ j : J, y3.code j.val = codes j := by decide +kernel
lemma x6_total : ∑ i : I, x6.mult i.val = 262144 := by
  rw [← FiniteCheck.add_eq]
  decide +kernel
lemma y3_total : ∑ j : J, y3.mult j.val = 125 := by
  rw [← FiniteCheck.add_eq]
  decide +kernel

end Prism.Tensor.Pack
