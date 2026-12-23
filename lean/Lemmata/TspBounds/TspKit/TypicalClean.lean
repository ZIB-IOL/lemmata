module

public import Lemmata.TspBounds.TspKit.TypicalBarrier

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Omit one redundant row equation. The product of all affine row
characters is one, so the omitted equation is automatically satisfied. -/
noncomputable section
namespace Typical
open Finset TspCount TspKit
open FixedHost.Rank (Cube chi sign chi_empty UniformTo)
open Weave (Color Name)
open TspWeighted (ShiftLaw plus Fibre)
variable {k n d t K : ℕ} {w : Wiring k n}

abbrev Rest (k n : ℕ) := {i : Row k n // i.val ≠ 0}
abbrev Seed (k n : ℕ) := Cube (Name n ⊕ Switch k n)
def phase (y : Seed k n) (j : Switch k n) := y (.inr j)
def twist (y : Seed k n) (j : Switch k n) := y (.inl j.1) ^^ phase y j
def eqs (w : Wiring k n) (y : Seed k n) (i : Rest k n) := affine w (phase y) i.val
def deqs (w : Wiring k n) (y : Seed k n) (i : Rest k n) := linear w (phase y) i.val
abbrev Clean (w : Wiring k n) := Fibre (eqs w)

lemma all_rows (y : Clean w) (i : Row k n) : affine w (phase y.val) i = false := by
  by_cases hi : i.val ≠ 0
  · exact y.property ⟨i,hi⟩
  have ht := total_affine w (phase y.val)
  rw [chi,prod_eq_single_of_mem i (mem_univ i)] at ht
  · cases h : affine w (phase y.val) i
    · rfl
    norm_num [h,sign] at ht
  intro j _ hj
  have he : j.val ≠ 0 := by intro h; exact hj (Fin.ext (by omega))
  rw [show affine w (phase y.val) j = false from y.property ⟨j,he⟩]
  rfl

lemma twist_shift : ShiftLaw (twist (k := k) (n := n)) twist := by
  intro a b; funext j
  simp only [twist,plus,phase]
  exact (by decide : ∀ a b c d : Bool, (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))) _ _ _ _

lemma eq_shift (w : Wiring k n) : ShiftLaw (eqs w) (deqs w) := by
  intro a b; funext i
  exact congrFun (affine_shift w (phase a) (phase b)) i.val

def project (S : Finset (Rest k n)) := S.image Subtype.val

lemma proper [NeZero k] [NeZero n] (S : Finset (Rest k n)) : project S ≠ univ := by
  intro hs
  have hz : (0 : Row k n) ∈ project S := hs.symm ▸ mem_univ _
  obtain ⟨j,_,hj⟩ := mem_image.mp hz
  exact j.property (by rw [hj];rfl)

lemma project_chi (S : Finset (Rest k n)) (w : Wiring k n) (y : Seed k n) :
    chi S (deqs w y) = chi (project S) (linear w (phase y)) := by
  rw [chi,chi,project,prod_image Subtype.val_injective.injOn]
  rfl

lemma joint_char (A : Finset (Switch k n)) (S : Finset (Row k n))
    (h : ∀ y, chi A (twist y) = chi S (linear w (phase y))) :
    A = boundary w S ∧ evenLists w S := by
  constructor
  · apply distinguish
    intro z
    let y : Seed k n := Sum.elim (fun _ => false) z
    have ht : twist y = z := by funext j; exact Bool.false_xor _
    have he := h y
    rw [ht,on_boundary] at he
    exact he
  intro v
  let y : Seed k n := Sum.elim v (fun j => v j.1)
  have he : chi A (twist y) = 1 := by
    refine prod_eq_one fun j _ => ?_
    change sign (v j.1 ^^ v j.1) = 1
    rw [Bool.xor_self]; rfl
  exact (h y).symm.trans he

theorem Regular.uniform [NeZero k] [NeZero n] (r : Regular w d t K) :
    Nonempty (Clean w) ∧ UniformTo (fun y : Clean w => twist y.val) d := by
  apply TspWeighted.conditional twist_shift (eq_shift w)
  intro A S ha h
  simp_rw [project_chi] at h
  obtain ⟨rfl,he⟩ := joint_char A (project S) h
  have hp := (r.extreme (S := project S) ha he).resolve_right (proper S)
  have hs : S = ∅ := by simpa [project] using hp
  rw [hp]
  exact ⟨by ext; simp [boundary,border,Cut.split,mask_at],hs⟩

end Typical
