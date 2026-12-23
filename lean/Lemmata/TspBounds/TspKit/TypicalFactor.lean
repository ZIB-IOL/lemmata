module

public import Lemmata.TspBounds.TspKit.TypicalWalk
public import Lemmata.TspBounds.TspKit.CleanPrice
public import Lemmata.TspBounds.Weighted.Selection

@[expose] public section

namespace Lemmata.TspBounds

/-! The selected walk is defined without finding an optimum. Junction
arms have the same phase on a list. A check row pairs its live pins. -/
noncomputable section
set_option synthInstance.maxSize 1024
namespace Typical
open Finset TspCount TspCount.Road TspKit
open Weave (Color Name name_card)
variable {k n : ℕ} (σ : Route k n) {w : Wiring k n}

def phases (y : Seed k n) : Phase (Node k n)
  | .inl j,false => y (.inl j.1)
  | .inl j,true => phase y j
  | .inr i,_ => y (.inl i.1)
def chosen (y : Seed k n) (x : Link k n) := (y (.inl x.1.1) ^^ x.2).toNat
def lit (w : Wiring k n) (y : Seed k n) (i : Row k n) (c : Color) :=
  phase y (source w (i,c)) ^^ endOf w (i,c)
def used (w : Wiring k n) (y : Seed k n) (z : Slot k n) :=
  (lit w y z.1 z.2 && lit w y z.1 (z.2+1)).toNat

lemma chosen_live (y : Seed k n) (x : Link k n) (b : Bool) :
    chosen y x = (live (phases y) (ports σ (.inl (x,b)))).toNat := by
  rcases x with ⟨⟨v,j⟩,e⟩
  cases b <;> rfl

lemma check_live (y : Clean w) (x : Contact k n) :
    (triangle w).deg (used w y.val) x = (live (phases y.val) (downPin x)).toNat := by
  obtain ⟨⟨i,c⟩,rfl⟩ := w.surjective x
  rw [triangle_deg]
  exact TspWeighted.triangle_rule (lit w y.val i) (all_rows y i) c

lemma phase_fit (y : Clean w) :
    Fits (links σ) (checks σ w) (lift (twist y.val)) (phases y.val)
      (chosen y.val) (used w y.val) := by
  constructor
  · rintro (j|i)
    · rfl
    simp [phases,lift]
  intro x
  obtain ⟨⟨a,b⟩|u,rfl⟩ := (ports σ).surjective x
  · rw [links,checks,Ports.link_degree,Ports.no_check,add_zero,chosen_live σ _ _ b]
  rw [links,checks,Ports.no_link,Ports.check_degree,zero_add,check_live y]
  rfl

def input (y : Clean w) := physical w σ (twist y.val)
def selected (y : Clean w) : Edge k n → ℕ :=
  TspKit.factor inner (phases y.val) (chosen y.val) (used w y.val)

lemma two (y : Clean w) (x : City k n) :
    (input σ y).deg (selected y) x = 2 := (phase_fit σ y).degree x

lemma maximum (w : Wiring k n) (x : Contact k n) :
    (triangle w).deg (fun _ => 1) x ≤ 2 := by
  obtain ⟨⟨i,c⟩,rfl⟩ := w.surjective x
  rw [triangle_deg]

lemma four_degree (w : Wiring k n) (y : Twists k n) (x : City k n) :
    (physical w σ y).deg (fun _ => 1) x ≤ 4 :=
  Ports.maximum (ports σ) _ (maximum w) (lift y) x

include σ in
lemma clean_cost (y : Clean w) :
    prices (selected y) (fare half device) = floorCost k n + 3*k*n := by
  rw [selected,(phase_fit σ y).price _ _ (typed σ w)]
  have he : facePrice inner half ordinary = base := by decide
  have hf : facePrice inner half junction = fixedBase + 1 := by decide
  simp only [Fintype.sum_sum_type,device,Sum.elim_inl,Sum.elim_inr,he,hf,sum_const,card_univ,
    joint_card,smul_eq_mul,floorCost]
  ring

end Typical
