module

public import Lemmata.TspBounds.Weave.Layout

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A small nonnegative average can exclude the bad set on the
entire translate of a linearly independent code. The key type and
weight function are arbitrary. -/
noncomputable section
namespace TspKit
open Finset TspCount FixedHost.Rank
open scoped BigOperators
open Weave (Name name_card embed)
variable {I : Type} [Fintype I] [DecidableEq I] {L n d : ℕ}

theorem codes (hn : 0 < n) (hi : Fintype.card I = L*n)
    (hd : multiplier L*d ≤ n) (hd' : d ≤ n) :
    ∃ S : I → Finset (Name n), IndependentTo S (2*d) := by
  let Ω := Port I → Equiv.Perm (Fin n)
  let a : Fin n := ⟨0,hn⟩
  let w (σ : Ω) (z : Port I) := embed z.2 (σ z a)
  have he : Exposes n w := by
    let e : Port I ↪ Port I × Fin n :=
      ⟨fun z => (z,a),fun _ _ h => congrArg Prod.fst h⟩
    exact (TspCount.independent
      (w := fun (z : Port I) (π : Equiv.Perm (Fin n)) i => embed z.2 (π i))
      (fun z => TspCount.perm hn (Fintype.card_fin n).ge (embed z.2))).map e
  have hs : ∀ σ, Separate (w σ) := fun _ _ _ _ h => congrArg Prod.fst h
  obtain ⟨σ,_,h,_⟩ := TspCount.supply he hn hi (name_card n) hd hd' hs
    (fun _ => 0) (by simp) (by norm_num) 0
  exact ⟨labels (w σ),h⟩

theorem hard_translate (S : I → Finset (Name n)) (hs : IndependentTo S (2*d))
    (Z : Cube I → ℝ) (hz : ∀ x, 0 ≤ Z x) {B : ℝ} (h : 2^(3*n)*(𝔼 x, Z x) < B) :
    ∃ φ : Cube (Name n) → Cube I, UniformTo φ (2*d) ∧ ∀ x, Z (φ x) < B := by
  have he (v) : (𝔼 t, Z (translate S t v)) = 𝔼 t, Z t :=
    Fintype.expect_equiv (TspWeighted.shiftBy (evaluate S v)) _ _ (fun _ => rfl)
  have hh : (𝔼 t, ∑ v, Z (translate S t v)) < B := by
    rw [expect_sum_comm]
    simp only [he,sum_const,card_univ,nsmul_eq_mul,Cube,Fintype.card_fun,name_card,
      Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact h
  obtain ⟨t,ht⟩ := have_small hh
  exact ⟨translate S t,translate_uniform hs t,fun x =>
    lt_of_le_of_lt (single_le_sum (f := fun a => Z (translate S t a))
      (fun _ _ => hz _) (mem_univ x)) ht⟩

end TspKit
