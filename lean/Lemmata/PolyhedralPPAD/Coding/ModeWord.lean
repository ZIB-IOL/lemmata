module

public import Lemmata.PolyhedralPPAD.Coding.TensorEnc
public import Lemmata.PolyhedralPPAD.Coding.Rounding

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Modes of a tensor local-law family

Manuscript: proof of `lem:lookup`, first part ("Its symbol at each site of the line has
probability above `1/2 − ξ` … The site modes therefore form a tensor code word"), with exact
constraints (`ξ = 0`).

* `unif_eq`: the iterated product measure is uniform.
* `QT_unc`: for `p ∈ QT F k n`, `Δ₁ⁿ · u_i(p) ≤ ū(p)` at every site (`thm:mfd` with
  `QT_distConst`).
* `mode_mem_TC`: if every site of `p ∈ QT F k n` has uncertainty `η` with `2η < Δ₁`, then any
  selection of site modes is a word of the tensor code `TC k n`. On each axis line the line law
  is pushed forward to the Reed–Solomon words and `lem:round` is applied on the line.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma unif_eq : ∀ (n : ℕ) (i : Sites F n), unif F n i = 1 / Fintype.card (Sites F n)
  | 0, _ => by show (1 : ℝ) = 1 / Fintype.card Unit; simp
  | n + 1, i => by
    show unif F n i.1 * (1 / Fintype.card F) = 1 / Fintype.card (Sites F n × F)
    rw [unif_eq n, Fintype.card_prod, Nat.cast_mul]; field_simp

/-- `thm:mfd` for the tensor Reed–Solomon local-law polytope. -/
theorem QT_unc {k : ℕ} (hk : 0 < k) (hkq : k ≤ Fintype.card F + 1) (n : ℕ)
    {p : Fam (Sites F n) F} (hp : p ∈ QT F k n) (i : Sites F n) :
    (1 - ((k : ℝ) - 1) / Fintype.card F) ^ n * unc (p i) ≤
      avg (unif F n) fun j => unc (p j) :=
  (mfd_forward (QT_diffClosed hk n) (QT_distConst hk hkq n)).1 p hp i

/-- Push-forward of a law along a map. -/
def push {K W : Type} [Fintype K] [DecidableEq W] (lam : K → ℝ) (g : K → W) : W → ℝ :=
  fun w => ∑ k, if g k = w then lam k else 0

lemma imageProb_push {K W A : Type} [Fintype K] [Fintype W] [DecidableEq W] [DecidableEq A]
    (lam : K → ℝ) (g : K → W) (f : W → A) (a : A) :
    imageProb (push lam g) f a = imageProb lam (f ∘ g) a := by
  unfold imageProb push
  have h : ∀ w, (if f w = a then ∑ k, (if g k = w then lam k else 0) else 0) =
      ∑ k, (if g k = w then (if f w = a then lam k else 0) else 0) := fun w => by
    by_cases h : f w = a <;> simp [h]
  rw [sum_congr rfl fun w _ => h w, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq]
  simp [Function.comp]

lemma isProb_push {K W : Type} [Fintype K] [Fintype W] [DecidableEq W] {lam : K → ℝ}
    (hl : IsProb lam) (g : K → W) : IsProb (push lam g) := by
  refine ⟨fun w => sum_nonneg fun k _ => by split_ifs <;> simp [hl.1 k], ?_⟩
  unfold push
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  exact hl.2

/-- **The modes form a tensor-code word.** -/
theorem mode_mem_TC {k : ℕ} {η : ℝ} (hη : 2 * η < 1 - ((k : ℝ) - 1) / Fintype.card F) :
    ∀ (n : ℕ) {p : Fam (Sites F n) F}, p ∈ QT F k n → (∀ i, unc (p i) ≤ η) →
      ∀ {m : Sites F n → F}, (∀ i a, p i a ≤ p i (m i)) → m ∈ TC k n
  | 0, _, _, _, _, _ => trivial
  | n + 1, p, hp, hu, m, hm => by
    refine ⟨fun y => mode_mem_TC hη n (hp.1 y) (fun i => hu (i, y)) (fun i a => hm (i, y) a),
      fun x => ?_⟩
    classical
    obtain ⟨K, _, lam, w, hl0, hl1, hw, heq⟩ := hp.2 x
    let W := {f : F → F // f ∈ rsCode k}
    let g : K → W := fun c => ⟨w c, hw c⟩
    have hpx : ∀ y a, p (x, y) a = ∑ c, lam c * (if a = w c y then 1 else 0) := fun y a => by
      have := congrFun (congrFun heq y) a
      rw [mix_apply] at this; exact this
    have hprob : ∀ y, IsProb (p (x, y)) := fun y =>
      hull_isProb (C := rsCode k) (hp.2 x) y
    obtain ⟨f, hf⟩ := scope_rounding (I := F) (S := F) (W := W) (fun y => p (x, y)) hprob
      (fun y => hu (x, y)) hη (fun f y => f.1 y) univ (fun _ => 1 / Fintype.card F)
      (fun _ => by positivity) (by simp [Fintype.card_ne_zero]) (fun i hi => absurd (mem_univ i) hi)
      (push lam g) (isProb_push ⟨hl0, hl1⟩ g)
      (fun y _ a => by
        rw [imageProb_push, hpx]
        unfold imageProb
        refine sum_congr rfl fun c _ => ?_
        simp only [Function.comp, g]
        by_cases h : w c y = a
        · rw [if_pos h, if_pos h.symm, mul_one]
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero])
      (fun f f' => by
        by_cases hff : f = f'
        · subst hff; simp [diff]
        · have hne : f.1 - f'.1 ≠ 0 := fun h => hff (Subtype.ext (sub_eq_zero.1 h))
          have := rs_wt (rs_sub f.2 f'.2) hne
          unfold wt avg at this
          simp only [diff, if_neg hff, mul_one]
          refine this.trans (le_of_eq (sum_congr rfl fun y _ => ?_))
          simp only [Pi.sub_apply, sub_eq_zero])
      (fun y => m (x, y)) (fun y a => hm (x, y) a)
    have : (fun y => m (x, y)) = f.1 := funext fun y => (hf y (mem_univ y)).symm
    rw [this]; exact f.2

end Lemmata.PolyhedralPPAD.Coding
