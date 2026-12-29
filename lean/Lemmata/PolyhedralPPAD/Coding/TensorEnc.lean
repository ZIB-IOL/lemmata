module

public import Lemmata.PolyhedralPPAD.Coding.ReedSolomon
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The tensor Reed–Solomon encoding

Manuscript: Section 5.2 ("The encoding").

Fix `k` distinct points `lam : Fin k → F` (the set `Λ`). An array `a` on `Λⁿ`
(`Sites (Fin k) n`) is interpolated one axis at a time by the Lagrange basis of `Λ`
(`enc`). `TC k n` is the tensor code: the words on `Fⁿ` (`Sites F n`) whose restriction to
every axis line has degree `< k`.

* `enc_emb`: `enc a` agrees with `a` on `Λⁿ`.
* `enc_mem`: `enc a ∈ TC k n`; `enc` is linear (`enc_sub`).
* `TC_uniq`: a word of `TC k n` is determined by its values on `Λⁿ`.
* `word_mem_QT`: the point-mass family of a word of `TC k n` lies in `QT F k n`.
* `enc_agree`: for distinct arrays, `Pr_i[enc a i = enc a' i] ≤ 1 − Δ₁ⁿ`.
-/

open Finset Polynomial

namespace Lemmata.PolyhedralPPAD.Coding

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma rs_add {k : ℕ} {f g : F → F} (hf : f ∈ rsCode k) (hg : g ∈ rsCode k) :
    f + g ∈ rsCode k := by
  obtain ⟨P, hP, hf⟩ := hf; obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨P + Q, (natDegree_add_le _ _).trans_lt (max_lt hP hQ), fun x => by simp [hf, hg]⟩

lemma rs_smul' {k : ℕ} {f : F → F} (hf : f ∈ rsCode k) (t : F) :
    (fun x => t * f x) ∈ rsCode k := by
  obtain ⟨P, hP, hf⟩ := hf
  exact ⟨C t * P, (natDegree_C_mul_le _ _).trans_lt hP, fun x => by simp [hf]⟩

/-- The tensor code: all axis lines have degree `< k`. -/
def TC (k : ℕ) : (n : ℕ) → Set (Sites F n → F)
  | 0 => Set.univ
  | n + 1 => {w | (∀ y, (fun x => w (x, y)) ∈ TC k n) ∧ ∀ x, (fun y => w (x, y)) ∈ rsCode k}

lemma TC_zero {k : ℕ} (hk : 0 < k) : ∀ n, (0 : Sites F n → F) ∈ TC k n
  | 0 => trivial
  | n + 1 => ⟨fun _ => TC_zero hk n, fun _ => rs_zero hk⟩

lemma TC_add {k : ℕ} : ∀ {n} {w w' : Sites F n → F}, w ∈ TC k n → w' ∈ TC k n →
    w + w' ∈ TC k n
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, h, h' => ⟨fun y => TC_add (h.1 y) (h'.1 y), fun x => rs_add (h.2 x) (h'.2 x)⟩

lemma TC_smul {k : ℕ} : ∀ {n} {w : Sites F n → F} (t : F), w ∈ TC k n →
    (fun x => t * w x) ∈ TC k n
  | 0, _, _, _ => trivial
  | _ + 1, _, t, h => ⟨fun y => TC_smul t (h.1 y), fun x => rs_smul' (h.2 x) t⟩

lemma TC_sub {k : ℕ} {n} {w w' : Sites F n → F} (h : w ∈ TC k n) (h' : w' ∈ TC k n) :
    w - w' ∈ TC k n := by
  have := TC_add h (TC_smul (-1) h')
  convert this using 1; funext x; simp [sub_eq_add_neg]

lemma TC_sum {k : ℕ} (hk : 0 < k) {n : ℕ} {ι : Type} (s : Finset ι) (w : ι → Sites F n → F)
    (h : ∀ i, w i ∈ TC k n) : (fun x => ∑ i ∈ s, w i x) ∈ TC k n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact TC_zero hk n
  | insert a s ha ih =>
    have := TC_add (h a) ih
    convert this using 1; funext x; simp [sum_insert ha]

variable {k : ℕ} (lam : Fin k → F)

/-- The points `Λⁿ` inside `Fⁿ`. -/
def emb : (n : ℕ) → Sites (Fin k) n → Sites F n
  | 0 => fun _ => ()
  | n + 1 => fun zi => (emb n zi.1, lam zi.2)

/-- The Lagrange basis polynomial of `Λ` at index `i`. -/
noncomputable def Lb (i : Fin k) : F[X] := Lagrange.basis univ lam i

/-- Interpolation of an array on `Λⁿ`, one axis at a time. -/
noncomputable def enc : (n : ℕ) → (Sites (Fin k) n → F) → Sites F n → F
  | 0 => fun a _ => a ()
  | n + 1 => fun a xy => ∑ i : Fin k, (Lb lam i).eval xy.2 * enc n (fun z => a (z, i)) xy.1

variable {lam}

lemma Lb_eval (hlam : Function.Injective lam) (i j : Fin k) :
    (Lb lam i).eval (lam j) = if i = j then 1 else 0 := by
  have hinj : Set.InjOn lam (univ : Finset (Fin k)) := fun a _ b _ h => hlam h
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self hinj (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

lemma Lb_natDegree (hlam : Function.Injective lam) (hk : 0 < k) (i : Fin k) :
    (Lb lam i).natDegree < k := by
  have hinj : Set.InjOn lam (univ : Finset (Fin k)) := fun a _ b _ h => hlam h
  unfold Lb; rw [Lagrange.natDegree_basis hinj (mem_univ _)]; simp; omega

/-- `enc a` agrees with `a` on `Λⁿ`. -/
theorem enc_emb (hlam : Function.Injective lam) :
    ∀ (n : ℕ) (a : Sites (Fin k) n → F) (z : Sites (Fin k) n), enc lam n a (emb lam n z) = a z
  | 0, a, z => rfl
  | n + 1, a, (z, j) => by
    show ∑ i : Fin k, (Lb lam i).eval (lam j) * enc lam n (fun z => a (z, i)) (emb lam n z) =
      a (z, j)
    simp only [Lb_eval hlam, enc_emb hlam n, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      if_true]

/-- `enc a` is a word of the tensor code. -/
theorem enc_mem (hlam : Function.Injective lam) (hk : 0 < k) :
    ∀ (n : ℕ) (a : Sites (Fin k) n → F), enc lam n a ∈ TC k n
  | 0, _ => trivial
  | n + 1, a => by
    refine ⟨fun y => ?_, fun x => ?_⟩
    · exact TC_sum hk univ (fun i x => (Lb lam i).eval y * enc lam n (fun z => a (z, i)) x)
        fun i => TC_smul _ (enc_mem hlam hk n _)
    · refine ⟨∑ i : Fin k, C (enc lam n (fun z => a (z, i)) x) * Lb lam i, ?_, fun y => ?_⟩
      · refine (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun i _ => ?_).trans_lt
          (by omega)
        refine (natDegree_C_mul_le _ _).trans ?_
        have := Lb_natDegree hlam hk i; omega
      · show ∑ i : Fin k, (Lb lam i).eval y * enc lam n (fun z => a (z, i)) x = _
        rw [eval_finset_sum]
        exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, mul_comm]

lemma enc_sub : ∀ (n : ℕ) (a a' : Sites (Fin k) n → F),
    enc lam n (a - a') = enc lam n a - enc lam n a'
  | 0, _, _ => rfl
  | n + 1, a, a' => by
    funext xy
    show ∑ i : Fin k, (Lb lam i).eval xy.2 * enc lam n (fun z => (a - a') (z, i)) xy.1 =
      (∑ i : Fin k, (Lb lam i).eval xy.2 * enc lam n (fun z => a (z, i)) xy.1) -
      ∑ i : Fin k, (Lb lam i).eval xy.2 * enc lam n (fun z => a' (z, i)) xy.1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := enc_sub n (fun z => a (z, i)) (fun z => a' (z, i))
    rw [show (fun z => (a - a') (z, i)) = (fun z => a (z, i)) - (fun z => a' (z, i)) from rfl,
      this, Pi.sub_apply, mul_sub]

/-- A word of the tensor code is determined by its values on `Λⁿ`. -/
theorem TC_uniq (hlam : Function.Injective lam) :
    ∀ (n : ℕ) {w w' : Sites F n → F}, w ∈ TC k n → w' ∈ TC k n →
      (∀ z, w (emb lam n z) = w' (emb lam n z)) → w = w'
  | 0, w, w', _, _, h => funext fun x => by cases x; exact h ()
  | n + 1, w, w', hw, hw', h => by
    have hslice : ∀ i : Fin k, (fun x => w (x, lam i)) = (fun x => w' (x, lam i)) := fun i =>
      TC_uniq hlam n (hw.1 _) (hw'.1 _) fun z => h (z, i)
    funext xy
    obtain ⟨x, y⟩ := xy
    obtain ⟨P, hP, hPw⟩ := hw.2 x
    obtain ⟨Q, hQ, hQw⟩ := hw'.2 x
    have hPQ : P = Q := by
      refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image lam) ?_ fun t ht => ?_
      · rw [card_image_of_injective _ hlam, card_univ, Fintype.card_fin]
        refine (degree_sub_le _ _).trans_lt ?_
        refine max_lt ((degree_le_natDegree).trans_lt ?_) ((degree_le_natDegree).trans_lt ?_)
        · exact_mod_cast hP
        · exact_mod_cast hQ
      · obtain ⟨i, -, rfl⟩ := mem_image.1 ht
        exact (hPw (lam i)).symm.trans ((congrFun (hslice i) x).trans (hQw (lam i)))
    exact (hPw y).trans (hPQ ▸ (hQw y).symm)

/-- The point-mass family of a word of the tensor code lies in `QT F k n`. -/
theorem word_mem_QT : ∀ (n : ℕ) {w : Sites F n → F}, w ∈ TC k n → word w ∈ QT F k n
  | 0, w, _ => fun i => ⟨fun a => by simp only [word]; split_ifs <;> norm_num, by simp [word]⟩
  | n + 1, w, hw => by
    refine ⟨fun b => word_mem_QT n (hw.1 b), fun a => ?_⟩
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => fun y => w (a, y), fun _ => zero_le_one,
      by simp, fun _ => hw.2 a, ?_⟩
    funext y s; simp [word]

lemma unif_sum : ∀ n : ℕ, ∑ i, unif F n i = 1
  | 0 => by show ∑ _i : Unit, (1 : ℝ) = 1; simp
  | n + 1 => by
    have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    show ∑ i : Sites F n × F, unif F n i.1 * (1 / Fintype.card F) = 1
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    simp_rw [show ∀ x, (Fintype.card F : ℝ) * (unif F n x * (1 / Fintype.card F)) = unif F n x
      from fun x => by field_simp]
    exact unif_sum n

/-- **Distance of the encoding.** For distinct arrays the encodings agree on a fraction at most
`1 − Δ₁ⁿ` of the sites. -/
theorem enc_agree (hlam : Function.Injective lam) (hk : 0 < k) (hkq : k ≤ Fintype.card F + 1)
    (n : ℕ) {a a' : Sites (Fin k) n → F} (hne : a ≠ a') :
    avg (unif F n) (fun i => if enc lam n a i = enc lam n a' i then 1 else 0) ≤
      1 - (1 - ((k : ℝ) - 1) / Fintype.card F) ^ n := by
  set w := enc lam n a - enc lam n a'
  have hw : w ∈ TC k n := TC_sub (enc_mem hlam hk n a) (enc_mem hlam hk n a')
  obtain ⟨z, hz⟩ : ∃ z, a z ≠ a' z := by by_contra h; push Not at h; exact hne (funext h)
  have hwz : w (emb lam n z) ≠ 0 := by
    simp only [w, Pi.sub_apply, enc_emb hlam, sub_ne_zero]; exact hz
  have hD := QT_distConst (F := F) hk hkq n (word w) (word_mem_QT n hw) (emb lam n z)
  have hdz : ∀ i, dz (word w i) = if w i = 0 then 0 else 1 := fun i => by
    unfold dz word
    rcases eq_or_ne (w i) 0 with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hdz, if_neg hwz, mul_one] at hD
  simp only [hdz] at hD
  have hsplit : avg (unif F n) (fun i => if enc lam n a i = enc lam n a' i then 1 else 0) +
      avg (unif F n) (fun i => if w i = 0 then 0 else 1) = 1 := by
    unfold avg
    rw [← sum_add_distrib]
    conv_rhs => rw [← unif_sum (F := F) n]
    refine sum_congr rfl fun i _ => ?_
    show _ + unif F n i * (if (enc lam n a - enc lam n a') i = 0 then 0 else 1) = _
    simp only [Pi.sub_apply, sub_eq_zero]
    split_ifs <;> ring
  linarith

end Lemmata.PolyhedralPPAD.Coding
