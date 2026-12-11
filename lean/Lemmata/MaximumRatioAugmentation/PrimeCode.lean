module

public import Lemmata.MaximumRatioAugmentation.Characters
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Prime-indexed code: a block is indexed by the d binary digits of its low
coordinate. Two distinct affine maps can agree on at most one block. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset Lemmata.MaximumRatioAugmentation.Walsh

/-- The existence witness used by the exposed least-prime definition. -/
theorem prime_exists (m : ℕ) : ∃ p, p.Prime ∧ 15*m^2 < p^2 := by
  obtain ⟨p,h,pprime⟩ := Nat.exists_infinite_primes (15*m^2+2)
  exact ⟨p,pprime,by nlinarith [Nat.le_mul_self p]⟩
noncomputable def prime (m : ℕ) := Nat.find (prime_exists m)
def width (m : ℕ) := 15*m^2
noncomputable def digits (m : ℕ) := Nat.clog 2 (prime m)

lemma prime_spec (m : ℕ) : (prime m).Prime ∧ width m < (prime m)^2 := Nat.find_spec (prime_exists m)
lemma prime_min {m p} (hp : p.Prime) (hw : 15*m^2 < p^2) : prime m ≤ p := Nat.find_min' _ ⟨hp,hw⟩

/-- The gap actually needed in (3.c), including the tight finite m=16 case. -/
theorem far_cap {m : ℕ} (hm : 12≤m) : 2*2^(digits m+2) + 16*m ≤ 5*m^2 := by
  have bound {p d : ℕ} (hp : p.Prime) (hw : 15*m^2<p^2) (hd : p≤2^d) : digits m ≤ d :=
    Nat.clog_le_of_le_pow ((prime_min hp hw).trans hd)
  by_cases h : m≤15
  · have hh := bound (p:=61) (d:=6) (by norm_num) (by nlinarith [Nat.mul_self_le_mul_self h]) (by decide)
    have he := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.add_le_add_right hh 2)
    norm_num at he; nlinarith [Nat.mul_self_le_mul_self hm, Nat.mul_le_mul_right 16 h]
  by_cases h' : m≤31
  · have hh := bound (p:=127) (d:=7) (by norm_num) (by nlinarith [Nat.mul_self_le_mul_self h']) (by decide)
    have he := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.add_le_add_right hh 2)
    norm_num at he
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 16≤m by omega)
    rw [hk] at he ⊢; nlinarith
  obtain ⟨p,hp3,hp1,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (4*m) (by omega)
  have hmin := prime_min hp3 (show 15*m^2<p^2 by nlinarith [Nat.mul_self_lt_mul_self hp1])
  have hdpos : 0 < digits m := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using (prime_spec m).1.one_lt)
  have hlt : 2^(digits m-1)<prime m := Nat.pow_lt_of_lt_clog (by omega : digits m-1 < digits m)
  have he : 2^(digits m+2)≤64*m := by
    rw [show digits m+2=(digits m-1)+3 by omega,pow_add]; norm_num; omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 32≤m by omega)
  rw [hk] at he ⊢; nlinarith

/-- Actual ordered binary expansion of the low-coordinate index. -/
noncomputable def bitsEquiv (d : ℕ) : Fin (2^d) ≃ Vertex d :=
  Equiv.ofBijective (fun i => binary d i.val) (by
    have hinj : Function.Injective (fun i : Fin (2^d) => binary d i.val) := by
      intro i j h
      have hh := congrArg (objective (fun k : Fin d => (2:ℤ)^k.val)) h
      simp only [binary_objective d _ i.isLt,binary_objective d _ j.isLt] at hh
      exact Fin.ext (by exact_mod_cast hh)
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,by simp [Vertex]⟩)

/-- Values of the two affine polynomials written in the manuscript. -/
def affine (p i u : ℕ) : ℕ := (i/p + (i%p)*u)%p

lemma affine_collision_unique {p i j u v : ℕ} (hp : p.Prime) (hi : i<p^2) (hj : j<p^2)
    (hne : i≠j) (hu : u<p) (hv : v<p)
    (h1 : affine p i u=affine p j u) (h2 : affine p i v=affine p j v) : u=v := by
  letI : Fact p.Prime := ⟨hp⟩
  have castEq (a b : ℕ) (h : a%p=b%p) : (a : ZMod p) = b := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have lift (x y : ℕ) (hx:x<p) (hy:y<p) (h : (x:ZMod p)=y) : x=y := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using he
  have castRow (k : ℕ) (h : affine p i k=affine p j k) :
      (i/p:ℕ)+(i%p:ℕ)*(k:ZMod p) = (j/p:ℕ)+(j%p:ℕ)*(k:ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_mul] using castEq _ _ h
  have e1 := castRow u h1; have e2 := castRow v h2
  have z : ((i%p:ℕ)-(j%p:ℕ):ZMod p)*((u:ZMod p)-v)=0 := by linear_combination e1-e2
  rcases mul_eq_zero.mp z with he|he
  · have hb := sub_eq_zero.mp he
    have ha : ((i/p:ℕ):ZMod p) = (j/p:ℕ) := by rw [hb] at e1; exact add_right_cancel e1
    have hh := lift _ _ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hi))
      ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hj)) ha
    have hh' := lift _ _ (Nat.mod_lt i hp.pos) (Nat.mod_lt j hp.pos) hb
    exact (hne (by have := Nat.div_add_mod i p; have := Nat.div_add_mod j p; grind)).elim
  · exact lift _ _ hu hv (sub_eq_zero.mp he)

noncomputable def term (d a b l : ℕ) : ℤ :=
  character (xor (binary d a) (binary d b)) (binary d l)

lemma term_abs (d a b l : ℕ) : |term d a b l|=1 := by
  rcases character_cases (xor (binary d a) (binary d b)) (binary d l) with h|h <;> simp [term,h]

lemma balanced_block {d a b : ℕ} (ha : a<2^d) (hb : b<2^d) (hne : a≠b) :
    ∑ l ∈ range (2^d), term d a b l = 0 := by
  have hne' : binary d a ≠ binary d b := by
    intro h
    have := (bitsEquiv d).injective (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) h
    exact hne (congrArg Fin.val this)
  rw [← Fin.sum_univ_eq_sum_range]
  exact ((bitsEquiv d).sum_comp (character (xor (binary d a) (binary d b)))).trans
    (character_sum_zero _ ((xor_eq_zero_iff _ _).not.mpr hne'))

end Lemmata.MaximumRatioAugmentation.Arithmetic
