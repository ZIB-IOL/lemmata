module

public import Lemmata.PolyhedralPPAD.Complexity.ProgE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The gain matrix entry by entry

`Rq r x` is `2 wt_r` times the coefficient of `x` in the direction `D r`
(plus its constant on the pin). The directions are affine maps of the field program applied to
the slot and scalar forms. Every slot form is `c · a(v) + k` for one variable `v` (or a
constant), and every coefficient of an affine map is a sum over the slots and scalars
(`lin_fst`, `lin_snd`). This file describes the slot and scalar forms by explicit data
(`Sl_fst`, `Sl_snd`, `Ts_fst`, `Ts_snd`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.GainE

open Lookup Coding LG Logical Field Compiler Asm

/-! ### Coefficients of an affine map -/

section Lin

variable {X : Type} [Fintype X] {m N nSc : ℕ}

lemma fst_sum {ι : Type} (s : Finset ι) (f : ι → LF X) (x : X) :
    (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := by
  rw [Prod.fst_sum, Finset.sum_apply]

lemma snd_sum {ι : Type} (s : Finset ι) (f : ι → LF X) : (∑ i ∈ s, f i).2 = ∑ i ∈ s, (f i).2 :=
  Prod.snd_sum

/-- **The coefficient of `x` in an affine map of forms.** -/
theorem lin_fst (A : Aff m N nSc) (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X) (i : Fin m)
    (x : X) : (A.lin S T i).1 x = ∑ s, A.pt s * (S s i).1 x +
      ∑ s, A.av s * ((m : ℚ)⁻¹ * ∑ i', (S s i').1 x) + ∑ k, A.sc k * (T k).1 x := by
  simp only [Aff.lin, Prod.fst_add, Pi.add_apply, fst_sum, Prod.smul_fst, Pi.smul_apply,
    smul_eq_mul, LF.cst, Pi.zero_apply, add_zero]

/-- **The constant of an affine map of forms.** -/
theorem lin_snd (A : Aff m N nSc) (S : Fin N → Fin m → LF X) (T : Fin nSc → LF X) (i : Fin m) :
    (A.lin S T i).2 = ∑ s, A.pt s * (S s i).2 +
      ∑ s, A.av s * ((m : ℚ)⁻¹ * ∑ i', (S s i').2) + ∑ k, A.sc k * (T k).2 + A.cst i := by
  simp only [Aff.lin, Prod.snd_add, snd_sum, Prod.smul_snd, smul_eq_mul, LF.cst]

end Lin

/-! ### The slot and scalar forms -/

section Slots

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (nF : ℕ)

/-- The variable of input slot `s` at position `i` (`none`: a constant slot). -/
noncomputable def vSu (s : Fin NIN) (i : Fin 𝔈.m) : Option (XV 𝔈 nF) :=
  ![some (xv i), some (yv i), some (lk 𝔈 nF false (Enc.vO (Sum.inl (0, i)) true)),
    some (lk 𝔈 nF false (Enc.vO (Sum.inl (1, i)) true)),
    some (lk 𝔈 nF false (Enc.vO (Sum.inl (2, i)) true)),
    some (lk 𝔈 nF true (Enc.vO (Sum.inl (0, i)) true)),
    some (lk 𝔈 nF true (Enc.vO (Sum.inl (1, i)) true)),
    some (lk 𝔈 nF true (Enc.vO (Sum.inl (2, i)) true)), none, none] s

/-- The coefficient of input slot `s`. -/
def cSu : Fin NIN → ℚ := ![4, 4, 2, 2, 2, 2, 2, 2, 0, 0]

/-- The constant of input slot `s` at position `i`, with code words `c₁`, `c₂`. -/
noncomputable def kSu (c₁ c₂ : Fin 𝔈.m → ℝ) (s : Fin NIN) (i : Fin 𝔈.m) : ℚ :=
  ![-2, -2, -1, -1, -1, -1, -1, -1, sq (c₁ i), sq (c₂ i)] s

variable {𝔈 nF}

lemma atom_fst [DecidableEq (XV 𝔈 nF)] (v x : XV 𝔈 nF) (c k : ℚ) :
    (LF.atom v c k).1 x = if some v = some x then c else 0 := by
  simp only [LF.atom, Option.some.injEq]
  by_cases h : x = v
  · subst h; simp
  · simp [h, Ne.symm h]

theorem Su_fst (c₁ c₂ : Fin 𝔈.m → ℝ) (s : Fin NIN) (i : Fin 𝔈.m) (x : XV 𝔈 nF) :
    (Su nF c₁ c₂ s i).1 x = if vSu 𝔈 nF s i = some x then cSu s else 0 := by
  fin_cases s
  all_goals first
    | exact atom_fst _ x _ _
    | (show (0 : XV 𝔈 nF → ℚ) x = if (none : Option (XV 𝔈 nF)) = some x then 0 else 0
       simp)

theorem Su_snd (c₁ c₂ : Fin 𝔈.m → ℝ) (s : Fin NIN) (i : Fin 𝔈.m) :
    (Su nF c₁ c₂ s i).2 = kSu 𝔈 c₁ c₂ s i := by
  fin_cases s <;> rfl

variable (𝔈 nF) in
/-- The variable of scalar `k`. -/
noncomputable def vT (k : Fin NSC) : XV 𝔈 nF :=
  ![lk 𝔈 nF false (Enc.vO (Sum.inr true) true), lk 𝔈 nF false (Enc.vO (Sum.inr false) true),
    lk 𝔈 nF true (Enc.vO (Sum.inr true) true), lk 𝔈 nF true (Enc.vO (Sum.inr false) true), tv] k

/-- The coefficient of scalar `k`. -/
def cT : Fin NSC → ℚ := ![1, 1, 1, 1, 4]
/-- The constant of scalar `k`. -/
def kT : Fin NSC → ℚ := ![0, 0, 0, 0, -2]

theorem Ts_fst (k : Fin NSC) (x : XV 𝔈 nF) :
    (Ts 𝔈 nF k).1 x = if some (vT 𝔈 nF k) = some x then cT k else 0 := by
  fin_cases k <;> exact atom_fst _ x _ _

theorem Ts_snd (k : Fin NSC) : (Ts 𝔈 nF k).2 = kT k := by
  fin_cases k <;> rfl

end Slots

/-! ### All slots -/

section AllSlots

variable {Γ : LocalGraph} (𝔈 : Enc Γ) (P : Prog 𝔈.m NIN NSC 3) {vs : Γ.Label} (H : Γ.Recip vs)

variable {𝔈} in
/-- The variable of slot `s` at position `i`. -/
noncomputable def vS {nF : ℕ} (s : Fin (NIN + nF)) (i : Fin 𝔈.m) : Option (XV 𝔈 nF) :=
  if h : s.val < NIN then vSu 𝔈 nF ⟨s, h⟩ i
  else some (uv ⟨s.val - NIN, by have := s.isLt; omega⟩ i)

/-- The coefficient of slot `s`. -/
def cS (s : ℕ) : ℚ := if h : s < NIN then cSu ⟨s, h⟩ else 2

/-- The constant of slot `s` at position `i`. -/
noncomputable def kS (c₁ c₂ : Fin 𝔈.m → ℝ) (s : ℕ) (i : Fin 𝔈.m) : ℚ :=
  if h : s < NIN then kSu 𝔈 c₁ c₂ ⟨s, h⟩ i else -1

theorem Sl_fst (s : Fin (NIN + P.nF)) (i : Fin 𝔈.m) (x : XV 𝔈 P.nF) :
    (Sl 𝔈 P H s i).1 x = if vS s i = some x then cS s else 0 := by
  unfold Sl slotsF
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s
  · rw [Fin.append_left, Su_fst]
    simp only [vS, cS, Fin.val_castAdd, s.isLt, dif_pos]
  · rw [Fin.append_right]
    have hs : ¬ (Fin.natAdd NIN s).val < NIN := by simp
    simp only [vS, cS, hs, dif_neg, not_false_eq_true, SU]
    rw [atom_fst]
    congr 3
    simp

theorem Sl_snd (s : Fin (NIN + P.nF)) (i : Fin 𝔈.m) :
    (Sl 𝔈 P H s i).2 = kS 𝔈 (cvs H) (cws H) s i := by
  unfold Sl slotsF
  refine Fin.addCases (fun s => ?_) (fun s => ?_) s
  · rw [Fin.append_left, Su_snd]
    simp only [kS, Fin.val_castAdd, s.isLt, dif_pos]
  · rw [Fin.append_right]
    have hs : ¬ (Fin.natAdd NIN s).val < NIN := by simp
    simp only [kS, hs, dif_neg, not_false_eq_true, SU, LF.atom]

end AllSlots

end Lemmata.PolyhedralPPAD.GainE
