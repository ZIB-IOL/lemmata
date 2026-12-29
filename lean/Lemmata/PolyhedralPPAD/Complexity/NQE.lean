module

public import Lemmata.PolyhedralPPAD.Complexity.GainN
public import Lemmata.PolyhedralPPAD.Complexity.ProgE
public import Lemmata.PolyhedralPPAD.Complexity.RhsE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integers `N(r,x)` from codes

`nqM m sg₁ sg₂ (rk r) (rk x) = N(r,x)` for the instance of `E` (`nqM_rk`),
where `m = m(E)` and `sg₁`, `sg₂` are the signs of the two source code words (`sq (cvs i)`,
`sq (cws i)`). The kind of `r` is read off its code; the coefficients of the field program are
an absolute integer table (`ptZ`, `avZ`, `scZ`, `csZ`: the table of `progA 1` scaled by `dA`,
`Complexity/ProgE.lean`); the slot and scalar data are the codes `vSC`, `vTZ` and the integers
`cSZ`, `kSZ`, `cTZ`, `kTZ`. Everything is a sum of integer products over `s < NIN + nF`,
`k < NSC` and `i' < m`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.NQE

open Lookup Coding LG Logical Compiler Asm GainE ProgE Ranked
open _root_.Lemmata.PolyhedralPPAD.Field
open Complexity EnumLk AllowE TermE

/-! ### Sums over ranges -/

/-- `Σ_{i < n} f i` as a list sum. -/
def lsum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

lemma lsum_eq (n : ℕ) (f : ℕ → ℤ) : lsum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum, List.range_succ, List.map_append, List.sum_append, ← lsum, ih,
      sum_range_succ]; simp

lemma lsum_cast (n : ℕ) (f : ℕ → ℤ) : (lsum n f : ℚ) = ∑ i : Fin n, (f i : ℚ) := by
  rw [lsum_eq, Fin.sum_univ_eq_sum_range (fun i => (f i : ℚ))]; push_cast; rfl

lemma lsum_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) : lsum n f = lsum n g := by
  rw [lsum_eq, lsum_eq]; exact sum_congr rfl fun i hi => h i (mem_range.1 hi)

/-! ### Codes of the variables -/

def xvC (i : ℕ) : List ℕ := [0, 0, i]
def yvC (i : ℕ) : List ℕ := [0, 1, 0, i]
def tvC : List ℕ := [0, 1, 1]
def uvC (j i : ℕ) : List ℕ := 1 :: 0 :: Enum.pc [j] [i]
def lkC (b : Bool) (yc : List ℕ) : List ℕ := if b then 1 :: 1 :: 1 :: 0 :: yc else 1 :: 1 :: 0 :: yc
def gpC : List ℕ := [1, 1, 1, 1]
/-- The code of `vO (inl (k, i)) true`. -/
def oC (k i : ℕ) : List ℕ := vOC (0 :: Enum.pc [k] [i]) 1

/-- The code of the variable of slot `s` at position `i` (`[]`: a constant slot). -/
def vSC (s i : ℕ) : List ℕ :=
  if s = 0 then xvC i else if s = 1 then yvC i else if s < 5 then lkC false (oC (s - 2) i)
  else if s < 8 then lkC true (oC (s - 5) i) else if s < 10 then [] else uvC (s - 10) i

/-- The code of the variable of scalar `k`. -/
def vTZ (k : ℕ) : List ℕ :=
  if k = 0 then lkC false (vOC [1, 1] 1) else if k = 1 then lkC false (vOC [1, 0] 1)
  else if k = 2 then lkC true (vOC [1, 1] 1) else if k = 3 then lkC true (vOC [1, 0] 1) else tvC

/-- The coefficient of slot `s`. -/
def cSZ (s : ℕ) : ℤ := if s < 2 then 4 else if s < 8 then 2 else if s < 10 then 0 else 2
/-- The constant of slot `s` at position `i`, with the code-word signs `sg₁`, `sg₂`. -/
def kSZ (sg₁ sg₂ : List ℤ) (s i : ℕ) : ℤ :=
  if s < 2 then -2 else if s < 8 then -1 else if s = 8 then sg₁.getD i 0
  else if s = 9 then sg₂.getD i 0 else -1
def cTZ (k : ℕ) : ℤ := if k < 4 then 1 else 4
def kTZ (k : ℕ) : ℤ := if k < 4 then 0 else -2

variable (E : EndOfLine)

section Rk

variable {nF : ℕ}

lemma rk_xv (i : Fin (encE E).m) : rk (xv i : XV (encE E) nF) = xvC i := rfl
lemma rk_yv (i : Fin (encE E).m) : rk (yv i : XV (encE E) nF) = yvC i := rfl
lemma rk_tv : rk (tv : XV (encE E) nF) = tvC := rfl
lemma rk_uv (j : Fin nF) (i : Fin (encE E).m) : rk (uv j i : XV (encE E) nF) = uvC j i := rfl
lemma rk_gp : rk (gp : XV (encE E) nF) = gpC := rfl
lemma rk_lk (b : Bool) (y : (encE E).LkV) : rk (lk (encE E) nF b y) = lkC b (rk y) := by
  cases b <;> rfl
lemma rk_vO0 (i : Fin (encE E).m) :
    rk (Enc.vO (Sum.inl (0, i)) true : (encE E).LkV) = oC 0 i := rfl

lemma rk_ne_nil (x : XV (encE E) nF) : rk x ≠ [] := by
  rcases x with (_ | _ | _) | _ <;> simp [rk]

lemma vS_rk (s : Fin (NIN + nF)) (i : Fin (encE E).m) :
    (∃ v, vS s i = some v ∧ rk v = vSC s i) ∨ (vS s i = none ∧ vSC s i = []) := by
  by_cases hs : s.val < NIN
  · have h10 : s.val < 10 := hs
    have hv : vS s i = vSu (encE E) nF ⟨s.val, hs⟩ i := by simp only [vS, hs, dite_true]
    rw [hv]
    generalize ht : (⟨s.val, hs⟩ : Fin NIN) = t
    have hst : s.val = t.val := by rw [← ht]
    rw [hst]
    fin_cases t
    all_goals first
      | (right; exact ⟨rfl, rfl⟩)
      | (left; refine ⟨_, rfl, ?_⟩; first | rfl | (rw [rk_lk]; rfl))
  · left
    refine ⟨uv ⟨s.val - NIN, by have := s.isLt; omega⟩ i, by simp only [vS, hs, dite_false], ?_⟩
    have : ¬ s.val < 10 := hs
    simp only [vSC, rk_uv]
    split_ifs <;> first | omega | rfl

theorem vSC_rk (s : Fin (NIN + nF)) (i : Fin (encE E).m) (x : XV (encE E) nF) :
    vS s i = some x ↔ vSC s i = rk x := by
  rcases vS_rk E s i with ⟨v, hv, hr⟩ | ⟨hv, hr⟩
  · rw [hv, ← hr, Option.some.injEq]
    exact ⟨fun h => h ▸ rfl, fun h => Ranked.inj h⟩
  · rw [hv, hr]
    exact ⟨fun h => (by cases h), fun h => absurd h.symm (rk_ne_nil E x)⟩

theorem vTZ_rk (k : Fin NSC) (x : XV (encE E) nF) :
    some (vT (encE E) nF k) = some x ↔ vTZ k = rk x := by
  have hk : rk (vT (encE E) nF k) = vTZ k := by
    fin_cases k <;> first | rfl | (simp only [vT, Matrix.cons_val]; rw [rk_lk]; rfl)
  rw [Option.some.injEq, ← hk]
  exact ⟨fun h => h ▸ rfl, fun h => Ranked.inj h⟩

theorem cSZ_eq (s : ℕ) : (cSZ s : ℚ) = cS s := by
  unfold cSZ cS
  by_cases h : s < NIN
  · rw [dif_pos h]
    have h10 : s < 10 := h
    interval_cases s <;> rfl
  · rw [dif_neg h]
    have : ¬ s < 10 := h
    simp only [show ¬ s < 2 by omega, show ¬ s < 8 by omega, this, if_false]; norm_num

theorem cTZ_eq (k : Fin NSC) : (cTZ k : ℚ) = cT k := by fin_cases k <;> rfl
theorem kTZ_eq (k : Fin NSC) : (kTZ k : ℚ) = kT k := by fin_cases k <;> rfl

theorem kSZ_eq (c₁ c₂ : Fin (encE E).m → ℝ) (sg₁ sg₂ : List ℤ)
    (h₁ : ∀ i : Fin (encE E).m, (sg₁.getD i 0 : ℚ) = Asm.sq (c₁ i))
    (h₂ : ∀ i : Fin (encE E).m, (sg₂.getD i 0 : ℚ) = Asm.sq (c₂ i)) (s : ℕ) (i : Fin (encE E).m) :
    (kSZ sg₁ sg₂ s i : ℚ) = kS (encE E) c₁ c₂ s i := by
  unfold kSZ kS
  by_cases h : s < NIN
  · rw [dif_pos h]
    have h10 : s < 10 := h
    interval_cases s
    all_goals first | rfl | (simp only [kSu]; first | exact h₁ i | exact h₂ i)
  · rw [dif_neg h]
    have : ¬ s < 10 := h
    simp only [show ¬ s < 2 by omega, show ¬ s < 8 by omega, show s ≠ 8 by omega,
      show s ≠ 9 by omega, if_false]; norm_num

end Rk

/-! ### One entry of an affine map of the field program, from codes -/

/-- `d · entQ`: the integer form of one entry of an affine map with integer tables
`pz, az, sz, cz` (`= d · pt, d · av, d · sc, d · cst`) on the first `N` slots. -/
def entG (m N : ℕ) (pz az sz : ℕ → ℤ) (cz : ℤ) (sg₁ sg₂ : List ℤ) (i : ℕ) (xc : List ℕ) : ℤ :=
  m * lsum N (fun s => pz s * if vSC s i = xc then cSZ s else 0) +
    lsum N (fun s => az s * lsum m (fun i' => if vSC s i' = xc then cSZ s else 0)) +
    m * lsum NSC (fun k => sz k * if vTZ k = xc then cTZ k else 0) +
    if xc = gpC then
      m * lsum N (fun s => pz s * kSZ sg₁ sg₂ s i) +
        lsum N (fun s => az s * lsum m (fun i' => kSZ sg₁ sg₂ s i')) +
        m * lsum NSC (fun k => sz k * kTZ k) + m * cz
    else 0

theorem entG_eq (P : Prog (encE E).m NIN NSC 3) {vs : (graph E).Label} (H : (graph E).Recip vs)
    {N : ℕ} (hN : N ≤ NIN + P.nF) (A : Aff (encE E).m N NSC) (d : ℕ) (pz az sz : ℕ → ℤ) (cz : ℤ)
    (hp : ∀ s : Fin N, (pz s : ℚ) = A.pt s * d) (ha : ∀ s : Fin N, (az s : ℚ) = A.av s * d)
    (hs : ∀ k : Fin NSC, (sz k : ℚ) = A.sc k * d) (hc : ∀ i, (cz : ℚ) = A.cst i * d)
    (sg₁ sg₂ : List ℤ)
    (h₁ : ∀ i : Fin (encE E).m, (sg₁.getD i 0 : ℚ) = Asm.sq (cvs H i))
    (h₂ : ∀ i : Fin (encE E).m, (sg₂.getD i 0 : ℚ) = Asm.sq (cws H i))
    (i : Fin (encE E).m) (x : XV (encE E) P.nF) :
    (entG (encE E).m N pz az sz cz sg₁ sg₂ i (rk x) : ℚ) = d * entQ (encE E) P H hN A i x := by
  have hk := kSZ_eq E (cvs H) (cws H) sg₁ sg₂ h₁ h₂
  have e1 : (lsum N (fun s => pz s * if vSC s i = rk x then cSZ s else 0) : ℚ) =
      d * ∑ s, A.pt s * (if vS (Fin.castLE hN s) i = some x then cS s else 0) := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have := vSC_rk E (Fin.castLE hN s) i x
    simp only [Fin.val_castLE] at this
    rw [if_congr this rfl rfl]
    split_ifs <;> push_cast <;> rw [hp] <;> [rw [cSZ_eq]; skip] <;> ring
  have e2 : (lsum N (fun s => az s * lsum (encE E).m
        (fun i' => if vSC s i' = rk x then cSZ s else 0)) : ℚ) =
      d * ∑ s, A.av s * ∑ i', (if vS (Fin.castLE hN s) i' = some x then cS s else 0) := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hi : ∑ i' : Fin (encE E).m, (((if vSC s i' = rk x then cSZ s else 0 : ℤ)) : ℚ) =
        ∑ i', (if vS (Fin.castLE hN s) i' = some x then cS s else 0) := by
      refine sum_congr rfl fun i' _ => ?_
      have := vSC_rk E (Fin.castLE hN s) i' x
      simp only [Fin.val_castLE] at this
      rw [if_congr this rfl rfl]
      split_ifs <;> push_cast <;> [exact cSZ_eq s; rfl]
    push_cast
    rw [lsum_cast, hi, ha]; ring
  have e3 : (lsum NSC (fun k => sz k * if vTZ k = rk x then cTZ k else 0) : ℚ) =
      d * ∑ k, A.sc k * (if some (vT (encE E) P.nF k) = some x then cT k else 0) := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [if_congr (vTZ_rk E k x) rfl rfl]
    split_ifs <;> push_cast <;> rw [hs] <;> [rw [cTZ_eq]; skip] <;> ring
  have e4 : (lsum N (fun s => pz s * kSZ sg₁ sg₂ s i) : ℚ) =
      d * ∑ s, A.pt s * kS (encE E) (cvs H) (cws H) s i := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    push_cast; rw [hp, hk]; ring
  have e5 : (lsum N (fun s => az s * lsum (encE E).m (fun i' => kSZ sg₁ sg₂ s i')) : ℚ) =
      d * ∑ s, A.av s * ∑ i', kS (encE E) (cvs H) (cws H) s i' := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have hi : ∑ i' : Fin (encE E).m, ((kSZ sg₁ sg₂ s i' : ℤ) : ℚ) =
        ∑ i', kS (encE E) (cvs H) (cws H) s i' :=
      sum_congr rfl fun i' _ => hk s i'
    push_cast
    rw [lsum_cast, hi, ha]; ring
  have e6 : (lsum NSC (fun k => sz k * kTZ k) : ℚ) = d * ∑ k, A.sc k * kT k := by
    rw [lsum_cast, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast; rw [hs, kTZ_eq]; ring
  unfold entG entQ coefQ cstQ
  have hx : (rk x = gpC) ↔ x = gp := by
    rw [← rk_gp E]; exact ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩
  simp only [hx]
  push_cast
  rw [e1, e2, e3]
  split_ifs
  · rw [e4, e5, e6, hc i]; ring
  · ring

/-! ### The table of the field program -/

/-- The number of instructions of the field program (the same at every `m > 0`, `nF_eq`). -/
noncomputable def nF0 : ℕ := (progA 1).nF

/-- `q · dA` as an integer. -/
noncomputable def zq (q : ℚ) : ℤ := (q * dA).num

lemma zq_cast {q : ℚ} (h : QD dA q) : (zq q : ℚ) = q * dA := by
  obtain ⟨z, hz⟩ := h
  unfold zq; rw [hz, Rat.num_intCast]

/-- Row `a` of the table: instruction `a` for `a < nF0`, output `a − nF0` otherwise. -/
noncomputable def shT (a : ℕ) : Shape NSC × ℚ :=
  if a < nF0 then iT 1 a else oT 1 ⟨(a - nF0) % 3, Nat.mod_lt _ (by norm_num)⟩

noncomputable def ptZ (a s : ℕ) : ℤ := zq ((shT a).1.1 s)
noncomputable def avZ (a s : ℕ) : ℤ := zq ((shT a).1.2.1 s)
noncomputable def scZ (a k : ℕ) : ℤ := if h : k < NSC then zq ((shT a).1.2.2 ⟨k, h⟩) else 0
noncomputable def csZ (a : ℕ) : ℤ := zq (shT a).2
/-- The number of slots read by row `a`. -/
noncomputable def nA (a : ℕ) : ℕ := if a < nF0 then NIN + a else NIN + nF0

section Table

variable {m : ℕ} (hm : 0 < m)
include hm

lemma nF_m : (progA m).nF = nF0 := nF_eq hm

lemma shT_inp (j : Fin (progA m).nF) : shT j = iT 1 j := by
  have : j.val < nF0 := nF_m hm ▸ j.isLt
  simp [shT, this]

lemma shT_out (k : Fin 3) : shT (nF0 + k) = oT 1 k := by
  have : (nF0 + k.val - nF0) % 3 = k.val := by rw [Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt k.isLt
  simp only [shT, show ¬ nF0 + k.val < nF0 by omega, if_false]
  congr 1; exact Fin.ext this

lemma nA_inp (j : Fin (progA m).nF) : nA j = NIN + j := by
  have : j.val < nF0 := nF_m hm ▸ j.isLt
  simp [nA, this]

lemma nA_out (k : Fin 3) : nA (nF0 + k) = NIN + (progA m).nF := by
  simp only [nA, show ¬ nF0 + k.val < nF0 by omega, if_false, nF_m hm]

theorem tab_inp (j : Fin (progA m).nF) :
    (∀ s : Fin (NIN + j), (ptZ j s : ℚ) = ((progA m).inp j).pt s * dA) ∧
    (∀ s : Fin (NIN + j), (avZ j s : ℚ) = ((progA m).inp j).av s * dA) ∧
    (∀ k : Fin NSC, (scZ j k : ℚ) = ((progA m).inp j).sc k * dA) ∧
    (∀ i, (csZ j : ℚ) = ((progA m).inp j).cst i * dA) := by
  have hD := (progA_den hm).1 j
  refine ⟨fun s => ?_, fun s => ?_, fun k => ?_, fun i => ?_⟩
  · rw [ptZ, shT_inp hm, ← inp_pt hm j s]; exact zq_cast (hD.1 s).1
  · rw [avZ, shT_inp hm, ← inp_av hm j s]; exact zq_cast (hD.1 s).2
  · rw [scZ, dif_pos k.isLt, shT_inp hm, ← inp_sc hm j k]; exact zq_cast (hD.2.1 k)
  · rw [csZ, shT_inp hm, ← inp_cst hm j i]; exact zq_cast (hD.2.2 i)

theorem tab_out (k : Fin 3) :
    (∀ s : Fin (NIN + (progA m).nF), (ptZ (nF0 + k) s : ℚ) = ((progA m).out k).pt s * dA) ∧
    (∀ s : Fin (NIN + (progA m).nF), (avZ (nF0 + k) s : ℚ) = ((progA m).out k).av s * dA) ∧
    (∀ l : Fin NSC, (scZ (nF0 + k) l : ℚ) = ((progA m).out k).sc l * dA) ∧
    (∀ i, (csZ (nF0 + k) : ℚ) = ((progA m).out k).cst i * dA) := by
  have hD := (progA_den hm).2 k
  refine ⟨fun s => ?_, fun s => ?_, fun l => ?_, fun i => ?_⟩
  · rw [ptZ, shT_out hm, ← out_pt hm k s]; exact zq_cast (hD.1 s).1
  · rw [avZ, shT_out hm, ← out_av hm k s]; exact zq_cast (hD.1 s).2
  · rw [scZ, dif_pos l.isLt, shT_out hm, ← out_sc hm k l]; exact zq_cast (hD.2.1 l)
  · rw [csZ, shT_out hm, ← out_cst hm k i]; exact zq_cast (hD.2.2 i)

end Table

/-! ### `N(r,x)` from codes -/

/-- Row `a` of the table at position `i`, against the code `xc`. -/
noncomputable def entA (m : ℕ) (sg₁ sg₂ : List ℤ) (a i : ℕ) (xc : List ℕ) : ℤ :=
  entG m (nA a) (ptZ a) (avZ a) (scZ a) (csZ a) sg₁ sg₂ i xc

/-- `N(lk b y, x)` from the codes of `y` and `x`. -/
noncomputable def lkZ (m : ℕ) (b : Bool) (yc xc : List ℕ) : ℤ :=
  2 * dA * m * lsum m (fun i => if yc = oC 0 i then
    (if xc = (if b then yvC i else xvC i) then 2 else 0) + (if xc = gpC then -1 else 0) else 0)

/-- **`N(r,x)` from the codes of `r` and `x`.** -/
noncomputable def nqM (m : ℕ) (sg₁ sg₂ : List ℤ) (rc xc : List ℕ) : ℤ :=
  if entry rc 0 = 0 then
    if entry rc 1 = 0 then 2 * entA m sg₁ sg₂ nF0 (entry rc 2) xc
    else if entry rc 2 = 0 then 2 * entA m sg₁ sg₂ (nF0 + 1) (entry rc 3) xc
    else 2 * lsum m (fun i => entA m sg₁ sg₂ (nF0 + 2) i xc)
  else if entry rc 1 = 0 then
    2 * entA m sg₁ sg₂ (entry (pfst (rc.drop 2)) 0) (entry (psnd (rc.drop 2)) 0) xc -
      2 * dA * m * ((if xc = uvC (entry (pfst (rc.drop 2)) 0) (entry (psnd (rc.drop 2)) 0)
        then 2 else 0) + (if xc = gpC then -1 else 0))
  else if entry rc 2 = 0 then lkZ m false (rc.drop 3) xc
  else if entry rc 3 = 0 then lkZ m true (rc.drop 4) xc
  else 0

section Kinds

variable (m : ℕ) (sg₁ sg₂ : List ℤ) (xc : List ℕ)

lemma nqM_xvC (i : ℕ) : nqM m sg₁ sg₂ (xvC i) xc = 2 * entA m sg₁ sg₂ nF0 i xc := by
  simp [nqM, xvC, AllowE.entry]
lemma nqM_yvC (i : ℕ) : nqM m sg₁ sg₂ (yvC i) xc = 2 * entA m sg₁ sg₂ (nF0 + 1) i xc := by
  simp [nqM, yvC, AllowE.entry]
lemma nqM_tvC : nqM m sg₁ sg₂ tvC xc = 2 * lsum m (fun i => entA m sg₁ sg₂ (nF0 + 2) i xc) := by
  simp [nqM, tvC, AllowE.entry]
lemma nqM_uvC (j i : ℕ) : nqM m sg₁ sg₂ (uvC j i) xc = 2 * entA m sg₁ sg₂ j i xc -
    2 * dA * m * ((if xc = uvC j i then 2 else 0) + (if xc = gpC then -1 else 0)) := by
  simp only [nqM, uvC, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, one_ne_zero,
    ↓reduceIte]
  congr
lemma nqM_lkC (b : Bool) (yc : List ℕ) : nqM m sg₁ sg₂ (lkC b yc) xc = lkZ m b yc xc := by
  cases b <;> simp [nqM, lkC, AllowE.entry]
lemma nqM_gpC : nqM m sg₁ sg₂ gpC xc = 0 := by simp [nqM, gpC, AllowE.entry]

end Kinds

lemma rk_iff {X : Type} [Ranked X] (x y : X) : rk x = rk y ↔ x = y :=
  ⟨fun h => Ranked.inj h, fun h => h ▸ rfl⟩

/-- **`N(r,x)` is `nqM` of the codes**, given the signs of the source code words. -/
theorem nqM_rk (sg₁ sg₂ : List ℤ)
    (h₁ : ∀ i : Fin (encE E).m, (sg₁.getD i 0 : ℚ) = Asm.sq (cvs (recip E) i))
    (h₂ : ∀ i : Fin (encE E).m, (sg₂.getD i 0 : ℚ) = Asm.sq (cws (recip E) i))
    (r x : XV (encE E) (progA (encE E).m).nF) :
    nqM (encE E).m sg₁ sg₂ (rk r) (rk x) =
      NQ (encE E) (progA (encE E).m) (recip E) dA r x := by
  have hm := (encE E).m_pos
  have hP := progA_den hm
  have hout : ∀ (k : Fin 3) (i : Fin (encE E).m),
      (entA (encE E).m sg₁ sg₂ (nF0 + k) i (rk x) : ℚ) =
        dA * entQ (encE E) (progA (encE E).m) (recip E) le_rfl ((progA (encE E).m).out k) i x := by
    intro k i
    obtain ⟨t1, t2, t3, t4⟩ := tab_out hm k
    unfold entA
    rw [nA_out hm k]
    exact entG_eq E (progA (encE E).m) (recip E) le_rfl ((progA (encE E).m).out k) dA _ _ _ _ t1 t2 t3 t4 sg₁ sg₂ h₁ h₂ i x
  have hg : (rk x = gpC) ↔ x = gp := by rw [← rk_gp E]; exact rk_iff _ _
  apply Int.cast_injective (α := ℚ)
  rcases r with ((i | i | u) | (⟨j, i⟩ | y | y | u))
  · change ((nqM _ sg₁ sg₂ (rk (xv i : XV (encE E) (progA (encE E).m).nF)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA (xv i) x : ℚ)
    rw [rk_xv, nqM_xvC, NQ_xv _ _ _ hP]
    push_cast
    have := hout 0 i
    simp only [Fin.val_zero, add_zero] at this
    rw [this]; ring
  · change ((nqM _ sg₁ sg₂ (rk (yv i : XV (encE E) (progA (encE E).m).nF)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA (yv i) x : ℚ)
    rw [rk_yv, nqM_yvC, NQ_yv _ _ _ hP]
    push_cast
    have h := hout 1 i
    rw [show ((1 : Fin 3) : ℕ) = 1 from rfl] at h
    rw [h]; ring
  · change ((nqM _ sg₁ sg₂ (rk (tv : XV (encE E) (progA (encE E).m).nF)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA tv x : ℚ)
    rw [rk_tv, nqM_tvC, NQ_tv _ _ _ hP]
    push_cast
    rw [lsum_cast, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := hout 2 i
    rw [show ((2 : Fin 3) : ℕ) = 2 from rfl] at h
    rw [h]; ring
  · change ((nqM _ sg₁ sg₂ (rk (uv j i : XV (encE E) (progA (encE E).m).nF)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA (uv j i) x : ℚ)
    rw [rk_uv, nqM_uvC, NQ_uv _ _ _ hP]
    obtain ⟨t1, t2, t3, t4⟩ := tab_inp hm j
    have he : (entA (encE E).m sg₁ sg₂ j i (rk x) : ℚ) =
        dA * entQ (encE E) (progA (encE E).m) (recip E) (by have := j.isLt; omega)
          ((progA (encE E).m).inp j) i x := by
      unfold entA
      rw [nA_inp hm j]
      exact entG_eq E (progA (encE E).m) (recip E) _ ((progA (encE E).m).inp j) dA _ _ _ _
        t1 t2 t3 t4 sg₁ sg₂ h₁ h₂ i x
    have hu : (rk x = uvC j i) ↔ x = uv j i := by rw [← rk_uv E j i]; exact rk_iff _ _
    simp only [hu, hg]
    push_cast
    rw [he]; ring
  · change ((nqM _ sg₁ sg₂ (rk (lk (encE E) (progA (encE E).m).nF false y)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA (lk (encE E) (progA (encE E).m).nF false y) x : ℚ)
    rw [rk_lk, nqM_lkC, NQ_lk _ _ _ hP, lkZ]
    push_cast
    rw [lsum_cast, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hy : rk y = oC 0 i ↔ y = Enc.vO (Sum.inl (0, i)) true := by
      rw [← rk_vO0 E i]; exact rk_iff _ _
    have hx : rk x = xvC i ↔ x = xv i := by rw [← rk_xv E i]; exact rk_iff _ _
    simp only [Bool.false_eq_true, ↓reduceIte, hy, hx, hg]
    split_ifs <;> push_cast <;> ring
  · change ((nqM _ sg₁ sg₂ (rk (lk (encE E) (progA (encE E).m).nF true y)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA (lk (encE E) (progA (encE E).m).nF true y) x : ℚ)
    rw [rk_lk, nqM_lkC, NQ_lk _ _ _ hP, lkZ]
    push_cast
    rw [lsum_cast, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hy : rk y = oC 0 i ↔ y = Enc.vO (Sum.inl (0, i)) true := by
      rw [← rk_vO0 E i]; exact rk_iff _ _
    have hx : rk x = yvC i ↔ x = yv i := by rw [← rk_yv E i]; exact rk_iff _ _
    simp only [Bool.false_eq_true, ↓reduceIte, hy, hx, hg]
    split_ifs <;> push_cast <;> ring
  · change ((nqM _ sg₁ sg₂ (rk (gp : XV (encE E) (progA (encE E).m).nF)) (rk x) : ℤ) : ℚ) =
      (NQ (encE E) (progA (encE E).m) (recip E) dA gp x : ℚ)
    rw [rk_gp, nqM_gpC, NQ_gp _ _ _ hP]

end Lemmata.PolyhedralPPAD.NQE
