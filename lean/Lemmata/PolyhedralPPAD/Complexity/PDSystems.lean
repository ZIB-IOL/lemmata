module

public import Lemmata.PolyhedralPPAD.Complexity.PDScales
public import Lemmata.PolyhedralPPAD.Basic.Polytope

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The two concrete integer systems and the endpoint consequence

Both core classes are a box plus paired set rows `c·∑_{i∈S_k} x_i ≤ U`, `−c·∑_{i∈S_k} x_i ≤ V`
(`sysA c S`, `sysB U V`, rows indexed by `Fin ((n+n)+(s+s))`: upper box `x_i ≤ 1`, lower box
`−x_i ≤ 0`, then the `+` and `−` set rows). `sys_feas`: feasibility is the cube plus the paired
rows; `sys_bound`: entries at most `H` when `1, |c|, |U|, |V| ≤ H`.

* Class (1), `MatchingInstance`: `S_v = {e : v ∈ e}`, `c = 1`, `U = 1`, `V = −1`, `H = 1`;
  the solution set is `matchingPolytope` (`feas1`), and the supplied perfect matching `pm`
  is feasible (`pm_feas`, from `pm_ok`).
* Class (2), `FullInstance` with `ζ = a/d` (`a = num ζ > 0`, `d = den ζ`): `S_k = sets[k]`,
  `c = d`, `U = d + a`, `V = a − d`, `H = d + a`; the solution set is `polytope` (`feas2`,
  `|∑ − 1| ≤ ζ ⇔ d∑ ≤ d + a ∧ −d∑ ≤ a − d`), and the strict point `x0` is feasible (`x0_feas`,
  from `strict_box`, `strict_rows`).

**`class1_endpoint`, `class2_endpoint`**: with `l = size (n + m + H)`, `r = size (den ρ)` and the
scales of `PDScales`, every valid fully coloured top node of the signed primal–dual colouring
yields an integer vector `num` with `num_n > 0` and `SolvesVI P M ρ (num_{<n}/num_n)`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDSystems

open WeakEOL PDColour Repair PDRepair PDScales

variable {n s : ℕ}

/-- The box row `e_i`. -/
def boxRow (i : Fin n) : Fin n → ℤ := Pi.single i 1

/-- The set row `c·1_S`. -/
def setRow (c : ℤ) (S : Finset (Fin n)) : Fin n → ℤ := fun i => if i ∈ S then c else 0

/-- Rows of the system: `e_i`, `−e_i`, `c 1_{S_k}`, `−c 1_{S_k}`. -/
def sysA (c : ℤ) (S : Fin s → Finset (Fin n)) : Fin ((n + n) + (s + s)) → Fin n → ℤ :=
  Fin.append (Fin.append boxRow fun i => -boxRow i)
    (Fin.append (fun k => setRow c (S k)) fun k => -setRow c (S k))

/-- Right sides: `1`, `0`, `U`, `V`. -/
def sysB (U V : ℤ) : Fin ((n + n) + (s + s)) → ℤ :=
  Fin.append (Fin.append (fun _ : Fin n => 1) fun _ : Fin n => 0)
    (Fin.append (fun _ : Fin s => U) fun _ : Fin s => V)

lemma sum_box (i : Fin n) (y : Fin n → ℝ) : ∑ k, ((boxRow i k : ℤ) : ℝ) * y k = y i := by
  simp [boxRow, Pi.single_apply]

lemma sum_set (c : ℤ) (S : Finset (Fin n)) (y : Fin n → ℝ) :
    ∑ k, ((setRow c S k : ℤ) : ℝ) * y k = c * ∑ k ∈ S, y k := by
  simp only [setRow, apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

variable {c U V : ℤ} {S : Fin s → Finset (Fin n)}

/-- **Feasibility of the system** is the cube plus the paired set rows. -/
theorem sys_feas (y : Fin n → ℝ) :
    (∀ j, resid (sysA c S) (sysB U V) y j ≤ 0) ↔
      y ∈ cube (Fin n) ∧ ∀ k, (c : ℝ) * ∑ i ∈ S k, y i ≤ U ∧ -((c : ℝ) * ∑ i ∈ S k, y i) ≤ V := by
  have rU : ∀ i, resid (sysA c S) (sysB U V) y (Fin.castAdd _ (Fin.castAdd _ i)) = y i - 1 :=
    fun i => by simp only [resid, sysA, sysB, Fin.append_left]; simp [sum_box]
  have rL : ∀ i, resid (sysA c S) (sysB U V) y (Fin.castAdd _ (Fin.natAdd _ i)) = -y i :=
    fun i => by
      simp only [resid, sysA, sysB, Fin.append_left, Fin.append_right]
      simp [sum_box, neg_mul, sum_neg_distrib]
  have rP : ∀ k, resid (sysA c S) (sysB U V) y (Fin.natAdd _ (Fin.castAdd _ k)) =
      (c : ℝ) * ∑ i ∈ S k, y i - U := fun k => by
      simp only [resid, sysA, sysB, Fin.append_left, Fin.append_right]; simp [sum_set]
  have rM : ∀ k, resid (sysA c S) (sysB U V) y (Fin.natAdd _ (Fin.natAdd _ k)) =
      -((c : ℝ) * ∑ i ∈ S k, y i) - V := fun k => by
    simp only [resid, sysA, sysB, Fin.append_right]
    simp [neg_mul, sum_neg_distrib, sum_set]
  constructor
  · intro h
    refine ⟨fun i => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩⟩
    · have := h (Fin.castAdd _ (Fin.natAdd _ i)); rw [rL i] at this; linarith
    · have := h (Fin.castAdd _ (Fin.castAdd _ i)); rw [rU i] at this; linarith
    · have := h (Fin.natAdd _ (Fin.castAdd _ k)); rw [rP k] at this; linarith
    · have := h (Fin.natAdd _ (Fin.natAdd _ k)); rw [rM k] at this; linarith
  · rintro ⟨hc, hk⟩ j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [rU]; linarith [(hc i).2]
      · rw [rL]; linarith [(hc i).1]
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [rP]; linarith [(hk k).1]
      · rw [rM]; linarith [(hk k).2]

/-- **Entry bounds.** -/
theorem sys_bound {H : ℝ} (h1 : 1 ≤ H) (hc : |(c : ℝ)| ≤ H) (hU : |(U : ℝ)| ≤ H)
    (hV : |(V : ℝ)| ≤ H) :
    (∀ j i, |((sysA c S j i : ℤ) : ℝ)| ≤ H) ∧ ∀ j, |((sysB (n := n) (s := s) U V j : ℤ) : ℝ)| ≤ H := by
  have hb : ∀ i k : Fin n, |((boxRow i k : ℤ) : ℝ)| ≤ H := fun i k => by
    have : |((boxRow i k : ℤ) : ℝ)| ≤ 1 := by
      unfold boxRow; rw [Pi.single_apply]; split_ifs <;> simp
    linarith
  have hs : ∀ (T : Finset (Fin n)) k, |((setRow c T k : ℤ) : ℝ)| ≤ H := fun T k => by
    unfold setRow; split_ifs
    · exact hc
    · simp; linarith
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [sysA, Fin.append_left]; exact hb a i
      · simp only [sysA, Fin.append_left, Fin.append_right, Pi.neg_apply, Int.cast_neg, abs_neg]
        exact hb a i
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [sysA, Fin.append_left, Fin.append_right]; exact hs (S a) i
      · simp only [sysA, Fin.append_right, Pi.neg_apply, Int.cast_neg, abs_neg]
        exact hs (S a) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [sysB, Fin.append_left]; simpa using h1
      · simp only [sysB, Fin.append_left, Fin.append_right]; simp; linarith
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
      · simp only [sysB, Fin.append_left, Fin.append_right]; exact hU
      · simp only [sysB, Fin.append_right]; exact hV

/-- From the cube, the system defines a set inside the cube. -/
lemma sys_box (y : Fin n → ℝ) (h : ∀ j, resid (sysA c S) (sysB U V) y j ≤ 0) :
    y ∈ cube (Fin n) := ((sys_feas y).mp h).1

/-- A gain bound by `ρ' ≤ ρ` gives the normalized bound `ρ` (for `ρ > 0`). -/
lemma gain_le_of_Gain {M : Matching (Fin n)} {x u : Fin n → ℝ} {ρ' ρ : ℝ} (hρ : 0 < ρ)
    (h : Gain M x u ≤ ρ') (hle : ρ' ≤ ρ) : gain M x u ≤ ρ := by
  rw [gain_eq, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [hρ.le]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    by_cases hg : Gain M x u ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hg (by linarith)).trans hρ.le
    · rw [div_le_iff₀ (by linarith)]; nlinarith

section Class1

variable (A : MatchingInstance)

/-- The vertex stars `{e : v ∈ e}`. -/
def star1 : Fin A.H.nv → Finset (Fin A.H.ne) := fun v => univ.filter fun e => v ∈ A.H.edge e

/-- Class (1) rows. -/
def A1 : Fin ((A.H.ne + A.H.ne) + (A.H.nv + A.H.nv)) → Fin A.H.ne → ℤ := sysA 1 (star1 A)
/-- Class (1) right sides. -/
def b1 : Fin ((A.H.ne + A.H.ne) + (A.H.nv + A.H.nv)) → ℤ := sysB 1 (-1)

/-- **The class (1) system defines the matching polytope.** -/
theorem feas1 (y : Fin A.H.ne → ℝ) :
    (∀ j, resid (A1 A) (b1 A) y j ≤ 0) ↔ y ∈ A.H.matchingPolytope := by
  rw [A1, b1, sys_feas]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_le_neg_iff]
  constructor
  · rintro ⟨hc, hk⟩; exact ⟨hc, fun v => le_antisymm (hk v).1 (hk v).2⟩
  · rintro ⟨hc, hk⟩; exact ⟨hc, fun v => ⟨(hk v).le, (hk v).ge⟩⟩

/-- The supplied perfect matching as a point. -/
noncomputable def pmPt : Fin A.H.ne → ℝ := fun e => if A.pm e then 1 else 0

/-- **The supplied perfect matching is feasible** (from `pm_ok`). -/
theorem pm_feas : ∀ j, resid (A1 A) (b1 A) (pmPt A) j ≤ 0 := by
  rw [feas1]
  refine ⟨fun e => by unfold pmPt; split_ifs <;> norm_num, fun v => ?_⟩
  have h := A.pm_ok v
  simp only [pmPt]
  rw [Finset.sum_boole, Finset.filter_filter]
  have : (univ.filter fun e => v ∈ A.H.edge e ∧ A.pm e = true) =
      univ.filter fun e => A.pm e = true ∧ v ∈ A.H.edge e := by
    ext e; simp [and_comm]
  rw [this, h]; norm_num

lemma bound1 : (∀ j i, |((A1 A j i : ℤ) : ℝ)| ≤ 1) ∧ ∀ j, |((b1 A j : ℤ) : ℝ)| ≤ 1 :=
  sys_bound le_rfl (by simp) (by simp) (by simp)

/-- **Class (1) endpoint consequence.** -/
theorem class1_endpoint (ρ : ℚ) (hρ : 0 < ρ) :
    let n := A.H.ne
    let m := (A.H.ne + A.H.ne) + (A.H.nv + A.H.nv)
    let l := Nat.size (n + m + 1)
    let r := Nat.size ρ.den
    ∀ x : Node (n + m), Valid (2 ^ nE n m l r) x → x.e = n + m →
      FC (sCol (pdF A.M.apply (rA (A1 A)) (rb (b1 A)) (2 ^ bE n m l r)) (2 ^ nE n m l r)) x →
      ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
        SolvesVI A.H.matchingPolytope A.M ρ (repPt num) := by
  intro n m l r x hx he hfc
  obtain ⟨hl, hn, hm, hh⟩ := lbits (n := n) (m := m) (h := 1) le_rfl
  obtain ⟨hA, hb⟩ := bound1 A
  obtain ⟨num, hpos, hfeas, -, hgain⟩ := pd_repair_scaled A.M (A1 A) (b1 A) (l := l) (r := r)
    (H := 1) hl hn hm zero_le_one (by exact_mod_cast hh) hA hb (fun y h => sys_box y h)
    (pm_feas A) hx he hfc
  refine ⟨num, hpos, (feas1 A _).mp hfeas, fun z hz => ?_⟩
  exact gain_le_of_Gain (by exact_mod_cast hρ) (hgain z hz.1 ((feas1 A z).mpr hz)) (rbits hρ)

end Class1

section Class2

variable (A : FullInstance)

/-- The sets `sets[k]`. -/
def sets2 : Fin A.sets.length → Finset (Fin A.n) := fun k => A.sets.get k

/-- `a = num ζ`, `d = den ζ`. -/
def za : ℤ := A.ζ.num
def zd : ℤ := A.ζ.den

/-- Class (2) rows `d·1_S`. -/
def A2 : Fin ((A.n + A.n) + (A.sets.length + A.sets.length)) → Fin A.n → ℤ :=
  sysA (zd A) (sets2 A)
/-- Class (2) right sides `d + a`, `a − d`. -/
def b2 : Fin ((A.n + A.n) + (A.sets.length + A.sets.length)) → ℤ :=
  sysB (zd A + za A) (za A - zd A)

lemma zd_pos : (0 : ℝ) < (zd A : ℝ) := by simp [zd, A.ζ.den_pos]

lemma za_pos : (0 : ℝ) < (za A : ℝ) := by
  simp only [za, Int.cast_pos]; exact Rat.num_pos.mpr A.ζ_pos

lemma zeta_eq : (A.ζ : ℝ) = (za A : ℝ) / (zd A : ℝ) := by
  simp only [za, zd, Int.cast_natCast]
  rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-- `|σ − 1| ≤ a/d ⇔ dσ ≤ d + a ∧ −dσ ≤ a − d`. -/
lemma abs_iff (σ : ℝ) : |σ - 1| ≤ A.ζ ↔
    (zd A : ℝ) * σ ≤ (zd A + za A : ℤ) ∧ -((zd A : ℝ) * σ) ≤ (za A - zd A : ℤ) := by
  have hd := zd_pos A
  have hz : (za A : ℝ) = (za A : ℝ) / zd A * zd A := (div_mul_cancel₀ _ hd.ne').symm
  rw [zeta_eq, abs_le]
  set z := (za A : ℝ) / zd A
  push_cast
  rw [hz]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- **The class (2) system defines `polytope`.** -/
theorem feas2 (y : Fin A.n → ℝ) :
    (∀ j, resid (A2 A) (b2 A) y j ≤ 0) ↔ y ∈ A.polytope := by
  rw [A2, b2, sys_feas]
  constructor
  · rintro ⟨hc, hk⟩
    refine ⟨hc, fun T hT => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
    exact (abs_iff A _).mpr (hk k)
  · rintro ⟨hc, hk⟩
    exact ⟨hc, fun k => (abs_iff A _).mp (hk _ (List.get_mem _ _))⟩

/-- **The supplied strict point is feasible** (from `strict_box`, `strict_rows`). -/
theorem x0_feas : ∀ j, resid (A2 A) (b2 A) (fun i => (A.x0 i : ℝ)) j ≤ 0 := by
  rw [feas2]
  have hz : (0 : ℝ) < A.ζ := by exact_mod_cast A.ζ_pos
  refine ⟨fun i => ?_, fun T hT => ?_⟩
  · obtain ⟨h1, h2⟩ := A.strict_box i
    have h1' : ((A.ζ / 4 : ℚ) : ℝ) ≤ A.x0 i := by exact_mod_cast h1
    have h2' : ((A.x0 i : ℚ) : ℝ) ≤ ((1 - A.ζ / 4 : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith
  · have h := A.strict_rows T hT
    have h' : ((|∑ i ∈ T, A.x0 i - 1| : ℚ) : ℝ) ≤ ((A.ζ - A.ζ / 4 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

lemma bound2 : (∀ j i, |((A2 A j i : ℤ) : ℝ)| ≤ (zd A + za A : ℤ)) ∧
    ∀ j, |((b2 A j : ℤ) : ℝ)| ≤ (zd A + za A : ℤ) := by
  have hd := zd_pos A
  have ha := za_pos A
  have hd1 : (1 : ℝ) ≤ zd A := by
    have : (1 : ℤ) ≤ zd A := by simp only [zd]; exact_mod_cast A.ζ.den_pos
    exact_mod_cast this
  push_cast
  refine sys_bound (by linarith) ?_ ?_ ?_
  · rw [abs_of_pos hd]; linarith
  · push_cast; rw [abs_of_pos (by linarith)]
  · push_cast; rw [abs_le]; constructor <;> linarith

/-- The bound `H = d + a` as a natural number. -/
def H2 : ℕ := A.ζ.den + A.ζ.num.toNat

lemma H2_eq : ((zd A + za A : ℤ) : ℝ) = (H2 A : ℝ) := by
  have : (0 : ℤ) ≤ A.ζ.num := (Rat.num_pos.mpr A.ζ_pos).le
  have h : ((A.ζ.num.toNat : ℕ) : ℝ) = (A.ζ.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg this
  simp only [zd, za, H2]; push_cast; rw [h]

/-- **Class (2) endpoint consequence.** -/
theorem class2_endpoint (ρ : ℚ) (hρ : 0 < ρ) :
    let n := A.n
    let m := (A.n + A.n) + (A.sets.length + A.sets.length)
    let l := Nat.size (n + m + H2 A)
    let r := Nat.size ρ.den
    ∀ x : Node (n + m), Valid (2 ^ nE n m l r) x → x.e = n + m →
      FC (sCol (pdF A.M.apply (rA (A2 A)) (rb (b2 A)) (2 ^ bE n m l r)) (2 ^ nE n m l r)) x →
      ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
        SolvesVI A.polytope A.M ρ (repPt num) := by
  intro n m l r x hx he hfc
  have hH1 : 1 ≤ H2 A := by have := A.ζ.den_pos; simp only [H2]; omega
  obtain ⟨hl, hn, hm, hh⟩ := lbits (n := n) (m := m) hH1
  obtain ⟨hA, hb⟩ := bound2 A
  rw [H2_eq] at hA hb
  obtain ⟨num, hpos, hfeas, -, hgain⟩ := pd_repair_scaled A.M (A2 A) (b2 A) (l := l) (r := r)
    (H := H2 A) hl hn hm (Nat.cast_nonneg _) (by exact_mod_cast hh) hA hb
    (fun y h => sys_box y h) (x0_feas A) hx he hfc
  refine ⟨num, hpos, (feas2 A _).mp hfeas, fun z hz => ?_⟩
  exact gain_le_of_Gain (by exact_mod_cast hρ) (hgain z hz.1 ((feas2 A z).mpr hz)) (rbits hρ)

end Class2

end PDSystems
end Lemmata.PolyhedralPPAD
