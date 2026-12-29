module

public import Lemmata.SparseEquilibria.FinGame

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Conditional letter laws and the martingale estimates (`thm:finite`, "Replacing the empirical
distributions")

"For a row string choose at every prefix a point of `S` whose letter law is the conditional law
of the next letter, and let `X ∈ S` be the average of these `λ` points; thus `Z₀ = p(X)` is the
average of the conditional letter laws. … On each of the relevant blocks the one-hot next letter
has conditional second moment matrix at most `I/(8m̄)`, and the differences from the conditional
means are martingale differences. Therefore, on these blocks,
`E(Z−Z₀)(Z−Z₀)ᵀ ⪯ I/(8λm̄)`, `E ZZᵀ, E Z₀Z₀ᵀ ⪯ I/(8m̄)`, and `E Z = E Z₀`."

Generic in a finite set `S` with a nonnegative weight `r` and a key `key : S → κ`:

* `cmass r key s = Σ_{key s' = key s} r s'`, `condE r key Φ s` (the conditional expectation
  of `Φ` given the key); `condE_congr`, `le_cmass`;
* **`condE_tower`**: `Σ_s r_s H_s condE Φ s = Σ_s r_s H_s Φ_s` for every `H` that is a function of the
  key;

then for strings `Str Λ λ` with the key `spre k s = s_{<k}`:

* `ind k l s = 1[s_k = l]`, `condL r k s l = condE r (spre k) (ind k l) s` (the conditional law of
  the next letter), `Z0 r s = (1/λ) Σ_k condL r k s` (`Z₀`); `posV u k s = u(s_k)`,
  `cPos r u k = condE (spre k) (posV u k)`, `mdiff r u k = posV u k − cPos r u k`;
* `emp_dot`, `Z0_dot`: `Z·u = (1/λ) Σ_k u(s_k)`, `Z₀·u = (1/λ) Σ_k cPos r u k`;
* **`mdiff_orth`** (martingale differences are orthogonal), `mdiff_sq_le`, `cPos_sq_le`;
* `posV_sq_le`: if every position marginal of a letter of the block `Blk` is at most `c`,
  `E u(s_k)² ≤ c‖u‖²` for `u` supported on the block;
* **`emp_sq_le`** (`E (Z·u)² ≤ c‖u‖²`), **`Z0_sq_le`** (`E (Z₀·u)² ≤ c‖u‖²`),
  **`diff_sq_le`** (`E ((Z−Z₀)·u)² ≤ (c/λ)‖u‖²`), **`emp_mean`** (`E Z = E Z₀`).
-/

open Real Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

/-! ### Conditional expectation given a key -/

section Cond
variable {S κ : Type*} [Fintype S] (r : S → ℝ) (key : S → κ)

/-- The mass of the class of `s`. -/
def cmass (s : S) : ℝ := ∑ s', if key s' = key s then r s' else 0

/-- The conditional expectation of `Φ` given the key. -/
def condE (Φ : S → ℝ) (s : S) : ℝ :=
  (∑ s', if key s' = key s then r s' * Φ s' else 0) / cmass r key s

variable {r key}

lemma cmass_congr {s s' : S} (h : key s = key s') : cmass r key s = cmass r key s' := by
  unfold cmass; rw [h]

lemma condE_congr (Φ : S → ℝ) {s s' : S} (h : key s = key s') :
    condE r key Φ s = condE r key Φ s' := by
  unfold condE cmass; rw [h]

lemma le_cmass (hr : ∀ s, 0 ≤ r s) (s : S) : r s ≤ cmass r key s := by
  unfold cmass
  have := single_le_sum (f := fun s' => if key s' = key s then r s' else 0)
    (fun s' _ => by split_ifs <;> simp [hr s']) (mem_univ s)
  simpa using this

/-- **The tower property**: `Σ_s r_s H_s condE Φ s = Σ_s r_s H_s Φ_s` when `H` is a function of
the key. -/
theorem condE_tower (hr : ∀ s, 0 ≤ r s) {H : S → ℝ} (hH : ∀ s s', key s = key s' → H s = H s')
    (Φ : S → ℝ) : ∑ s, r s * (H s * condE r key Φ s) = ∑ s, r s * (H s * Φ s) := by
  have e1 : ∀ s, r s * (H s * condE r key Φ s) =
      ∑ s', if key s' = key s then r s * H s * (r s' * Φ s') / cmass r key s else 0 := by
    intro s
    unfold condE
    rw [mul_div_assoc', mul_div_assoc', mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun s' _ => ?_
    split_ifs <;> ring
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun s' _ => ?_
  have e2 : ∀ s, (if key s' = key s then r s * H s * (r s' * Φ s') / cmass r key s else 0) =
      (if key s = key s' then r s else 0) * (H s' * (r s' * Φ s') / cmass r key s') := by
    intro s
    by_cases h : key s = key s'
    · rw [hH s s' h, cmass_congr h]; simp only [h, ite_true]; ring
    · simp [h, Ne.symm h]
  simp_rw [e2]
  rw [← sum_mul]
  change cmass r key s' * _ = _
  by_cases hm : cmass r key s' = 0
  · have : r s' = 0 := le_antisymm (hm ▸ le_cmass hr s') (hr s')
    rw [hm, this]; ring
  · field_simp

/-- `condE` is linear in finite sums. -/
lemma condE_sum {L : Type*} [Fintype L] (Φ : L → S → ℝ) (c : L → ℝ) (s : S) :
    condE r key (fun s' => ∑ l, Φ l s' * c l) s = ∑ l, condE r key (Φ l) s * c l := by
  unfold condE
  simp_rw [div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s'' _ => ?_
  split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
  · simp

end Cond

/-! ### Strings: conditional letter laws -/

variable {Λ : Type*} [Fintype Λ] {lam : ℕ}

/-- The prefix `s_{<k}`. -/
def spre (k : Fin lam) (s : Str Λ lam) : {i : Fin lam // i < k} → Λ := fun i => s i.1

/-- `1[s_k = l]`. -/
def ind (k : Fin lam) (l : Λ) (s : Str Λ lam) : ℝ := if s k = l then 1 else 0

/-- The conditional law of the `k`-th letter given the prefix `s_{<k}`. -/
def condL (r : Str Λ lam → ℝ) (k : Fin lam) (s : Str Λ lam) (l : Λ) : ℝ :=
  condE r (spre k) (ind k l) s

/-- `Z₀`: the average of the conditional letter laws. -/
def Z0 (r : Str Λ lam → ℝ) (s : Str Λ lam) (l : Λ) : ℝ := (∑ k, condL r k s l) / lam

/-- `u(s_k)`. -/
def posV (u : Λ → ℝ) (k : Fin lam) (s : Str Λ lam) : ℝ := u (s k)

/-- The conditional mean of `u(s_k)` given `s_{<k}`. -/
def cPos (r : Str Λ lam → ℝ) (u : Λ → ℝ) (k : Fin lam) : Str Λ lam → ℝ :=
  condE r (spre k) (posV u k)

/-- The martingale difference `u(s_k) − E[u(s_k) | s_{<k}]`. -/
def mdiff (r : Str Λ lam → ℝ) (u : Λ → ℝ) (k : Fin lam) (s : Str Λ lam) : ℝ :=
  posV u k s - cPos r u k s

lemma posV_eq (u : Λ → ℝ) (k : Fin lam) (s : Str Λ lam) :
    posV u k s = ∑ l, ind k l s * u l := by
  unfold posV ind; simp [ite_mul]

omit [Fintype Λ] in
lemma emp_eq (s : Str Λ lam) (l : Λ) : emp s l = (∑ k, ind k l s) / lam := by
  unfold emp ind
  rw [Finset.natCast_card_filter]

/-- `Z·u = (1/λ) Σ_k u(s_k)`. -/
lemma emp_dot (s : Str Λ lam) (u : Λ → ℝ) :
    ∑ l, emp s l * u l = (∑ k, posV u k s) / lam := by
  simp_rw [emp_eq, div_mul_eq_mul_div, ← sum_div, posV_eq, sum_mul]
  rw [sum_comm]

/-- `Z₀·u = (1/λ) Σ_k E[u(s_k) | s_{<k}]`. -/
lemma Z0_dot (r : Str Λ lam → ℝ) (s : Str Λ lam) (u : Λ → ℝ) :
    ∑ l, Z0 r s l * u l = (∑ k, cPos r u k s) / lam := by
  unfold Z0 cPos
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have : posV u k = fun s' => ∑ l, ind k l s' * u l := funext fun s' => posV_eq u k s'
  rw [this, condE_sum]
  rfl

/-! ### The martingale estimates -/

variable {r : Str Λ lam → ℝ}

omit [Fintype Λ] in
lemma spre_mono {j k : Fin lam} (hjk : j ≤ k) {s s' : Str Λ lam} (h : spre k s = spre k s') :
    spre j s = spre j s' := by
  funext i
  have := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hjk⟩
  exact this

lemma cPos_meas (u : Λ → ℝ) (k : Fin lam) {s s' : Str Λ lam} (h : spre k s = spre k s') :
    cPos r u k s = cPos r u k s' := condE_congr _ h

lemma mdiff_meas (u : Λ → ℝ) {j k : Fin lam} (hjk : j < k) {s s' : Str Λ lam}
    (h : spre k s = spre k s') : mdiff r u j s = mdiff r u j s' := by
  unfold mdiff posV
  have hs : s j = s' j := congrFun h ⟨j, hjk⟩
  rw [hs, cPos_meas u j (spre_mono hjk.le h)]

/-- **Martingale differences are orthogonal.** -/
theorem mdiff_orth (hr : ∀ s, 0 ≤ r s) (u : Λ → ℝ) {j k : Fin lam} (hjk : j < k) :
    ∑ s, r s * (mdiff r u j s * mdiff r u k s) = 0 := by
  have ht : ∑ s, r s * (mdiff r u j s * cPos r u k s) = ∑ s, r s * (mdiff r u j s * posV u k s) :=
    condE_tower hr (key := spre k) (H := mdiff r u j) (fun s s' h => mdiff_meas u hjk h) (posV u k)
  have : ∀ s, r s * (mdiff r u j s * mdiff r u k s) =
      r s * (mdiff r u j s * posV u k s) - r s * (mdiff r u j s * cPos r u k s) := by
    intro s; unfold mdiff; ring
  simp_rw [this]
  rw [sum_sub_distrib, ht, sub_self]

/-- `E ξ_k² = E u(s_k)² − E (E[u(s_k) | s_{<k}])²`. -/
lemma mdiff_sq_eq (hr : ∀ s, 0 ≤ r s) (u : Λ → ℝ) (k : Fin lam) :
    ∑ s, r s * mdiff r u k s ^ 2 =
      ∑ s, r s * posV u k s ^ 2 - ∑ s, r s * cPos r u k s ^ 2 := by
  have ht : ∑ s, r s * (cPos r u k s * cPos r u k s) =
      ∑ s, r s * (cPos r u k s * posV u k s) :=
    condE_tower hr (key := spre k) (H := cPos r u k) (fun s s' h => cPos_meas u k h) (posV u k)
  have h1 : ∑ s, r s * mdiff r u k s ^ 2 = ∑ s, (r s * posV u k s ^ 2 -
      2 * (r s * (cPos r u k s * posV u k s)) + r s * (cPos r u k s * cPos r u k s)) :=
    sum_congr rfl fun s _ => by unfold mdiff; ring
  have h2 : ∑ s, r s * cPos r u k s ^ 2 = ∑ s, r s * (cPos r u k s * cPos r u k s) :=
    sum_congr rfl fun s _ => by ring
  rw [h1, h2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith

lemma mdiff_sq_le (hr : ∀ s, 0 ≤ r s) (u : Λ → ℝ) (k : Fin lam) :
    ∑ s, r s * mdiff r u k s ^ 2 ≤ ∑ s, r s * posV u k s ^ 2 := by
  rw [mdiff_sq_eq hr]
  linarith [sum_nonneg fun s (_ : s ∈ univ) => mul_nonneg (hr s) (sq_nonneg (cPos r u k s))]

lemma cPos_sq_le (hr : ∀ s, 0 ≤ r s) (u : Λ → ℝ) (k : Fin lam) :
    ∑ s, r s * cPos r u k s ^ 2 ≤ ∑ s, r s * posV u k s ^ 2 := by
  have := mdiff_sq_eq hr u k
  linarith [sum_nonneg fun s (_ : s ∈ univ) => mul_nonneg (hr s) (sq_nonneg (mdiff r u k s))]

/-- **Second moment of a position**: if every position marginal of a letter of the block is at
most `c`, then `E u(s_k)² ≤ c‖u‖²` for `u` supported on the block. -/
lemma posV_sq_le {Blk : Λ → Prop} {c : ℝ} (k : Fin lam)
    (hpm : ∀ l, Blk l → ∑ s, r s * ind k l s ≤ c) {u : Λ → ℝ} (hu : ∀ l, ¬Blk l → u l = 0) :
    ∑ s, r s * posV u k s ^ 2 ≤ c * ∑ l, u l ^ 2 := by
  have e : ∀ s, posV u k s ^ 2 = ∑ l, ind k l s * u l ^ 2 := fun s => by
    have := posV_eq (fun l => u l ^ 2) k s
    simpa [posV] using this
  simp_rw [e, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  have : ∑ s, r s * (ind k l s * u l ^ 2) = (∑ s, r s * ind k l s) * u l ^ 2 := by
    rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
  rw [this]
  by_cases hl : Blk l
  · exact mul_le_mul_of_nonneg_right (hpm l hl) (sq_nonneg _)
  · rw [hu l hl]; simp

/-- Averaging `λ` second-moment bounds. -/
lemma avg_sq_le (hr : ∀ s, 0 ≤ r s) (hl : 0 < lam) {F : Fin lam → Str Λ lam → ℝ} {M : ℝ}
    (hF : ∀ k, ∑ s, r s * F k s ^ 2 ≤ M) :
    ∑ s, r s * ((∑ k, F k s) / lam) ^ 2 ≤ M := by
  have hl' : (0 : ℝ) < lam := by exact_mod_cast hl
  have hp : ∀ s, ((∑ k, F k s) / lam) ^ 2 ≤ (∑ k, F k s ^ 2) / lam := by
    intro s
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin lam))) (f := fun k => F k s)
    rw [card_univ, Fintype.card_fin] at this
    rw [div_pow, div_le_div_iff₀ (by positivity) hl']
    nlinarith
  calc ∑ s, r s * ((∑ k, F k s) / lam) ^ 2 ≤ ∑ s, r s * ((∑ k, F k s ^ 2) / lam) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hp s) (hr s)
    _ = (∑ k, ∑ s, r s * F k s ^ 2) / lam := by
        rw [sum_comm, sum_div]
        exact sum_congr rfl fun s _ => by rw [mul_div_assoc', mul_sum, sum_div]
    _ ≤ (∑ _k : Fin lam, M) / lam := div_le_div_of_nonneg_right (sum_le_sum fun k _ => hF k) hl'.le
    _ = M := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

section Blocks
variable (hr : ∀ s, 0 ≤ r s) (hl : 0 < lam) {Blk : Λ → Prop} {c : ℝ}
  (hpm : ∀ k l, Blk l → ∑ s, r s * ind k l s ≤ c) {u : Λ → ℝ} (hu : ∀ l, ¬Blk l → u l = 0)
include hr hl hpm hu

/-- **`E (Z·u)² ≤ c‖u‖²`** on the block. -/
theorem emp_sq_le : ∑ s, r s * (∑ l, emp s l * u l) ^ 2 ≤ c * ∑ l, u l ^ 2 := by
  simp_rw [emp_dot]
  exact avg_sq_le hr hl fun k => posV_sq_le k (hpm k) hu

/-- **`E (Z₀·u)² ≤ c‖u‖²`** on the block. -/
theorem Z0_sq_le : ∑ s, r s * (∑ l, Z0 r s l * u l) ^ 2 ≤ c * ∑ l, u l ^ 2 := by
  simp_rw [Z0_dot]
  exact avg_sq_le hr hl fun k => (cPos_sq_le hr u k).trans (posV_sq_le k (hpm k) hu)

/-- **`E ((Z − Z₀)·u)² ≤ (c/λ)‖u‖²`** on the block. -/
theorem diff_sq_le :
    ∑ s, r s * (∑ l, (emp s l - Z0 r s l) * u l) ^ 2 ≤ c / lam * ∑ l, u l ^ 2 := by
  have hl' : (0 : ℝ) < lam := by exact_mod_cast hl
  have e : ∀ s, ∑ l, (emp s l - Z0 r s l) * u l = (∑ k, mdiff r u k s) / lam := by
    intro s
    simp_rw [sub_mul, sum_sub_distrib, emp_dot, Z0_dot, ← sub_div, ← sum_sub_distrib]
    rfl
  simp_rw [e]
  have hexp : ∑ s, r s * ((∑ k, mdiff r u k s) / lam) ^ 2 =
      (∑ k, ∑ s, r s * mdiff r u k s ^ 2) / lam ^ 2 := by
    have : ∀ s, r s * ((∑ k, mdiff r u k s) / lam) ^ 2 =
        (∑ j, ∑ k, r s * (mdiff r u j s * mdiff r u k s)) / lam ^ 2 := by
      intro s
      rw [div_pow, sq, sum_mul_sum, mul_div_assoc', mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [mul_sum]
    simp_rw [this]
    rw [← sum_div]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    rw [sum_eq_single j]
    · exact sum_congr rfl fun s _ => by ring
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with h | h
      · rw [← mdiff_orth hr u h]; exact sum_congr rfl fun s _ => by ring
      · exact mdiff_orth hr u h
    · simp
  rw [hexp]
  have hb : ∑ k, ∑ s, r s * mdiff r u k s ^ 2 ≤ lam * (c * ∑ l, u l ^ 2) := by
    calc ∑ k, ∑ s, r s * mdiff r u k s ^ 2 ≤ ∑ _k : Fin lam, c * ∑ l, u l ^ 2 :=
          sum_le_sum fun k _ => (mdiff_sq_le hr u k).trans (posV_sq_le k (hpm k) hu)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ lam * (c * ∑ l, u l ^ 2) := hb
    _ = _ := by field_simp

end Blocks

/-- **`E Z = E Z₀`.** -/
theorem emp_mean (hr : ∀ s, 0 ≤ r s) (l : Λ) :
    ∑ s, r s * emp s l = ∑ s, r s * Z0 r s l := by
  unfold Z0
  simp_rw [emp_eq, mul_div_assoc', ← sum_div, mul_sum]
  congr 1
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s k => r s * condL r k s l)]
  refine sum_congr rfl fun k _ => ?_
  have := condE_tower hr (key := spre k) (H := fun _ => (1 : ℝ)) (fun _ _ _ => rfl) (ind k l)
  simpa [condL] using this.symm

/-! ### Independent powers -/

/-- The `k`-th letter of `w^{⊗λ}` has law `w` (for `Σ w = 1`). -/
lemma powLaw_ind {w : Λ → ℝ} (hw : ∑ l, w l = 1) (k : Fin lam) (l : Λ) :
    ∑ s : Str Λ lam, powLaw w s * ind k l s = w l := by
  set F : Fin lam → Λ → ℝ := fun i => if i = k then (fun a => if a = l then w a else 0) else w
  have e : ∀ s : Str Λ lam, powLaw w s * ind k l s = ∏ i, F i (s i) := by
    intro s
    unfold powLaw pureT ind
    have hc : ∏ i ∈ ({k}ᶜ : Finset (Fin lam)), F i (s i) = ∏ i ∈ ({k}ᶜ : Finset (Fin lam)), w (s i) :=
      prod_congr rfl fun i hi => by
        have : i ≠ k := by simpa using hi
        simp [F, this]
    rw [Fintype.prod_eq_mul_prod_compl k (f := fun i => F i (s i)), hc,
      Fintype.prod_eq_mul_prod_compl k (f := fun i => w (s i))]
    simp only [F, ite_true]
    split_ifs <;> ring
  simp_rw [e]
  rw [← Fintype.prod_sum F, Fintype.prod_eq_mul_prod_compl k]
  have hc2 : ∏ i ∈ ({k}ᶜ : Finset (Fin lam)), ∑ a, F i a = 1 :=
    prod_eq_one fun i hi => by
      have : i ≠ k := by simpa using hi
      simp [F, this, hw]
  rw [hc2, mul_one]
  simp [F]

/-- **`E_{w^{⊗λ}} Z = w`** for `Σ w = 1` and `λ > 0`. -/
theorem powLaw_emp {w : Λ → ℝ} (hw : ∑ l, w l = 1) (hl : 0 < lam) (l : Λ) :
    ∑ s : Str Λ lam, powLaw w s * emp s l = w l := by
  have hl' : (lam : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  simp_rw [emp_eq, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  simp_rw [powLaw_ind hw]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Lemmata.SparseEquilibria.Exchange
