module

public import Lemmata.PolyhedralPPAD.Complexity.SignCirc
public import Lemmata.PolyhedralPPAD.Complexity.PDData
public import Lemmata.PolyhedralPPAD.Complexity.PDSign

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The sign colouring circuit of the shared data `PDCode`

For a code `d` and exponents `eB`, `eN` (`B = 2^eB`, `N = 2^eN`), coordinate `j` of the
colouring compares two sums of shifted input words (`SignCirc`): with `a = codeA d`,
`b = codeB d`, `v` the grid vector,

* primal `i < n`: left `[src i] v_{src} + B ∑_k (−a_{k i})⁺ v_{n+k}`, right `B ∑_k (a_{k i})⁺ v_{n+k}`;
* dual `k`: left `∑_i (a_{k i})⁺ v_i + N (−b_k)⁺`, right `∑_i (−a_{k i})⁺ v_i + N b_k⁺`.

Multiplication by a coefficient is repetition of the term (the coefficients are unary in the
code: `|a| ≤ |c|`, `|b| ≤ |U| + |V| + 1`), multiplication by `B` or `N` is a shift of the term;
no term is repeated `B` or `N` times. The width `pdW = |L| + |R| + wb + eB + eN` precludes
overflow (`sum_lt_pow`).

* `pdLT`, `pdRT`, `pdW`; **`cmp_iff`**: `∑ R < ∑ L ↔ 0 < pdNum v j` for an agreeing code.
* **`badF_iff`**: the bad bit is `SBad` (`PDSign.sbad_iff`).
* **`pdColCirc`**: a `ColCirc (n + m) N (sCol (pdF …) N)` for every agreeing code;
  **`rep_pdColCirc`**: its gadget is the code `pdColR d r`, computed from `(d, r)` alone;
  **`poly_pdColR`**.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDCirc

open Circ WeakBits WeakEOL WeakCirc PDColour PDSign PDData PDSystems Repair PDRepair
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Term lists from the code -/

/-- `k` copies of the term `q`. -/
def reps (k : ℕ) (q : Term) : List Term := (List.range k).map (fun _ => q)

/-- The blocks `g 0, …, g (K − 1)` in sequence. -/
def blk (K : ℕ) (g : ℕ → List Term) : List Term := ((List.range K).map g).flatten

/-- The source term of primal coordinate `i`. -/
def srcT (d : PDCode) (i : ℕ) : List Term := if srcC d i = 0 then [] else [(srcC d i, 0)]

/-- **Left (positive) terms of coordinate `j`.** -/
def pdLT (d : PDCode) (eB eN j : ℕ) : List Term :=
  if j < d.1 then srcT d j ++ blk (pdM d) (fun k => reps (-codeA d k j).toNat (d.1 + k + 1, eB))
  else blk d.1 (fun i => reps (codeA d (j - d.1) i).toNat (i + 1, 0)) ++
    reps (-codeB d (j - d.1)).toNat (0, eN)

/-- **Right (negative) terms of coordinate `j`.** -/
def pdRT (d : PDCode) (eB eN j : ℕ) : List Term :=
  if j < d.1 then blk (pdM d) (fun k => reps (codeA d k j).toNat (d.1 + k + 1, eB))
  else blk d.1 (fun i => reps (-codeA d (j - d.1) i).toNat (i + 1, 0)) ++
    reps (codeB d (j - d.1)).toNat (0, eN)

/-- **The width of coordinate `j`.** -/
def pdW (d : PDCode) (wb eB eN j : ℕ) : ℕ :=
  (pdLT d eB eN j).length + (pdRT d eB eN j).length + wb + eB + eN

/-! ### Sums over the lists -/

lemma sum_reps (f : Term → ℕ) (k : ℕ) (q : Term) : ((reps k q).map f).sum = k * f q := by
  simp [reps, List.map_const', List.sum_replicate]

lemma lsum_range (h : ℕ → ℕ) : ∀ K, ((List.range K).map h).sum = ∑ k ∈ range K, h k
  | 0 => by simp
  | K + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range h K,
      Finset.sum_range_succ]; simp

lemma sum_blk (f : Term → ℕ) (K : ℕ) (g : ℕ → List Term) :
    ((blk K g).map f).sum = ∑ k ∈ range K, ((g k).map f).sum := by
  rw [blk, List.map_flatten, List.sum_flatten, List.map_map, ← lsum_range]
  simp [Function.comp_def]

lemma mem_reps {k : ℕ} {q q' : Term} (h : q' ∈ reps k q) : q' = q := by
  simp only [reps, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h; rfl

lemma mem_blk {K : ℕ} {g : ℕ → List Term} {q : Term} (h : q ∈ blk K g) : ∃ k < K, q ∈ g k := by
  simp only [blk, List.mem_flatten, List.mem_map, List.mem_range] at h
  obtain ⟨_, ⟨k, hk, rfl⟩, hq⟩ := h
  exact ⟨k, hk, hq⟩

lemma shift_pdLT {d : PDCode} {eB eN j : ℕ} {q : Term} (h : q ∈ pdLT d eB eN j) :
    q.2 ≤ eB + eN := by
  unfold pdLT at h
  split_ifs at h
  · rcases List.mem_append.mp h with h | h
    · unfold srcT at h; split_ifs at h
      · simp at h
      · simp at h; rw [h]; simp
    · obtain ⟨k, -, hk⟩ := mem_blk h; rw [mem_reps hk]; simp
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨k, -, hk⟩ := mem_blk h; rw [mem_reps hk]; simp
    · rw [mem_reps h]; simp

lemma shift_pdRT {d : PDCode} {eB eN j : ℕ} {q : Term} (h : q ∈ pdRT d eB eN j) :
    q.2 ≤ eB + eN := by
  unfold pdRT at h
  split_ifs at h
  · obtain ⟨k, -, hk⟩ := mem_blk h; rw [mem_reps hk]; simp
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨k, -, hk⟩ := mem_blk h; rw [mem_reps hk]; simp
    · rw [mem_reps h]; simp

/-- **No overflow**: `|ts|` terms below `2^E` sum below `2^{|ts| + E}`. -/
lemma sum_lt_pow (f : Term → ℕ) {E : ℕ} : ∀ ts : List Term, (∀ q ∈ ts, f q < 2 ^ E) →
    (ts.map f).sum < 2 ^ (ts.length + E)
  | [], _ => by simp
  | q :: ts, h => by
    have h1 := h q (by simp)
    have h2 := sum_lt_pow f ts (fun q' hq => h q' (by simp [hq]))
    have h3 : 2 ^ E ≤ 2 ^ (ts.length + E) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [show ts.length + 1 + E = (ts.length + E) + 1 by omega, pow_succ]
    omega

variable {D wb : ℕ}

lemma tval_lt (x : Fin D × Fin wb → Bool) (hwb : 1 ≤ wb) (q : Term) :
    tval x q < 2 ^ (wb + q.2) := by
  unfold tval
  rw [pow_add]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  split_ifs
  · exact Nat.one_lt_two_pow (by omega)
  · unfold wval; split_ifs
    · exact ofBits_lt _
    · positivity

/-! ### The comparison is the integer sign test -/

section Agree

variable {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)} {c U V : ℤ}

lemma pdM_eq (h : PDAgree d n s M S c U V) : pdM d = n + n + (s + s) := by
  simp [pdM, mOf, h.dim, h.len]

lemma wval_eq {D : ℕ} (x : Fin D × Fin wb → Bool) (j : Fin D) :
    wval x j.val = ofBits (fun t => x (j, t)) := by
  simp [wval, j.isLt]

lemma lsum_fin (K : ℕ) (h : ℕ → ℕ) : ∑ k ∈ range K, h k = ∑ k : Fin K, h k.val :=
  (Fin.sum_univ_eq_sum_range h K).symm

/-- **The comparison of coordinate `j` is the sign of `pdNum`.** -/
theorem cmp_iff (h : PDAgree d n s M S c U V) (eB eN : ℕ)
    (x : Fin (n + (n + n + (s + s))) × Fin wb → Bool) (j : Fin (n + (n + n + (s + s)))) :
    ((pdRT d eB eN j.val).map (tval x)).sum < ((pdLT d eB eN j.val).map (tval x)).sum ↔
      0 < pdNum M (sysA c S) (sysB U V) (2 ^ eB) (2 ^ eN)
        (fun j => ofBits (fun t => x (j, t))) j := by
  have hn := h.dim
  have hm := pdM_eq h
  set v : Fin (n + (n + n + (s + s))) → ℕ := fun j => ofBits (fun t => x (j, t)) with hv
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · -- primal coordinate `i`
    have hlt : (Fin.castAdd ((n + n + (s + s))) i).val < d.1 := by simp [hn]
    simp only [pdLT, pdRT, hlt, if_true, List.map_append, List.sum_append, sum_blk, sum_reps]
    rw [hm, hn, lsum_fin, lsum_fin]
    have hy : ∀ k : Fin ((n + n + (s + s))), tval x (n + k.val + 1, eB) =
        v (Fin.natAdd n k) * 2 ^ eB := fun k => by
      simp only [tval, show n + k.val + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
      rw [show n + k.val = (Fin.natAdd n k).val from rfl, wval_eq]
    have hA : ∀ k : Fin ((n + n + (s + s))), codeA d k.val (Fin.castAdd ((n + n + (s + s))) i).val = sysA c S k i :=
      fun k => codeA_eq h k i
    have hsrc : (((srcT d (Fin.castAdd ((n + n + (s + s))) i).val).map (tval x)).sum : ℤ) =
        srcVal M (fun j => (v (Fin.castAdd ((n + n + (s + s))) j) : ℤ)) i := by
      have hs := srcC_eq h i
      simp only [Fin.coe_castAdd] at hs ⊢
      unfold srcT srcVal
      rcases hM : M.src i with _ | j'
      · rw [hM] at hs; simp [hs]
      · rw [hM] at hs
        simp only [Option.map_some, Option.getD_some] at hs
        simp only [hs, show j'.val + 1 ≠ 0 by omega, if_false, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, tval, Nat.add_sub_cancel, pow_zero, mul_one]
        rw [show j'.val = (Fin.castAdd ((n + n + (s + s))) j').val from rfl, wval_eq]
    simp only [hy, hA]
    simp only [Fin.coe_castAdd] at hsrc ⊢
    rw [← Int.ofNat_lt, ← sub_pos]
    push_cast at hsrc ⊢
    rw [hsrc]
    simp only [pdNum, Fin.append_left]
    have key : ∀ k : Fin ((n + n + (s + s))), ((-sysA c S k i).toNat : ℤ) - (sysA c S k i).toNat =
        -sysA c S k i := fun k => by
      have := Int.toNat_sub_toNat_neg (sysA c S k i); linarith
    have : srcVal M (fun j => (v (Fin.castAdd ((n + n + (s + s))) j) : ℤ)) i +
        ∑ k : Fin ((n + n + (s + s))), ((-sysA c S k i).toNat : ℤ) * (v (Fin.natAdd n k) * 2 ^ eB) -
        ∑ k : Fin ((n + n + (s + s))), ((sysA c S k i).toNat : ℤ) * (v (Fin.natAdd n k) * 2 ^ eB) =
        srcVal M (fun j => (v (Fin.castAdd ((n + n + (s + s))) j) : ℤ)) i -
          2 ^ eB * ∑ k : Fin ((n + n + (s + s))), sysA c S k i * (v (Fin.natAdd n k) : ℤ) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib, Finset.mul_sum, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_mul, key]; ring
    rw [this]
  · -- dual coordinate `k`
    have hlt : ¬ (Fin.natAdd n k).val < d.1 := by simp [hn]
    have hsub : (Fin.natAdd n k).val - d.1 = k.val := by simp [hn]
    simp only [pdLT, pdRT, hlt, if_false, hsub, List.map_append, List.sum_append, sum_blk,
      sum_reps]
    rw [hn, lsum_fin, lsum_fin]
    have hx : ∀ i : Fin n, tval x (i.val + 1, 0) = v (Fin.castAdd ((n + n + (s + s))) i) := fun i => by
      simp only [tval, show i.val + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel, pow_zero,
        mul_one]
      rw [show i.val = (Fin.castAdd ((n + n + (s + s))) i).val from rfl, wval_eq]
    have hc0 : tval x (0, eN) = 2 ^ eN := by simp [tval]
    have hA : ∀ i : Fin n, codeA d k.val i.val = sysA c S k i := fun i => codeA_eq h k i
    have hB : codeB d k.val = sysB (n := n) (s := s) U V k := codeB_eq h k
    simp only [hx, hc0, hA, hB]
    simp only [pdNum, Fin.append_right]
    have hpos : (0 : ℤ) < 2 ^ eB := by positivity
    rw [mul_pos_iff_of_pos_left hpos, ← Int.ofNat_lt, ← sub_pos]
    push_cast
    have key : ∀ z : ℤ, (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := Int.toNat_sub_toNat_neg
    have : ∑ i : Fin n, ((sysA c S k i).toNat : ℤ) * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) +
        ((-sysB (n := n) (s := s) U V k).toNat : ℤ) * 2 ^ eN -
        (∑ i : Fin n, ((-sysA c S k i).toNat : ℤ) * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) +
          ((sysB (n := n) (s := s) U V k).toNat : ℤ) * 2 ^ eN) =
        ∑ i : Fin n, sysA c S k i * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) -
          2 ^ eN * sysB (n := n) (s := s) U V k := by
      have e1 : ∑ i : Fin n, ((sysA c S k i).toNat : ℤ) * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) -
          ∑ i : Fin n, ((-sysA c S k i).toNat : ℤ) * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) =
          ∑ i : Fin n, sysA c S k i * (v (Fin.castAdd ((n + n + (s + s))) i) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_mul, key]
      have e2 := key (sysB (n := n) (s := s) U V k)
      linear_combination e1 - (2 ^ eN : ℤ) * e2
    rw [this]

end Agree


/-! ### No overflow -/

lemma fits_pdLT {d : PDCode} {wb eB eN j : ℕ} : ∀ q ∈ pdLT d eB eN j, q.2 + wb ≤ pdW d wb eB eN j :=
  fun q hq => by have := shift_pdLT hq; unfold pdW; omega

lemma fits_pdRT {d : PDCode} {wb eB eN j : ℕ} : ∀ q ∈ pdRT d eB eN j, q.2 + wb ≤ pdW d wb eB eN j :=
  fun q hq => by have := shift_pdRT hq; unfold pdW; omega

lemma lt_pdLT {d : PDCode} {eB eN j : ℕ} (x : Fin D × Fin wb → Bool) (hwb : 1 ≤ wb) :
    ((pdLT d eB eN j).map (tval x)).sum < 2 ^ pdW d wb eB eN j := by
  refine lt_of_lt_of_le (sum_lt_pow (tval x) (E := wb + eB + eN) _ fun q hq => ?_)
    (Nat.pow_le_pow_right (by omega) (by unfold pdW; omega))
  exact (tval_lt x hwb q).trans_le (Nat.pow_le_pow_right (by omega)
    (by have := shift_pdLT hq; omega))

lemma lt_pdRT {d : PDCode} {eB eN j : ℕ} (x : Fin D × Fin wb → Bool) (hwb : 1 ≤ wb) :
    ((pdRT d eB eN j).map (tval x)).sum < 2 ^ pdW d wb eB eN j := by
  refine lt_of_lt_of_le (sum_lt_pow (tval x) (E := wb + eB + eN) _ fun q hq => ?_)
    (Nat.pow_le_pow_right (by omega) (by unfold pdW; omega))
  exact (tval_lt x hwb q).trans_le (Nat.pow_le_pow_right (by omega)
    (by have := shift_pdRT hq; omega))

/-! ### The bad bit is the sign condition -/

section Circuit

variable {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)} {c U V : ℤ}

/-- **The bad bit of coordinate `j` is `SBad`** on grid vectors `v ≤ N = 2^eN`. -/
theorem badF_iff (h : PDAgree d n s M S c U V) (eB eN : ℕ) (hwb : wb = eN + 1)
    (x : Fin (n + (n + n + (s + s))) × Fin wb → Bool)
    (hx : ∀ j, ofBits (fun t => x (j, t)) ≤ 2 ^ eN) (j : Fin (n + (n + n + (s + s)))) :
    badF (pdW d wb eB eN j.val) (pdLT d eB eN j.val) (pdRT d eB eN j.val) ⟨wb - 1, by omega⟩ x j
        = true ↔
      SBad (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ eB)) (2 ^ eN)
        (fun j => ofBits (fun t => x (j, t))) j := by
  have hB : ((2 ^ eB : ℤ) : ℝ) = (2 : ℝ) ^ eB := by push_cast; rfl
  have hs := sbad_iff M (sysA c S) (sysB U V) (2 ^ eB) (N := 2 ^ eN) (by positivity)
    (fun j => ofBits (fun t => x (j, t))) j
  rw [hB] at hs
  rw [hs]
  have hw1 : 1 ≤ wb := by omega
  have hz : (¬ ∃ t : Fin wb, x (j, t) = true) ↔ ofBits (fun t => x (j, t)) = 0 := by
    rw [ofBits_eq_zero_iff]; simp
  have ht : x (j, ⟨wb - 1, by omega⟩) = false ↔ ofBits (fun t => x (j, t)) < 2 ^ eN := by
    have he : wb - 1 = eN := by omega
    have := lt_top_iff (by omega : 0 < wb) (fun t => x (j, t)) (by rw [he]; exact hx j)
    rw [this.symm.trans (by rw [he])]
  rw [← cmp_iff h eB eN x j,
    ← ofBits_sumF_all x hw1 fits_pdRT (lt_pdRT x hw1),
    ← ofBits_sumF_all x hw1 fits_pdLT (lt_pdLT x hw1), ← hz, ← ht]
  simp [badF]

/-- **The circuit's colour is `sCol`** on `{0..N}^{n+m}`. -/
theorem colF_eq (h : PDAgree d n s M S c U V) (eB eN K : ℕ) (hwb : wb = eN + 1)
    (hK : n + (n + n + (s + s)) < 2 ^ K)
    (x : Fin (n + (n + n + (s + s))) × Fin wb → Bool)
    (hx : ∀ j, ofBits (fun t => x (j, t)) ≤ 2 ^ eN) :
    ofBits (colF K (pdW d wb eB eN) (pdLT d eB eN) (pdRT d eB eN) ⟨wb - 1, by omega⟩ x) =
      sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ eB)) (2 ^ eN)
        (fun j => ofBits (fun t => x (j, t))) := by
  have hN : 0 < 2 ^ eN := by positivity
  have hb := badF_iff h eB eN hwb x hx
  unfold colF
  by_cases hex : ∃ j, SBad (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ eB)) (2 ^ eN)
      (fun j => ofBits (fun t => x (j, t))) j
  · classical
    let F := Finset.univ.filter fun j => SBad (pdF M.apply (rA (sysA c S)) (rb (sysB U V))
      (2 ^ eB)) (2 ^ eN) (fun j => ofBits (fun t => x (j, t))) j
    have hne : F.Nonempty := by
      obtain ⟨j, hj⟩ := hex; exact ⟨j, by simp [F, hj]⟩
    set j0 := F.min' hne with hj0
    have hP : SBad (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ eB)) (2 ^ eN)
        (fun j => ofBits (fun t => x (j, t))) j0 := by
      have := F.min'_mem hne; simpa [F] using this
    have hmin : ∀ j' < j0, ¬ SBad (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ eB))
        (2 ^ eN) (fun j => ofBits (fun t => x (j, t))) j' := by
      intro j' hj' hP'
      have := F.min'_le j' (by simp [F, hP'])
      exact absurd hj' (not_lt.mpr this)
    rw [(sCol_eq_succ_iff hN _ j0).mpr ⟨hP, hmin⟩]
    refine ofBits_selF_succ hK ((hb j0).mpr hP) fun c' hc' => ?_
    rw [Bool.eq_false_iff]
    intro hc''
    exact hmin c' (Fin.lt_def.mpr hc') ((hb c').mp hc'')
  · simp only [not_exists] at hex
    rw [(sCol_eq_zero_iff hN _).mpr hex]
    refine ofBits_selF_zero K fun j => ?_
    rw [Bool.eq_false_iff]
    intro hj
    exact hex j ((hb j).mp hj)

/-! ### The colour circuit of an agreeing code -/

/-- The colour-word width. -/
abbrev colK (D : ℕ) : ℕ := Nat.size D + 1

lemma lt_colK (D : ℕ) : D < 2 ^ colK D :=
  lt_of_lt_of_le (Nat.lt_size_self D) (Nat.pow_le_pow_right (by omega) (by simp [colK]))

lemma size_pow_pos (e : ℕ) : 0 < Nat.size (2 ^ e) := by rw [Nat.size_pow]; omega

/-- **The sign colouring circuit of an agreeing code.** -/
def pdColCirc (h : PDAgree d n s M S c U V) (r : ℕ) :
    ColCirc (n + mOf n s) (2 ^ pdN (d, r))
      (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ pdB (d, r))) (2 ^ pdN (d, r))) where
  g := colF (colK (n + mOf n s)) (pdW d (Nat.size (2 ^ pdN (d, r))) (pdB (d, r)) (pdN (d, r)))
    (pdLT d (pdB (d, r)) (pdN (d, r))) (pdRT d (pdB (d, r)) (pdN (d, r)))
    ⟨Nat.size (2 ^ pdN (d, r)) - 1, by have := size_pow_pos (pdN (d, r)); omega⟩
  G := colG _ _ _ _ _ _ _
  spec v hv := colF_eq h (pdB (d, r)) (pdN (d, r)) (colK (n + mOf n s)) Nat.size_pow
    (lt_colK _) v hv

/-- **The code of the sign circuit**, computed from `(d, r)` alone. -/
def pdColR (d : PDCode) (r : ℕ) : RC :=
  colR (d.1 + pdM d) (pdN (d, r) + 1) (colK (d.1 + pdM d))
    (pdW d (pdN (d, r) + 1) (pdB (d, r)) (pdN (d, r)))
    (pdLT d (pdB (d, r)) (pdN (d, r))) (pdRT d (pdB (d, r)) (pdN (d, r))) (pdN (d, r))

/-- **The sign circuit is the code `pdColR d r`**, inputs numbered as `ColCirc` codes are. -/
theorem rep_pdColCirc (h : PDAgree d n s M S c U V) (r : ℕ) :
    Circ.Rep (pdColCirc h r).G (fun p => p.1.val * Nat.size (2 ^ pdN (d, r)) + p.2.val) Fin.val
      (pdColR d r) := by
  have hR := rep_colG (n + mOf n s) (Nat.size (2 ^ pdN (d, r))) (colK (n + mOf n s))
    (pdW d (Nat.size (2 ^ pdN (d, r))) (pdB (d, r)) (pdN (d, r)))
    (pdLT d (pdB (d, r)) (pdN (d, r))) (pdRT d (pdB (d, r)) (pdN (d, r)))
    ⟨Nat.size (2 ^ pdN (d, r)) - 1, by have := size_pow_pos (pdN (d, r)); omega⟩
  have hD : d.1 + pdM d = n + mOf n s := by rw [h.dim, pdM_eq h]; rfl
  refine hR.congr rfl ?_
  simp only [pdColR, hD, Nat.size_pow, Nat.add_sub_cancel]

end Circuit

/-! ### The code is computed in polynomial time -/

section Cost

variable {α : Type} [Coded α]

@[fun_prop] theorem codeAFn {f : α → PDCode} {g h : α → ℕ} (hf : Poly f) (hg : Poly g)
    (hh : Poly h) : Poly (fun a => codeA (f a) (g a) (h a)) :=
  poly_codeA.comp (hf.pair (hg.pair hh))

@[fun_prop] theorem codeBFn {f : α → PDCode} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => codeB (f a) (g a)) := poly_codeB.comp (hf.pair hg)

@[fun_prop] theorem srcCFn {f : α → PDCode} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => srcC (f a) (g a)) := poly_srcC.comp (hf.pair hg)

@[fun_prop] theorem pdMFn {f : α → PDCode} (hf : Poly f) : Poly (fun a => pdM (f a)) := by
  unfold pdM mOf; fun_prop

@[fun_prop] theorem pdBFn {f : α → PDCode × ℕ} (hf : Poly f) : Poly (fun a => pdB (f a)) :=
  poly_pdB.comp hf

@[fun_prop] theorem pdNFn {f : α → PDCode × ℕ} (hf : Poly f) : Poly (fun a => pdN (f a)) :=
  poly_pdN.comp hf

theorem repsFn {k : α → ℕ} {q : α → Term} (hk : Poly k) (hq : Poly q) :
    Poly (fun a => reps (k a) (q a)) := by
  unfold reps
  exact mapFnC (f := fun a _ => q a) (hq.comp fst) (Poly.range.comp hk)

theorem blkFn {K : α → ℕ} {g : α → ℕ → List Term} (hg : Poly (fun p : α × ℕ => g p.1 p.2))
    (hK : Poly K) : Poly (fun a => blk (K a) (g a)) := by
  unfold blk
  exact Poly.flatten.comp (mapFnC hg (Poly.range.comp hK))

theorem poly_srcT : Poly (fun p : PDCode × ℕ => srcT p.1 p.2) := by
  unfold srcT
  have : Poly (fun p : PDCode × ℕ => [(srcC p.1 p.2, (0 : ℕ))]) :=
    cons.comp ((by fun_prop : Poly (fun p : PDCode × ℕ => (srcC p.1 p.2, (0 : ℕ)))).pair
      (const []))
  exact poly_iteD (by fun_prop) (const _) this

/-- **The term lists are computed in polynomial time.** -/
theorem poly_pdLT : Poly (fun p : PDCode × ℕ × ℕ × ℕ => pdLT p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pdLT
  have h1 := blkFn (K := fun p : PDCode × ℕ × ℕ × ℕ => pdM p.1)
    (g := fun p k => reps (-codeA p.1 k p.2.2.2).toNat (p.1.1 + k + 1, p.2.1))
    (repsFn (by fun_prop) (by fun_prop)) (by fun_prop)
  have h2 := blkFn (K := fun p : PDCode × ℕ × ℕ × ℕ => p.1.1)
    (g := fun p i => reps (codeA p.1 (p.2.2.2 - p.1.1) i).toNat (i + 1, 0))
    (repsFn (by fun_prop) (by fun_prop)) (by fun_prop)
  have h3 := repsFn (k := fun p : PDCode × ℕ × ℕ × ℕ => (-codeB p.1 (p.2.2.2 - p.1.1)).toNat)
    (q := fun p => ((0 : ℕ), p.2.2.1)) (by fun_prop) (by fun_prop)
  have h4 := poly_srcT.comp (fst.pair (snd.comp (snd.comp snd)) :
    Poly (fun p : PDCode × ℕ × ℕ × ℕ => (p.1, p.2.2.2)))
  exact poly_iteD (by fun_prop) (Poly.append.comp (h4.pair h1)) (Poly.append.comp (h2.pair h3))

theorem poly_pdRT : Poly (fun p : PDCode × ℕ × ℕ × ℕ => pdRT p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pdRT
  have h1 := blkFn (K := fun p : PDCode × ℕ × ℕ × ℕ => pdM p.1)
    (g := fun p k => reps (codeA p.1 k p.2.2.2).toNat (p.1.1 + k + 1, p.2.1))
    (repsFn (by fun_prop) (by fun_prop)) (by fun_prop)
  have h2 := blkFn (K := fun p : PDCode × ℕ × ℕ × ℕ => p.1.1)
    (g := fun p i => reps (-codeA p.1 (p.2.2.2 - p.1.1) i).toNat (i + 1, 0))
    (repsFn (by fun_prop) (by fun_prop)) (by fun_prop)
  have h3 := repsFn (k := fun p : PDCode × ℕ × ℕ × ℕ => (codeB p.1 (p.2.2.2 - p.1.1)).toNat)
    (q := fun p => ((0 : ℕ), p.2.2.1)) (by fun_prop) (by fun_prop)
  exact poly_iteD (by fun_prop) h1 (Poly.append.comp (h2.pair h3))

@[fun_prop] theorem pdLTFn {f : α → PDCode} {x y z : α → ℕ} (hf : Poly f) (hx : Poly x)
    (hy : Poly y) (hz : Poly z) : Poly (fun a => pdLT (f a) (x a) (y a) (z a)) :=
  poly_pdLT.comp (hf.pair (hx.pair (hy.pair hz)))

@[fun_prop] theorem pdRTFn {f : α → PDCode} {x y z : α → ℕ} (hf : Poly f) (hx : Poly x)
    (hy : Poly y) (hz : Poly z) : Poly (fun a => pdRT (f a) (x a) (y a) (z a)) :=
  poly_pdRT.comp (hf.pair (hx.pair (hy.pair hz)))

@[fun_prop] theorem sumRFn {D wb W : α → ℕ} {ts : α → List Term} {j : α → ℕ} (hD : Poly D)
    (hwb : Poly wb) (hW : Poly W) (hts : Poly ts) (hj : Poly j) :
    Poly (fun a => sumR (D a) (wb a) (W a) (ts a) (j a)) :=
  poly_sumR.comp ((hD.pair (hwb.pair (hW.pair hts))).pair hj)

theorem poly_badR : Poly (fun p : ((ℕ × ℕ × ℕ) × (List Term × List Term)) × ℕ × ℕ =>
    badR p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold badR
  have hf := famRFn (K := fun p : ((ℕ × ℕ × ℕ) × (List Term × List Term)) × ℕ × ℕ => p.1.1.2.1)
    (g := fun p t => wireR [p.2.2 * p.1.1.2.1 + t]) (by fun_prop) (by fun_prop)
  fun_prop

@[fun_prop] theorem pdWFn {f : α → PDCode} {w x y z : α → ℕ} (hf : Poly f) (hw : Poly w)
    (hx : Poly x) (hy : Poly y) (hz : Poly z) : Poly (fun a => pdW (f a) (w a) (x a) (y a) (z a)) := by
  unfold pdW; fun_prop

/-- **The sign circuit's code is computed in polynomial time** from `(d, r)`. -/
theorem poly_pdColR : Poly (fun q : PDCode × ℕ => pdColR q.1 q.2) := by
  unfold pdColR colR
  have hin : Poly (fun q : (PDCode × ℕ) × ℕ =>
      (((q.1.1.1 + pdM q.1.1, pdN q.1 + 1, pdW q.1.1 (pdN q.1 + 1) (pdB q.1) (pdN q.1) q.2),
        (pdLT q.1.1 (pdB q.1) (pdN q.1) q.2, pdRT q.1.1 (pdB q.1) (pdN q.1) q.2)),
        pdN q.1, q.2)) := by fun_prop
  have hb := poly_badR.comp hin
  simp only [Function.comp_def] at hb
  have hfam := famRFn (K := fun q : PDCode × ℕ => q.1.1 + pdM q.1)
    (g := fun q j => badR (q.1.1 + pdM q.1) (pdN q + 1)
      (pdW q.1 (pdN q + 1) (pdB q) (pdN q) j) (pdLT q.1 (pdB q) (pdN q) j)
      (pdRT q.1 (pdB q) (pdN q) j) (pdN q) j) hb (by fun_prop)
  have hD : Poly (fun q : PDCode × ℕ => q.1.1 + pdM q.1) := by fun_prop
  have hsel := poly_selR.comp (hD.pair (succ.comp (poly_size.comp hD)))
  simp only [Function.comp_def] at hsel
  exact poly_seqR.comp (hfam.pair hsel)

end Cost

end PDCirc
end Lemmata.PolyhedralPPAD
