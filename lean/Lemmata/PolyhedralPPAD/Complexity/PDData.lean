module

public import Lemmata.PolyhedralPPAD.Complexity.PDSystems
public import Lemmata.PolyhedralPPAD.Complexity.OutF
public import Lemmata.PolyhedralPPAD.Complexity.IntPoly

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Shared concrete data for the two membership reductions

One coded representation `PDCode = (n, sets, c, U, V, src)` of a box plus paired set-row system
`sysA c S`, `sysB U V` with a matching (`src`: `0` or `j + 1`), and its meaning `PDAgree d n s M S
c U V` (dimension, number of set rows, each listed row duplicate-free with entries `< n` and
exactly the indices of `S k`, the three integers, the sources). This is the common interface of
the sign circuit and the repair decoder.

* Scales from the code alone (all unary, `Poly`): `pdH = |c| + |U| + |V| + 1`,
  `pdM = (n+n) + (s+s)`, `pdL = n + pdM + pdH`; exponents `pdB (d, r) = bE`, `pdN (d, r) = nE`
  (`B = 2^pdB`, `N = 2^pdN`; tolerance `2^{-r}`). `pdL_bounds` gives the hypotheses of
  `scales_ok` (with `x < 2^x`).
* **`sys_endpoint`**: for any such system with a feasible point, every valid fully coloured top
  node yields an integer `num`, `num_n > 0`, feasible, with every gain `≤ 2^{-r}`;
  **`code_endpoint`**: the same at the scales computed from any agreeing code.
* Class (1): `toPD1 : MICode → PDCode` (`poly_toPD1`), **`agree_toPD1`**: every `Agree1 c A`
  gives `PDAgree (toPD1 c) … (star1 A) 1 1 (−1)`.
* Class (2): `toPD2 : FCode → PDCode` with the coded, unreduced `ζ = p/q`: rows `q∑ ≤ q + p`,
  `−q∑ ≤ p − q` (`feas2g`, any representation); `poly_toPD2`; **`agree_toPD2`**.
* **`class1_code`, `class2_code`**: every valid code, any `r` with `2^{-r} ≤ ρ`, every valid fully
  coloured top node at the code's scales ⇒ `num` with `SolvesVI P M ρ (num_{<n}/num_n)`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD
namespace PDData

open WeakEOL PDColour Repair PDRepair PDScales PDSystems OutE OutF
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### The generic endpoint theorem -/

lemma natAbs_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- **Endpoint theorem for any box + paired set-row system** with a feasible point. -/
theorem sys_endpoint {n s : ℕ} (M : Matching (Fin n)) (c U V : ℤ) (S : Fin s → Finset (Fin n))
    {H l r : ℕ} (hH1 : 1 ≤ H) (hc : c.natAbs ≤ H) (hU : U.natAbs ≤ H) (hV : V.natAbs ≤ H)
    (hl : 1 ≤ l) (hn : n + 1 ≤ 2 ^ l) (hm : (n + n) + (s + s) ≤ 2 ^ l) (hHl : H ≤ 2 ^ l)
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid (sysA c S) (sysB U V) u₀ j ≤ 0)
    {x : Node (n + ((n + n) + (s + s)))}
    (hx : Valid (2 ^ nE n ((n + n) + (s + s)) l r) x) (he : x.e = n + ((n + n) + (s + s)))
    (hfc : FC (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V))
      (2 ^ bE n ((n + n) + (s + s)) l r)) (2 ^ nE n ((n + n) + (s + s)) l r)) x) :
    ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
      (∀ j, resid (sysA c S) (sysB U V) (repPt num) j ≤ 0) ∧
      ∀ u : Fin n → ℝ, (∀ j, resid (sysA c S) (sysB U V) u j ≤ 0) →
        Gain M (repPt num) u ≤ 1 / 2 ^ r := by
  have cast_le : ∀ z : ℤ, z.natAbs ≤ H → |(z : ℝ)| ≤ (H : ℝ) := fun z h => by
    rw [← natAbs_real]; exact_mod_cast h
  obtain ⟨hA, hb⟩ := sys_bound (c := c) (U := U) (V := V) (S := S) (H := (H : ℝ))
    (by exact_mod_cast hH1) (cast_le c hc) (cast_le U hU) (cast_le V hV)
  obtain ⟨num, hpos, hfeas, -, hgain⟩ := pd_repair_scaled M (sysA c S) (sysB U V)
    (l := l) (r := r) (H := (H : ℝ)) hl hn hm (Nat.cast_nonneg _) (by exact_mod_cast hHl)
    hA hb (fun y h => sys_box y h) hu₀ hx he hfc
  exact ⟨num, hpos, hfeas, fun u hu => hgain u (sys_box u hu) hu⟩

/-! ### The shared code and its meaning -/

/-- **The shared concrete data**: `(n, sets, c, U, V, src)`. -/
abbrev PDCode := ℕ × List (List ℕ) × ℤ × ℤ × ℤ × List ℕ

/-- **`d` lists the system `sysA c S`, `sysB U V` on `Fin n` with the matching `M`.** -/
structure PDAgree (d : PDCode) (n s : ℕ) (M : Matching (Fin n)) (S : Fin s → Finset (Fin n))
    (c U V : ℤ) : Prop where
  dim : d.1 = n
  len : d.2.1.length = s
  mem : ∀ (k : Fin s) (i : Fin n), i.val ∈ d.2.1.getD k.val [] ↔ i ∈ S k
  lt : ∀ L ∈ d.2.1, ∀ a ∈ L, a < n
  nodup : ∀ L ∈ d.2.1, L.Nodup
  cc : d.2.2.1 = c
  cU : d.2.2.2.1 = U
  cV : d.2.2.2.2.1 = V
  len_src : d.2.2.2.2.2.length = n
  src : ∀ i : Fin n, d.2.2.2.2.2.getD i.val 0 = ((M.src i).map (fun j => j.val + 1)).getD 0

/-- Entry bound from the three integers. -/
def hOf (c U V : ℤ) : ℕ := c.natAbs + U.natAbs + V.natAbs + 1
/-- Number of rows. -/
def mOf (n s : ℕ) : ℕ := (n + n) + (s + s)
/-- The unary bit-length parameter `l = n + m + H`. -/
def lOf (n s : ℕ) (c U V : ℤ) : ℕ := n + mOf n s + hOf c U V

/-- `H` of a code. -/
def pdH (d : PDCode) : ℕ := hOf d.2.2.1 d.2.2.2.1 d.2.2.2.2.1
/-- `m` of a code. -/
def pdM (d : PDCode) : ℕ := mOf d.1 d.2.1.length
/-- `l` of a code. -/
def pdL (d : PDCode) : ℕ := lOf d.1 d.2.1.length d.2.2.1 d.2.2.2.1 d.2.2.2.2.1
/-- **Exponent of `B`** from the code and the tolerance exponent `r`. -/
def pdB (q : PDCode × ℕ) : ℕ := bE q.1.1 (pdM q.1) (pdL q.1) q.2
/-- **Exponent of `N`.** -/
def pdN (q : PDCode × ℕ) : ℕ := nE q.1.1 (pdM q.1) (pdL q.1) q.2

lemma pdL_bounds (n s : ℕ) (c U V : ℤ) :
    1 ≤ lOf n s c U V ∧ n + 1 ≤ 2 ^ lOf n s c U V ∧ mOf n s ≤ 2 ^ lOf n s c U V ∧
      hOf c U V ≤ 2 ^ lOf n s c U V := by
  have h := Nat.lt_two_pow_self (n := lOf n s c U V)
  simp only [lOf, hOf] at h ⊢
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma pdB_eq {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ} (h : PDAgree d n s M S c U V) (r : ℕ) :
    pdB (d, r) = bE n (mOf n s) (lOf n s c U V) r := by
  simp only [pdB, pdM, pdL, h.dim, h.len, h.cc, h.cU, h.cV]

lemma pdN_eq {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)}
    {c U V : ℤ} (h : PDAgree d n s M S c U V) (r : ℕ) :
    pdN (d, r) = nE n (mOf n s) (lOf n s c U V) r := by
  simp only [pdN, pdM, pdL, h.dim, h.len, h.cc, h.cU, h.cV]

/-- **Endpoint theorem at the scales of an agreeing code.** -/
theorem code_endpoint {d : PDCode} {n s : ℕ} {M : Matching (Fin n)}
    {S : Fin s → Finset (Fin n)} {c U V : ℤ} (h : PDAgree d n s M S c U V) (r : ℕ)
    {u₀ : Fin n → ℝ} (hu₀ : ∀ j, resid (sysA c S) (sysB U V) u₀ j ≤ 0)
    {x : Node (n + mOf n s)} (hx : Valid (2 ^ pdN (d, r)) x) (he : x.e = n + mOf n s)
    (hfc : FC (sCol (pdF M.apply (rA (sysA c S)) (rb (sysB U V)) (2 ^ pdB (d, r)))
      (2 ^ pdN (d, r))) x) :
    ∃ num : Fin (n + 1) → ℤ, 0 < num (Fin.last n) ∧
      (∀ j, resid (sysA c S) (sysB U V) (repPt num) j ≤ 0) ∧
      ∀ u : Fin n → ℝ, (∀ j, resid (sysA c S) (sysB U V) u j ≤ 0) →
        Gain M (repPt num) u ≤ 1 / 2 ^ r := by
  rw [pdN_eq h] at hx hfc
  rw [pdB_eq h] at hfc
  obtain ⟨hl, hn, hm, hH⟩ := pdL_bounds n s c U V
  exact sys_endpoint M c U V S (H := hOf c U V) (by simp [hOf]) (by simp [hOf]; omega)
    (by simp [hOf]; omega) (by simp [hOf]; omega) hl hn hm hH hu₀ hx he hfc

/-! ### Class (1) -/

/-- The star of vertex `v` in a coded matching instance: the edges listing `v`. -/
def star1C (c : MICode) (v : ℕ) : List ℕ :=
  (List.range c.2.1).filter fun k => decide (v ∈ c.2.2.1.getD k [])

/-- **Class (1) shared data.** -/
def toPD1 (c : MICode) : PDCode :=
  (c.2.1, (List.range c.1).map (star1C c), 1, 1, -1, c.2.2.2.2.1)

theorem poly_toPD1 : Poly toPD1 := by
  have hs : Poly (fun q : MICode × ℕ => star1C q.1 q.2) := by
    unfold star1C
    exact filterFn (p := fun q : (MICode × ℕ) × ℕ => decide (q.1.2 ∈ q.1.1.2.2.1.getD q.2 []))
      (memFn (snd.comp fst) ((getD ([] : List ℕ)).comp
        ((fst.comp (snd.comp (snd.comp (fst.comp fst)))).pair snd)))
      (range.comp (fst.comp (snd.comp fst)))
  have hl : Poly (fun c : MICode => (List.range c.1).map (star1C c)) :=
    mapFn (f := fun q : MICode × ℕ => star1C q.1 q.2) hs (range.comp fst)
  unfold toPD1
  exact (fst.comp snd).pair (hl.pair ((const _).pair ((const _).pair ((const _).pair
    (fst.comp (snd.comp (snd.comp (snd.comp snd))))))))

lemma getD_range_map {β : Type} (f : ℕ → List β) {K k : ℕ} (hk : k < K) :
    ((List.range K).map f).getD k [] = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- **Every valid class (1) code gives agreeing shared data.** -/
theorem agree_toPD1 {c : MICode} {A : MatchingInstance} (h : Agree1 c A) :
    PDAgree (toPD1 c) A.H.ne A.H.nv A.M (star1 A) 1 1 (-1) where
  dim := h.ne
  len := by simp [toPD1, h.nv]
  mem k i := by
    simp only [toPD1]
    rw [getD_range_map _ (by rw [h.nv]; exact k.isLt)]
    simp only [star1C, List.mem_filter, List.mem_range, decide_eq_true_eq, star1,
      Finset.mem_filter, Finset.mem_univ, true_and, h.ne]
    exact ⟨fun hh => (h.edge i k).mpr hh.2, fun hh => ⟨i.isLt, (h.edge i k).mp hh⟩⟩
  lt L hL a ha := by
    simp only [toPD1, List.mem_map, List.mem_range] at hL
    obtain ⟨v, -, rfl⟩ := hL
    simp only [star1C, List.mem_filter, List.mem_range] at ha
    exact h.ne ▸ ha.1
  nodup L hL := by
    simp only [toPD1, List.mem_map, List.mem_range] at hL
    obtain ⟨v, -, rfl⟩ := hL
    exact (List.nodup_range).filter _
  cc := rfl
  cU := rfl
  cV := rfl
  len_src := h.len_src
  src := h.src

/-- **Class (1) at the code's scales**: every valid code `c` of `A`, every `r` with
`2^{-r} ≤ ρ`, every valid fully coloured top node of the signed colouring of the system
listed by `toPD1 c` at `B = 2^pdB`, `N = 2^pdN` ⇒ an exact rational VI solution. -/
theorem class1_code {c : MICode} {A : MatchingInstance} (h : Agree1 c A) {ρ : ℝ} (hρ : 0 < ρ)
    {r : ℕ} (hr : 1 / 2 ^ r ≤ ρ) {x : Node (A.H.ne + mOf A.H.ne A.H.nv)}
    (hx : Valid (2 ^ pdN (toPD1 c, r)) x) (he : x.e = A.H.ne + mOf A.H.ne A.H.nv)
    (hfc : FC (sCol (pdF A.M.apply (rA (sysA 1 (star1 A))) (rb (sysB 1 (-1)))
      (2 ^ pdB (toPD1 c, r))) (2 ^ pdN (toPD1 c, r))) x) :
    ∃ num : Fin (A.H.ne + 1) → ℤ, 0 < num (Fin.last _) ∧
      SolvesVI A.H.matchingPolytope A.M ρ (repPt num) := by
  obtain ⟨num, hpos, hfeas, hgain⟩ := code_endpoint (agree_toPD1 h) r (pm_feas A) hx he hfc
  exact ⟨num, hpos, (feas1 A _).mp hfeas, fun z hz =>
    gain_le_of_Gain hρ (hgain z ((feas1 A z).mpr hz)) hr⟩

/-! ### Class (2) -/

/-- `|σ − 1| ≤ p/q ⇔ qσ ≤ q + p ∧ −qσ ≤ p − q` for any representation `ζ = p/q`, `q > 0`. -/
lemma abs_iff_pq {p q : ℕ} (hq : 0 < q) {ζ : ℝ} (hζ : ζ = (p : ℝ) / q) (σ : ℝ) :
    |σ - 1| ≤ ζ ↔ ((q : ℤ) : ℝ) * σ ≤ ((q + p : ℤ) : ℝ) ∧
      -(((q : ℤ) : ℝ) * σ) ≤ ((p - q : ℤ) : ℝ) := by
  have hd : (0 : ℝ) < q := by exact_mod_cast hq
  have e1 : σ - 1 ≤ (p : ℝ) / q ↔ (σ - 1) * q ≤ p := le_div_iff₀ hd
  have e2 : -((p : ℝ) / q) ≤ σ - 1 ↔ -(p : ℝ) ≤ (σ - 1) * q := by
    rw [← neg_div, div_le_iff₀ hd]
  rw [hζ, abs_le, e1, e2]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- **The class (2) system for any representation `ζ = p/q` defines `polytope`.** -/
theorem feas2g (A : FullInstance) {p q : ℕ} (hq : 0 < q) (hζ : qv (p, q) = A.ζ)
    (y : Fin A.n → ℝ) :
    (∀ j, resid (sysA (q : ℤ) (sets2 A)) (sysB ((q : ℤ) + p) ((p : ℤ) - q)) y j ≤ 0) ↔
      y ∈ A.polytope := by
  have hζ' : (A.ζ : ℝ) = (p : ℝ) / q := by rw [← hζ, qv]; push_cast; rfl
  rw [sys_feas]
  constructor
  · rintro ⟨hc, hk⟩
    refine ⟨hc, fun T hT => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hT
    exact (abs_iff_pq hq hζ' _).mpr (by exact_mod_cast hk k)
  · rintro ⟨hc, hk⟩
    exact ⟨hc, fun k => by exact_mod_cast (abs_iff_pq hq hζ' _).mp (hk _ (List.get_mem _ _))⟩

/-- **Class (2) shared data**, with the coded (unreduced) `ζ = p/q`. -/
def toPD2 (c : FCode) : PDCode :=
  (c.1, c.2.1, (c.2.2.1.2 : ℤ), (c.2.2.1.2 : ℤ) + c.2.2.1.1, (c.2.2.1.1 : ℤ) - c.2.2.1.2,
    c.2.2.2.1)

theorem poly_toPD2 : Poly toPD2 := by
  unfold toPD2
  have hp : Poly (fun c : FCode => (c.2.2.1.1 : ℤ)) := ofNat.comp (fst.comp (fst.comp (snd.comp snd)))
  have hq : Poly (fun c : FCode => (c.2.2.1.2 : ℤ)) := ofNat.comp (snd.comp (fst.comp (snd.comp snd)))
  exact fst.pair ((fst.comp snd).pair (hq.pair ((IntPoly.addIntFn hq hp).pair
    ((IntPoly.subIntFn hp hq).pair (fst.comp (snd.comp (snd.comp snd)))))))

/-- **Every valid class (2) code gives agreeing shared data.** -/
theorem agree_toPD2 {c : FCode} {A : FullInstance} (h : Agree2 c A) :
    PDAgree (toPD2 c) A.n A.sets.length A.M (sets2 A) (c.2.2.1.2 : ℤ)
      ((c.2.2.1.2 : ℤ) + c.2.2.1.1) ((c.2.2.1.1 : ℤ) - c.2.2.1.2) := by
  have hlen : c.2.1.length = A.sets.length := by
    simpa using congrArg List.length h.sets
  have hk : ∀ k : Fin A.sets.length, (c.2.1.getD k.val []).toFinset =
      (A.sets.get k).map Fin.valEmbedding := fun k => by
    have := congrArg (fun L => L[k.val]?) h.sets
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact k.isLt),
      List.getElem?_eq_getElem k.isLt] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.isLt)]
    simpa using this
  refine ⟨h.n, hlen, fun k i => ?_, fun L hL a ha => ?_, h.sets_nodup, rfl, rfl, rfl,
    h.len_src, h.src⟩
  · simp only [toPD2]
    rw [← List.mem_toFinset, hk k]
    try simp [sets2]
    exact ⟨fun ⟨a, ha, e⟩ => Fin.ext e ▸ ha, fun hi => ⟨i, hi, rfl⟩⟩
  · obtain ⟨-, S, -, e⟩ := h.row_exact hL
    have : a ∈ L.toFinset := List.mem_toFinset.mpr ha
    rw [e] at this
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp this
    exact j.isLt

/-- The supplied strict point satisfies the coded system. -/
theorem x0_feas2g {c : FCode} {A : FullInstance} (h : Agree2 c A) :
    ∀ j, resid (sysA (c.2.2.1.2 : ℤ) (sets2 A))
      (sysB ((c.2.2.1.2 : ℤ) + c.2.2.1.1) ((c.2.2.1.1 : ℤ) - c.2.2.1.2))
      (fun i => (A.x0 i : ℝ)) j ≤ 0 := by
  rw [feas2g A h.ζ_den h.ζ]
  exact (feas2 A _).mp (x0_feas A)

/-- **Class (2) at the code's scales.** -/
theorem class2_code {c : FCode} {A : FullInstance} (h : Agree2 c A) {ρ : ℝ} (hρ : 0 < ρ)
    {r : ℕ} (hr : 1 / 2 ^ r ≤ ρ) {x : Node (A.n + mOf A.n A.sets.length)}
    (hx : Valid (2 ^ pdN (toPD2 c, r)) x) (he : x.e = A.n + mOf A.n A.sets.length)
    (hfc : FC (sCol (pdF A.M.apply (rA (sysA (c.2.2.1.2 : ℤ) (sets2 A)))
      (rb (sysB ((c.2.2.1.2 : ℤ) + c.2.2.1.1) ((c.2.2.1.1 : ℤ) - c.2.2.1.2)))
      (2 ^ pdB (toPD2 c, r))) (2 ^ pdN (toPD2 c, r))) x) :
    ∃ num : Fin (A.n + 1) → ℤ, 0 < num (Fin.last _) ∧
      SolvesVI A.polytope A.M ρ (repPt num) := by
  obtain ⟨num, hpos, hfeas, hgain⟩ := code_endpoint (agree_toPD2 h) r (x0_feas2g h) hx he hfc
  have hF := feas2g A h.ζ_den h.ζ
  exact ⟨num, hpos, (hF _).mp hfeas, fun z hz => gain_le_of_Gain hρ (hgain z ((hF z).mpr hz)) hr⟩

/-! ### Scales are `Poly` -/

theorem poly_pdB : Poly pdB := by
  unfold pdB pdM pdL bE tE dE kE wE lOf mOf hOf
  fun_prop

theorem poly_pdN : Poly pdN := by
  unfold pdN pdM pdL nE cE bE tE dE kE wE lOf mOf hOf
  fun_prop

/-! ### Index-level rows of a code (the interface of the sign circuit and the decoder) -/

/-- **Matrix entry `(j, i)` read from the code**: rows `e_i`, `−e_i`, `c 1_{S_k}`, `−c 1_{S_k}`. -/
def codeA (d : PDCode) (j i : ℕ) : ℤ :=
  if j < d.1 then (if i = j then 1 else 0)
  else if j < d.1 + d.1 then (if i = j - d.1 then -1 else 0)
  else if j < d.1 + d.1 + d.2.1.length then
    (if i ∈ d.2.1.getD (j - (d.1 + d.1)) [] then d.2.2.1 else 0)
  else if i ∈ d.2.1.getD (j - (d.1 + d.1) - d.2.1.length) [] then -d.2.2.1 else 0

/-- **Right side `j` read from the code.** -/
def codeB (d : PDCode) (j : ℕ) : ℤ :=
  if j < d.1 then 1 else if j < d.1 + d.1 then 0
  else if j < d.1 + d.1 + d.2.1.length then d.2.2.2.1 else d.2.2.2.2.1

/-- **Matching source of coordinate `i`**: `0`, or `j + 1`. -/
def srcC (d : PDCode) (i : ℕ) : ℕ := d.2.2.2.2.2.getD i 0

section Agree

variable {d : PDCode} {n s : ℕ} {M : Matching (Fin n)} {S : Fin s → Finset (Fin n)} {c U V : ℤ}

/-- **The code's entries are the system's.** -/
theorem codeA_eq (h : PDAgree d n s M S c U V) (j : Fin (mOf n s)) (i : Fin n) :
    codeA d j.val i.val = sysA c S j i := by
  have hn := h.dim; have hs := h.len
  unfold mOf at j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp only [sysA, Fin.append_left, boxRow, codeA, Fin.coe_castAdd, hn, a.isLt, if_true]
      by_cases e : i = a
      · subst e; simp
      · simp [Pi.single_apply, e, show i.val ≠ a.val from fun h => e (Fin.ext h)]
    · simp only [sysA, Fin.append_left, Fin.append_right, boxRow, codeA, Fin.coe_castAdd,
        Fin.coe_natAdd, hn, show ¬ n + a.val < n by omega, show n + a.val < n + n by omega,
        if_true, if_false, Nat.add_sub_cancel_left, Pi.neg_apply]
      by_cases e : i = a
      · subst e; simp
      · simp [Pi.single_apply, e, show i.val ≠ a.val from fun h => e (Fin.ext h)]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [sysA, Fin.append_right, Fin.append_left, setRow, codeA, Fin.coe_castAdd,
        Fin.coe_natAdd, hn, hs, show ¬ n + n + k.val < n by omega,
        show ¬ n + n + k.val < n + n by omega, show n + n + k.val < n + n + s by omega,
        if_true, if_false, Nat.add_sub_cancel_left]
      have this : (i.val ∈ d.2.1[k.val]?.getD []) ↔ i ∈ S k := h.mem k i
      by_cases e : i ∈ S k
      · simp [e, this.mpr e, h.cc]
      · have e' : ¬ (i.val ∈ d.2.1[k.val]?.getD []) := fun hh => e (this.mp hh)
        simp [e, e']
    · simp only [sysA, Fin.append_right, setRow, codeA, Fin.coe_natAdd, hn, hs,
        show ¬ n + n + (s + k.val) < n by omega, show ¬ n + n + (s + k.val) < n + n by omega,
        show ¬ n + n + (s + k.val) < n + n + s by omega, if_false, Pi.neg_apply,
        show n + n + (s + k.val) - (n + n) - s = k.val by omega]
      have this : (i.val ∈ d.2.1[k.val]?.getD []) ↔ i ∈ S k := h.mem k i
      by_cases e : i ∈ S k
      · simp [e, this.mpr e, h.cc]
      · have e' : ¬ (i.val ∈ d.2.1[k.val]?.getD []) := fun hh => e (this.mp hh)
        simp [e, e']

/-- **The code's right sides are the system's.** -/
theorem codeB_eq (h : PDAgree d n s M S c U V) (j : Fin (mOf n s)) :
    codeB d j.val = sysB (n := n) (s := s) U V j := by
  have hn := h.dim; have hs := h.len
  unfold mOf at j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · simp [sysB, codeB, hn, a.isLt]
    · simp only [sysB, Fin.append_left, Fin.append_right, codeB, Fin.coe_castAdd,
        Fin.coe_natAdd, hn, show ¬ n + a.val < n by omega, show n + a.val < n + n by omega,
        if_true, if_false]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [sysB, Fin.append_right, Fin.append_left, codeB, Fin.coe_castAdd,
        Fin.coe_natAdd, hn, hs, show ¬ n + n + k.val < n by omega,
        show ¬ n + n + k.val < n + n by omega, show n + n + k.val < n + n + s by omega,
        if_true, if_false, h.cU]
    · simp only [sysB, Fin.append_right, codeB, Fin.coe_natAdd, hn, hs,
        show ¬ n + n + (s + k.val) < n by omega, show ¬ n + n + (s + k.val) < n + n by omega,
        show ¬ n + n + (s + k.val) < n + n + s by omega, if_false, h.cV]

/-- **The code's sources are the matching's.** -/
theorem srcC_eq (h : PDAgree d n s M S c U V) (i : Fin n) :
    srcC d i.val = ((M.src i).map (fun j => j.val + 1)).getD 0 := h.src i

end Agree

theorem poly_codeA : Poly (fun q : PDCode × ℕ × ℕ => codeA q.1 q.2.1 q.2.2) := by
  unfold codeA
  have hm : ∀ (L : List (List ℕ)) (k : ℕ), L.getD k [] = L[k]?.getD [] := fun _ _ => rfl
  simp only [hm]
  fun_prop

theorem poly_codeB : Poly (fun q : PDCode × ℕ => codeB q.1 q.2) := by
  unfold codeB; fun_prop

theorem poly_srcC : Poly (fun q : PDCode × ℕ => srcC q.1 q.2) := by
  unfold srcC
  have hm : ∀ (L : List ℕ) (k : ℕ), L.getD k 0 = L[k]?.getD 0 := fun _ _ => rfl
  simp only [hm]
  fun_prop

end PDData
end Lemmata.PolyhedralPPAD
