module

public import Lemmata.PolyhedralPPAD.Complexity.GraphData
public import Lemmata.PolyhedralPPAD.Complexity.EnumLk
public import Lemmata.PolyhedralPPAD.Complexity.Digits

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bit placement and the allowed site entries

The site-table entries excluded by the
lookup polytope (`allowT`) are decided from rank codes by an explicit `Poly` program. This
gives the uniform enumeration of the subtype `{x // ¬ allowT …}` of `LkE`.

Placement facts for `encE E`:
* `fE_zero`, `fE_one`, `fE_lam`: the indices of `0`, `1` and `lam d` are `0`, `1` and `d`.
* `coordsF`: the coordinate indices of a site, and `rk i = siteCode (coordsF i)` (`rk_site`).
  `coordsF (emb z) = siteL z` (`coordsF_emb`). A site is an embedded point of `Λ^κ` iff all its
  coordinate indices are `< κ` (`mem_range_emb`).
* `info b = z ↔ numE b = valL κ (siteL z)` (`info_eq_iff`): the bit numbered `y` sits at the
  base-`κ` digits of `y`.

`allowC` decides `allowT` from `(stage, patterns, coordinate indices, entry index)`
(`allowT_iff`), using the rule codes `rsE`/`rpE` of `GraphData` for the addressed bits.
-/

namespace Lemmata.PolyhedralPPAD.AllowE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData

variable (E : EndOfLine)

/-! ### Indices of field elements -/

lemma fE_inj {a b : (encE E).F} (h : (fE E a).val = (fE E b).val) : a = b :=
  (fE E).injective (Fin.ext h)

lemma tdeg_pos : 0 < tdeg (graph E) := by
  have h1 := kap_lt (graph E); have h2 := kap_pos (graph E)
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, pow_zero] at h1; omega

lemma fE_zero : (fE E 0).val = 0 := by
  rw [← bv_vl, vl_zero]
  have := bv_of_bits (List.replicate (tdeg (graph E)) false) 0 (by simp)
  simpa using this

lemma fE_one : (fE E 1).val = 1 := by
  rw [← bv_vl]
  have hv : vl E 1 = GF2.oneL (tdeg (graph E)) := rfl
  rw [hv]
  obtain ⟨t, ht⟩ : ∃ t, tdeg (graph E) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (tdeg_pos E)).symm⟩
  rw [ht]
  have := bv_of_bits (GF2.oneL (t + 1)) 1 (by
    intro j hj
    rcases j with _ | j
    · simp [GF2.oneL]
    · simp [GF2.oneL, Nat.testBit_succ])
  rw [this, GF2.length_oneL]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

lemma fE_lam (d : Fin (encE E).κ) : (fE E ((encE E).lam d)).val = d.val := by
  rw [← bv_vl]
  have hv : vl E ((encE E).lam d) = List.ofFn fun j : Fin (tdeg (graph E)) => d.val.testBit j :=
    rfl
  rw [hv, bv_of_bits _ d.val (by intro j hj; simp), List.length_ofFn]
  exact Nat.mod_eq_of_lt (lt_trans d.isLt (kap_lt (graph E)))

lemma fE_bitF (b : Bool) : (fE E ((encE E).bitF b)).val = if b then 1 else 0 := by
  cases b
  · simp [Enc.bitF, fE_zero]
  · simp [Enc.bitF, fE_one]

/-! ### Coordinates of sites -/

/-- The coordinate indices of a site. -/
noncomputable def coordsF : (n : ℕ) → Sites (encE E).F n → List ℕ
  | 0, _ => []
  | n + 1, s => coordsF n (s : Sites (encE E).F n × (encE E).F).1 ++
      [(fE E (s : Sites (encE E).F n × (encE E).F).2).val]

lemma length_coordsF : ∀ (n : ℕ) (s : Sites (encE E).F n), (coordsF E n s).length = n
  | 0, _ => rfl
  | n + 1, s => by
      show (coordsF E n _ ++ _).length = _
      rw [List.length_append, length_coordsF n]; rfl

/-- **The code of a site** is `siteCode` of its coordinate indices. -/
theorem rk_site : ∀ (n : ℕ) (s : Sites (encE E).F n), rk s = siteCode (coordsF E n s)
  | 0, _ => rfl
  | n + 1, s => by
      have hrs : rk s = Enum.pc (rk (s : Sites (encE E).F n × (encE E).F).1)
          (rk (s : Sites (encE E).F n × (encE E).F).2) := rfl
      show rk s = siteCode (coordsF E n _ ++ _)
      rw [hrs, rk_site n, rk_F, siteCode_append]

lemma coordsF_inj (n : ℕ) {s s' : Sites (encE E).F n} (h : coordsF E n s = coordsF E n s') :
    s = s' := Ranked.inj (by rw [rk_site, rk_site, h])

/-- Coordinates of an embedded point. -/
theorem coordsF_emb : ∀ (n : ℕ) (z : Sites (Fin (encE E).κ) n),
    coordsF E n (emb (encE E).lam n z) = siteL n z
  | 0, _ => rfl
  | n + 1, z => by
      show coordsF E n (emb (encE E).lam n (z : Sites (Fin (encE E).κ) n × Fin (encE E).κ).1) ++
        [(fE E ((encE E).lam (z : Sites (Fin (encE E).κ) n × Fin (encE E).κ).2)).val] = _
      rw [coordsF_emb n, fE_lam]; rfl

lemma siteL_lt {κ : ℕ} : ∀ (n : ℕ) (z : Sites (Fin κ) n), ∀ d ∈ siteL n z, d < κ
  | 0, _, d, h => by simp [siteL] at h
  | n + 1, z, d, h => by
      change d ∈ siteL n (z : Sites (Fin κ) n × Fin κ).1 ++ [(z : Sites (Fin κ) n × Fin κ).2.val]
        at h
      rcases List.mem_append.1 h with h | h
      · exact siteL_lt n _ d h
      · simp at h; rw [h]; exact Fin.isLt _

/-- **A site is embedded iff its coordinate indices are `< κ`.** -/
theorem mem_range_emb : ∀ (n : ℕ) (s : Sites (encE E).F n),
    (∃ z, emb (encE E).lam n z = s) ↔ ∀ d ∈ coordsF E n s, d < (encE E).κ
  | n, s => by
      constructor
      · rintro ⟨z, rfl⟩; rw [coordsF_emb]; exact siteL_lt n z
      · intro h
        induction n with
        | zero => exact ⟨(), rfl⟩
        | succ n ih =>
            obtain ⟨s1, a⟩ := (s : Sites (encE E).F n × (encE E).F)
            have hc : coordsF E (n + 1) ((s1, a) : Sites (encE E).F n × (encE E).F) =
                coordsF E n s1 ++ [(fE E a).val] := rfl
            rw [hc] at h
            obtain ⟨z1, hz1⟩ := ih s1 fun d hd => h d (List.mem_append_left _ hd)
            have ha : (fE E a).val < (encE E).κ := h _ (by simp)
            refine ⟨((z1, ⟨(fE E a).val, ha⟩) : Sites (Fin (encE E).κ) n × Fin (encE E).κ), ?_⟩
            show ((emb (encE E).lam n z1, (encE E).lam ⟨(fE E a).val, ha⟩) :
              Sites (encE E).F n × (encE E).F) = (s1, a)
            rw [hz1]
            congr 1
            exact fE_inj E (by rw [fE_lam])

/-! ### The placement of the bits -/

/-- The value of a digit list in base `κ`, most significant first. -/
def valL (κ : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun acc d => acc * κ + d) 0

lemma valL_append (κ : ℕ) (ds : List ℕ) (d : ℕ) : valL κ (ds ++ [d]) = valL κ ds * κ + d := by
  simp [valL, List.foldl_append]

lemma valL_digitsL (κ : ℕ) (hκ : 0 < κ) : ∀ (n x : ℕ), valL κ (digitsL κ n x) = x % κ ^ n
  | 0, x => by simp [valL, digitsL, Nat.mod_one]
  | n + 1, x => by
      rw [digitsL, valL_append, valL_digitsL κ hκ n, pow_succ, mul_comm (κ ^ n) κ, Nat.mod_mul]
      ring

lemma digitsL_valL (κ : ℕ) (hκ : 0 < κ) : ∀ (ds : List ℕ), (∀ d ∈ ds, d < κ) →
    digitsL κ ds.length (valL κ ds) = ds := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton ds d ih =>
      intro h
      have hd : d < κ := h d (by simp)
      rw [List.length_append, List.length_singleton, digitsL, valL_append,
        Nat.add_comm (valL κ ds * κ) d, Nat.add_mul_div_right _ _ hκ, Nat.div_eq_of_lt hd,
        zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
        ih fun d' hd' => h d' (List.mem_append_left _ hd')]

lemma valL_lt (κ : ℕ) : ∀ (ds : List ℕ), (∀ d ∈ ds, d < κ) → valL κ ds < κ ^ ds.length := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro _; simp [valL]
  | append_singleton ds d ih =>
      intro h
      have hd : d < κ := h d (by simp)
      have := ih fun d' hd' => h d' (List.mem_append_left _ hd')
      rw [valL_append, List.length_append, List.length_singleton, pow_succ]
      nlinarith

lemma kappa_eq : (encE E).κ = kap (graph E) := rfl

lemma numE_lt_pow (b : Bits (graph E)) : (numE E b).val < (encE E).κ ^ (encE E).κ := by
  have h1 := (numE E b).isLt
  have h2 := bits_le (graph E)
  rw [Lookup.card_sites, Fintype.card_fin] at h2
  exact lt_of_lt_of_le h1 h2

/-- **The bit numbered `y` sits at the base-`κ` digits of `y`.** -/
theorem info_eq_iff (b : Bits (graph E)) (z : Sites (Fin (encE E).κ) (encE E).κ) :
    (encE E).info b = z ↔ (numE E b).val = valL (encE E).κ (siteL _ z) := by
  have hinfo : siteL _ ((encE E).info b) = digitsL (encE E).κ (encE E).κ (numE E b).val :=
    siteL_info (graph E) (numE E) b
  have hκ : 0 < (encE E).κ := (encE E).hκ
  constructor
  · rintro rfl
    rw [hinfo, valL_digitsL _ hκ, Nat.mod_eq_of_lt (numE_lt_pow E b)]
  · intro h
    apply siteL_inj
    rw [hinfo, h]
    have := digitsL_valL (encE E).κ hκ (siteL _ z) (siteL_lt _ z)
    rwa [length_siteL] at this


/-! ### Deciding the allowed entries -/

/-- A pattern as a list of `0/1`, the entries of its rank code. -/
def patL (f : Fin 3 → Bool) : List ℕ := List.ofFn fun k => if f k then 1 else 0

/-- The addressed-bit condition of a rule code `r` for the bit numbered `y` and entry `a`. -/
def ruleOK (L1 y a : ℕ) (r : RC) (p : List ℕ) : Bool :=
  (!decide (y = L1 + r.1.1) || decide (a = p[0]?.getD 0)) &&
    (!decide (y = L1 + r.1.2.1) || decide (a = p[1]?.getD 0)) &&
    (!decide (y = L1 + r.1.2.2) || decide (a = p[2]?.getD 0))

/-- The value of a digit list, capped at `B` at every step (so it is never large in unary). -/
def valC (B κ : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun acc d => min B (acc * κ + d)) 0

lemma valC_eq (B κ : ℕ) (ds : List ℕ) : valC B κ ds = min B (valL κ ds) := by
  suffices h : ∀ acc, ds.foldl (fun acc d => min B (acc * κ + d)) (min B acc) =
      min B (ds.foldl (fun acc d => acc * κ + d) acc) by
    have := h 0; simpa [valC, valL] using this
  induction ds with
  | nil => intro acc; rfl
  | cons d ds ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      rcases Nat.eq_zero_or_pos κ with hk | hk
      · subst hk; simp
      by_cases ha : acc ≤ B
      · rw [min_eq_right ha]
      · rw [min_eq_left (by omega : B ≤ acc)]
        have : B ≤ B * κ := Nat.le_mul_of_pos_right B hk
        have : B ≤ acc * κ := le_trans this (Nat.mul_le_mul_right κ (by omega))
        rw [min_eq_left (by omega : B ≤ B * κ + d), min_eq_left (by omega : B ≤ acc * κ + d)]

/-- **The decision of `allowT`** from the stage `s`, the patterns, the coordinate indices of the
site and the index of the entry. -/
def allowC (l : List Bool) (s : ℕ) (p1 p2 ds : List ℕ) (a : ℕ) : Bool :=
  if ds.any (fun d => decide (kOf l ≤ d)) then true
  else if valC (bitsOf l) (kOf l) ds < bitsOf l then
    decide (a ≤ 1) &&
      (if valC (bitsOf l) (kOf l) ds < lOf l - 1 then
        decide (a = if valC (bitsOf l) (kOf l) ds + 1 ≤ s then 1 else 0) else true) &&
      ruleOK (lOf l - 1) (valC (bitsOf l) (kOf l) ds) a (rsE l s) p1 &&
      ruleOK (lOf l - 1) (valC (bitsOf l) (kOf l) ds) a (rpE l s) p2
  else decide (a = 0)

lemma ruleOK_iff (L1 y a : ℕ) (r : Rule (graph E).Pos) (f : Fin 3 → Bool) :
    ruleOK L1 y a (rcode (pnE E) r) (patL f) = true ↔
      ∀ k : Fin 3, y = L1 + pnE E (r.a k) → a = if f k then 1 else 0 := by
  unfold ruleOK rcode patL
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero_pi, imp_iff_not_or]
  simp [List.getElem?_ofFn, and_assoc]

lemma numE_inr (p : (graph E).Pos) : (numE E (Sum.inr p)).val = (graph E).L - 1 + pnE E p :=
  numE_pnE E p

lemma numE_inj {b b' : Bits (graph E)} (h : (numE E b).val = (numE E b').val) : b = b' :=
  (numE E).injective (Fin.ext h)

lemma numE_surj (y : ℕ) (hy : y < Fintype.card (Bits (graph E))) : ∃ b, (numE E b).val = y := by
  have hs : Function.Surjective (numE E) :=
    (Fintype.bijective_iff_injective_and_card (numE E)).2 ⟨(numE E).injective, by simp⟩ |>.2
  obtain ⟨b, hb⟩ := hs ⟨y, hy⟩
  exact ⟨b, by rw [hb]⟩

lemma eq_iff_fE (a b : (encE E).F) : a = b ↔ (fE E a).val = (fE E b).val :=
  ⟨fun h => h ▸ rfl, fun h => fE_inj E h⟩

/-- **`allowB` from the number of the bit.** -/
theorem allowB_iff (β : Branch (graph E)) (b : Bits (graph E)) (a : (encE E).F) :
    (encE E).allowB β b a ↔ (fE E a).val ≤ 1 ∧
      ((numE E b).val < (graph E).L - 1 →
        (fE E a).val = if (numE E b).val + 1 ≤ β.1.val then 1 else 0) ∧
      (∀ k : Fin 3, (numE E b).val = (graph E).L - 1 + pnE E (((graph E).rs β.1).a k) →
        (fE E a).val = if β.2.1 k then 1 else 0) ∧
      (∀ k : Fin 3, (numE E b).val = (graph E).L - 1 + pnE E (((graph E).rp β.1).a k) →
        (fE E a).val = if β.2.2 k then 1 else 0) := by
  unfold Enc.allowB
  have h01 : (a = 0 ∨ a = 1) ↔ (fE E a).val ≤ 1 := by
    rw [eq_iff_fE E a 0, eq_iff_fE E a 1, fE_zero, fE_one]; omega
  have hst : (∀ j, b = Sum.inl j → a = (encE E).bitF (Enc.stageBit β.1 j)) ↔
      ((numE E b).val < (graph E).L - 1 →
        (fE E a).val = if (numE E b).val + 1 ≤ β.1.val then 1 else 0) := by
    rcases b with j | p
    · simp only [Sum.inl.injEq, forall_eq', eq_iff_fE, fE_bitF, Enc.stageBit, decide_eq_true_eq]
      rw [numE_val]
      exact ⟨fun h _ => h, fun h => h j.isLt⟩
    · simp only [reduceCtorEq, false_imp_iff, implies_true, true_iff]
      intro h
      rw [numE_inr] at h; omega
  have hr : ∀ (r : Rule (graph E).Pos) (f : Fin 3 → Bool),
      (∀ k, b = Sum.inr (r.a k) → a = (encE E).bitF (f k)) ↔
      (∀ k : Fin 3, (numE E b).val = (graph E).L - 1 + pnE E (r.a k) →
        (fE E a).val = if f k then 1 else 0) := by
    intro r f
    refine forall_congr' fun k => ?_
    rw [eq_iff_fE, fE_bitF]
    constructor
    · intro h hk; exact h (numE_inj E (by rw [hk, numE_inr]))
    · intro h hk; exact h (by rw [hk, numE_inr])
  rw [h01, hst, hr, hr]

/-- **`allowT` is decided by `allowC`** on the codes. -/
theorem allowT_iff (β : Branch (graph E)) (i : Sites (encE E).F (encE E).κ) (a : (encE E).F) :
    (encE E).allowT β i a ↔
      allowC E.encode β.1.val (patL β.2.1) (patL β.2.2) (coordsF E _ i) (fE E a).val = true := by
  have hk : kOf E.encode = (encE E).κ := kOf_encode E
  have hb : bitsOf E.encode = Fintype.card (Bits (graph E)) := bitsOf_encode E
  have hl : lOf E.encode = (graph E).L := lOf_encode E
  have hemb := Enc.emb_inj' (encE E).lam_inj (encE E).κ
  unfold allowC Enc.allowT Enc.site
  rw [hk, hb, hl]
  by_cases hA : (coordsF E _ i).any (fun d => decide ((encE E).κ ≤ d)) = true
  · rw [if_pos hA]
    have hn : ¬ ∃ z, emb (encE E).lam (encE E).κ z = i := by
      rw [mem_range_emb]
      intro h
      obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 hA
      have := h d hd; simp at hd'; omega
    simp only [iff_true]
    exact ⟨fun b hb' => absurd ⟨_, hb'⟩ hn, fun z hz _ => absurd ⟨z, hz⟩ hn⟩
  rw [if_neg hA]
  have hall : ∀ d ∈ coordsF E _ i, d < (encE E).κ := by
    intro d hd
    by_contra h
    exact hA (List.any_eq_true.2 ⟨d, hd, by simp; omega⟩)
  obtain ⟨z, rfl⟩ := (mem_range_emb E _ i).2 hall
  rw [coordsF_emb]
  have hsite : ∀ b, emb (encE E).lam (encE E).κ ((encE E).info b) =
      emb (encE E).lam (encE E).κ z ↔ (numE E b).val = valL (encE E).κ (siteL _ z) := by
    intro b
    rw [← info_eq_iff]
    exact ⟨fun h => hemb h, fun h => h ▸ rfl⟩
  rw [valC_eq]
  by_cases hy : valL (encE E).κ (siteL _ z) < Fintype.card (Bits (graph E))
  · rw [min_eq_right hy.le, if_pos hy]
    obtain ⟨b0, hb0⟩ := numE_surj E _ hy
    have hrs := rsE_eq E β.1
    have hrp := rpE_eq E β.1
    rw [← hrs, ← hrp, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, ruleOK_iff,
      ruleOK_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, -⟩
      have := (allowB_iff E β b0 a).1 (h1 b0 ((hsite b0).2 hb0))
      rw [hb0] at this
      obtain ⟨c1, c2, c3, c4⟩ := this
      refine ⟨⟨⟨c1, ?_⟩, c3⟩, c4⟩
      by_cases hc : valL (encE E).κ (siteL _ z) < (graph E).L - 1
      · rw [if_pos hc, decide_eq_true_eq]; exact c2 hc
      · rw [if_neg hc]
    · rintro ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
      refine ⟨fun b hb' => ?_, fun z' hz' hno => ?_⟩
      · have hbb : b = b0 := numE_inj E (by rw [(hsite b).1 hb', hb0])
        subst hbb
        rw [allowB_iff, hb0]
        refine ⟨c1, fun hc => ?_, c3, c4⟩
        rw [if_pos hc] at c2; simpa using c2
      · exact absurd ((info_eq_iff E b0 z').2 (by rw [hb0, hemb hz'])) (hno b0)
  · rw [min_eq_left (not_lt.1 hy), if_neg (lt_irrefl _)]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨-, h2⟩
      have := h2 z rfl (fun b hbz => hy (by
        rw [← (info_eq_iff E b z).1 hbz]; exact (numE E b).isLt))
      rw [this, fE_zero]
    · intro ha
      refine ⟨fun b hb' => absurd ((hsite b).1 hb' ▸ (numE E b).isLt) hy, fun z' _ _ => ?_⟩
      exact fE_inj E (by rw [ha, fE_zero])


/-! ### Reading the codes -/

/-- The first component of `pc a b`. -/
def pfst (c : List ℕ) : List ℕ := (c.drop 1).take (c.headD 0)
/-- The second component of `pc a b`. -/
def psnd (c : List ℕ) : List ℕ := c.drop (c.headD 0 + 2)

lemma pfst_pc (a b : List ℕ) : pfst (Enum.pc a b) = a := by simp [pfst, Enum.pc_eq]
lemma psnd_pc (a b : List ℕ) : psnd (Enum.pc a b) = b := by
  simp only [psnd, Enum.pc_eq, List.headD_cons, List.append_nil]
  rw [show a.length + 2 = (a.length + 1) + 1 by omega, List.drop_succ_cons,
    ← List.singleton_append, ← List.append_assoc, List.drop_left' (by simp)]

/-- The entry `k` of a code (`0` past its end). -/
def entry (xs : List ℕ) (k : ℕ) : ℕ := xs[k]?.getD 0

/-- The `0/1` entries of the code of a pattern. -/
def patOf (xs : List ℕ) : List ℕ := [entry xs 1, entry xs 3, entry xs 5]

lemma rk_pat (p : Fin 3 → Bool) :
    rk p = [1, if p 0 then 1 else 0, 1, if p 1 then 1 else 0, 1, if p 2 then 1 else 0] := rfl

lemma patOf_rk (p : Fin 3 → Bool) : patOf (rk p) = patL p := by
  rw [rk_pat]; rfl

/-- The digits of a site code with `k` digits. -/
def digOf (k : ℕ) (xs : List ℕ) : List ℕ := (List.range k).map fun j => entry xs (k + 2 * j + 1)

lemma siteCode_eq : ∀ ds : List ℕ, siteCode ds =
    (List.range ds.length).reverse.map (3 * ·) ++ ds.flatMap (fun d => [1, d]) := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds d ih =>
      rw [siteCode_append, ih, Enum.pc_eq]
      simp [List.range_succ, List.flatMap_append, List.length_flatMap]
      omega

lemma flat_get : ∀ (ds : List ℕ) (j : ℕ), j < ds.length →
    (ds.flatMap fun d => [1, d])[2 * j + 1]? = ds[j]?
  | [], _, h => by simp at h
  | d :: ds, 0, _ => rfl
  | d :: ds, j + 1, h => by
      rw [List.flatMap_cons, show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
        List.getElem?_append_right (by simp), show 2 * j + 1 + 2 - [1, d].length = 2 * j + 1 by simp,
        flat_get ds j (by simpa using h)]
      simp

lemma digOf_siteCode (ds : List ℕ) : digOf ds.length (siteCode ds) = ds := by
  apply List.ext_getElem (by simp [digOf])
  intro j h1 h2
  simp only [digOf, List.length_map, List.length_range] at h1
  simp only [digOf, entry, List.getElem_map, List.getElem_range, siteCode_eq]
  have hl : ((List.range ds.length).reverse.map (3 * ·)).length = ds.length := by simp
  rw [List.getElem?_append_right (by rw [hl]; omega), List.length_map, List.length_reverse,
    List.length_range, show ds.length + 2 * j + 1 - ds.length = 2 * j + 1 by omega,
    flat_get ds j h1, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The test on the code of `(β, i, a)`**: not allowed. -/
def qAllow (p : List Bool × List ℕ) : Bool :=
  !allowC p.1 ((pfst (pfst p.2)).headD 0) (patOf (pfst (psnd (pfst p.2))))
    (patOf (psnd (psnd (pfst p.2)))) (digOf (kOf p.1) (pfst (psnd p.2)))
    ((psnd (psnd p.2)).headD 0)

theorem qAllow_rk (x : Branch (graph E) × Sites (encE E).F (encE E).κ × (encE E).F) :
    qAllow (E.encode, rk x) = true ↔ ¬ (encE E).allowT x.1 x.2.1 x.2.2 := by
  obtain ⟨⟨s, p1, p2⟩, i, a⟩ := x
  have hx : rk (((s, p1, p2), i, a) : Branch (graph E) × Sites (encE E).F (encE E).κ × (encE E).F) =
      Enum.pc (Enum.pc [s.val] (Enum.pc (rk p1) (rk p2))) (Enum.pc (rk i) (rk a)) := rfl
  have hd : digOf (kOf E.encode) (rk i) = coordsF E _ i := by
    rw [kOf_encode, rk_site]
    have := digOf_siteCode (coordsF E _ i)
    rwa [length_coordsF] at this
  unfold qAllow
  simp only [hx, pfst_pc, psnd_pc, patOf_rk, rk_F, List.headD_cons]
  rw [hd, Bool.not_eq_true', ← Bool.not_eq_true, allowT_iff]

end Lemmata.PolyhedralPPAD.AllowE

/-! ### Cost and the enumeration -/

namespace Lemmata.PolyhedralPPAD.AllowE

open Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData Enum
open Superstring.BitCode Superstring.BitCode.Poly

theorem poly_valC : Poly (fun p : (ℕ × ℕ) × List ℕ => valC p.1.1 p.1.2 p.2) := by
  have hf : Poly (fun q : ((ℕ × ℕ) × ℕ) × ℕ => (q.1.1, min q.1.1.1 (q.1.2 * q.1.1.2 + q.2))) := by
    fun_prop
  have hfold := Poly.foldl (f := fun (q : (ℕ × ℕ) × ℕ) (d : ℕ) => (q.1, min q.1.1 (q.2 * q.1.2 + d)))
    hf (Polynomial.X + Polynomial.X) (by
    intro xs st j
    rcases st with ⟨⟨B, κ⟩, acc⟩
    have h1 : ∀ (ys : List ℕ) (c : ℕ), (ys.foldl (fun q d => (q.1, min q.1.1 (q.2 * q.1.2 + d)))
        ((B, κ), c)).1 = (B, κ) ∧ (ys.foldl (fun q d => (q.1, min q.1.1 (q.2 * q.1.2 + d)))
        ((B, κ), c)).2 ≤ max B c := by
      intro ys
      induction ys with
      | nil => intro c; exact ⟨rfl, le_max_right _ _⟩
      | cons y ys ih =>
          intro c
          simp only [List.foldl_cons]
          obtain ⟨e1, e2⟩ := ih (min B (c * κ + y))
          exact ⟨e1, le_trans e2 (max_le (le_max_left _ _) (le_trans (min_le_left _ _)
            (le_max_left _ _)))⟩
    obtain ⟨e1, e2⟩ := h1 (xs.take j) acc
    rw [← Prod.eta ((xs.take j).foldl _ _), e1]
    simp only [bitSize_prod, bitSize_nat, Polynomial.eval_add, Polynomial.eval_X]
    omega)
  have h := snd.comp (hfold.comp (snd.pair (fst.pair (const 0))))
  convert h using 1
  funext p
  rcases p with ⟨⟨B, κ⟩, ds⟩
  simp only [Function.comp_apply, valC]
  suffices H : ∀ (ys : List ℕ) (c : ℕ), (ys.foldl (fun q d => (q.1, min q.1.1 (q.2 * q.1.2 + d)))
      ((B, κ), c)).2 = ys.foldl (fun acc d => min B (acc * κ + d)) c from (H ds 0).symm
  intro ys
  induction ys with
  | nil => intro c; rfl
  | cons y ys ih => intro c; simp only [List.foldl_cons]; exact ih _

@[fun_prop] theorem valCFn {α : Type} [Coded α] {f g : α → ℕ} {h : α → List ℕ} (hf : Poly f)
    (hg : Poly g) (hh : Poly h) : Poly (fun a => valC (f a) (g a) (h a)) :=
  poly_valC.comp ((hf.pair hg).pair hh)

attribute [local irreducible] rsE rpE in
@[fun_prop] theorem rsEFn {α : Type} [Coded α] {f : α → List Bool} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => rsE (f a) (g a)) :=
  Poly.comp (g := fun p : List Bool × ℕ => rsE p.1 p.2) poly_rsE (hf.pair hg)
attribute [local irreducible] rsE rpE in
@[fun_prop] theorem rpEFn {α : Type} [Coded α] {f : α → List Bool} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => rpE (f a) (g a)) :=
  Poly.comp (g := fun p : List Bool × ℕ => rpE p.1 p.2) poly_rpE (hf.pair hg)
@[fun_prop] theorem kOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => kOf (f a)) := poly_kOf.comp hf
@[fun_prop] theorem lOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => lOf (f a)) := poly_lOf.comp hf
@[fun_prop] theorem bitsOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => bitsOf (f a)) := poly_bitsOf.comp hf

@[fun_prop] theorem ruleOKFn {α : Type} [Coded α] {L1 y a : α → ℕ} {r : α → RC} {p : α → List ℕ}
    (h1 : Poly L1) (h2 : Poly y) (h3 : Poly a) (h4 : Poly r) (h5 : Poly p) :
    Poly (fun x => ruleOK (L1 x) (y x) (a x) (r x) (p x)) := by
  unfold ruleOK; fun_prop

section
attribute [local irreducible] rsE rpE kOf lOf bitsOf valC ruleOK

theorem poly_allowC : Poly (fun p : List Bool × ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    allowC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  unfold allowC
  have hany : Poly (fun p : List Bool × ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
      p.2.2.2.2.1.any (fun d => decide (kOf p.1 ≤ d))) :=
    anyFn (p := fun q : (List Bool × ℕ × List ℕ × List ℕ × List ℕ × ℕ) × ℕ =>
      decide (kOf q.1.1 ≤ q.2)) (by fun_prop) (by fun_prop)
  fun_prop

end

@[fun_prop] theorem pfstFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => pfst (f a)) := by unfold pfst; fun_prop
@[fun_prop] theorem psndFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => psnd (f a)) := by unfold psnd; fun_prop
@[fun_prop] theorem patOfFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => patOf (f a)) := by unfold patOf entry; fun_prop

theorem poly_digOf : Poly (fun p : ℕ × List ℕ => digOf p.1 p.2) := by
  unfold digOf
  unfold entry
  exact mapFn (f := fun q : (ℕ × List ℕ) × ℕ => q.1.2[q.1.1 + 2 * q.2 + 1]?.getD 0)
    (by fun_prop) (by fun_prop)

@[fun_prop] theorem digOfFn {α : Type} [Coded α] {f : α → ℕ} {g : α → List ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => digOf (f a) (g a)) := poly_digOf.comp (hf.pair hg)

attribute [local irreducible] allowC pfst psnd patOf digOf kOf in
theorem poly_qAllow : Poly qAllow := by
  unfold qAllow
  have harg : Poly (fun p : List Bool × List ℕ => (p.1, (pfst (pfst p.2)).headD 0,
      patOf (pfst (psnd (pfst p.2))), patOf (psnd (psnd (pfst p.2))),
      digOf (kOf p.1) (pfst (psnd p.2)), (psnd (psnd p.2)).headD 0)) := by fun_prop
  exact not.comp (Poly.comp (g := fun p : List Bool × ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    allowC p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) poly_allowC harg)

open Classical in
/-- **The excluded site entries `{x // ¬ allowT x}` of `LkE`, uniformly.** -/
noncomputable def enumNotAllow : UEnum EndOfLine.encode (fun E =>
    {x : Branch (graph E) × Sites (encE E).F (encE E).κ × (encE E).F //
      ¬ (encE E).allowT x.1 x.2.1 x.2.2}) :=
  Enum.filter (Enum.prod enumBranch (Enum.prod enumSites enumF))
    (fun E x => ¬ (encE E).allowT x.1 x.2.1 x.2.2) qAllow poly_qAllow (fun E x => by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact qAllow_rk E x)

end Lemmata.PolyhedralPPAD.AllowE
