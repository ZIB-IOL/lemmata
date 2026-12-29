module

public import Lemmata.PolyhedralPPAD.Complexity.Enum
public import Lemmata.PolyhedralPPAD.Complexity.CanonE
public import Lemmata.PolyhedralPPAD.Size.Enc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform enumerations of the lookup types

Explicit `Poly` enumerations, uniform in `E` (input `E.encode`), of the
component types of the lookup variables `LkV` of `encE E`, by their rank codes.

* `enumF`: field elements, codes `[k]` for `k < 2ᵗ`.
* `enumB3`: `Fin 3 → Bool`, a constant list. `enumBranch`: `Fin L × (Fin 3 → Bool)²`.
* `enumSites`: `Sites F κ`. The code of the site with index `x` is `siteCode (digits_q x)`
  (`sites_code`). The count `q^κ` is computed with the cap `2^18·|Bits|^16 ≥ m` (`m_le`),
  which never binds.
-/

namespace Lemmata.PolyhedralPPAD.EnumLk

open Ranked Enum Lookup Coding LG Compiler Complexity ParseEOL Params Asm
open Superstring.BitCode Superstring.BitCode.Poly

/-! ### Site codes from digits -/

/-- The code of a site from its digits (most significant first). -/
def siteCode (ds : List ℕ) : List ℕ := ds.foldl (fun acc d => pc acc [d]) []

lemma siteCode_append (ds : List ℕ) (d : ℕ) : siteCode (ds ++ [d]) = pc (siteCode ds) [d] := by
  simp [siteCode, List.foldl_append]

section
variable {F : Type} [Ranked F] (q : ℕ) (ix : F ≃ Fin q) (hrk : ∀ a, rk a = [(ix a).val])
include hrk

/-- **Codes of sites**: exactly the `siteCode` of the digits of the indices `< qⁿ`. -/
theorem sites_code : ∀ n, (∀ s : Sites F n, ∃ x < q ^ n, rk s = siteCode (digitsL q n x)) ∧
    (∀ x < q ^ n, ∃ s : Sites F n, rk s = siteCode (digitsL q n x))
  | 0 => ⟨fun _ => ⟨0, by simp, rfl⟩, fun _ _ => ⟨(), rfl⟩⟩
  | n + 1 => by
      obtain ⟨ih1, ih2⟩ := sites_code n
      refine ⟨fun s => ?_, fun x hx => ?_⟩
      · obtain ⟨x', hx', he⟩ := ih1 (s : Sites F n × F).1
        have ha := (ix (s : Sites F n × F).2).isLt
        refine ⟨x' * q + (ix (s : Sites F n × F).2).val, ?_, ?_⟩
        · rw [pow_succ]
          have : x' + 1 ≤ q ^ n := hx'
          nlinarith
        · have hrs : rk s = pc (rk (s : Sites F n × F).1) (rk (s : Sites F n × F).2) := rfl
          have hq : 0 < q := by omega
          rw [hrs, he, hrk, digitsL, siteCode_append]
          congr 3
          · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha, zero_add]
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      · have hq : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · subst h; simp at hx
          · exact h
        have hx' : x / q < q ^ n := by
          rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hx
        obtain ⟨s', hs'⟩ := ih2 _ hx'
        let a : F := ix.symm ⟨x % q, Nat.mod_lt _ hq⟩
        let s : Sites F (n + 1) := ((s', a) : Sites F n × F)
        refine ⟨s, ?_⟩
        have hrs : rk s = pc (rk s') (rk a) := rfl
        rw [hrs, hs', hrk, digitsL, siteCode_append]
        simp [a]

end

/-! ### Cost of site codes -/

lemma bitSize_pc1 (a : List ℕ) (d : ℕ) : bitSize (pc a [d]) = bitSize a + a.length + d + 7 := by
  have h := bitSize_append a [1, d]
  simp only [pc_eq, List.length_singleton, List.singleton_append, List.append_nil] at *
  simp only [bitSize_cons, bitSize_nat, bitSize_nil] at h ⊢
  omega

lemma length_pc1 (a : List ℕ) (d : ℕ) : (pc a [d]).length = a.length + 3 := by
  simp [pc_eq]

lemma foldl_pc_bound (ds : List ℕ) (a : List ℕ) (D : ℕ) (hD : ∀ d ∈ ds, d ≤ D) :
    (ds.foldl (fun acc d => pc acc [d]) a).length = a.length + 3 * ds.length ∧
    bitSize (ds.foldl (fun acc d => pc acc [d]) a) ≤
      bitSize a + ds.length * (a.length + 3 * ds.length + D + 7) := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (pc a [d]) (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))
      have hd := hD d List.mem_cons_self
      rw [length_pc1] at h1 h2
      rw [bitSize_pc1] at h2
      refine ⟨by rw [h1]; simp; ring, ?_⟩
      simp only [List.length_cons]
      nlinarith

lemma lt_bitSize_of_mem : ∀ {xs : List ℕ} {d : ℕ}, d ∈ xs → d < bitSize xs
  | x :: xs, d, h => by
      rcases List.mem_cons.1 h with rfl | h
      · simp only [bitSize_cons, bitSize_nat]; omega
      · have := lt_bitSize_of_mem h; simp only [bitSize_cons]; omega

theorem poly_siteCode : Poly siteCode := by
  have hf : Poly (fun p : List ℕ × ℕ => pc p.1 [p.2]) :=
    poly_pc.comp (fst.pair (cons.comp (snd.pair (const []))))
  have hfold := Poly.foldl (f := fun acc d => pc acc [d]) hf (Polynomial.X + Polynomial.X * (Polynomial.X + 3 * Polynomial.X +
      Polynomial.X + 7)) (by
    intro xs a j
    have hD : ∀ d ∈ xs.take j, d ≤ bitSize xs := fun d hd =>
      (lt_bitSize_of_mem (List.mem_of_mem_take hd)).le
    obtain ⟨-, h2⟩ := foldl_pc_bound (xs.take j) a (bitSize xs) hD
    have hl1 : (xs.take j).length ≤ bitSize xs := by
      have := length_le_bitSize xs; have := List.length_take_le' j xs; omega
    have hl2 : a.length ≤ bitSize a := by have := length_le_bitSize a; omega
    simp only [bitSize_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    set S := bitSize xs + bitSize a
    have : (xs.take j).length * (a.length + 3 * (xs.take j).length + bitSize xs + 7) ≤
        S * (S + 3 * S + S + 7) := Nat.mul_le_mul (by omega) (by omega)
    omega)
  have h := hfold.comp ((Superstring.BitCode.Poly.id : Poly (_root_.id : List ℕ → List ℕ)).pair
    (const ([] : List ℕ)))
  convert h using 1
  funext ds; rfl

/-! ### Field elements, branches -/

variable (E : EndOfLine)

lemma rk_F (a : (encE E).F) : rk a = [(fE E a).val] := rfl

section
attribute [local irreducible] qOf

theorem poly_listF : Poly (fun l : List Bool => (List.range (qOf l)).map fun k => [k]) := by
  have h1 : Poly (fun l : List Bool => List.range (qOf l)) := Poly.comp (g := List.range) Poly.range poly_qOf
  exact mapFn (cons.comp (snd.pair (const []))) h1

end

/-- **Field elements.** -/
noncomputable def enumF : UEnum EndOfLine.encode (fun E => (encE E).F) :=
  ofList (fun l => (List.range (qOf l)).map fun k => [k]) poly_listF (fun E c => by
      simp only [List.mem_map, List.mem_range, qOf_encode]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨(fE E).symm ⟨k, hk⟩, by rw [rk_F]; simp⟩
      · rintro ⟨a, rfl⟩; exact ⟨(fE E a).val, (fE E a).isLt, (rk_F E a).symm⟩)

/-- **`Fin 3 → Bool`**, a constant type. -/
def enumB3 : UEnum EndOfLine.encode (fun _ => (Fin 3 → Bool)) := constE (2 ^ 3) e8.symm

/-- **Branches** `Fin L × (Fin 3 → Bool) × (Fin 3 → Bool)`. -/
def enumBranch : UEnum EndOfLine.encode (fun E => Branch (graph E)) :=
  prod (fin (fun E => (graph E).L) lOf poly_lOf lOf_encode) (prod enumB3 enumB3)

/-! ### Sites -/

/-- `κ`, read off the encoded instance. -/
def kOf (l : List Bool) : ℕ := (params (bitsOf l)).1

/-- The cap `2^18·|Bits|^16 ≥ m`. -/
def mcap (l : List Bool) : ℕ := 2 ^ 18 * bitsOf l ^ 16

/-- `q^κ` (`= |Sites|`), saturated at `mcap`. -/
def nSites (l : List Bool) : ℕ := capPow (mcap l) (qOf l) (kOf l)

lemma kOf_encode : kOf E.encode = (encE E).κ := by
  unfold kOf; rw [bitsOf_encode, params_eq]; rfl

lemma card_sites : Fintype.card (Sites (encE E).F (encE E).κ) = qV E ^ (encE E).κ := by
  rw [Fintype.card_congr (sitesEquiv (fE E) _), Fintype.card_fin]

lemma nSites_encode : nSites E.encode = qV E ^ (encE E).κ := by
  unfold nSites
  rw [capPow_eq, qOf_encode, kOf_encode]
  refine min_eq_left ?_
  rw [← card_sites]
  refine (card_sites_le_m (encE E)).trans ?_
  unfold mcap
  rw [bitsOf_encode]
  exact m_le (graph E)

section
attribute [local irreducible] params bitsOf qOf mcap siteCode digitsL

theorem poly_kOf : Poly kOf := by
  have hp : Poly (fun l : List Bool => params (bitsOf l)) := poly_paramsOf
  have h := Poly.comp (g := Prod.fst) fst hp
  have e : kOf = Prod.fst ∘ fun l : List Bool => params (bitsOf l) := by funext l; rfl
  rw [e]; exact h

theorem poly_mcap : Poly mcap := by
  have hb : Poly bitsOf := poly_bitsOf
  have h1 : Poly (fun l : List Bool => bitsOf l * bitsOf l) := mul.comp (hb.pair hb)
  have h2 : Poly (fun l : List Bool => (bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)) :=
    mul.comp (h1.pair h1)
  have h3 : Poly (fun l : List Bool => ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)) *
      ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l))) := mul.comp (h2.pair h2)
  have h4 : Poly (fun l : List Bool => (((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)) *
      ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l))) * (((bitsOf l * bitsOf l) *
      (bitsOf l * bitsOf l)) * ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)))) :=
    mul.comp (h3.pair h3)
  have h : Poly (fun l : List Bool => 2 ^ 18 * ((((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)) *
      ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l))) * (((bitsOf l * bitsOf l) *
      (bitsOf l * bitsOf l)) * ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l))))) :=
    mul.comp ((const (2 ^ 18)).pair h4)
  have e : mcap = fun l : List Bool => 2 ^ 18 * ((((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)) *
      ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l))) * (((bitsOf l * bitsOf l) *
      (bitsOf l * bitsOf l)) * ((bitsOf l * bitsOf l) * (bitsOf l * bitsOf l)))) := by
    funext l; unfold mcap; ring
  rw [e]; exact h

theorem poly_nSites : Poly nSites := by
  have h := capPowFn poly_mcap poly_qOf poly_kOf
  have e : nSites = fun l : List Bool => capPow (mcap l) (qOf l) (kOf l) := by funext l; rfl
  rw [e]; exact h

theorem poly_listSites : Poly (fun l : List Bool =>
    (List.range (nSites l)).map fun x => siteCode (digitsL (qOf l) (kOf l) x)) := by
  have hd : Poly (fun c : List Bool × ℕ => digitsL (qOf c.1) (kOf c.1) c.2) :=
    Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
      (((poly_qOf.comp fst).pair (poly_kOf.comp fst)).pair snd)
  have hc : Poly (fun c : List Bool × ℕ => siteCode (digitsL (qOf c.1) (kOf c.1) c.2)) :=
    Poly.comp (g := siteCode) poly_siteCode hd
  have hr : Poly (fun l : List Bool => List.range (nSites l)) :=
    Poly.comp (g := List.range) Poly.range poly_nSites
  exact mapFn hc hr

end

/-- **Sites** `Sites F κ`. -/
noncomputable def enumSites : UEnum EndOfLine.encode (fun E => Sites (encE E).F (encE E).κ) :=
  ofList (fun l => (List.range (nSites l)).map fun x => siteCode (digitsL (qOf l) (kOf l) x))
    poly_listSites (fun E c => by
      simp only [List.mem_map, List.mem_range, nSites_encode, qOf_encode, kOf_encode]
      obtain ⟨h1, h2⟩ := sites_code (qV E) (fE E) (rk_F E) (encE E).κ
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨s, hs⟩ := h2 x hx
        exact ⟨s, hs⟩
      · rintro ⟨s, rfl⟩
        obtain ⟨x, hx, he⟩ := h1 s
        exact ⟨x, hx, he.symm⟩)

/-! ### Axis lines -/

/-- One trailing coordinate of a line: `ℓ ↦ inl (ℓ, d)`. -/
def stepL (acc : List ℕ) (d : ℕ) : List ℕ := 0 :: pc acc [d]

/-- The code of the line with axis level `i`, site prefix `x < q^i`, and trailing coordinates
`y < q^r`. -/
def lineCode (q i r x y : ℕ) : List ℕ := (digitsL q r y).foldl stepL (1 :: siteCode (digitsL q i x))

lemma lineCode_succ (q i r x y : ℕ) :
    lineCode q i (r + 1) x y = stepL (lineCode q i r x (y / q)) (y % q) := by
  simp [lineCode, digitsL, List.foldl_append]

section
variable {F : Type} [Ranked F] (q : ℕ) (ix : F ≃ Fin q) (hrk : ∀ a, rk a = [(ix a).val])
include hrk

/-- **Codes of axis lines.** -/
theorem line_code : ∀ n, (∀ ℓ : Line F n, ∃ i r, i + r + 1 = n ∧ ∃ x < q ^ i, ∃ y < q ^ r,
      rk ℓ = lineCode q i r x y) ∧
    (∀ i r, i + r + 1 = n → ∀ x < q ^ i, ∀ y < q ^ r, ∃ ℓ : Line F n, rk ℓ = lineCode q i r x y)
  | 0 => ⟨fun ℓ => (ℓ : Empty).elim, fun i r h => by omega⟩
  | n + 1 => by
      obtain ⟨ih1, ih2⟩ := line_code n
      obtain ⟨hs1, hs2⟩ := sites_code q ix hrk n
      refine ⟨fun ℓ => ?_, fun i r hir x hx y hy => ?_⟩
      · rcases (ℓ : (Line F n × F) ⊕ Sites F n) with ⟨ℓ', a⟩ | s
        · obtain ⟨i, r, hir, x, hx, y, hy, he⟩ := ih1 ℓ'
          have ha := (ix a).isLt
          refine ⟨i, r + 1, by omega, x, hx, y * q + (ix a).val, ?_, ?_⟩
          · rw [pow_succ]; have : y + 1 ≤ q ^ r := hy; nlinarith
          · have hq : 0 < q := by omega
            change 0 :: pc (rk ℓ') (rk a) = _
            rw [lineCode_succ, he, hrk, stepL]
            congr 4
            · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha, zero_add]
            · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
        · obtain ⟨x, hx, he⟩ := hs1 s
          refine ⟨n, 0, rfl, x, hx, 0, by simp, ?_⟩
          change 1 :: rk s = _
          rw [he]; rfl
      · rcases r with _ | r
        · have hi : i = n := by omega
          subst hi
          obtain ⟨s, hs⟩ := hs2 x hx
          refine ⟨(Sum.inr s : (Line F i × F) ⊕ Sites F i), ?_⟩
          change 1 :: rk s = _
          rw [hs]
          simp [lineCode, digitsL]
        · have hq : 0 < q := by
            rcases Nat.eq_zero_or_pos q with h | h
            · subst h; simp at hy
            · exact h
          have hy' : y / q < q ^ r := by
            rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hy
          obtain ⟨ℓ', hℓ'⟩ := ih2 i r (by omega) x hx (y / q) hy'
          let a : F := ix.symm ⟨y % q, Nat.mod_lt _ hq⟩
          refine ⟨(Sum.inl (ℓ', a) : (Line F n × F) ⊕ Sites F n), ?_⟩
          change 0 :: pc (rk ℓ') (rk a) = _
          rw [lineCode_succ, hℓ', hrk, stepL]
          simp [a]

end

/-! ### Cost of line codes -/

lemma bitSize_stepL (a : List ℕ) (d : ℕ) : bitSize (stepL a d) = bitSize a + a.length + d + 9 := by
  have := bitSize_pc1 a d
  simp only [stepL, bitSize_cons, bitSize_nat]; omega

lemma length_stepL (a : List ℕ) (d : ℕ) : (stepL a d).length = a.length + 4 := by
  simp [stepL, pc_eq]

lemma foldl_stepL_bound (ds : List ℕ) (a : List ℕ) (D : ℕ) (hD : ∀ d ∈ ds, d ≤ D) :
    (ds.foldl stepL a).length = a.length + 4 * ds.length ∧
    bitSize (ds.foldl stepL a) ≤ bitSize a + ds.length * (a.length + 4 * ds.length + D + 9) := by
  induction ds generalizing a with
  | nil => simp
  | cons d ds ih =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (stepL a d) (fun d' hd' => hD d' (List.mem_cons_of_mem _ hd'))
      have hd := hD d List.mem_cons_self
      rw [length_stepL] at h1 h2
      rw [bitSize_stepL] at h2
      refine ⟨by rw [h1]; simp; ring, ?_⟩
      simp only [List.length_cons]
      nlinarith

theorem poly_foldl_stepL : Poly (fun p : List ℕ × List ℕ => p.1.foldl stepL p.2) := by
  have hf : Poly (fun p : List ℕ × ℕ => stepL p.1 p.2) :=
    cons.comp ((const 0).pair (poly_pc.comp (fst.pair (cons.comp (snd.pair (const []))))))
  exact Poly.foldl (f := stepL) hf (Polynomial.X + Polynomial.X * (Polynomial.X + 4 * Polynomial.X +
      Polynomial.X + 9)) (by
    intro xs a j
    have hD : ∀ d ∈ xs.take j, d ≤ bitSize xs := fun d hd =>
      (lt_bitSize_of_mem (List.mem_of_mem_take hd)).le
    obtain ⟨-, h2⟩ := foldl_stepL_bound (xs.take j) a (bitSize xs) hD
    have hl1 : (xs.take j).length ≤ bitSize xs := by
      have := length_le_bitSize xs; have := List.length_take_le' j xs; omega
    have hl2 : a.length ≤ bitSize a := by have := length_le_bitSize a; omega
    simp only [bitSize_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    set S := bitSize xs + bitSize a
    have : (xs.take j).length * (a.length + 4 * (xs.take j).length + bitSize xs + 9) ≤
        S * (S + 4 * S + S + 9) := Nat.mul_le_mul (by omega) (by omega)
    omega)

theorem poly_lineCode : Poly (fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
    lineCode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hy : Poly (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => digitsL p.1 p.2.2.1 p.2.2.2.2) :=
    Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
      ((fst.pair (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp (snd.comp snd))))
  have hx : Poly (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => digitsL p.1 p.2.1 p.2.2.2.1) :=
    Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
      ((fst.pair (fst.comp snd)).pair (fst.comp (snd.comp (snd.comp snd))))
  have hs : Poly (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => 1 :: siteCode (digitsL p.1 p.2.1 p.2.2.2.1)) :=
    cons.comp ((const 1).pair (Poly.comp (g := siteCode) poly_siteCode hx))
  have h := Poly.comp (g := fun p : List ℕ × List ℕ => p.1.foldl stepL p.2) poly_foldl_stepL
    (hy.pair hs)
  exact h

/-- `q^j`, saturated at `mcap` (exact for `j ≤ κ`). -/
def powQ (l : List Bool) (j : ℕ) : ℕ := capPow (mcap l) (qOf l) j

lemma powQ_encode (j : ℕ) (hj : j ≤ (encE E).κ) : powQ E.encode j = qV E ^ j := by
  unfold powQ
  rw [capPow_eq, qOf_encode]
  refine min_eq_left ?_
  have h1 : qV E ^ j ≤ qV E ^ (encE E).κ := Nat.pow_le_pow_right (Nat.two_pow_pos _) hj
  rw [← nSites_encode E] at h1
  unfold nSites at h1
  rw [capPow_eq] at h1
  exact h1.trans (min_le_right _ _)

/-- The listing of line codes: axis level `i < κ`, prefix `x < q^i`, trailing `y < q^(κ-1-i)`. -/
def lineList (l : List Bool) : List (List ℕ) :=
  ((List.range (kOf l)).map fun i => ((List.range (powQ l i)).map fun x =>
    (List.range (powQ l (kOf l - 1 - i))).map fun y =>
      lineCode (qOf l) i (kOf l - 1 - i) x y).flatten).flatten

section
attribute [local irreducible] params bitsOf qOf mcap kOf siteCode digitsL lineCode capPow

theorem poly_powQ : Poly (fun p : List Bool × ℕ => powQ p.1 p.2) := by
  have h := capPowFn (poly_mcap.comp fst) (poly_qOf.comp fst) snd
  have e : (fun p : List Bool × ℕ => powQ p.1 p.2) =
      fun p : List Bool × ℕ => capPow ((mcap ∘ Prod.fst) p) ((qOf ∘ Prod.fst) p) p.2 := by
    funext p; rfl
  rw [e]; exact h

theorem poly_lineList : Poly lineList := by
  -- innermost: ((l, i), x), y
  have hR : Poly (fun c : ((List Bool × ℕ) × ℕ) × ℕ => kOf c.1.1.1 - 1 - c.1.1.2) :=
    sub.comp ((sub.comp ((poly_kOf.comp (fst.comp (fst.comp fst))).pair (const 1))).pair
      (snd.comp (fst.comp fst)))
  have hc : Poly (fun c : ((List Bool × ℕ) × ℕ) × ℕ =>
      lineCode (qOf c.1.1.1) c.1.1.2 (kOf c.1.1.1 - 1 - c.1.1.2) c.1.2 c.2) :=
    Poly.comp (g := fun p : ℕ × ℕ × ℕ × ℕ × ℕ => lineCode p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      poly_lineCode ((poly_qOf.comp (fst.comp (fst.comp fst))).pair ((snd.comp (fst.comp fst)).pair
        (hR.pair ((snd.comp fst).pair snd))))
  have hR2 : Poly (fun c : (List Bool × ℕ) × ℕ => kOf c.1.1 - 1 - c.1.2) :=
    sub.comp ((sub.comp ((poly_kOf.comp (fst.comp fst)).pair (const 1))).pair (snd.comp fst))
  have hy : Poly (fun c : (List Bool × ℕ) × ℕ => List.range (powQ c.1.1 (kOf c.1.1 - 1 - c.1.2))) :=
    Poly.comp (g := List.range) Poly.range (Poly.comp (g := fun p : List Bool × ℕ => powQ p.1 p.2)
      poly_powQ ((fst.comp fst).pair hR2))
  have h2 : Poly (fun c : (List Bool × ℕ) × ℕ => (List.range (powQ c.1.1 (kOf c.1.1 - 1 - c.1.2))).map
      fun y => lineCode (qOf c.1.1) c.1.2 (kOf c.1.1 - 1 - c.1.2) c.2 y) := mapFn hc hy
  have hx : Poly (fun c : List Bool × ℕ => List.range (powQ c.1 c.2)) :=
    Poly.comp (g := List.range) Poly.range poly_powQ
  have h1 : Poly (fun c : List Bool × ℕ => ((List.range (powQ c.1 c.2)).map fun x =>
      (List.range (powQ c.1 (kOf c.1 - 1 - c.2))).map fun y =>
        lineCode (qOf c.1) c.2 (kOf c.1 - 1 - c.2) x y).flatten) :=
    Poly.comp (g := List.flatten) Poly.flatten (mapFn h2 hx)
  have hi : Poly (fun l : List Bool => List.range (kOf l)) :=
    Poly.comp (g := List.range) Poly.range poly_kOf
  have h := Poly.comp (g := List.flatten) Poly.flatten (mapFn h1 hi)
  have e : lineList = List.flatten ∘ fun l : List Bool => (List.range (kOf l)).map fun i =>
      ((List.range (powQ l i)).map fun x => (List.range (powQ l (kOf l - 1 - i))).map fun y =>
        lineCode (qOf l) i (kOf l - 1 - i) x y).flatten := by
    funext l; rfl
  rw [e]; exact h

end

/-- **Axis lines** `Line F κ`. -/
noncomputable def enumLine : UEnum EndOfLine.encode (fun E => Line (encE E).F (encE E).κ) :=
  ofList lineList poly_lineList (fun E c => by
    obtain ⟨h1, h2⟩ := line_code (qV E) (fE E) (rk_F E) (encE E).κ
    unfold lineList
    rw [kOf_encode, qOf_encode]
    constructor
    · intro h
      obtain ⟨L, hL, hc⟩ := List.mem_flatten.1 h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hL
      obtain ⟨L', hL', hc'⟩ := List.mem_flatten.1 hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hL'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc'
      rw [List.mem_range] at hi hx hy
      rw [powQ_encode E i hi.le] at hx
      rw [powQ_encode E _ (by omega)] at hy
      exact h2 i _ (by omega) x hx y hy
    · rintro ⟨ℓ, rfl⟩
      obtain ⟨i, r, hir, x, hx, y, hy, he⟩ := h1 ℓ
      have hr : r = (encE E).κ - 1 - i := by omega
      subst hr
      rw [he]
      refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨x, List.mem_range.2 ?_, rfl⟩, ?_⟩
      · rw [powQ_encode E i (by omega)]; exact hx
      · refine List.mem_map.2 ⟨y, List.mem_range.2 ?_, rfl⟩
        rw [powQ_encode E _ (by omega)]; exact hy)

/-! ### Reed–Solomon words: polynomials from coefficient lists -/

section Pol
open Polynomial

variable {R : Type} [CommRing R]

/-- The polynomial with coefficients `cs`, most significant first (Horner). -/
noncomputable def pOf (cs : List R) : R[X] := cs.foldl (fun p c => p * X + C c) 0

lemma eval_foldl (cs : List R) (p : R[X]) (y : R) :
    (cs.foldl (fun p c => p * X + C c) p).eval y = cs.foldl (fun a c => a * y + c) (p.eval y) := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons]; rw [ih]; simp

lemma eval_pOf (cs : List R) (y : R) : (pOf cs).eval y = cs.foldl (fun a c => a * y + c) 0 := by
  rw [pOf, eval_foldl, eval_zero]

lemma coeff_foldl (cs : List R) (p : R[X]) (k : ℕ) (hp : ∀ N, k ≤ N → p.coeff N = 0) :
    ∀ N, k + cs.length ≤ N → (cs.foldl (fun p c => p * X + C c) p).coeff N = 0 := by
  induction cs generalizing p k with
  | nil => simpa using hp
  | cons c cs ih =>
      intro N hN
      simp only [List.foldl_cons]
      refine ih _ (k + 1) (fun N hN => ?_) N (by simp at hN; omega)
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [coeff_add, coeff_mul_X, coeff_C, hp M (by omega)]
      simp

lemma natDegree_pOf (cs : List R) (n : ℕ) (hn : 0 < n) (h : cs.length = n) :
    (pOf cs).natDegree < n := by
  have := coeff_foldl cs 0 0 (fun _ _ => coeff_zero _)
  have hle : (pOf cs).natDegree ≤ n - 1 :=
    natDegree_le_iff_coeff_eq_zero.2 fun N hN => this N (by omega)
  omega

/-- Every polynomial of degree `< n` has a coefficient list of length `n`. -/
lemma exists_pOf : ∀ (n : ℕ) (P : R[X]), (∀ N, n ≤ N → P.coeff N = 0) →
    ∃ cs : List R, cs.length = n ∧ pOf cs = P
  | 0, P, h => ⟨[], rfl, by ext N; rw [h N (Nat.zero_le _)]; simp [pOf]⟩
  | n + 1, P, h => by
      obtain ⟨cs, hl, he⟩ := exists_pOf n P.divX fun N hN => by rw [coeff_divX]; exact h _ (by omega)
      refine ⟨cs ++ [P.coeff 0], by simp [hl], ?_⟩
      rw [pOf, List.foldl_append]
      change pOf cs * X + C (P.coeff 0) = P
      rw [he, divX_mul_X_add]

end Pol

/-! ### Digits: surjectivity -/

lemma digitsL_lt (q : ℕ) (hq : 0 < q) : ∀ (n x : ℕ), ∀ d ∈ digitsL q n x, d < q
  | 0, _, d, h => by simp [digitsL] at h
  | n + 1, x, d, h => by
      rw [digitsL, List.mem_append] at h
      rcases h with h | h
      · exact digitsL_lt q hq n _ d h
      · rw [List.mem_singleton] at h; subst h; exact Nat.mod_lt _ hq

lemma digitsL_surj (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (ds : List ℕ), ds.length = n →
    (∀ d ∈ ds, d < q) → ∃ x < q ^ n, digitsL q n x = ds
  | 0, ds, hl, _ => ⟨0, by simp, by simp [digitsL, List.length_eq_zero_iff.1 hl]⟩
  | n + 1, ds, hl, hd => by
      obtain ⟨L, b, rfl⟩ : ∃ L b, ds = L ++ [b] := by
        rcases List.eq_nil_or_concat ds with h | ⟨L, b, h⟩
        · subst h; simp at hl
        · exact ⟨L, b, by simpa using h⟩
      have hb : b < q := hd b (by simp)
      obtain ⟨x, hx, he⟩ := digitsL_surj q hq n L (by simpa using hl)
        (fun d h => hd d (List.mem_append_left _ h))
      refine ⟨x * q + b, ?_, ?_⟩
      · rw [pow_succ]; have : x + 1 ≤ q ^ n := hx; nlinarith
      · rw [digitsL, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb, zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb, he]

/-! ### Field elements as bit lists -/

open GF2 in
lemma bv_of_bits : ∀ (l : List Bool) (k : ℕ), (∀ j (h : j < l.length), l[j] = k.testBit j) →
    Complexity.bv l = k % 2 ^ l.length
  | [], k, _ => by simp [Nat.mod_one]
  | b :: l, k, h => by
      have h0 := h 0 (by simp)
      have ih := bv_of_bits l (k / 2) fun j hj => by
        have := h (j + 1) (by simp; omega)
        simpa [Nat.testBit_succ] using this
      simp only [Complexity.bv_cons, List.length_cons, ih]
      rw [pow_succ', Nat.mod_mul]
      simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
      subst h0
      rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;> simp [h2]

/-- The bit list of a field element of `encE E`. -/
noncomputable def vl (a : (encE E).F) : List Bool := GF2.GFE.val (M := modF (graph E)) a

lemma length_vl (a : (encE E).F) : (vl E a).length = tdeg (graph E) :=
  GF2.GFE.length_val (M := modF (graph E)) (a : GF2.GFE (modF (graph E)))

lemma val_bits (a : (encE E).F) (j : ℕ) (hj : j < (vl E a).length) :
    (vl E a)[j] = (fE E a).val.testBit j := by
  have hj' : j < tdeg (graph E) := by rw [length_vl] at hj; exact hj
  have h := congrFun (eF_fE E a) ⟨j, hj'⟩
  have h2 := congrArg ZMod.val h
  rw [vsymm_val] at h2
  change (GF2.bit ((vl E a)[j]'hj) : ZMod 2).val = _ at h2
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h2]
  cases (vl E a)[j] <;> rfl

lemma bv_vl (a : (encE E).F) : Complexity.bv (vl E a) = (fE E a).val := by
  rw [bv_of_bits _ _ (val_bits E a), length_vl]
  exact Nat.mod_eq_of_lt (fE E a).isLt

lemma vl_eq_enumL (a : (encE E).F) : vl E a = GF2.enumL (tdeg (graph E)) (fE E a).val :=
  GF2.bv_inj (by rw [length_vl, GF2.length_enumL]) (by
    rw [bv_vl, GF2.bv_enumL, Nat.mod_eq_of_lt (fE E a).isLt])

/-! ### Horner evaluation on bit lists -/

/-- One Horner step `acc ↦ acc·x + a` on bit lists, padded to length `t`. -/
def hStep (c : List Bool) (t : ℕ) (x : List Bool) (acc a : List Bool) : List Bool :=
  Complexity.padB (GF2.padd (GF2.fmul c t acc x) a) t

/-- Horner evaluation at `x` of the coefficient bit lists `ds` (most significant first). -/
def hornerL (c : List Bool) (t : ℕ) (x : List Bool) (ds : List (List Bool)) : List Bool :=
  ds.foldl (hStep c t x) (List.replicate t false)

lemma padB_self (l : List Bool) : Complexity.padB l l.length = l := by
  refine List.ext_getElem (by simp [Complexity.padB]) fun n h1 h2 => ?_
  simp [Complexity.padB, List.getElem?_eq_getElem h2]

lemma vl_horner (cs : List (encE E).F) (y acc : (encE E).F) :
    vl E (cs.foldl (fun a c => a * y + c) acc) =
      (cs.map (vl E)).foldl (hStep (modF (graph E)).c (tdeg (graph E)) (vl E y)) (vl E acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih]
      congr 1
      have h : vl E (acc * y + c) = GF2.padd (GF2.fmul (modF (graph E)).c (tdeg (graph E))
          (vl E acc) (vl E y)) (vl E c) := rfl
      rw [hStep, ← h, ← length_vl E (acc * y + c), padB_self]

/-- The index of a bit list of length `t`: its position among `enumL t 0, …, enumL t (q-1)`. -/
def idxL (t q : ℕ) (l : List Bool) : ℕ := Number.posOf ((List.range q).map (GF2.enumL t)) l

lemma idxL_enumL (t k : ℕ) (hk : k < 2 ^ t) : idxL t (2 ^ t) (GF2.enumL t k) = k := by
  have hnd : ((List.range (2 ^ t)).map (GF2.enumL t)).Nodup := by
    refine (List.nodup_range).map_on fun a ha b hb he => ?_
    have := congrArg Complexity.bv he
    rw [GF2.bv_enumL, GF2.bv_enumL, Nat.mod_eq_of_lt (List.mem_range.1 ha),
      Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this
    exact this
  have h := Number.posOf_getElem hnd k (by simpa using hk)
  simp only [List.getElem_map, List.getElem_range] at h
  exact h

lemma fE_idx (z : (encE E).F) : (fE E z).val = idxL (tdeg (graph E)) (qV E) (vl E z) := by
  rw [vl_eq_enumL, idxL_enumL _ _ (fE E z).isLt]

/-- **The code of a Reed–Solomon word** with coefficient indices `ds`: the list of the indices
of its values at the points `0, …, q-1`. -/
def wordCode (c : List Bool) (t q : ℕ) (ds : List ℕ) : List ℕ :=
  listEnc ((List.range q).map fun i =>
    [idxL t q (hornerL c t (GF2.enumL t i) (ds.map (GF2.enumL t)))])

lemma numF_eq (n : ℕ) (h1 : n < Fintype.card (encE E).F) (h2 : n < qV E) :
    (encE E).numF ⟨n, h1⟩ = (fE E).symm ⟨n, h2⟩ := rfl

lemma vl_zero : vl E 0 = List.replicate (tdeg (graph E)) false := rfl

/-- **Codes of polynomial words.** -/
theorem word_rk (cs : List (encE E).F) (hf : (fun y => (pOf cs).eval y) ∈ rsCode (encE E).κ) :
    rk (⟨_, hf⟩ : (encE E).RSW) = wordCode (modF (graph E)).c (tdeg (graph E)) (qV E)
      (cs.map fun a => (fE E a).val) := by
  change listEnc (List.ofFn fun i : Fin (Fintype.card (encE E).F) =>
    rk ((pOf cs).eval ((encE E).numF i))) = _
  unfold wordCode
  congr 1
  refine List.ext_getElem (by simp [card_F]) fun n h1 h2 => ?_
  have h2' : n < qV E := by simpa using h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, rk_F]
  rw [numF_eq E n _ h2', fE_idx, eval_pOf, vl_horner, vl_zero, vl_eq_enumL, Equiv.apply_symm_apply,
    List.map_map]
  congr 3
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, vl_eq_enumL]

/-! ### The listing of Reed–Solomon words -/

/-- The modulus, read off the encoded instance. -/
def cOf (l : List Bool) : List Bool := (params (bitsOf l)).2.2

lemma cOf_encode : cOf E.encode = (modF (graph E)).c := by
  unfold cOf; rw [bitsOf_encode, params_eq]

/-- All word codes: one per coefficient digit list `digits_q x`, `x < q^κ`. -/
def rswList (l : List Bool) : List (List ℕ) :=
  (List.range (nSites l)).map fun x => wordCode (cOf l) (tOf l) (qOf l) (digitsL (qOf l) (kOf l) x)

theorem mem_rswList (c : List ℕ) : c ∈ rswList E.encode ↔ ∃ f : (encE E).RSW, rk f = c := by
  have hq : 0 < qV E := Nat.two_pow_pos _
  have hκ := (encE E).hκ
  unfold rswList
  rw [nSites_encode, cOf_encode, tOf_encode, qOf_encode, kOf_encode]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range] at hx
    set ds := digitsL (qV E) (encE E).κ x
    let cs : List (encE E).F := ds.map fun d => (fE E).symm ⟨d % qV E, Nat.mod_lt _ hq⟩
    have hf : (fun y => (pOf cs).eval y) ∈ rsCode (encE E).κ :=
      ⟨pOf cs, natDegree_pOf cs _ hκ (by simp [cs, ds, length_digitsL]), fun _ => rfl⟩
    refine ⟨⟨_, hf⟩, ?_⟩
    rw [word_rk]
    congr 1
    simp only [cs, List.map_map]
    conv_rhs => rw [← List.map_id ds]
    refine List.map_congr_left fun d hd => ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply, id_eq]
    exact Nat.mod_eq_of_lt (digitsL_lt _ hq _ _ d hd)
  · rintro ⟨⟨f, P, hP, hfP⟩, rfl⟩
    obtain ⟨cs, hl, rfl⟩ := exists_pOf (encE E).κ P fun N hN =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hfe : f = fun y => (pOf cs).eval y := funext hfP
    subst hfe
    have hw := word_rk E cs ⟨pOf cs, hP, hfP⟩
    obtain ⟨x, hx, he⟩ := digitsL_surj (qV E) hq (encE E).κ (cs.map fun a => (fE E a).val)
      (by simp [hl]) (fun d hd => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd; exact (fE E a).isLt)
    exact List.mem_map.2 ⟨x, List.mem_range.2 hx, by rw [he]; exact hw.symm⟩

/-! ### Cost of word codes -/

lemma listEnc_eq : ∀ ls : List (List ℕ), listEnc ls = (ls.map fun l => l.length :: l).flatten
  | [] => rfl
  | l :: ls => by rw [listEnc, listEnc_eq ls]; simp

theorem poly_listEnc : Poly listEnc := by
  have h : Poly (fun ls : List (List ℕ) => (ls.map fun l => l.length :: l).flatten) :=
    Poly.comp (g := List.flatten) Poly.flatten
      (mapFn (f := fun p : List (List ℕ) × List ℕ => p.2.length :: p.2)
        (cons.comp ((length.comp snd).pair snd)) Superstring.BitCode.Poly.id)
  have e : listEnc = fun ls : List (List ℕ) => (ls.map fun l => l.length :: l).flatten :=
    funext listEnc_eq
  rw [e]; exact h

theorem poly_padB : Poly (fun p : List Bool × ℕ => Complexity.padB p.1 p.2) := by
  have h : Poly (fun p : List Bool × ℕ => (List.range p.2).map fun k => p.1[k]?.getD false) :=
    mapFn (f := fun c : (List Bool × ℕ) × ℕ => c.1.1[c.2]?.getD false)
      ((getD false).comp ((fst.comp fst).pair snd)) (Poly.range.comp snd)
  exact h

/-- The fold of Horner steps with the parameters carried in the state. -/
def hStepS (st : (List Bool × ℕ × List Bool) × List Bool) (a : List Bool) :
    (List Bool × ℕ × List Bool) × List Bool :=
  (st.1, hStep st.1.1 st.1.2.1 st.1.2.2 st.2 a)

lemma length_hStep (c : List Bool) (t : ℕ) (x acc a : List Bool) : (hStep c t x acc a).length = t := by
  simp [hStep, Complexity.padB]

lemma foldl_hStepS : ∀ (xs : List (List Bool)) (st : (List Bool × ℕ × List Bool) × List Bool),
    (xs.foldl hStepS st).1 = st.1 ∧ (xs.foldl hStepS st).2 = xs.foldl (hStep st.1.1 st.1.2.1 st.1.2.2) st.2 ∧
      ((xs.foldl hStepS st).2 = st.2 ∨ (xs.foldl hStepS st).2.length = st.1.2.1)
  | [], st => ⟨rfl, rfl, Or.inl rfl⟩
  | a :: xs, st => by
      obtain ⟨h1, h2, h3⟩ := foldl_hStepS xs (hStepS st a)
      refine ⟨h1, h2, Or.inr ?_⟩
      simp only [List.foldl_cons]
      rcases h3 with h3 | h3
      · rw [h3]; exact length_hStep _ _ _ _ _
      · rw [h3]; rfl

section
attribute [local irreducible] GF2.fmul GF2.padd Complexity.padB

theorem poly_hStepS : Poly (fun p : ((List Bool × ℕ × List Bool) × List Bool) × List Bool =>
    hStepS p.1 p.2) := by
  have hc : Poly (fun p : ((List Bool × ℕ × List Bool) × List Bool) × List Bool => p.1.1.1) :=
    fst.comp (fst.comp fst)
  have ht : Poly (fun p : ((List Bool × ℕ × List Bool) × List Bool) × List Bool => p.1.1.2.1) :=
    fst.comp (snd.comp (fst.comp fst))
  have hx : Poly (fun p : ((List Bool × ℕ × List Bool) × List Bool) × List Bool => p.1.1.2.2) :=
    snd.comp (snd.comp (fst.comp fst))
  have hm := fmulFn hc ht (snd.comp fst) hx
  have ha := paddFn hm snd
  have hp := Poly.comp (g := fun p : List Bool × ℕ => Complexity.padB p.1 p.2) poly_padB (ha.pair ht)
  have h := (fst.comp fst).pair hp
  have e : (fun p : ((List Bool × ℕ × List Bool) × List Bool) × List Bool => hStepS p.1 p.2) =
      fun p => (p.1.1, Complexity.padB (GF2.padd (GF2.fmul p.1.1.1 p.1.1.2.1 p.1.2 p.1.1.2.2) p.2)
        p.1.1.2.1) := by
    funext p; rfl
  rw [e]; exact h

end

theorem poly_foldHS : Poly (fun p : List (List Bool) × ((List Bool × ℕ × List Bool) × List Bool) =>
    p.1.foldl hStepS p.2) := by
  refine Poly.foldl (f := hStepS) poly_hStepS (3 * Polynomial.X + 1) fun xs st j => ?_
  obtain ⟨⟨c, t, x⟩, acc⟩ := st
  obtain ⟨h1, -, h3⟩ := foldl_hStepS (xs.take j) ((c, t, x), acc)
  simp only [bitSize_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  have e : (xs.take j).foldl hStepS ((c, t, x), acc) = ((c, t, x), ((xs.take j).foldl hStepS ((c, t, x), acc)).2) :=
    Prod.ext h1 rfl
  rw [e]
  generalize ((xs.take j).foldl hStepS ((c, t, x), acc)).2 = L at h3
  simp only [bitSize_prod]
  rcases h3 with h3 | h3
  · dsimp only at h3; rw [h3]; omega
  · dsimp only at h3
    rw [Complexity.bitSize_bools L, h3]
    simp only [bitSize_nat]
    omega

theorem poly_hornerL : Poly (fun p : (List Bool × ℕ × List Bool) × List (List Bool) =>
    hornerL p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have h := Poly.comp (g := Prod.snd) snd (Poly.comp
    (g := fun p : List (List Bool) × ((List Bool × ℕ × List Bool) × List Bool) => p.1.foldl hStepS p.2)
    poly_foldHS (snd.pair (fst.pair (poly_replicate.comp (fst.comp (snd.comp fst))))))
  have e : (fun p : (List Bool × ℕ × List Bool) × List (List Bool) => hornerL p.1.1 p.1.2.1 p.1.2.2 p.2) =
      Prod.snd ∘ fun p : (List Bool × ℕ × List Bool) × List (List Bool) =>
        p.2.foldl hStepS (p.1, List.replicate p.1.2.1 false) := by
    funext p
    simp only [Function.comp_apply, (foldl_hStepS _ _).2.1]
    rfl
  rw [e]; exact h

theorem poly_idxL : Poly (fun p : (ℕ × ℕ) × List Bool => idxL p.1.1 p.1.2 p.2) := by
  have hl : Poly (fun p : (ℕ × ℕ) × List Bool => (List.range p.1.2).map (GF2.enumL p.1.1)) :=
    mapFn (f := fun c : ((ℕ × ℕ) × List Bool) × ℕ => GF2.enumL c.1.1.1 c.2)
      (poly_enumL.comp ((fst.comp (fst.comp fst)).pair snd)) (Poly.range.comp (snd.comp fst))
  exact Poly.comp (g := fun p : List (List Bool) × List Bool => Number.posOf p.1 p.2)
    (poly_posOf []) (hl.pair snd)

section
attribute [local irreducible] hornerL idxL GF2.enumL listEnc

theorem poly_wordCode : Poly (fun p : (List Bool × ℕ × ℕ) × List ℕ =>
    wordCode p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  -- context `c = (p, i)`
  have hds : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ => c.1.2.map (GF2.enumL c.1.1.2.1)) :=
    mapFn (f := fun d : (((List Bool × ℕ × ℕ) × List ℕ) × ℕ) × ℕ => GF2.enumL d.1.1.1.2.1 d.2)
      (poly_enumL.comp ((fst.comp (snd.comp (fst.comp (fst.comp fst)))).pair snd))
      (snd.comp fst)
  have ht : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ => c.1.1.2.1) :=
    fst.comp (snd.comp (fst.comp fst))
  have hq : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ => c.1.1.2.2) :=
    snd.comp (snd.comp (fst.comp fst))
  have hx : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ => GF2.enumL c.1.1.2.1 c.2) :=
    poly_enumL.comp (ht.pair snd)
  have hh : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ =>
      hornerL c.1.1.1 c.1.1.2.1 (GF2.enumL c.1.1.2.1 c.2) (c.1.2.map (GF2.enumL c.1.1.2.1))) :=
    Poly.comp (g := fun p : (List Bool × ℕ × List Bool) × List (List Bool) =>
      hornerL p.1.1 p.1.2.1 p.1.2.2 p.2) poly_hornerL
      (((fst.comp (fst.comp fst)).pair (ht.pair hx)).pair hds)
  have hi : Poly (fun c : ((List Bool × ℕ × ℕ) × List ℕ) × ℕ =>
      idxL c.1.1.2.1 c.1.1.2.2 (hornerL c.1.1.1 c.1.1.2.1 (GF2.enumL c.1.1.2.1 c.2)
        (c.1.2.map (GF2.enumL c.1.1.2.1)))) :=
    Poly.comp (g := fun p : (ℕ × ℕ) × List Bool => idxL p.1.1 p.1.2 p.2) poly_idxL
      ((ht.pair hq).pair hh)
  have hs := cons.comp (hi.pair (const ([] : List ℕ)))
  have hm := mapFn hs (Poly.range.comp (snd.comp (snd.comp fst)))
  have h := Poly.comp (g := listEnc) poly_listEnc hm
  exact h

end

section
attribute [local irreducible] wordCode params bitsOf qOf kOf nSites digitsL

theorem poly_cOf : Poly cOf := by
  have h := Poly.comp (g := fun p : ℕ × ℕ × List Bool => p.2.2) (snd.comp snd) poly_paramsOf
  exact h

theorem poly_rswList : Poly rswList := by
  have hd : Poly (fun c : List Bool × ℕ => digitsL (qOf c.1) (kOf c.1) c.2) :=
    Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
      (((poly_qOf.comp fst).pair (poly_kOf.comp fst)).pair snd)
  have hw : Poly (fun c : List Bool × ℕ =>
      wordCode (cOf c.1) (tOf c.1) (qOf c.1) (digitsL (qOf c.1) (kOf c.1) c.2)) :=
    Poly.comp (g := fun p : (List Bool × ℕ × ℕ) × List ℕ => wordCode p.1.1 p.1.2.1 p.1.2.2 p.2)
      poly_wordCode (((poly_cOf.comp fst).pair ((poly_tOf.comp fst).pair (poly_qOf.comp fst))).pair hd)
  exact mapFn hw (Poly.comp (g := List.range) Poly.range poly_nSites)

end

/-- **Reed–Solomon words** `RSW`, uniformly. -/
noncomputable def enumRSW : UEnum EndOfLine.encode (fun E => (encE E).RSW) :=
  ofList rswList poly_rswList (fun E c => mem_rswList E c)

/-! ### A fibrewise listing from a surjective `Poly` listing -/

/-- `UEnumF` from a surjective `Poly` listing, deduplicated. -/
def ofListF {ι : Type} {enc : ι → List Bool} {A : ι → Type} [∀ i, Ranked (A i)]
    {B : (i : ι) → A i → Type} [∀ i a, Ranked (B i a)] (g : List Bool × List ℕ → List (List ℕ))
    (hg : Poly g) (hmem : ∀ i (a : A i) c, c ∈ g (enc i, rk a) ↔ ∃ b : B i a, rk b = c) :
    UEnumF enc A B where
  f p := dedupL [] (g p)
  poly := (poly_dedupL []).comp hg
  nodup _ _ := nodup_dedupL _ _
  mem i a c := (mem_dedupL _ _ _).trans (hmem i a c)

/-! ### The circuit sizes and the predicate counts -/

/-- `(n, cc S, cc P)`, read off the encoded instance. -/
def ccOf (l : List Bool) : ℕ × ℕ × ℕ :=
  let p := parseC (l.length, l)
  let g := (parseC (l.length, p.2.2)).2.1
  (p.1, p.1 + p.2.1 + p.1, p.1 + g + p.1)

lemma ccOf_encode : ccOf E.encode = (E.n, cc E.S, cc E.P) := by
  have hS := n_le_circuit E.S
  have hP := n_le_circuit E.P
  have gS := gateCount_le_circuit E.S
  have gP := gateCount_le_circuit E.P
  have hl : E.encode.length = E.S.encode.length + E.P.encode.length := by
    simp [EndOfLine.encode]
  have h1 : parseC (E.encode.length, E.encode) = (E.n, E.S.gateCount, E.P.encode) :=
    parseC_enc E.S _ (by omega) (by omega) E.P.encode
  have h2 : parseC (E.encode.length, E.P.encode) = (E.n, E.P.gateCount, []) := by
    have := parseC_enc E.P E.encode.length (by omega) (by omega) []
    rwa [List.append_nil] at this
  unfold ccOf
  rw [h1]
  dsimp only
  rw [h2]
  rfl

/-- The number of predicates at step `s` of the glued graph with sizes `c = (n, a, b)`. -/
def predLen (c : ℕ × ℕ × ℕ) (s : ℕ) : ℕ :=
  if decide (s ≤ c.2.1 + c.2.2 + c.1) then
    (if decide (s ≤ c.2.1 + c.2.2) then c.2.1 + c.2.2 + c.2.2 else c.2.1 + c.2.2 + c.1)
  else
    (if decide (2 * (c.2.1 + c.2.2 + c.1) - s ≤ c.2.2 + c.2.1) then c.2.2 + c.2.1 + c.2.1
      else c.2.2 + c.2.1 + c.1)

lemma half_preds_len {n : ℕ} {Pos : Type} (H : Half n Pos) (k : ℕ) :
    (H.preds k).length = if k ≤ cc H.C1 + cc H.C2 then cc H.C1 + cc H.C2 + cc H.C2
      else cc H.C1 + cc H.C2 + n := by
  unfold Half.preds
  split_ifs <;> simp [Half.fillPreds, Half.erasePreds] <;> omega

lemma preds_len (s : Fin (graph E).L) :
    ((graph E).preds s).length = predLen (E.n, cc E.S, cc E.P) s.val := by
  change (if s.val ≤ (fwd E).T then (fwd E).preds s.val
    else (fwd E).swap.preds (2 * (fwd E).T - s.val)).length = _
  have hT : (fwd E).T = cc E.S + cc E.P + E.n := rfl
  unfold predLen
  rw [hT]
  dsimp only
  simp only [decide_eq_true_eq]
  by_cases h1 : s.val ≤ cc E.S + cc E.P + E.n
  · rw [if_pos h1, if_pos h1, half_preds_len]
  · have e1 : cc (fwd E).swap.C1 = cc E.P := rfl
    have e2 : cc (fwd E).swap.C2 = cc E.S := rfl
    rw [if_neg h1, if_neg h1, half_preds_len, e1, e2]

attribute [local irreducible] parseC in
theorem poly_ccOf : Poly ccOf := by
  have hp : Poly (fun l : List Bool => parseC (l.length, l)) := poly_parseC.comp (length.pair id)
  have hn : Poly (fun l : List Bool => (parseC (l.length, l)).1) := Poly.comp (g := Prod.fst) fst hp
  have hs : Poly (fun l : List Bool => (parseC (l.length, l)).2) := Poly.comp (g := Prod.snd) snd hp
  have hg : Poly (fun l : List Bool => (parseC (l.length, l)).2.1) := Poly.comp (g := Prod.fst) fst hs
  have hr : Poly (fun l : List Bool => (parseC (l.length, l)).2.2) := Poly.comp (g := Prod.snd) snd hs
  have hp2 : Poly (fun l : List Bool => parseC (l.length, (parseC (l.length, l)).2.2)) :=
    poly_parseC.comp (length.pair hr)
  have hg2 : Poly (fun l : List Bool => (parseC (l.length, (parseC (l.length, l)).2.2)).2.1) :=
    Poly.comp (g := Prod.fst) fst (Poly.comp (g := Prod.snd) snd hp2)
  have h := hn.pair ((add.comp ((add.comp (hn.pair hg)).pair hn)).pair
    (add.comp ((add.comp (hn.pair hg2)).pair hn)))
  have e : ccOf = fun l : List Bool => ((parseC (l.length, l)).1,
      (parseC (l.length, l)).1 + (parseC (l.length, l)).2.1 + (parseC (l.length, l)).1,
      (parseC (l.length, l)).1 + (parseC (l.length, (parseC (l.length, l)).2.2)).2.1 +
        (parseC (l.length, l)).1) := by
    funext l; unfold ccOf; rfl
  rw [e]; exact h

theorem poly_predLen : Poly (fun p : (ℕ × ℕ × ℕ) × ℕ => predLen p.1 p.2) := by
  unfold predLen
  fun_prop

/-! ### The predicate fibre -/

/-- The step of a branch, read off its code `listEnc [[j], _] = 1 :: j :: _`. -/
def stepOf (b : List ℕ) : ℕ := b[1]?.getD 0

lemma stepOf_rk (β : Branch (graph E)) : stepOf (rk β) = β.1.val := rfl

/-- The listing of `Fin (preds β.1).length × (Fin 3 → Bool)` from `(E.encode, rk β)`. -/
def predList (p : List Bool × List ℕ) : List (List ℕ) :=
  ((List.range (predLen (ccOf p.1) (stepOf p.2))).map fun k =>
    (enumB3.f p.1).map fun b => pc [k] b).flatten

/-- **The predicate fibre**, uniformly. -/
noncomputable def enumPredF : UEnumF EndOfLine.encode (fun E => Branch (graph E))
    (fun E β => Fin ((graph E).preds β.1).length × (Fin 3 → Bool)) :=
  ofListF predList (by
    have hb : Poly (fun c : (List Bool × List ℕ) × ℕ => enumB3.f c.1.1) := enumB3.poly.comp (fst.comp fst)
    have hk : Poly (fun c : (List Bool × List ℕ) × ℕ => (enumB3.f c.1.1).map fun b => pc [c.2] b) :=
      mapFn (f := fun d : ((List Bool × List ℕ) × ℕ) × List ℕ => pc [d.1.2] d.2)
        (poly_pc.comp ((cons.comp ((snd.comp fst).pair (const []))).pair snd)) hb
    have hst : Poly stepOf := (getD 0).comp (Superstring.BitCode.Poly.id.pair (const 1))
    have hl : Poly (fun p : List Bool × List ℕ => predLen (ccOf p.1) (stepOf p.2)) :=
      Poly.comp (g := fun p : (ℕ × ℕ × ℕ) × ℕ => predLen p.1 p.2) poly_predLen
        ((poly_ccOf.comp fst).pair (hst.comp snd))
    exact Poly.comp (g := List.flatten) Poly.flatten (mapFn hk (Poly.comp (g := List.range) Poly.range hl)))
    (fun E β c => by
      unfold predList
      rw [stepOf_rk, ccOf_encode, ← preds_len]
      constructor
      · intro h
        obtain ⟨L, hL, hc⟩ := List.mem_flatten.1 h
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hL
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
        obtain ⟨g, rfl⟩ := (enumB3.mem E b).1 hb
        exact ⟨(⟨k, List.mem_range.1 hk⟩, g), rfl⟩
      · rintro ⟨⟨k, g⟩, rfl⟩
        refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩, ?_⟩
        exact List.mem_map.2 ⟨rk g, (enumB3.mem E _).2 ⟨g, rfl⟩, rfl⟩)

/-! ### `OutK` and `LkV` -/

/-- `m = q^(κ+1)`, saturated at `mcap`. -/
def mOf (l : List Bool) : ℕ := capPow (mcap l) (qOf l) (kOf l + 1)

lemma mOf_encode : mOf E.encode = (encE E).m := by
  have hm : (encE E).m = (2 ^ tdeg (graph E)) ^ (kap (graph E) + 1) := m_eq (graph E)
  have hk : (encE E).κ = kap (graph E) := rfl
  unfold mOf
  rw [capPow_eq, qOf_encode, kOf_encode, hk, ← hm]
  refine min_eq_left ?_
  unfold mcap
  rw [bitsOf_encode]
  exact m_le (graph E)

theorem poly_mOf : Poly mOf := by
  have h := capPowFn poly_mcap poly_qOf (add.comp (poly_kOf.pair (const 1)))
  exact h

/-- `Bool`, a constant type. -/
def enumBool : UEnum EndOfLine.encode (fun _ => Bool) := constE 2 finTwoEquiv.symm.symm

/-- **The output keys** `(Fin 3 × Fin m) ⊕ Bool`. -/
noncomputable def enumOutK : UEnum EndOfLine.encode (fun E => (encE E).OutK) :=
  sum (prod (fin (fun _ => 3) (fun _ => 3) (const 3) (fun _ => rfl))
    (fin (fun E => (encE E).m) mOf poly_mOf mOf_encode)) enumBool

/-- **The lookup variables** `LkV`, uniformly. -/
noncomputable def enumLkV : UEnum EndOfLine.encode (fun E => (encE E).LkV) :=
  sum enumBranch <| sum (prod enumBranch (prod enumSites enumF)) <|
    sum (prod enumBranch (prod enumLine enumRSW)) <|
      sum (Enum.sigma enumBranch enumPredF) <| sum unit (prod enumOutK enumBool)

end Lemmata.PolyhedralPPAD.EnumLk
