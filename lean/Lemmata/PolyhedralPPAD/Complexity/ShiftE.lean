module

public import Lemmata.PolyhedralPPAD.Complexity.RowsE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shifts `ES`, `EP` at a site, from `E.encode`

The output sums of the lookup are filtered by
`χ (x + shift k β s) v = 1`, with `shift` the tensor Reed–Solomon word of a one-step edit,
evaluated at a site `s`. The word is computed on bit lists (field elements of `F₂[X]/(c)` as
coefficient lists, `vl`):
* `enc_sum`: the tensor interpolation is `∑_y a y · ∏_j L_{y_j}(z_j)` (`PL`);
* `lbB`: the Lagrange basis value `L_i(z) = ∏_{j ≠ i} (z − λ_j)(λ_i − λ_j)⁻¹` (`vl_Lb`);
* `wdB`: `wd x z = ∑_b [x b] ∏_j L_{info(b)_j}(z_j)` over the bit indices `k = numE b`
  (`vl_wd`);
* `editB`: the bits of `editS`/`editP` from the rule codes `rsE`/`rpE` (`editB_S`, `editB_P`);
* `shiftB`: the shift at a site (`vl_shift`). All are `Poly`.
-/

namespace Lemmata.PolyhedralPPAD.ShiftE

open Finset Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE LenE Polynomial

/-! ### The tensor interpolation as a sum of products -/

section Generic

variable {F : Type} [Field F] [Fintype F] {k : ℕ} (lam : Fin k → F)

/-- `∏_j L_{y_j}(z_j)`. -/
noncomputable def PL : (n : ℕ) → Sites (Fin k) n → Sites F n → F
  | 0, _, _ => 1
  | n + 1, y, z => PL n (y : Sites (Fin k) n × Fin k).1 (z : Sites F n × F).1 *
      (Lb lam (y : Sites (Fin k) n × Fin k).2).eval (z : Sites F n × F).2

theorem enc_sum : ∀ (n : ℕ) (a : Sites (Fin k) n → F) (z : Sites F n),
    enc lam n a z = ∑ y, a y * PL lam n y z
  | 0, a, z => by
      show a () = ∑ y : Unit, a y * 1
      rw [Fintype.sum_unique]; simp
  | n + 1, a, z => by
      show ∑ i : Fin k, (Lb lam i).eval (z : Sites F n × F).2 *
          enc lam n (fun w => a (w, i)) (z : Sites F n × F).1 =
        ∑ y : Sites (Fin k) n × Fin k, a y * (PL lam n y.1 (z : Sites F n × F).1 *
          (Lb lam y.2).eval (z : Sites F n × F).2)
      rw [Fintype.sum_prod_type_right]
      refine sum_congr rfl fun i _ => ?_
      rw [enc_sum n, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      ring

theorem Lb_eval (i : Fin k) (x : F) :
    (Lb lam i).eval x = ∏ j ∈ univ.erase i, (x - lam j) * (lam i - lam j)⁻¹ := by
  unfold Lb Lagrange.basis
  rw [eval_prod]
  refine prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor, mul_comm]

end Generic

/-! ### Field values as bit lists -/

/-- The Lagrange basis value `L_i(z)` on bit lists, nodes `λ_j = enumL t j`, `j < κ`; the
accumulator is padded to length `t` at each step. -/
def lbB (c : List Bool) (t κ i : ℕ) (z : List Bool) : List Bool :=
  (List.range κ).foldl (fun acc j => Complexity.padB (if j = i then acc else
    GF2.fmul c t acc (GF2.fmul c t (GF2.padd z (GF2.enumL t j))
      (GF2.finvL c t (GF2.padd (GF2.enumL t i) (GF2.enumL t j))))) t) (GF2.oneL t)

/-- `∏_j L_{y_j}(z_j)` on bit lists. -/
def plB (c : List Bool) (t κ : ℕ) (ys : List ℕ) (zs : List (List Bool)) : List Bool :=
  (List.zip ys zs).foldl (fun acc p => Complexity.padB (GF2.fmul c t acc (lbB c t κ p.1 p.2)) t)
    (GF2.oneL t)

/-- The word `∑_k [bits k] ∏_j L_{digit_j(k)}(z_j)` on bit lists. -/
def wdB (c : List Bool) (t κ : ℕ) (bits : List Bool) (zs : List (List Bool)) : List Bool :=
  (List.range bits.length).foldl (fun acc k => Complexity.padB (if bits[k]?.getD false then
    GF2.padd acc (plB c t κ (digitsL κ κ k) zs) else acc) t) (List.replicate t false)

lemma padd_replicate : ∀ (l : List Bool), GF2.padd l (List.replicate l.length false) = l
  | [] => rfl
  | a :: l => by
      show xor a false :: GF2.padd l (List.replicate l.length false) = a :: l
      rw [padd_replicate l, Bool.xor_false]

variable (E : EndOfLine)

lemma vl_add (a b : (encE E).F) : vl E (a + b) = GF2.padd (vl E a) (vl E b) := rfl
lemma vl_sub (a b : (encE E).F) : vl E (a - b) = GF2.padd (vl E a) (vl E b) := rfl
lemma vl_mul (a b : (encE E).F) :
    vl E (a * b) = GF2.fmul (modF (graph E)).c (tdeg (graph E)) (vl E a) (vl E b) := rfl
lemma vl_inv (a : (encE E).F) :
    vl E a⁻¹ = GF2.finvL (modF (graph E)).c (tdeg (graph E)) (vl E a) :=
  (GF2.finvL_eq (M := modF (graph E)) a).symm
lemma vl_one : vl E 1 = GF2.oneL (tdeg (graph E)) := rfl
lemma vl_lam (d : Fin (encE E).κ) : vl E ((encE E).lam d) = GF2.enumL (tdeg (graph E)) d.val := by
  rw [vl_eq_enumL, fE_lam]

lemma padB_vl (a : (encE E).F) : Complexity.padB (vl E a) (tdeg (graph E)) = vl E a := by
  conv_lhs => rw [← length_vl E a]
  exact padB_self _

/-- **The Lagrange basis values on bit lists.** -/
theorem vl_Lb (i : Fin (encE E).κ) (x : (encE E).F) :
    vl E ((Lb (encE E).lam i).eval x) =
      lbB (modF (graph E)).c (tdeg (graph E)) (encE E).κ i.val (vl E x) := by
  rw [Lb_eval, ← Finset.filter_ne', prod_filter]
  let lamN : ℕ → (encE E).F := fun m => if hm : m < (encE E).κ then (encE E).lam ⟨m, hm⟩ else 0
  let g : ℕ → (encE E).F := fun m => if m = i.val then 1 else
    (x - lamN m) * ((encE E).lam i - lamN m)⁻¹
  have hg : ∀ j : Fin (encE E).κ, (if j ≠ i then (x - (encE E).lam j) * ((encE E).lam i - (encE E).lam j)⁻¹
      else 1) = g j.val := by
    intro j
    by_cases h : j = i
    · subst h; simp [g]
    · have hv : j.val ≠ i.val := fun e => h (Fin.ext e)
      simp only [g, lamN, if_pos h, if_neg hv, dif_pos j.isLt, Fin.eta, ne_eq, not_false_eq_true,
        if_true]
  rw [Finset.prod_congr rfl (fun j _ => hg j), Fin.prod_univ_eq_prod_range g (encE E).κ]
  have key : ∀ n, n ≤ (encE E).κ → vl E (∏ m ∈ range n, g m) =
      (List.range n).foldl (fun acc j => Complexity.padB (if j = i.val then acc else
        GF2.fmul (modF (graph E)).c (tdeg (graph E)) acc
          (GF2.fmul (modF (graph E)).c (tdeg (graph E))
            (GF2.padd (vl E x) (GF2.enumL (tdeg (graph E)) j))
            (GF2.finvL (modF (graph E)).c (tdeg (graph E))
              (GF2.padd (GF2.enumL (tdeg (graph E)) i.val) (GF2.enumL (tdeg (graph E)) j)))))
          (tdeg (graph E))) (GF2.oneL (tdeg (graph E))) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        rw [prod_range_succ, List.range_succ, List.foldl_append, ← ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [← padB_vl E ((∏ m ∈ range n, g m) * g n)]
        congr 1
        by_cases h : n = i.val
        · simp only [g, h, ↓reduceIte, mul_one]
        · simp only [g, h, ↓reduceIte, lamN, dif_pos (show n < (encE E).κ by omega)]
          rw [vl_mul, vl_mul, vl_sub, vl_inv, vl_sub, vl_lam, vl_lam]
  exact key (encE E).κ le_rfl

/-- **The products of basis values on bit lists**, along the coordinate indices. -/
theorem vl_PL : ∀ (n : ℕ) (y : Sites (Fin (encE E).κ) n) (z : Sites (encE E).F n),
    vl E (PL (encE E).lam n y z) = plB (modF (graph E)).c (tdeg (graph E)) (encE E).κ
      (siteL n y) ((coordsF E n z).map (GF2.enumL (tdeg (graph E))))
  | 0, _, _ => rfl
  | n + 1, y, z => by
      show vl E (PL (encE E).lam n (y : Sites (Fin (encE E).κ) n × Fin (encE E).κ).1
          (z : Sites (encE E).F n × (encE E).F).1 *
          (Lb (encE E).lam (y : Sites (Fin (encE E).κ) n × Fin (encE E).κ).2).eval
            (z : Sites (encE E).F n × (encE E).F).2) =
        plB _ _ _ (siteL n (y : Sites (Fin (encE E).κ) n × Fin (encE E).κ).1 ++
          [(y : Sites (Fin (encE E).κ) n × Fin (encE E).κ).2.val])
          ((coordsF E n (z : Sites (encE E).F n × (encE E).F).1 ++
            [(fE E (z : Sites (encE E).F n × (encE E).F).2).val]).map _)
      rw [← padB_vl, vl_mul, vl_PL n, vl_Lb, plB, plB, List.map_append, List.zip_append (by
        rw [length_siteL, List.length_map, length_coordsF]), List.foldl_append, vl_eq_enumL]
      rfl

lemma card_bitsE : Fintype.card (Bits (graph E)) =
    (graph E).L - 1 + (E.n + (cc E.S + cc E.P)) := by
  show Fintype.card (Fin ((graph E).L - 1) ⊕ TPos E) = _
  simp [TPos, Fintype.card_sum]

/-- **The tensor word of a bit vector at a site, on bit lists.** -/
theorem vl_wd (x : Bits (graph E) → Bool) (z : Sites (encE E).F (encE E).κ) (bits : List Bool)
    (hlen : bits.length = Fintype.card (Bits (graph E)))
    (hbit : ∀ b, bits[(numE E b).val]?.getD false = x b) :
    vl E ((encE E).wd x z) = wdB (modF (graph E)).c (tdeg (graph E)) (encE E).κ bits
      ((coordsF E (encE E).κ z).map (GF2.enumL (tdeg (graph E)))) := by
  let bit : ℕ → Bool := fun k => bits[k]?.getD false
  set nB := Fintype.card (Bits (graph E))
  set zs := (coordsF E (encE E).κ z).map (GF2.enumL (tdeg (graph E)))
  let G : Bits (graph E) → (encE E).F := fun b =>
    (encE E).bitF (x b) * PL (encE E).lam (encE E).κ ((encE E).info b) z
  have h1 : (encE E).wd x z = ∑ b, G b := by
    unfold Enc.wd
    rw [enc_sum]
    simp only [Enc.arr, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp [G]
  let G' : ℕ → (encE E).F := fun m => ∑ b, if (numE E b).val = m then G b else 0
  have h2 : ∑ b, G b = ∑ m ∈ range nB, G' m := by
    simp only [G']
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_ite_eq, if_pos (mem_range.2 (numE E b).isLt)]
  have hG' : ∀ m (hm : m < nB), ∃ b, (numE E b).val = m ∧ G' m = G b := by
    intro m hm
    obtain ⟨b, hb⟩ := numE_surj E m hm
    refine ⟨b, hb, ?_⟩
    simp only [G']
    rw [sum_eq_single b]
    · simp [hb]
    · intro b' _ hb'
      rw [if_neg]; intro h; exact hb' (numE_inj E (by rw [h, hb]))
    · simp
  have key : ∀ n, n ≤ nB → vl E (∑ m ∈ range n, G' m) =
      (List.range n).foldl (fun acc k => Complexity.padB (if bits[k]?.getD false then
        GF2.padd acc (plB (modF (graph E)).c (tdeg (graph E)) (encE E).κ
          (digitsL (encE E).κ (encE E).κ k) zs) else acc) (tdeg (graph E)))
        (List.replicate (tdeg (graph E)) false) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        rw [sum_range_succ, List.range_succ, List.foldl_append, ← ih (by omega)]
        simp only [List.foldl_cons, List.foldl_nil]
        obtain ⟨b, hb, he⟩ := hG' n (by omega)
        rw [← padB_vl E (∑ m ∈ range n, G' m + G' n)]
        congr 1
        rw [he, show bits[n]?.getD false = x b from hb ▸ hbit b, vl_add]
        simp only [G]
        have hs : siteL (encE E).κ ((encE E).info b) = digitsL (encE E).κ (encE E).κ n :=
          hb ▸ siteL_info (graph E) (numE E) b
        cases x b
        · simp only [Enc.bitF, Bool.false_eq_true, ↓reduceIte, zero_mul]
          rw [show vl E 0 = List.replicate (tdeg (graph E)) false from rfl]
          rw [← length_vl E (∑ m ∈ range n, G' m)]
          exact padd_replicate _
        · simp only [Enc.bitF, ↓reduceIte, one_mul]
          rw [vl_PL, hs]
  rw [h1, h2, wdB, hlen]
  exact key nB le_rfl

/-! ### The edits and the shifts -/

/-- The stage after a step forward (`fwd`) or back, as `Fin L` arithmetic. -/
def stepF (L s : ℕ) (fwd : Bool) : ℕ := if fwd then (s + 1 % L) % L else (L - 1 % L + s) % L

/-- Bit `k` of the edit: stage bits `k < L − 1`, then the position bit `L − 1 + pos`. -/
def editB (L s : ℕ) (fwd : Bool) (pos : ℕ) (v : Bool) (k : ℕ) : Bool :=
  if k < L - 1 then xor (decide (k + 1 ≤ stepF L s fwd)) (decide (k + 1 ≤ s))
  else decide (k - (L - 1) = pos) && v

/-- The edit as a bit list of length `nB`. -/
def editL (nB L s : ℕ) (fwd : Bool) (pos : ℕ) (v : Bool) : List Bool :=
  (List.range nB).map (editB L s fwd pos v)

lemma pnE_inj {p p' : TPos E} (h : pnE E p = pnE E p') : p = p' := by
  have h' : (numE E (Sum.inr p)).val = (numE E (Sum.inr p')).val := by
    rw [numE_pnE, numE_pnE, h]
  exact Sum.inr_injective (numE_inj E h')

lemma editB_S (s : Fin (graph E).L) (ρ : Fin 3 → Bool) (b : Bits (graph E)) :
    editB (graph E).L s.val true (pnE E ((graph E).rs s).pos) (((graph E).rs s).val ρ)
      (numE E b).val = Enc.editS s ρ b := by
  rcases b with j | p
  · rw [numE_val]
    simp only [editB, stepF, if_pos j.isLt, ↓reduceIte, Enc.editS, Enc.stageBit]
    congr 2
  · erw [numE_pnE]
    rw [editB, if_neg (by omega), Nat.add_sub_cancel_left]
    show (decide (pnE E p = pnE E ((graph E).rs s).pos) && _) =
      (decide (p = ((graph E).rs s).pos) && _)
    congr 1
    exact decide_eq_decide.2 ⟨pnE_inj E, fun h => h ▸ rfl⟩

lemma editB_P (s : Fin (graph E).L) (ρ : Fin 3 → Bool) (b : Bits (graph E)) :
    editB (graph E).L s.val false (pnE E ((graph E).rp s).pos) (((graph E).rp s).val ρ)
      (numE E b).val = Enc.editP s ρ b := by
  rcases b with j | p
  · rw [numE_val]
    simp only [editB, stepF, if_pos j.isLt, Bool.false_eq_true, ↓reduceIte, Enc.editP, Enc.stageBit]
    congr 2
  · erw [numE_pnE]
    rw [editB, if_neg (by omega), Nat.add_sub_cancel_left]
    show (decide (pnE E p = pnE E ((graph E).rp s).pos) && _) =
      (decide (p = ((graph E).rp s).pos) && _)
    congr 1
    exact decide_eq_decide.2 ⟨pnE_inj E, fun h => h ▸ rfl⟩

/-- The number of bits, from the code: `L − 1 + n + cc_S + cc_P`. -/
def nBOf (l : List Bool) : ℕ := lOf l - 1 + ((ccOf l).1 + ((ccOf l).2.1 + (ccOf l).2.2))

lemma nBOf_encode : nBOf E.encode = Fintype.card (Bits (graph E)) := by
  rw [card_bitsE, nBOf, lOf_encode, ccOf_encode]

/-- The edit word at a site, or zero when there is no step. -/
def edW (l : List Bool) (fwd : Bool) (bc zc : List ℕ) : List Bool :=
  if exC l fwd bc then
    wdB (cOf l) (tOf l) (kOf l)
      (editL (nBOf l) (lOf l) (stepOf bc) fwd
        (if fwd then (rsE l (stepOf bc)).2.1 else (rpE l (stepOf bc)).2.1)
        ((if fwd then (rsE l (stepOf bc)).2.2.1 else (rpE l (stepOf bc)).2.2.1)[
          pIdx (if fwd then pfst (psnd bc) else psnd (psnd bc))]?.getD false))
      (zc.map (GF2.enumL (tOf l)))
  else List.replicate (tOf l) false

/-- **The shift `shift k β` at a site**, from the codes of `k`, `β` and the site coordinates. -/
def shiftB (l : List Bool) (k : ℕ) (bc zc : List ℕ) : List Bool :=
  if k = 0 then List.replicate (tOf l) false else edW l (decide (k = 1)) bc zc

lemma getD_editL (nB L s : ℕ) (fwd : Bool) (pos : ℕ) (v : Bool) (k : ℕ) (hk : k < nB) :
    (editL nB L s fwd pos v)[k]?.getD false = editB L s fwd pos v k := by
  simp [editL, List.getElem?_range hk]

lemma edW_rk (fwd : Bool) (β : Branch (graph E)) (z : Sites (encE E).F (encE E).κ) :
    edW E.encode fwd (rk β) (coordsF E (encE E).κ z) =
      vl E ((if fwd then (encE E).ES β else (encE E).EP β) z) := by
  obtain ⟨s, ρ1, ρ2⟩ := β
  have hx : rk ((s, ρ1, ρ2) : Branch (graph E)) = Enum.pc [s.val] (Enum.pc (rk ρ1) (rk ρ2)) := rfl
  have hst : stepOf (rk ((s, ρ1, ρ2) : Branch (graph E))) = s.val := stepOf_rk E _
  unfold edW
  rw [exC_rk, hst, cOf_encode, tOf_encode, kOf_encode, lOf_encode, nBOf_encode]
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte, hx, psnd_pc, pIdx_rk]
    unfold Enc.EP
    by_cases h : Enc.exP ((s, ρ1, ρ2) : Branch (graph E))
    · rw [if_pos h, if_pos h, ← rpE_eq E s]
      simp only [rcode]
      rw [tbl_get]
      refine (vl_wd E _ z _ (by simp [editL]) fun b => ?_).symm
      rw [getD_editL _ _ _ _ _ _ _ (numE E b).isLt]
      exact editB_P E s ρ2 b
    · rw [if_neg h, if_neg h]; rfl
  · simp only [↓reduceIte, hx, psnd_pc, pfst_pc, pIdx_rk]
    unfold Enc.ES
    by_cases h : Enc.exS ((s, ρ1, ρ2) : Branch (graph E))
    · rw [if_pos h, if_pos h, ← rsE_eq E s]
      simp only [rcode]
      rw [tbl_get]
      refine (vl_wd E _ z _ (by simp [editL]) fun b => ?_).symm
      rw [getD_editL _ _ _ _ _ _ _ (numE E b).isLt]
      exact editB_S E s ρ1 b
    · rw [if_neg h, if_neg h]; rfl

/-- **The shifts at a site, on bit lists.** -/
theorem vl_shift (k : Fin 3) (β : Branch (graph E)) (z : Sites (encE E).F (encE E).κ) :
    vl E ((encE E).shift k β z) = shiftB E.encode k.val (rk β) (coordsF E (encE E).κ z) := by
  unfold shiftB Enc.shift
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.val_zero]
    rw [tOf_encode]; rfl
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.val_one, decide_true]
    rw [edW_rk]; rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceIte,
      show (2 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 1 from by decide]
    rw [edW_rk]; rfl

/-! ### Cost -/

section Cost

open Superstring.BitCode Superstring.BitCode.Poly

/-- **Folds with the accumulator padded to a `Poly` length are `Poly`.** -/
theorem poly_foldPad {γ α : Type} [Coded γ] [Coded α] {g : γ × List Bool × α → List Bool}
    (hg : Poly g) {T : γ → ℕ} (hT : Poly T) {xs : γ → List α} (hxs : Poly xs)
    {a0 : γ → List Bool} (ha : Poly a0) :
    Poly (fun c => (xs c).foldl (fun acc x => Complexity.padB (g (c, acc, x)) (T c)) (a0 c)) := by
  let step : γ × List Bool → α → γ × List Bool :=
    fun st x => (st.1, Complexity.padB (g (st.1, st.2, x)) (T st.1))
  have hstep : Poly (fun p : (γ × List Bool) × α => step p.1 p.2) :=
    (fst.comp fst).pair (Poly.comp (g := fun q : List Bool × ℕ => Complexity.padB q.1 q.2)
      poly_padB ((hg.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).pair
        (hT.comp (fst.comp fst))))
  have hfold : ∀ (ys : List α) (st : γ × List Bool), (ys.foldl step st).1 = st.1 ∧
      ((ys.foldl step st).2 = st.2 ∨ (ys.foldl step st).2.length = T st.1) := by
    intro ys
    induction ys with
    | nil => intro st; exact ⟨rfl, Or.inl rfl⟩
    | cons y ys ih =>
        intro st
        obtain ⟨h1, h2⟩ := ih (step st y)
        refine ⟨h1, Or.inr ?_⟩
        rcases h2 with h2 | h2
        · rw [List.foldl_cons, h2]; simp [step, Complexity.padB]
        · rw [List.foldl_cons, h2]
  have hval : ∀ (ys : List α) (c : γ) (a : List Bool), (ys.foldl step (c, a)).2 =
      ys.foldl (fun acc x => Complexity.padB (g (c, acc, x)) (T c)) a := by
    intro ys
    induction ys with
    | nil => intro c a; rfl
    | cons y ys ih => intro c a; exact ih c _
  obtain ⟨P, hP⟩ := Poly.output_size hT
  have hF : Poly (fun p : List α × (γ × List Bool) => p.1.foldl step p.2) := by
    refine Poly.foldl (f := step) hstep (Polynomial.X + 2 * P + 1) fun ys st j => ?_
    obtain ⟨c, a⟩ := st
    obtain ⟨h1, h2⟩ := hfold (ys.take j) (c, a)
    have e : (ys.take j).foldl step (c, a) = (c, ((ys.take j).foldl step (c, a)).2) :=
      Prod.ext h1 rfl
    rw [e]
    generalize ((ys.take j).foldl step (c, a)).2 = L at h2
    have hTc : T c + 1 ≤ P.eval (bitSize (ys, (c, a))) := by
      have := hP c
      rw [bitSize_nat] at this
      refine this.trans (eval_mono_nat P ?_)
      simp only [bitSize_prod]; omega
    simp only [bitSize_prod, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    rcases h2 with h2 | h2
    · dsimp only at h2; rw [h2]; omega
    · dsimp only at h2
      rw [Complexity.bitSize_bools L, h2]
      simp only [bitSize_prod] at hTc
      omega
  have e : (fun c => (xs c).foldl (fun acc x => Complexity.padB (g (c, acc, x)) (T c)) (a0 c)) =
      fun c => ((xs c).foldl step (c, a0 c)).2 := by
    funext c; exact (hval _ _ _).symm
  rw [e]
  exact snd.comp (hF.comp (hxs.pair (Poly.id.pair ha)))

@[fun_prop] theorem enumLFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => GF2.enumL (f a) (g a)) := poly_enumL.comp (hf.pair hg)
@[fun_prop] theorem finvLFn {α : Type} [Coded α] {c a : α → List Bool} {t : α → ℕ}
    (hc : Poly c) (ht : Poly t) (ha : Poly a) : Poly (fun x => GF2.finvL (c x) (t x) (a x)) :=
  poly_finvL.comp ((hc.pair ht).pair ha)
@[fun_prop] theorem oneLFn {α : Type} [Coded α] {t : α → ℕ} (ht : Poly t) :
    Poly (fun x => GF2.oneL (t x)) := poly_oneL.comp ht
@[fun_prop] theorem replicateFn {α : Type} [Coded α] {t : α → ℕ} (ht : Poly t) :
    Poly (fun x => List.replicate (t x) false) := poly_replicate.comp ht

attribute [local irreducible] GF2.fmul GF2.padd GF2.finvL GF2.enumL GF2.oneL in
theorem poly_lbB : Poly (fun p : (List Bool × ℕ × ℕ × ℕ) × List Bool =>
    lbB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  unfold lbB
  refine poly_foldPad (γ := (List Bool × ℕ × ℕ × ℕ) × List Bool) (α := ℕ)
    (g := fun q : ((List Bool × ℕ × ℕ × ℕ) × List Bool) × List Bool × ℕ =>
      if q.2.2 = q.1.1.2.2.2 then q.2.1 else
      GF2.fmul q.1.1.1 q.1.1.2.1 q.2.1 (GF2.fmul q.1.1.1 q.1.1.2.1
        (GF2.padd q.1.2 (GF2.enumL q.1.1.2.1 q.2.2))
        (GF2.finvL q.1.1.1 q.1.1.2.1 (GF2.padd (GF2.enumL q.1.1.2.1 q.1.1.2.2.2)
          (GF2.enumL q.1.1.2.1 q.2.2))))) ?_ (by fun_prop) (by fun_prop) (by fun_prop)
  exact iteP (eqFn (snd.comp snd) (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
    (fst.comp snd) (by fun_prop)

@[fun_prop] theorem lbBFn {α : Type} [Coded α] {c z : α → List Bool} {t κ i : α → ℕ}
    (hc : Poly c) (ht : Poly t) (hκ : Poly κ) (hi : Poly i) (hz : Poly z) :
    Poly (fun a => lbB (c a) (t a) (κ a) (i a) (z a)) :=
  Poly.comp (g := fun p : (List Bool × ℕ × ℕ × ℕ) × List Bool =>
    lbB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) poly_lbB ((hc.pair (ht.pair (hκ.pair hi))).pair hz)

lemma zip_eq_range {β : Type} (ys : List ℕ) (zs : List β) (d : β) :
    List.zip ys zs = (List.range (min ys.length zs.length)).map fun k => (ys[k]?.getD 0, zs[k]?.getD d) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have ha : n < ys.length := by simp at h1; omega
    have hb : n < zs.length := by simp at h1; omega
    simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

theorem poly_zipLB : Poly (fun p : List ℕ × List (List Bool) => List.zip p.1 p.2) := by
  have e : (fun p : List ℕ × List (List Bool) => List.zip p.1 p.2) = fun p =>
      (List.range (min p.1.length p.2.length)).map fun k => (p.1[k]?.getD 0, p.2[k]?.getD []) := by
    funext p; exact zip_eq_range _ _ _
  rw [e]
  exact mapFn (((getD 0).comp ((fst.comp fst).pair snd)).pair ((getD []).comp ((snd.comp fst).pair snd)))
    (Poly.range.comp (Poly.min.comp ((Poly.length.comp fst).pair (Poly.length.comp snd))))

attribute [local irreducible] GF2.fmul lbB in
theorem poly_plB : Poly (fun p : (List Bool × ℕ × ℕ) × List ℕ × List (List Bool) =>
    plB p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold plB
  refine poly_foldPad (γ := (List Bool × ℕ × ℕ) × List ℕ × List (List Bool))
    (α := ℕ × List Bool)
    (g := fun q : ((List Bool × ℕ × ℕ) × List ℕ × List (List Bool)) × List Bool × ℕ × List Bool =>
      GF2.fmul q.1.1.1 q.1.1.2.1 q.2.1 (lbB q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2.1 q.2.2.2))
    (by fun_prop) (by fun_prop) ?_ (by fun_prop)
  exact poly_zipLB.comp ((fst.comp snd).pair (snd.comp snd))

@[fun_prop] theorem plBFn {α : Type} [Coded α] {c : α → List Bool} {t κ : α → ℕ}
    {ys : α → List ℕ} {zs : α → List (List Bool)} (hc : Poly c) (ht : Poly t) (hκ : Poly κ)
    (hy : Poly ys) (hz : Poly zs) : Poly (fun a => plB (c a) (t a) (κ a) (ys a) (zs a)) :=
  Poly.comp (g := fun p : (List Bool × ℕ × ℕ) × List ℕ × List (List Bool) =>
    plB p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) poly_plB ((hc.pair (ht.pair hκ)).pair (hy.pair hz))

@[fun_prop] theorem digitsLFn {α : Type} [Coded α] {f g h : α → ℕ} (hf : Poly f) (hg : Poly g)
    (hh : Poly h) : Poly (fun a => digitsL (f a) (g a) (h a)) :=
  Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
    ((hf.pair hg).pair hh)

attribute [local irreducible] GF2.padd plB digitsL in
theorem poly_wdB : Poly (fun p : (List Bool × ℕ × ℕ) × List Bool × List (List Bool) =>
    wdB p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold wdB
  refine poly_foldPad (γ := (List Bool × ℕ × ℕ) × List Bool × List (List Bool)) (α := ℕ)
    (g := fun q : ((List Bool × ℕ × ℕ) × List Bool × List (List Bool)) × List Bool × ℕ =>
      if q.1.2.1[q.2.2]?.getD false then GF2.padd q.2.1 (plB q.1.1.1 q.1.1.2.1
      q.1.1.2.2 (digitsL q.1.1.2.2 q.1.1.2.2 q.2.2) q.1.2.2) else q.2.1) ?_ (by fun_prop)
    (by fun_prop) (by fun_prop)
  exact Poly.ite ((getD false).comp ((fst.comp (snd.comp fst)).pair (snd.comp snd)))
    (by fun_prop) (fst.comp snd)

@[fun_prop] theorem wdBFn {α : Type} [Coded α] {c bits : α → List Bool} {t κ : α → ℕ}
    {zs : α → List (List Bool)} (hc : Poly c) (ht : Poly t) (hκ : Poly κ) (hb : Poly bits)
    (hz : Poly zs) : Poly (fun a => wdB (c a) (t a) (κ a) (bits a) (zs a)) :=
  Poly.comp (g := fun p : (List Bool × ℕ × ℕ) × List Bool × List (List Bool) =>
    wdB p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) poly_wdB ((hc.pair (ht.pair hκ)).pair (hb.pair hz))

theorem poly_editB : Poly (fun p : (ℕ × ℕ × Bool × ℕ × Bool) × ℕ =>
    editB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2) := by
  unfold editB stepF
  fun_prop

@[fun_prop] theorem editLFn {α : Type} [Coded α] {nB L s pos : α → ℕ} {fwd v : α → Bool}
    (h1 : Poly nB) (h2 : Poly L) (h3 : Poly s) (h4 : Poly fwd) (h5 : Poly pos) (h6 : Poly v) :
    Poly (fun a => editL (nB a) (L a) (s a) (fwd a) (pos a) (v a)) := by
  unfold editL
  exact mapFn (f := fun q : α × ℕ => editB (L q.1) (s q.1) (fwd q.1) (pos q.1) (v q.1) q.2)
    (poly_editB.comp (((h2.comp fst).pair ((h3.comp fst).pair ((h4.comp fst).pair
      ((h5.comp fst).pair (h6.comp fst))))).pair snd)) (Poly.range.comp h1)

@[fun_prop] theorem nBOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => nBOf (f a)) := by
  unfold nBOf
  have hc : Poly (fun a => ccOf (f a)) := poly_ccOf.comp hf
  fun_prop
@[fun_prop] theorem cOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => cOf (f a)) := poly_cOf.comp hf

attribute [local irreducible] wdB editL exC rsE rpE pfst psnd pIdx nBOf stepOf cOf tOf kOf lOf
  GF2.enumL in
theorem poly_edW : Poly (fun p : (List Bool × Bool) × List ℕ × List ℕ =>
    edW p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold edW
  have he : Poly (fun p : (List Bool × Bool) × List ℕ × List ℕ => exC p.1.1 p.1.2 p.2.1) :=
    Poly.comp (g := fun q : (List Bool × Bool) × List ℕ => exC q.1.1 q.1.2 q.2) poly_exC
      (fst.pair (fst.comp snd))
  have hz : Poly (fun p : (List Bool × Bool) × List ℕ × List ℕ =>
      p.2.2.map (GF2.enumL (tOf p.1.1))) :=
    mapFn (f := fun q : ((List Bool × Bool) × List ℕ × List ℕ) × ℕ => GF2.enumL (tOf q.1.1.1) q.2)
      (by fun_prop) (snd.comp snd)
  exact Poly.ite he (by fun_prop) (by fun_prop)

attribute [local irreducible] edW tOf in
/-- **The shifts are `Poly`.** -/
theorem poly_shiftB : Poly (fun p : (List Bool × ℕ) × List ℕ × List ℕ =>
    shiftB p.1.1 p.1.2 p.2.1 p.2.2) := by
  unfold shiftB
  have h := poly_edW
  refine iteP (eqFn (snd.comp fst) (const 0)) (by fun_prop) ?_
  exact Poly.comp (g := fun p : (List Bool × Bool) × List ℕ × List ℕ => edW p.1.1 p.1.2 p.2.1 p.2.2)
    h (((fst.comp fst).pair (eqFn (snd.comp fst) (const 1))).pair snd)

end Cost

end Lemmata.PolyhedralPPAD.ShiftE
