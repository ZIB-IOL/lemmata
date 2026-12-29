module

public import Lemmata.PolyhedralPPAD.Complexity.EnumLkE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The lengths of the lookup equations

The auxiliary variables of the row system are `Σ e, Fin |lhs e| × Bool`, so
their enumeration needs `|lhs e|` from the code of `e`. Most lengths are closed forms
(`|Branch| = 64 L`, `|F| = q`, `2`, `4`, `1`). The other three are counted on the enumerations
already available:
* `|{f ∈ RSW | f t = a}|`: codes of words whose entry at `fE t` is `fE a`;
* `|{x ∈ F | χ x v = 1}|`: indices with Walsh sign `+1` (`sgnB`). Then
  `|outSet (k, i)| = 64 L · |{x | χ x v = 1}|` (`card_outSet_inl`): translation by the shift
  is a bijection, so the shifts `ES`/`EP` do not enter;
* `|{β | exS β}|`, `|{β | exP β}|`: branch codes with an existing step, from `rsE`/`rpE`.

`card_filter_enum`: on a uniform enumeration, the size of a subset with a code test is the
length of the filtered list.
-/

namespace Lemmata.PolyhedralPPAD.LenE

open Finset Lookup Coding LG Asm Ranked EnumLk Complexity ParseEOL Params GraphData AllowE Enum
open EnumLkE

/-! ### Counting on an enumeration -/

theorem card_filter_enum {ι : Type} {enc : ι → List Bool} {A : ι → Type} [∀ i, Ranked (A i)]
    [∀ i, Fintype (A i)] (eA : UEnum enc A) (i : ι) (P : A i → Prop) [DecidablePred P]
    (q : List ℕ → Bool) (hq : ∀ x, q (rk x) = decide (P x)) :
    (univ.filter P).card = ((eA.f (enc i)).filter q).length := by
  have hnd : ((eA.f (enc i)).filter q).Nodup := (eA.nodup i).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have he : ((eA.f (enc i)).filter q).toFinset = (univ.filter P).image rk := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, eA.mem, mem_image, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩; exact ⟨x, by rwa [hq, decide_eq_true_iff] at h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, by rw [hq, decide_eq_true_iff]; exact hx⟩
  rw [he, card_image_of_injective _ Ranked.inj]

variable (E : EndOfLine)

/-! ### Reed–Solomon fibres -/

lemma rk_rsw_entry (f : (encE E).RSW) (j : ℕ) (hj : j < qV E) :
    AllowE.entry (rk f) (2 * j + 1) = (fE E (f.1 ((fE E).symm ⟨j, hj⟩))).val := by
  have hc : Fintype.card (encE E).F = qV E := card_F E
  have h1 : rk f = Ranked.listEnc (List.ofFn fun i : Fin (Fintype.card (encE E).F) =>
      rk (f.1 ((encE E).numF i))) := rfl
  have h2 : ∀ (n : ℕ) (g : Fin n → List ℕ), (∀ i, g i = [(g i).headD 0]) →
      Ranked.listEnc (List.ofFn g) = (List.ofFn fun i => [1, (g i).headD 0]).flatten := by
    intro n g hg
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, Ranked.listEnc,
          ih (fun i => g i.succ) (fun i => hg i.succ)]
        conv_lhs => rw [hg 0]
        rfl
  have hfl : ∀ (n : ℕ) (v : Fin n → ℕ) (j : ℕ) (hj : j < n),
      AllowE.entry (List.ofFn fun i => [1, v i]).flatten (2 * j + 1) = v ⟨j, hj⟩ := by
    intro n v j hj
    induction n generalizing j with
    | zero => omega
    | succ n ih =>
        rw [List.ofFn_succ, List.flatten_cons]
        rcases j with _ | j
        · rfl
        · unfold AllowE.entry
          rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
            List.getElem?_append_right (by simp), show 2 * j + 1 + 2 - [1, v 0].length =
              2 * j + 1 by simp]
          exact ih (fun i => v i.succ) j (by omega)
  rw [h1, h2 _ _ (fun i => rk_F E _ ▸ rfl)]
  have hj' : j < Fintype.card (encE E).F := hc ▸ hj
  rw [hfl _ (fun i => (rk (f.1 ((encE E).numF i))).headD 0) j hj', rk_F]
  simp only [List.headD_cons]
  rw [numF_eq E j hj' hj]

/-- The number of Reed–Solomon words with value index `a` at the point with index `j`. -/
noncomputable def rswCount (l : List Bool) (j a : ℕ) : ℕ :=
  ((enumRSW.f l).filter fun c => decide (AllowE.entry c (2 * j + 1) = a)).length

lemma card_rsw_fibre (t a : (encE E).F) :
    (univ.filter fun f : (encE E).RSW => f.1 t = a).card =
      rswCount E.encode (fE E t).val (fE E a).val := by
  refine card_filter_enum (A := fun E => (encE E).RSW) enumRSW E
    (fun f : (encE E).RSW => f.1 t = a)
    (fun c => decide (AllowE.entry c (2 * (fE E t).val + 1) = (fE E a).val)) fun f => ?_
  rw [rk_rsw_entry E f _ (fE E t).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply]
  exact decide_eq_decide.2 (eq_iff_fE E _ _).symm

/-! ### Walsh signs -/

lemma vIx_eK (i : Fin (encE E).m) : (vIx E ((encE E).eK i).2).val = i.val % qV E := by
  have hi : (numK (graph E)).symm ((encE E).eK i) = i := (numK (graph E)).symm_apply_apply i
  generalize (encE E).eK i = x at hi ⊢
  obtain ⟨s, v⟩ := x
  have h := numK_symm_val (graph E) s v
  have hv : (vEquiv (tdeg (graph E)) v).val < qV E := (vEquiv (tdeg (graph E)) v).isLt
  show (vEquiv (tdeg (graph E)) v).val = _
  rw [← hi]
  have key : ((vEquiv (tdeg (graph E)) v).val + 2 ^ tdeg (graph E) *
      ((sitesEquiv (fEquiv (graph E)) (kap (graph E))) s).val) % qV E =
      (vEquiv (tdeg (graph E)) v).val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  exact key.symm.trans (congrArg (· % qV E) h.symm)

/-- The number of field indices with Walsh sign `+1` against `r`. -/
noncomputable def wCount (l : List Bool) (r : ℕ) : ℕ :=
  ((enumF.f l).filter fun c => sgnB (tOf l) (c.headD 0) r).length

lemma card_chi_one (w : (encE E).V) :
    (univ.filter fun x : (encE E).F => (encE E).χ x w = 1).card =
      wCount E.encode (vIx E w).val := by
  refine card_filter_enum enumF E _ _ fun x => ?_
  rw [rk_F, tOf_encode, chi_sgn]
  simp only [List.headD_cons]
  cases sgnB (tdeg (graph E)) (fE E x).val (vIx E w).val <;> norm_num

/-- **The primary output sums**: the shift is a translation, so it does not enter. -/
theorem card_outSet_inl (k : Fin 3) (i : Fin (encE E).m) :
    ((encE E).outSet (Sum.inl (k, i))).card =
      Fintype.card (Branch (graph E)) * wCount E.encode (i.val % qV E) := by
  unfold Enc.outSet
  rw [card_map, ← vIx_eK, ← card_chi_one, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun x => (x.1.1, ⟨x.1.2 + (encE E).shift k x.1.1 ((encE E).eK i).1, x.2⟩)
      invFun := fun y => ⟨(y.1, y.2.1 - (encE E).shift k y.1 ((encE E).eK i).1), by
        simpa using y.2.2⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }

/-! ### Branches with a step -/

/-- The truth-table index of a pattern code. -/
def pIdx (c : List ℕ) : ℕ := AllowE.entry c 1 + 2 * AllowE.entry c 3 + 4 * AllowE.entry c 5

lemma pIdx_rk (f : Fin 3 → Bool) : pIdx (rk f) = patIdx f := by rw [rk_pat]; rfl

/-- The test that a branch code has a step forward (`b = true`) or back. -/
def exC (l : List Bool) (b : Bool) (c : List ℕ) : Bool :=
  if b then ((rsE l (stepOf c)).2.2.2)[pIdx (pfst (psnd c))]?.getD false
  else ((rpE l (stepOf c)).2.2.2)[pIdx (psnd (psnd c))]?.getD false

lemma tbl_get (f : (Fin 3 → Bool) → Bool) (p : Fin 3 → Bool) :
    (tbl f)[patIdx p]?.getD false = f p := by
  simp only [tbl]
  rw [List.getElem?_map, List.getElem?_range (patIdx_lt p), Option.map_some, Option.getD_some,
    pat_patIdx]

lemma exC_rk (b : Bool) (β : Branch (graph E)) :
    exC E.encode b (rk β) = if b then Enc.exS β else Enc.exP β := by
  obtain ⟨s, p1, p2⟩ := β
  have hx : rk ((s, p1, p2) : Branch (graph E)) = Enum.pc [s.val] (Enum.pc (rk p1) (rk p2)) := rfl
  unfold exC
  rw [stepOf_rk, hx]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, psnd_pc, pIdx_rk]
    rw [← rpE_eq E s]
    exact tbl_get _ _
  · simp only [↓reduceIte, psnd_pc, pfst_pc, pIdx_rk]
    rw [← rsE_eq E s]
    exact tbl_get _ _

/-- The number of branches with a step forward (`b = true`) or back. -/
noncomputable def exCount (l : List Bool) (b : Bool) : ℕ := ((enumBranch.f l).filter (exC l b)).length

theorem card_outSet_inr (b : Bool) :
    ((encE E).outSet (Sum.inr b)).card = exCount E.encode b := by
  cases b
  · unfold Enc.outSet
    rw [card_map]
    refine card_filter_enum enumBranch E _ _ fun β => ?_
    rw [exC_rk]; simp
  · unfold Enc.outSet
    rw [card_map]
    refine card_filter_enum enumBranch E _ _ fun β => ?_
    rw [exC_rk]; simp


/-! ### The length of an equation from its code -/

/-- The summand of a code of an eight-fold sum. -/
def tag8 (c : List ℕ) : ℕ :=
  if AllowE.entry c 0 = 0 then 0 else if AllowE.entry c 1 = 0 then 1
  else if AllowE.entry c 2 = 0 then 2 else if AllowE.entry c 3 = 0 then 3
  else if AllowE.entry c 4 = 0 then 4 else if AllowE.entry c 5 = 0 then 5
  else if AllowE.entry c 6 = 0 then 6 else 7

/-- The body of a code of an eight-fold sum. -/
def bodyC (c : List ℕ) : List ℕ := if tag8 c = 7 then c.drop 7 else c.drop (tag8 c + 1)

/-- The size of an output sum from the code of its output kind. -/
noncomputable def outLen (l : List Bool) (o : List ℕ) : ℕ :=
  if AllowE.entry o 0 = 0 then 64 * lOf l * wCount l (AllowE.entry (psnd (o.drop 1)) 0 % qOf l)
  else exCount l (decide (AllowE.entry o 1 = 1))

/-- **The length `|lhs e|` from the code of `e`.** -/
noncomputable def lenC (p : List Bool × List ℕ) : ℕ :=
  if tag8 p.2 = 0 then 64 * lOf p.1
  else if tag8 p.2 = 1 then qOf p.1
  else if tag8 p.2 = 2 then rswCount p.1 (AllowE.entry (pfst (psnd (psnd (bodyC p.2)))) 0)
    (AllowE.entry (psnd (psnd (psnd (bodyC p.2)))) 0)
  else if tag8 p.2 = 3 then 2 else if tag8 p.2 = 4 then 4
  else if tag8 p.2 = 5 then 2 else if tag8 p.2 = 6 then 1
  else if AllowE.entry (psnd (bodyC p.2)) 0 = 1 then 1 + outLen p.1 (pfst (bodyC p.2)) else 2

lemma card_pat_fix (k : Fin 3) (b : Bool) :
    (univ.filter fun pat : Fin 3 → Bool => pat k = b).card = 4 := by
  revert k b; decide

lemma vO_not_mem (o : (encE E).OutK) (b : Bool) : Enc.vO o b ∉ (encE E).outSet o := by
  rcases o with ⟨k, i⟩ | _ | _ <;>
    simp [Enc.outSet, Enc.vO, Enc.eT2_apply, Enc.eW_apply, Enc.vT, Enc.vW]

lemma tag8_lt (j : ℕ) (hj : j < 7) (r : List ℕ) :
    tag8 (List.replicate j 1 ++ 0 :: r) = j ∧ bodyC (List.replicate j 1 ++ 0 :: r) = r := by
  interval_cases j <;> simp [tag8, bodyC, AllowE.entry]

lemma tag8_seven (r : List ℕ) :
    tag8 (List.replicate 7 1 ++ r) = 7 ∧ bodyC (List.replicate 7 1 ++ r) = r := by
  simp [tag8, bodyC, AllowE.entry]

/-- **`lenC` is the length of the equation.** -/
theorem lenC_rk (e : (encE E).LkE) : lenC (E.encode, rk e) = ((encE E).lhs e).card := by
  have hL : lOf E.encode = (graph E).L := lOf_encode E
  have hq : qOf E.encode = qV E := qOf_encode E
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, a⟩ | x | ⟨β, π, k, b⟩ | x | ⟨⟩ | ⟨o, _ | _⟩
  · have hc : rk (Sum.inl () : (encE E).LkE) = List.replicate 0 1 ++ 0 :: [] := rfl
    obtain ⟨h1, -⟩ := tag8_lt 0 (by omega) []
    rw [hc, lenC, if_pos h1]
    simp [Enc.lhs, card_branch, hL]; ring
  · have hc : rk (Sum.inr (Sum.inl (β, i)) : (encE E).LkE) =
        List.replicate 1 1 ++ 0 :: rk (β, i) := rfl
    obtain ⟨h1, -⟩ := tag8_lt 1 (by omega) (rk (β, i))
    rw [hc, lenC, h1, if_neg (by decide), if_pos rfl]
    simp [Enc.lhs, hq, card_F]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) : (encE E).LkE) =
        List.replicate 2 1 ++ 0 :: Enum.pc (rk β) (Enum.pc (rk ℓ) (Enum.pc [(fE E t).val]
          [(fE E a).val])) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 2 (by omega) (Enum.pc (rk β) (Enum.pc (rk ℓ)
      (Enum.pc [(fE E t).val] [(fE E a).val])))
    rw [hc, lenC, h1, h2, if_neg (by decide), if_neg (by decide), if_pos rfl]
    simp only [psnd_pc, pfst_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    rw [Enc.lhs, card_map, card_rsw_fibre]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : (encE E).LkE) =
        List.replicate 3 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, -⟩ := tag8_lt 3 (by omega) (rk x)
    rw [hc, lenC, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    rw [Enc.lhs, card_pair (by simp [Enc.vT, Enc.vPin])]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) :
        (encE E).LkE) = List.replicate 4 1 ++ 0 :: rk (⟨β, π, k, b⟩ : Σ β : Branch (graph E),
          Fin ((graph E).preds β.1).length × Fin 3 × Bool) := rfl
    obtain ⟨h1, -⟩ := tag8_lt 4 (by omega) (rk (⟨β, π, k, b⟩ : Σ β : Branch (graph E),
      Fin ((graph E).preds β.1).length × Fin 3 × Bool))
    rw [hc, lenC, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]
    rw [Enc.lhs, card_map, card_pat_fix]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) :
        (encE E).LkE) = List.replicate 5 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, -⟩ := tag8_lt 5 (by omega) (rk x)
    rw [hc, lenC, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl]
    rw [Enc.lhs, card_pair (by simp [Enc.vP, Enc.vPin])]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) :
        (encE E).LkE) = List.replicate 6 1 ++ 0 :: [] := rfl
    obtain ⟨h1, -⟩ := tag8_lt 6 (by omega) []
    rw [hc, lenC, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    rw [Enc.lhs, card_singleton]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, false))))))) :
        (encE E).LkE) = List.replicate 7 1 ++ Enum.pc (rk o) [0] := rfl
    obtain ⟨h1, h2⟩ := tag8_seven (Enum.pc (rk o) [0])
    rw [hc, lenC, h1, h2, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, zero_ne_one,
      ↓reduceIte]
    rw [Enc.lhs, card_pair (by simp [Enc.vO])]
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, true))))))) :
        (encE E).LkE) = List.replicate 7 1 ++ Enum.pc (rk o) [1] := rfl
    obtain ⟨h1, h2⟩ := tag8_seven (Enum.pc (rk o) [1])
    rw [hc, lenC, h1, h2, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [psnd_pc, pfst_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceIte]
    have hO : outLen E.encode (rk o) = ((encE E).outSet o).card := by
      rcases o with ⟨k, i⟩ | c
      · have ho : rk (Sum.inl (k, i) : (encE E).OutK) = 0 :: Enum.pc [k.val] [i.val] := rfl
        rw [ho]
        simp only [outLen, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte,
          List.drop_succ_cons, List.drop_zero, psnd_pc]
        rw [card_outSet_inl, card_branch, hL, hq]
      · have ho : rk (Sum.inr c : (encE E).OutK) = 1 :: [if c then 1 else 0] := rfl
        rw [ho]
        simp only [outLen, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, one_ne_zero,
          ↓reduceIte, List.getElem?_cons_succ]
        rw [card_outSet_inr]
        cases c <;> rfl
    rw [hO, Enc.lhs, card_insert_of_notMem (vO_not_mem E o false), Nat.add_comm]

/-! ### Cost -/

section Cost

open Superstring.BitCode Superstring.BitCode.Poly

@[fun_prop] theorem entryFn {α : Type} [Coded α] {f : α → List ℕ} {g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => AllowE.entry (f a) (g a)) := by unfold AllowE.entry; fun_prop

@[fun_prop] theorem sgnBFn {α : Type} [Coded α] {f g h : α → ℕ} (hf : Poly f) (hg : Poly g)
    (hh : Poly h) : Poly (fun a => sgnB (f a) (g a) (h a)) := poly_sgnB.comp (hf.pair (hg.pair hh))

@[fun_prop] theorem tOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => tOf (f a)) := poly_tOf.comp hf
@[fun_prop] theorem qOfFn {α : Type} [Coded α] {f : α → List Bool} (hf : Poly f) :
    Poly (fun a => qOf (f a)) := poly_qOf.comp hf

attribute [local irreducible] AllowE.entry enumRSW in
theorem poly_rswCount : Poly (fun p : List Bool × ℕ × ℕ => rswCount p.1 p.2.1 p.2.2) := by
  unfold rswCount
  have hp : Poly (fun q : (List Bool × ℕ × ℕ) × List ℕ =>
      decide (AllowE.entry q.2 (2 * q.1.2.1 + 1) = q.1.2.2)) :=
    eqFn (entryFn snd (add.comp ((mul.comp ((const 2).pair (fst.comp (snd.comp fst)))).pair
      (const 1)))) (snd.comp (snd.comp fst))
  exact Poly.comp (g := List.length) Poly.length (filterFn (xs := fun p : List Bool × ℕ × ℕ => enumRSW.f p.1)
    (p := fun q : (List Bool × ℕ × ℕ) × List ℕ =>
      decide (AllowE.entry q.2 (2 * q.1.2.1 + 1) = q.1.2.2)) hp (enumRSW.poly.comp fst))

attribute [local irreducible] tOf sgnB enumF in
theorem poly_wCount : Poly (fun p : List Bool × ℕ => wCount p.1 p.2) := by
  unfold wCount
  have hp : Poly (fun q : (List Bool × ℕ) × List ℕ => sgnB (tOf q.1.1) (q.2.headD 0) q.1.2) :=
    sgnBFn (poly_tOf.comp (fst.comp fst)) ((Poly.headD 0).comp snd) (snd.comp fst)
  exact Poly.comp (g := List.length) Poly.length (filterFn (xs := fun p : List Bool × ℕ => enumF.f p.1)
    (p := fun q : (List Bool × ℕ) × List ℕ => sgnB (tOf q.1.1) (q.2.headD 0) q.1.2)
    hp (enumF.poly.comp fst))

@[fun_prop] theorem pIdxFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => pIdx (f a)) := by unfold pIdx; fun_prop

@[fun_prop] theorem stepOfFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => stepOf (f a)) := by unfold stepOf; fun_prop

attribute [local irreducible] rsE rpE pfst psnd pIdx stepOf in
theorem poly_exC : Poly (fun p : (List Bool × Bool) × List ℕ => exC p.1.1 p.1.2 p.2) := by
  unfold exC
  fun_prop

attribute [local irreducible] exC enumBranch in
theorem poly_exCount : Poly (fun p : List Bool × Bool => exCount p.1 p.2) := by
  unfold exCount
  exact Poly.comp (g := List.length) Poly.length (filterFn (xs := fun p : List Bool × Bool => enumBranch.f p.1)
    (p := fun q : (List Bool × Bool) × List ℕ => exC q.1.1 q.1.2 q.2) poly_exC
    (enumBranch.poly.comp fst))

attribute [local irreducible] rswCount wCount exCount in
@[fun_prop] theorem rswCountFn {α : Type} [Coded α] {f : α → List Bool} {g h : α → ℕ}
    (hf : Poly f) (hg : Poly g) (hh : Poly h) : Poly (fun a => rswCount (f a) (g a) (h a)) :=
  Poly.comp (g := fun p : List Bool × ℕ × ℕ => rswCount p.1 p.2.1 p.2.2) poly_rswCount
    (hf.pair (hg.pair hh))
attribute [local irreducible] rswCount wCount exCount in
@[fun_prop] theorem wCountFn {α : Type} [Coded α] {f : α → List Bool} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => wCount (f a) (g a)) :=
  Poly.comp (g := fun p : List Bool × ℕ => wCount p.1 p.2) poly_wCount (hf.pair hg)
attribute [local irreducible] rswCount wCount exCount in
@[fun_prop] theorem exCountFn {α : Type} [Coded α] {f : α → List Bool} {g : α → Bool}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => exCount (f a) (g a)) :=
  Poly.comp (g := fun p : List Bool × Bool => exCount p.1 p.2) poly_exCount (hf.pair hg)
@[fun_prop] theorem tag8Fn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => tag8 (f a)) := by unfold tag8; fun_prop
@[fun_prop] theorem bodyCFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => bodyC (f a)) := by unfold bodyC; fun_prop

attribute [local irreducible] AllowE.entry pfst psnd lOf qOf wCount exCount in
@[fun_prop] theorem outLenFn {α : Type} [Coded α] {f : α → List Bool} {g : α → List ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => outLen (f a) (g a)) := by
  unfold outLen; fun_prop

attribute [local irreducible] AllowE.entry pfst psnd lOf qOf rswCount outLen tag8 bodyC in
/-- **The equation lengths are `Poly`.** -/
theorem poly_lenC : Poly lenC := by
  unfold lenC; fun_prop

end Cost

/-! ### The auxiliary variables of the row system -/

section Aux

open Superstring.BitCode Superstring.BitCode.Poly

/-- The listing of `Fin (g p) × Bool`. -/
def finBL (g : List Bool × List ℕ → ℕ) (p : List Bool × List ℕ) : List (List ℕ) :=
  ((List.range (g p)).map fun k => [Enum.pc [k] [0], Enum.pc [k] [1]]).flatten

/-- **A fibre `Fin (n i a) × Bool`**, with the size computed by a `Poly` program on codes. -/
noncomputable def finBF {ι : Type} {enc : ι → List Bool} {A : ι → Type} [∀ i, Ranked (A i)]
    (n : (i : ι) → A i → ℕ) (g : List Bool × List ℕ → ℕ) (hg : Poly g)
    (hn : ∀ i a, g (enc i, rk a) = n i a) :
    UEnumF enc A (fun i a => Fin (n i a) × Bool) :=
  ofListF (finBL g) (by
    unfold finBL
    have hk : Poly (fun c : (List Bool × List ℕ) × ℕ => [Enum.pc [c.2] [0], Enum.pc [c.2] [1]]) :=
      Poly.cons.comp ((poly_pc.comp ((Poly.cons.comp (snd.pair (const []))).pair
        (const [0]))).pair (Poly.cons.comp ((poly_pc.comp ((Poly.cons.comp (snd.pair
          (const []))).pair (const [1]))).pair (const []))))
    exact Poly.comp (g := List.flatten) Poly.flatten
      (mapFn hk (Poly.comp (g := List.range) Poly.range hg)))
    (fun i a c => by
      unfold finBL
      rw [hn]
      constructor
      · intro h
        obtain ⟨L, hL, hc⟩ := List.mem_flatten.1 h
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hL
        rcases List.mem_pair.1 hc with rfl | rfl
        · exact ⟨(⟨k, List.mem_range.1 hk⟩, false), rfl⟩
        · exact ⟨(⟨k, List.mem_range.1 hk⟩, true), rfl⟩
      · rintro ⟨⟨k, b⟩, rfl⟩
        refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩, ?_⟩
        cases b
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self)

/-- The length from the code of an equation of `eqsT`: lookup equations, then `p₀ = 1`. -/
noncomputable def lenT (p : List Bool × List ℕ) : ℕ :=
  if AllowE.entry p.2 0 = 0 then lenC (p.1, p.2.drop 2) else 1

variable (nF : EndOfLine → ℕ)

/-- **`lenT` is the length of an equation of `eqsT`**, for every number of free slots. -/
lemma lenT_lk (l : List Bool) (b : ℕ) (c : List ℕ) : lenT (l, 0 :: b :: c) = lenC (l, c) := by
  simp [lenT, AllowE.entry]

theorem lenT_rk (e : (eqsT (encE E) (nF E)).E) :
    lenT (E.encode, rk e) = (eqsT (encE E) (nF E)).toSys.len e := by
  rcases e with (e | e) | ⟨⟩
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show lenT (E.encode, 0 :: 0 :: rk x) = (((encE E).lhs x).map (lk (encE E) (nF E) false)).card
    rw [lenT_lk, card_map]
    exact lenC_rk E x
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show lenT (E.encode, 0 :: 1 :: rk x) = (((encE E).lhs x).map (lk (encE E) (nF E) true)).card
    rw [lenT_lk, card_map]
    exact lenC_rk E x
  · show lenT (E.encode, [1]) = ({gp} : Finset (XV (encE E) (nF E))).card
    rw [card_singleton]
    simp [lenT, AllowE.entry]

attribute [local irreducible] lenC AllowE.entry in
theorem poly_lenT : Poly lenT := by
  unfold lenT
  have hE : Poly (fun p : List Bool × List ℕ => decide (AllowE.entry p.2 0 = 0)) :=
    eqFn (entryFn snd (const 0)) (const 0)
  exact iteP hE (Poly.comp (g := lenC) poly_lenC (fst.pair (Poly.drop.comp ((const 2).pair snd))))
    (const 1)

/-- The equation indices of `eqsT`: two lookup blocks and the pinned one. -/
noncomputable def enumEqT : UEnum EndOfLine.encode (fun E => (eqsT (encE E) (nF E)).E) :=
  sum (sum enumLkE enumLkE) unit

/-- **The auxiliary variables `Σ e, Fin |lhs e| × Bool` of the row system, uniformly.** -/
noncomputable def enumAux : UEnum EndOfLine.encode (fun E => (eqsT (encE E) (nF E)).toSys.Aux) :=
  Enum.sigma (enumEqT nF) (finBF (fun E e => (eqsT (encE E) (nF E)).toSys.len e) lenT poly_lenT
    (fun E e => lenT_rk E nF e))

end Aux

end Lemmata.PolyhedralPPAD.LenE
