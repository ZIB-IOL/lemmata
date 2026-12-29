module

public import Lemmata.PolyhedralPPAD.Complexity.ShiftE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rank selection and the terms of the equations

The row system orders the terms of an equation by rank
(`term e k = Ranked.ordGet (lhs e) k`). There is no sort here: the `k`-th code of a listed set
is the code with exactly `k` smaller codes (`kthC`, `kthC_eq`), with the lexicographic order on
codes decided by `ltC` (`ltC_eq`).
-/

namespace Lemmata.PolyhedralPPAD.TermE

open Finset Ranked Superstring.BitCode Superstring.BitCode.Poly

/-! ### The order of codes -/

/-- `a < b` lexicographically: a common prefix of length `i`, then `a` ends or is smaller. -/
def ltC (a b : List ℕ) : Bool :=
  (List.range (min a.length b.length + 1)).any fun i => decide (a.take i = b.take i) &&
    (decide (i = a.length ∧ i < b.length) ||
      decide (i < a.length ∧ i < b.length ∧ a[i]?.getD 0 < b[i]?.getD 0))

lemma ltC_nil (b : List ℕ) : ltC [] b = decide ([] < b) := by
  cases b with
  | nil => simp [ltC]
  | cons y b => simp [ltC, List.nil_lt_cons]

lemma ltC_cons_nil (x : ℕ) (a : List ℕ) : ltC (x :: a) [] = false := by
  simp [ltC]

lemma ltC_cons (x y : ℕ) (a b : List ℕ) :
    ltC (x :: a) (y :: b) = (decide (x < y) || (decide (x = y) && ltC a b)) := by
  unfold ltC
  rw [List.length_cons, List.length_cons,
    show min (a.length + 1) (b.length + 1) = min a.length b.length + 1 by omega,
    List.range_succ_eq_map, List.any_cons, List.any_map]
  congr 1
  have hf : ∀ i, (decide (List.take (i + 1) (x :: a) = List.take (i + 1) (y :: b)) &&
      (decide (i + 1 = a.length + 1 ∧ i + 1 < b.length + 1) ||
        decide (i + 1 < a.length + 1 ∧ i + 1 < b.length + 1 ∧
          (x :: a)[i + 1]?.getD 0 < (y :: b)[i + 1]?.getD 0))) =
      (decide (x = y) && (decide (a.take i = b.take i) && (decide (i = a.length ∧ i < b.length) ||
        decide (i < a.length ∧ i < b.length ∧ a[i]?.getD 0 < b[i]?.getD 0)))) := by
    intro i
    by_cases hxy : x = y <;> simp [hxy]
  have hany : ∀ (L : List ℕ) (c : Bool) (g : ℕ → Bool),
      L.any (fun i => c && g i) = (c && L.any g) := by
    intro L c g; cases c <;> simp
  simp only [Function.comp_def, Nat.succ_eq_add_one, hf]
  exact hany _ _ _

/-- **`ltC` decides the lexicographic order.** -/
theorem ltC_eq : ∀ a b : List ℕ, ltC a b = decide (a < b)
  | [], b => ltC_nil b
  | x :: a, [] => by rw [ltC_cons_nil]; simp [List.not_lt_nil]
  | x :: a, y :: b => by
      rw [ltC_cons, ltC_eq a b, Bool.eq_iff_iff]
      simp [List.cons_lt_cons_iff]

/-! ### Selection by rank -/

/-- The code in `L` with exactly `k` smaller codes. -/
def kthC (L : List (List ℕ)) (k : ℕ) : List ℕ :=
  (L.filter fun c => decide ((L.filter fun d => ltC d c).length = k)).headD []

section Select

variable {X : Type} [Ranked X]

lemma count_lt (s : Finset X) (L : List (List ℕ)) (hnd : L.Nodup)
    (hmem : ∀ c, c ∈ L ↔ ∃ x ∈ s, rk x = c) (x : X) :
    (L.filter fun d => ltC d (rk x)).length = (s.filter fun y => rk y < rk x).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  have he : (L.filter fun d => ltC d (rk x)).toFinset = (s.filter fun y => rk y < rk x).image rk := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, hmem, ltC_eq, decide_eq_true_eq, mem_image,
      mem_filter]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨hy, h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
  rw [he, card_image_of_injective _ Ranked.inj]

lemma card_lt_ordList (s : Finset X) (i : ℕ) (hi : i < (ordList s).length) :
    (s.filter fun y => rk y < rk (ordList s)[i]).card = i := by
  classical
  set l := ordList s with hl
  have hsorted : List.Pairwise rkLe l := Finset.pairwise_sort s rkLe
  have hnd : l.Nodup := nodup_ordList s
  have hlt : ∀ j (hj : j < l.length), j < i → rk l[j] < rk l[i] := by
    intro j hj hji
    have hle : rkLe l[j] l[i] := List.pairwise_iff_getElem.1 hsorted j i hj hi hji
    have hne : l[j] ≠ l[i] := fun h => by
      have := (hnd.getElem_inj_iff).1 h; omega
    exact lt_of_le_of_ne hle fun h => hne (Ranked.inj h)
  have hge : ∀ j (hj : j < l.length), i ≤ j → ¬ rk l[j] < rk l[i] := by
    intro j hj hij h
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact lt_irrefl _ h
    · exact not_le.2 h (List.pairwise_iff_getElem.1 hsorted i j hi hj hij)
  have hfs : (s.filter fun y => rk y < rk l[i]) = (l.filter fun y => decide (rk y < rk l[i])).toFinset := by
    ext y
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hl, mem_ordList]
  show (s.filter fun y => rk y < rk l[i]).card = i
  rw [hfs, List.toFinset_card_of_nodup (hnd.filter _)]
  generalize hv : rk l[i] = v at hlt hge ⊢
  rw [← List.take_append_drop i l, List.filter_append, List.length_append]
  rw [List.filter_eq_self.2, List.filter_eq_nil_iff.2]
  · simp; omega
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rw [List.getElem_drop]
    simpa using hge (i + j) (by simp at hj; omega) (by omega)
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
    rw [List.getElem_take]
    simpa using hlt j (by simp at hj; omega) (by simp at hj; omega)

/-- **Rank selection**: on a listing of the codes of `s`, `kthC` returns the code of the
`k`-th element of `s` in rank order. -/
theorem kthC_eq (s : Finset X) (L : List (List ℕ)) (hnd : L.Nodup)
    (hmem : ∀ c, c ∈ L ↔ ∃ x ∈ s, rk x = c) (k : Fin s.card) :
    kthC L k = rk (ordGet s k) := by
  have hk : k.val < (ordList s).length := by rw [length_ordList]; exact k.isLt
  have hv : ordGet s k = (ordList s)[k.val] := rfl
  set F := L.filter fun c => decide ((L.filter fun d => ltC d c).length = k.val) with hF
  have hin : rk (ordGet s k) ∈ F := by
    rw [hF, List.mem_filter, hmem, count_lt s L hnd hmem, hv, card_lt_ordList s _ hk]
    exact ⟨⟨_, ordGet_mem s k, by rw [hv]⟩, by simp⟩
  have hall : ∀ c ∈ F, c = rk (ordGet s k) := by
    intro c hc
    rw [hF, List.mem_filter] at hc
    obtain ⟨hcL, hcnt⟩ := hc
    obtain ⟨x, hx, rfl⟩ := (hmem c).1 hcL
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_ordList.2 hx)
    rw [count_lt s L hnd hmem, card_lt_ordList s j hj, decide_eq_true_eq] at hcnt
    rw [hv]
    congr 2
  unfold kthC
  rw [← hF]
  cases hF' : F with
  | nil => rw [hF'] at hin; simp at hin
  | cons a F' => exact hall a (by rw [hF']; exact List.mem_cons_self)

end Select

theorem poly_ltC : Poly (fun p : List ℕ × List ℕ => ltC p.1 p.2) := by
  unfold ltC
  exact anyFn (p := fun q : (List ℕ × List ℕ) × ℕ => decide (q.1.1.take q.2 = q.1.2.take q.2) &&
      (decide (q.2 = q.1.1.length ∧ q.2 < q.1.2.length) ||
        decide (q.2 < q.1.1.length ∧ q.2 < q.1.2.length ∧
          q.1.1[q.2]?.getD 0 < q.1.2[q.2]?.getD 0))) (by fun_prop) (by fun_prop)

@[fun_prop] theorem ltCFn {α : Type} [Coded α] {f g : α → List ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => ltC (f a) (g a)) := poly_ltC.comp (hf.pair hg)

attribute [local irreducible] ltC in
theorem poly_kthC : Poly (fun p : List (List ℕ) × ℕ => kthC p.1 p.2) := by
  unfold kthC
  have hcnt : Poly (fun q : (List (List ℕ) × ℕ) × List ℕ =>
      decide ((q.1.1.filter fun d => ltC d q.2).length = q.1.2)) :=
    eqFn (Poly.length.comp (filterFn (xs := fun q : (List (List ℕ) × ℕ) × List ℕ => q.1.1)
      (p := fun r : ((List (List ℕ) × ℕ) × List ℕ) × List ℕ => ltC r.2 r.1.2)
      (by fun_prop) (fst.comp fst))) (snd.comp fst)
  exact (Poly.headD []).comp (filterFn hcnt fst)

/-! ### Listings of finite sets by codes -/

/-- `L` lists the codes of `s`, without repetition. -/
def Lists {Y : Type} [Ranked Y] (s : Finset Y) (L : List (List ℕ)) : Prop :=
  L.Nodup ∧ ∀ c, c ∈ L ↔ ∃ y ∈ s, rk y = c

section Lists

variable {Y A : Type} [Ranked Y] [Ranked A]

lemma lists_univ {ι : Type} {enc : ι → List Bool} {X : ι → Type} [∀ i, Ranked (X i)]
    [∀ i, Fintype (X i)] (eX : Enum.UEnum enc X) (i : ι) : Lists (univ : Finset (X i)) (eX.f (enc i)) :=
  ⟨eX.nodup i, fun c => by simp [eX.mem]⟩

lemma Lists.filter {s : Finset A} {L : List (List ℕ)} (h : Lists s L) (p : A → Prop)
    [DecidablePred p] (q : List ℕ → Bool) (hq : ∀ a ∈ s, q (rk a) = decide (p a)) :
    Lists (s.filter p) (L.filter q) := by
  refine ⟨h.1.filter _, fun c => ?_⟩
  simp only [List.mem_filter, h.2, mem_filter]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    exact ⟨a, ⟨ha, by rwa [hq a ha, decide_eq_true_iff] at hc⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by rw [hq a ha]; exact decide_eq_true hp⟩

lemma Lists.map {s : Finset A} {L : List (List ℕ)} (h : Lists s L) (f : A ↪ Y)
    (g : List ℕ → List ℕ) (hg : ∀ a ∈ s, g (rk a) = rk (f a)) :
    Lists (s.map f) (L.map g) := by
  refine ⟨?_, fun c => ?_⟩
  · refine List.Nodup.map_on (fun c hc c' hc' he => ?_) h.1
    obtain ⟨a, ha, rfl⟩ := (h.2 c).1 hc
    obtain ⟨a', ha', rfl⟩ := (h.2 c').1 hc'
    rw [hg a ha, hg a' ha'] at he
    rw [f.injective (Ranked.inj he)]
  · simp only [List.mem_map, h.2, mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨f a, ⟨a, ha, rfl⟩, (hg a ha).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨rk a, ⟨a, ha, rfl⟩, hg a ha⟩

lemma lists_single (y : Y) : Lists {y} [rk y] := by
  refine ⟨List.nodup_singleton _, fun c => ?_⟩
  simp [eq_comm]

lemma Lists.insert [DecidableEq Y] {s : Finset Y} {L : List (List ℕ)} (h : Lists s L) (y : Y)
    (hy : y ∉ s) : Lists (insert y s) (rk y :: L) := by
  refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, h.1⟩, fun c => ?_⟩
  · obtain ⟨y', hy', he⟩ := (h.2 _).1 hm
    exact hy (Ranked.inj he ▸ hy')
  · simp only [List.mem_cons, h.2, mem_insert]
    constructor
    · rintro (rfl | ⟨y', hy', rfl⟩)
      · exact ⟨y, Or.inl rfl, rfl⟩
      · exact ⟨y', Or.inr hy', rfl⟩
    · rintro ⟨y', rfl | hy', rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y', hy', rfl⟩

lemma lists_pair [DecidableEq Y] (y y' : Y) (h : y ≠ y') : Lists {y, y'} [rk y, rk y'] :=
  (lists_single y').insert y (by simpa using h)

end Lists

/-! ### The terms of the lookup equations -/

section LkTerms

open Lookup Coding LG Asm EnumLk Complexity ParseEOL Params GraphData AllowE Enum EnumLkE LenE
open ShiftE

/-- Codes of the lookup variables `vT β s a`, `vPin`, `vO o b`. -/
def vTC (bc sc : List ℕ) (a : ℕ) : List ℕ := 1 :: 0 :: Enum.pc bc (Enum.pc sc [a])
def vPinC : List ℕ := [1, 1, 1, 1, 0]
def vOC (oc : List ℕ) (b : ℕ) : List ℕ := 1 :: 1 :: 1 :: 1 :: 1 :: Enum.pc oc [b]

/-- The site coordinates of the position with index `i`. -/
def siteD (l : List Bool) (i : ℕ) : List ℕ := digitsL (qOf l) (kOf l) (i / qOf l)

/-- The test of an entry `(β, x)` of the output sum with kind code `oc`. -/
def outP (l : List Bool) (oc x : List ℕ) : Bool :=
  sgnB (tOf l) (idxL (tOf l) (qOf l) (GF2.padd (GF2.enumL (tOf l) (AllowE.entry (psnd x) 0))
    (shiftB l (AllowE.entry (pfst (oc.drop 1)) 0) (pfst x)
      (siteD l (AllowE.entry (psnd (oc.drop 1)) 0)))))
    (AllowE.entry (psnd (oc.drop 1)) 0 % qOf l)

/-- The code of the variable of the entry `(β, x)` of the output sum. -/
def outM (l : List Bool) (oc x : List ℕ) : List ℕ :=
  vTC (pfst x) (siteCode (siteD l (AllowE.entry (psnd (oc.drop 1)) 0))) (AllowE.entry (psnd x) 0)

/-- The listing of an output sum from the code of its kind. -/
noncomputable def outL (l : List Bool) (oc : List ℕ) : List (List ℕ) :=
  if AllowE.entry oc 0 = 0 then
    (((Enum.prod enumBranch enumF).f l).filter (outP l oc)).map (outM l oc)
  else ((enumBranch.f l).filter (exC l (decide (AllowE.entry oc 1 = 1)))).map (0 :: ·)

/-- **The listing of `lhs e`** from the code of `e : LkE`. -/
noncomputable def lkL (l : List Bool) (c : List ℕ) : List (List ℕ) :=
  if tag8 c = 0 then (enumBranch.f l).map (0 :: ·)
  else if tag8 c = 1 then
    (enumF.f l).map fun a => vTC (pfst (bodyC c)) (psnd (bodyC c)) (AllowE.entry a 0)
  else if tag8 c = 2 then
    ((enumRSW.f l).filter fun f => decide (AllowE.entry f
        (2 * AllowE.entry (pfst (psnd (psnd (bodyC c)))) 0 + 1) =
          AllowE.entry (psnd (psnd (psnd (bodyC c)))) 0)).map fun f =>
      1 :: 1 :: 0 :: Enum.pc (pfst (bodyC c)) (Enum.pc (pfst (psnd (bodyC c))) f)
  else if tag8 c = 3 then [1 :: 0 :: bodyC c, vPinC]
  else if tag8 c = 4 then
    ((enumB3.f l).filter fun pt => decide (AllowE.entry pt
        (2 * AllowE.entry (pfst (psnd (psnd (bodyC c)))) 0 + 1) =
          AllowE.entry (psnd (psnd (psnd (bodyC c)))) 0)).map fun pt =>
      1 :: 1 :: 1 :: 0 :: Enum.pc (pfst (bodyC c)) (Enum.pc (pfst (psnd (bodyC c))) pt)
  else if tag8 c = 5 then [1 :: 1 :: 1 :: 0 :: bodyC c, vPinC]
  else if tag8 c = 6 then [vPinC]
  else if AllowE.entry (psnd (bodyC c)) 0 = 1 then
    vOC (pfst (bodyC c)) 0 :: outL l (pfst (bodyC c))
  else [vOC (pfst (bodyC c)) 1, vOC (pfst (bodyC c)) 0]

variable (E : EndOfLine)

lemma coordsF_sites : ∀ (n : ℕ) (s : Sites (encE E).F n),
    coordsF E n s = digitsL (qV E) n (sitesEquiv (fE E) n s).val
  | 0, _ => rfl
  | n + 1, s => by
      obtain ⟨s1, a⟩ := (s : Sites (encE E).F n × (encE E).F)
      have hv : (sitesEquiv (fE E) (n + 1) ((s1, a) : Sites (encE E).F n × (encE E).F)).val =
          (fE E a).val + qV E * (sitesEquiv (fE E) n s1).val := by
        show ((finProdFinEquiv (sitesEquiv (fE E) n s1, fE E a) : Fin (qV E ^ n * qV E)) : ℕ) = _
        rw [finProdFinEquiv_apply_val]
      show coordsF E n s1 ++ [(fE E a).val] = _
      rw [hv, digitsL, coordsF_sites n s1]
      have ha : (fE E a).val < qV E := (fE E a).isLt
      have hq : 0 < qV E := by positivity
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha]

lemma coordsF_eK (i : Fin (encE E).m) :
    coordsF E (encE E).κ ((encE E).eK i).1 = siteD E.encode i.val := by
  have hi : (numK (graph E)).symm ((encE E).eK i) = i := (numK (graph E)).symm_apply_apply i
  rw [siteD, qOf_encode, kOf_encode]
  generalize (encE E).eK i = x at hi ⊢
  obtain ⟨s, v⟩ := x
  have h := numK_symm_val (graph E) s v
  have hv : (vEquiv (tdeg (graph E)) v).val < qV E := (vEquiv (tdeg (graph E)) v).isLt
  have hq : 0 < qV E := by positivity
  have hd : i.val / qV E = (sitesEquiv (fEquiv (graph E)) (kap (graph E)) s).val := by
    rw [← hi]
    refine (congrArg (· / qV E) h).trans ?_
    show ((vEquiv (tdeg (graph E)) v).val + qV E *
      (sitesEquiv (fEquiv (graph E)) (kap (graph E)) s).val) / qV E = _
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hv, zero_add]
  rw [hd, coordsF_sites]
  rfl

lemma entry_rk_pat (pat : Fin 3 → Bool) (k : Fin 3) :
    AllowE.entry (rk pat) (2 * k.val + 1) = if pat k then 1 else 0 := by
  rw [rk_pat]; fin_cases k <;> rfl

/-- **The output sums are listed by `outL`.** -/
theorem lists_out (o : (encE E).OutK) : Lists ((encE E).outSet o) (outL E.encode (rk o)) := by
  rcases o with ⟨k, i⟩ | b
  · have ho : rk (Sum.inl (k, i) : (encE E).OutK) = 0 :: Enum.pc [k.val] [i.val] := rfl
    rw [ho]
    simp only [outL, outP, outM, List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc,
      AllowE.entry, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
    unfold Enc.outSet
    refine ((lists_univ (Enum.prod enumBranch enumF) E).filter _ _ fun x _ => ?_).map _ _
      fun x _ => ?_
    · obtain ⟨β, a⟩ := x
      have hx : rk ((β, a) : Branch (graph E) × (encE E).F) = Enum.pc (rk β) [(fE E a).val] := rfl
      rw [hx, outP]
      simp only [List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, AllowE.entry,
        List.getElem?_cons_zero, Option.getD_some]
      rw [tOf_encode, qOf_encode, ← coordsF_eK, ← vl_shift, ← vl_eq_enumL, ← vl_add, ← fE_idx,
        ← vIx_eK, chi_sgn]
      cases sgnB (tdeg (graph E)) (fE E (a + (encE E).shift k β ((encE E).eK i).1)).val
        (vIx E ((encE E).eK i).2).val <;> norm_num
    · obtain ⟨β, a⟩ := x
      have hx : rk ((β, a) : Branch (graph E) × (encE E).F) = Enum.pc (rk β) [(fE E a).val] := rfl
      rw [hx, outM]
      simp only [List.drop_succ_cons, List.drop_zero, pfst_pc, psnd_pc, AllowE.entry,
        List.getElem?_cons_zero, Option.getD_some]
      rw [← coordsF_eK, ← rk_site]
      rfl
  · have ho : rk (Sum.inr b : (encE E).OutK) = 1 :: [if b then 1 else 0] := rfl
    rw [ho, outL, if_neg (by simp [AllowE.entry])]
    have hb : decide (AllowE.entry (1 :: [if b then 1 else 0]) 1 = 1) = b := by
      cases b <;> rfl
    rw [hb]
    cases b
    · exact ((lists_univ enumBranch E).filter _ _ fun β _ => by rw [exC_rk]; simp).map Enc.eW _
        fun β _ => rfl
    · exact ((lists_univ enumBranch E).filter _ _ fun β _ => by rw [exC_rk]; simp).map Enc.eW _
        fun β _ => rfl

/-- **`lkL` lists `lhs e`** for every lookup equation `e`. -/
theorem lists_lk (e : (encE E).LkE) : Lists ((encE E).lhs e) (lkL E.encode (rk e)) := by
  rcases e with ⟨⟩ | ⟨β, i⟩ | ⟨β, ℓ, t, a⟩ | x | ⟨β, π, k, b⟩ | x | ⟨⟩ | ⟨o, _ | _⟩
  · have hc : rk (Sum.inl () : (encE E).LkE) = List.replicate 0 1 ++ 0 :: [] := rfl
    obtain ⟨h1, -⟩ := tag8_lt 0 (by omega) []
    rw [hc, lkL, if_pos h1]
    exact (lists_univ enumBranch E).map Enc.eW _ fun β _ => rfl
  · have hc : rk (Sum.inr (Sum.inl (β, i)) : (encE E).LkE) =
        List.replicate 1 1 ++ 0 :: Enum.pc (rk β) (rk i) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 1 (by omega) (Enum.pc (rk β) (rk i))
    rw [hc, lkL, h1, if_neg (by decide), if_pos rfl, h2, pfst_pc, psnd_pc]
    exact (lists_univ enumF E).map (Enc.eT β i) _ fun a _ => by rw [rk_F]; rfl
  · have hc : rk (Sum.inr (Sum.inr (Sum.inl (β, ℓ, t, a))) : (encE E).LkE) =
        List.replicate 2 1 ++ 0 :: Enum.pc (rk β) (Enum.pc (rk ℓ) (Enum.pc [(fE E t).val]
          [(fE E a).val])) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 2 (by omega) (Enum.pc (rk β) (Enum.pc (rk ℓ)
      (Enum.pc [(fE E t).val] [(fE E a).val])))
    rw [hc, lkL, h1, if_neg (by decide), if_neg (by decide), if_pos rfl, h2]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    refine ((lists_univ enumRSW E).filter _ _ fun f _ => ?_).map (Enc.eL β ℓ) _ fun f _ => rfl
    have := rk_rsw_entry E f _ (fE E t).isLt
    unfold AllowE.entry at this
    rw [this]
    simp only [Fin.eta, Equiv.symm_apply_apply]
    exact decide_eq_decide.2 (eq_iff_fE E _ _).symm
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : (encE E).LkE) =
        List.replicate 3 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 3 (by omega) (rk x)
    rw [hc, lkL, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, h2]
    exact lists_pair (Enc.vT x.1.1 x.1.2.1 x.1.2.2) Enc.vPin (by simp [Enc.vT, Enc.vPin])
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨β, π, k, b⟩)))) :
        (encE E).LkE) = List.replicate 4 1 ++ 0 :: Enum.pc (rk β) (Enum.pc [π.val]
          (Enum.pc [k.val] [if b then 1 else 0])) := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 4 (by omega) (Enum.pc (rk β) (Enum.pc [π.val]
      (Enum.pc [k.val] [if b then 1 else 0])))
    rw [hc, lkL, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl, h2]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some]
    refine ((lists_univ enumB3 E).filter _ _ fun pat _ => ?_).map (Enc.eP β π) _ fun pat _ => rfl
    have := entry_rk_pat pat k
    unfold AllowE.entry at this
    rw [this]
    cases pat k <;> cases b <;> simp
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) :
        (encE E).LkE) = List.replicate 5 1 ++ 0 :: rk x := rfl
    obtain ⟨h1, h2⟩ := tag8_lt 5 (by omega) (rk x)
    rw [hc, lkL, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos rfl, h2]
    exact lists_pair (Enc.vP x.1.1 x.1.2.1 x.1.2.2) Enc.vPin (by simp [Enc.vP, Enc.vPin])
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) :
        (encE E).LkE) = List.replicate 6 1 ++ 0 :: [] := rfl
    obtain ⟨h1, -⟩ := tag8_lt 6 (by omega) []
    rw [hc, lkL, h1, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    exact lists_single Enc.vPin
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, false))))))) :
        (encE E).LkE) = List.replicate 7 1 ++ Enum.pc (rk o) [0] := rfl
    obtain ⟨h1, h2⟩ := tag8_seven (Enum.pc (rk o) [0])
    rw [hc, lkL, h1, h2, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some,
      zero_ne_one, ↓reduceIte]
    exact lists_pair (Enc.vO o true) (Enc.vO o false) (by simp [Enc.vO])
  · have hc : rk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (o, true))))))) :
        (encE E).LkE) = List.replicate 7 1 ++ Enum.pc (rk o) [1] := rfl
    obtain ⟨h1, h2⟩ := tag8_seven (Enum.pc (rk o) [1])
    rw [hc, lkL, h1, h2, if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [pfst_pc, psnd_pc, AllowE.entry, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceIte]
    exact (lists_out E o).insert (Enc.vO o false) (vO_not_mem E o false)

/-- The listing of `lhs e` for the equations of `eqsT`: the two lookup blocks, then `p₀`. -/
noncomputable def lhsL (l : List Bool) (c : List ℕ) : List (List ℕ) :=
  if AllowE.entry c 0 = 0 then
    (lkL l (c.drop 2)).map fun d => if AllowE.entry c 1 = 0 then 1 :: 1 :: 0 :: d else 1 :: 1 :: 1 :: 0 :: d
  else [[1, 1, 1, 1]]

/-- The code of the `k`-th term of the equation with code `c`. -/
noncomputable def termC (l : List Bool) (c : List ℕ) (k : ℕ) : List ℕ := kthC (lhsL l c) k

variable (nF : EndOfLine → ℕ)

theorem lists_lhsT (e : (eqsT (encE E) (nF E)).E) :
    Lists ((eqsT (encE E) (nF E)).lhs e) (lhsL E.encode (rk e)) := by
  rcases e with (e | e) | ⟨⟩
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show Lists (((encE E).lhs x).map (lk (encE E) (nF E) false)) (lhsL E.encode (0 :: 0 :: rk x))
    simp only [lhsL, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
    exact (lists_lk E x).map _ _ fun y _ => rfl
  · obtain ⟨x, rfl⟩ : ∃ x : (encE E).LkE, (show (encE E).eqs.E from x) = e := ⟨e, rfl⟩
    show Lists (((encE E).lhs x).map (lk (encE E) (nF E) true)) (lhsL E.encode (0 :: 1 :: rk x))
    simp only [lhsL, AllowE.entry, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ↓reduceIte, List.drop_succ_cons, List.drop_zero, one_ne_zero]
    exact (lists_lk E x).map _ _ fun y _ => rfl
  · show Lists ({gp} : Finset (XV (encE E) (nF E))) (lhsL E.encode [1])
    simp only [lhsL, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, one_ne_zero,
      ↓reduceIte]
    exact lists_single gp

/-- **The terms of the equations of the row system from their codes.** -/
theorem termC_rk (e : (eqsT (encE E) (nF E)).E) (k : Fin ((eqsT (encE E) (nF E)).toSys.len e)) :
    termC E.encode (rk e) k.val = rk ((eqsT (encE E) (nF E)).toSys.term e k) :=
  kthC_eq _ _ (lists_lhsT E nF e).1 (lists_lhsT E nF e).2 k

end LkTerms

/-! ### Cost of the listings -/

section CostL

open Lookup Coding LG Asm EnumLk Complexity ParseEOL Params GraphData AllowE Enum EnumLkE LenE
open ShiftE

@[fun_prop] theorem siteCodeFn {α : Type} [Coded α] {f : α → List ℕ} (hf : Poly f) :
    Poly (fun a => siteCode (f a)) := poly_siteCode.comp hf
@[fun_prop] theorem idxLFn {α : Type} [Coded α] {t q : α → ℕ} {f : α → List Bool} (ht : Poly t)
    (hq : Poly q) (hf : Poly f) : Poly (fun a => idxL (t a) (q a) (f a)) :=
  poly_idxL.comp ((ht.pair hq).pair hf)
@[fun_prop] theorem shiftBFn {α : Type} [Coded α] {l : α → List Bool} {k : α → ℕ}
    {b z : α → List ℕ} (hl : Poly l) (hk : Poly k) (hb : Poly b) (hz : Poly z) :
    Poly (fun a => shiftB (l a) (k a) (b a) (z a)) :=
  Poly.comp (g := fun p : (List Bool × ℕ) × List ℕ × List ℕ => shiftB p.1.1 p.1.2 p.2.1 p.2.2)
    poly_shiftB ((hl.pair hk).pair (hb.pair hz))
@[fun_prop] theorem exCFn {α : Type} [Coded α] {l : α → List Bool} {b : α → Bool}
    {c : α → List ℕ} (hl : Poly l) (hb : Poly b) (hc : Poly c) :
    Poly (fun a => exC (l a) (b a) (c a)) :=
  Poly.comp (g := fun p : (List Bool × Bool) × List ℕ => exC p.1.1 p.1.2 p.2) poly_exC
    ((hl.pair hb).pair hc)
attribute [local irreducible] qOf kOf digitsL in
@[fun_prop] theorem siteDFn {α : Type} [Coded α] {l : α → List Bool} {i : α → ℕ} (hl : Poly l)
    (hi : Poly i) : Poly (fun a => siteD (l a) (i a)) := by
  unfold siteD
  have hq : Poly (fun a => qOf (l a)) := Poly.comp (g := qOf) poly_qOf hl
  have hk : Poly (fun a => kOf (l a)) := Poly.comp (g := kOf) poly_kOf hl
  have hd : Poly (fun a => i a / qOf (l a)) :=
    Poly.comp (g := fun p : ℕ × ℕ => p.1 / p.2) Poly.div (hi.pair hq)
  exact Poly.comp (g := fun p : (ℕ × ℕ) × ℕ => digitsL p.1.1 p.1.2 p.2) poly_digitsL
    ((hq.pair hk).pair hd)
@[fun_prop] theorem pcFn {α : Type} [Coded α] {f g : α → List ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => Enum.pc (f a) (g a)) := poly_pc.comp (hf.pair hg)
theorem consFn' {α β : Type} [Coded α] [Coded β] {f : α → β} {g : α → List β} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => f a :: g a) := Poly.cons.comp (hf.pair hg)
@[fun_prop] theorem vTCFn {α : Type} [Coded α] {b s : α → List ℕ} {x : α → ℕ} (hb : Poly b)
    (hs : Poly s) (hx : Poly x) : Poly (fun a => vTC (b a) (s a) (x a)) := by
  unfold vTC
  exact consFn' (const 1) (consFn' (const 0) (pcFn hb (pcFn hs (consFn' hx (const [])))))
@[fun_prop] theorem vOCFn {α : Type} [Coded α] {o : α → List ℕ} {b : α → ℕ} (ho : Poly o)
    (hb : Poly b) : Poly (fun a => vOC (o a) (b a)) := by
  unfold vOC
  exact consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (consFn' (const 1)
    (consFn' (const 1) (pcFn ho (consFn' hb (const [])))))))

attribute [local irreducible] AllowE.entry pfst psnd sgnB idxL shiftB siteD tOf qOf
  GF2.padd GF2.enumL in
theorem poly_outP : Poly (fun p : (List Bool × List ℕ) × List ℕ => outP p.1.1 p.1.2 p.2) := by
  unfold outP
  fun_prop

attribute [local irreducible] AllowE.entry pfst psnd siteD vTC siteCode in
theorem poly_outM : Poly (fun p : (List Bool × List ℕ) × List ℕ => outM p.1.1 p.1.2 p.2) := by
  unfold outM
  fun_prop

attribute [local irreducible] AllowE.entry outP outM exC enumBranch enumF Enum.prod in
theorem poly_outL : Poly (fun p : List Bool × List ℕ => outL p.1 p.2) := by
  unfold outL
  have hP : Poly (fun p : List Bool × List ℕ => (Enum.prod enumBranch enumF).f p.1) :=
    (Enum.prod enumBranch enumF).poly.comp fst
  have hB : Poly (fun p : List Bool × List ℕ => enumBranch.f p.1) := enumBranch.poly.comp fst
  have h1 : Poly (fun p : List Bool × List ℕ =>
      (((Enum.prod enumBranch enumF).f p.1).filter (outP p.1 p.2)).map (outM p.1 p.2)) :=
    mapFn (f := fun q : (List Bool × List ℕ) × List ℕ => outM q.1.1 q.1.2 q.2) poly_outM
      (filterFn (p := fun q : (List Bool × List ℕ) × List ℕ => outP q.1.1 q.1.2 q.2) poly_outP hP)
  have h3 : Poly (fun p : List Bool × List ℕ =>
      ((enumBranch.f p.1).filter (exC p.1 (decide (AllowE.entry p.2 1 = 1)))).map (0 :: ·)) :=
    mapFn (Poly.cons.comp ((const 0).pair snd)) (filterFn (p := fun q : (List Bool × List ℕ) ×
      List ℕ => exC q.1.1 (decide (AllowE.entry q.1.2 1 = 1)) q.2)
      (exCFn (fst.comp fst) (eqFn (entryFn (snd.comp fst) (const 1)) (const 1)) snd) hB)
  exact iteP (eqFn (entryFn snd (const 0)) (const 0)) h1 h3

@[fun_prop] theorem outLFn {α : Type} [Coded α] {l : α → List Bool} {c : α → List ℕ}
    (hl : Poly l) (hc : Poly c) : Poly (fun a => outL (l a) (c a)) :=
  Poly.comp (g := fun p : List Bool × List ℕ => outL p.1 p.2) poly_outL (hl.pair hc)

attribute [local irreducible] AllowE.entry pfst psnd tag8 bodyC outL vTC vOC Enum.pc in
theorem poly_lkL : Poly (fun p : List Bool × List ℕ => lkL p.1 p.2) := by
  unfold lkL
  have hB : Poly (fun p : List Bool × List ℕ => (enumBranch.f p.1).map (0 :: ·)) :=
    mapFn (Poly.cons.comp ((const 0).pair snd)) (enumBranch.poly.comp fst)
  have hF : Poly (fun p : List Bool × List ℕ => (enumF.f p.1).map fun a =>
      vTC (pfst (bodyC p.2)) (psnd (bodyC p.2)) (AllowE.entry a 0)) :=
    mapFn (f := fun q : (List Bool × List ℕ) × List ℕ =>
      vTC (pfst (bodyC q.1.2)) (psnd (bodyC q.1.2)) (AllowE.entry q.2 0)) (by fun_prop)
      (enumF.poly.comp fst)
  have hR : Poly (fun p : List Bool × List ℕ => ((enumRSW.f p.1).filter fun f => decide
      (AllowE.entry f (2 * AllowE.entry (pfst (psnd (psnd (bodyC p.2)))) 0 + 1) =
        AllowE.entry (psnd (psnd (psnd (bodyC p.2)))) 0)).map fun f =>
      1 :: 1 :: 0 :: Enum.pc (pfst (bodyC p.2)) (Enum.pc (pfst (psnd (bodyC p.2))) f)) := by
    refine mapFn (f := fun q : (List Bool × List ℕ) × List ℕ =>
      1 :: 1 :: 0 :: Enum.pc (pfst (bodyC q.1.2)) (Enum.pc (pfst (psnd (bodyC q.1.2))) q.2))
      ?_ (filterFn (p := fun q : (List Bool × List ℕ) × List ℕ => decide
        (AllowE.entry q.2 (2 * AllowE.entry (pfst (psnd (psnd (bodyC q.1.2)))) 0 + 1) =
          AllowE.entry (psnd (psnd (psnd (bodyC q.1.2)))) 0)) (by fun_prop)
            (enumRSW.poly.comp fst))
    exact consFn' (const 1) (consFn' (const 1) (consFn' (const 0)
      (pcFn (pfstFn (bodyCFn (snd.comp fst))) (pcFn (pfstFn (psndFn (bodyCFn (snd.comp fst))))
        snd))))
  have hP : Poly (fun p : List Bool × List ℕ => ((enumB3.f p.1).filter fun pt => decide
      (AllowE.entry pt (2 * AllowE.entry (pfst (psnd (psnd (bodyC p.2)))) 0 + 1) =
        AllowE.entry (psnd (psnd (psnd (bodyC p.2)))) 0)).map fun pt =>
      1 :: 1 :: 1 :: 0 :: Enum.pc (pfst (bodyC p.2)) (Enum.pc (pfst (psnd (bodyC p.2))) pt)) := by
    refine mapFn (f := fun q : (List Bool × List ℕ) × List ℕ =>
      1 :: 1 :: 1 :: 0 :: Enum.pc (pfst (bodyC q.1.2)) (Enum.pc (pfst (psnd (bodyC q.1.2))) q.2))
      ?_ (filterFn (p := fun q : (List Bool × List ℕ) × List ℕ => decide
        (AllowE.entry q.2 (2 * AllowE.entry (pfst (psnd (psnd (bodyC q.1.2)))) 0 + 1) =
          AllowE.entry (psnd (psnd (psnd (bodyC q.1.2)))) 0)) (by fun_prop)
            (enumB3.poly.comp fst))
    exact consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (consFn' (const 0)
      (pcFn (pfstFn (bodyCFn (snd.comp fst))) (pcFn (pfstFn (psndFn (bodyCFn (snd.comp fst))))
        snd)))))
  have hb : Poly (fun p : List Bool × List ℕ => bodyC p.2) := bodyCFn snd
  have h3 : Poly (fun p : List Bool × List ℕ => [1 :: 0 :: bodyC p.2, vPinC]) :=
    consFn' (consFn' (const 1) (consFn' (const 0) hb)) (consFn' (const vPinC) (const []))
  have h5 : Poly (fun p : List Bool × List ℕ => [1 :: 1 :: 1 :: 0 :: bodyC p.2, vPinC]) :=
    consFn' (consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) hb))))
      (consFn' (const vPinC) (const []))
  have ho : Poly (fun p : List Bool × List ℕ => pfst (bodyC p.2)) := pfstFn hb
  have h7 : Poly (fun p : List Bool × List ℕ =>
      vOC (pfst (bodyC p.2)) 0 :: outL p.1 (pfst (bodyC p.2))) :=
    consFn' (vOCFn ho (const 0)) (outLFn fst ho)
  have h8 : Poly (fun p : List Bool × List ℕ =>
      [vOC (pfst (bodyC p.2)) 1, vOC (pfst (bodyC p.2)) 0]) :=
    consFn' (vOCFn ho (const 1)) (consFn' (vOCFn ho (const 0)) (const []))
  have ht : ∀ j : ℕ, Poly (fun p : List Bool × List ℕ => decide (tag8 p.2 = j)) := fun j =>
    eqFn (tag8Fn snd) (const j)
  exact iteP (ht 0) hB (iteP (ht 1) hF (iteP (ht 2) hR (iteP (ht 3) h3 (iteP (ht 4) hP
    (iteP (ht 5) h5 (iteP (ht 6) (const _) (iteP (eqFn (entryFn (psndFn (bodyCFn snd))
      (const 0)) (const 1)) h7 h8)))))))

attribute [local irreducible] AllowE.entry lkL in
theorem poly_lhsL : Poly (fun p : List Bool × List ℕ => lhsL p.1 p.2) := by
  unfold lhsL
  have hk : Poly (fun p : List Bool × List ℕ => lkL p.1 (p.2.drop 2)) :=
    Poly.comp (g := fun p : List Bool × List ℕ => lkL p.1 p.2) poly_lkL
      (fst.pair (Poly.drop.comp ((const 2).pair snd)))
  have hm := mapFn (f := fun q : (List Bool × List ℕ) × List ℕ =>
    if AllowE.entry q.1.2 1 = 0 then 1 :: 1 :: 0 :: q.2 else 1 :: 1 :: 1 :: 0 :: q.2)
    (iteP (eqFn (entryFn (snd.comp fst) (const 1)) (const 0))
      (Poly.cons.comp ((const 1).pair (Poly.cons.comp ((const 1).pair
        (Poly.cons.comp ((const 0).pair snd))))))
      (Poly.cons.comp ((const 1).pair (Poly.cons.comp ((const 1).pair
        (Poly.cons.comp ((const 1).pair (Poly.cons.comp ((const 0).pair snd))))))))) hk
  exact iteP (eqFn (entryFn snd (const 0)) (const 0)) hm (const _)

attribute [local irreducible] lhsL kthC in
/-- **The term codes are `Poly`.** -/
theorem poly_termC : Poly (fun p : (List Bool × List ℕ) × ℕ => termC p.1.1 p.1.2 p.2) := by
  unfold termC
  exact Poly.comp (g := fun p : List (List ℕ) × ℕ => kthC p.1 p.2) poly_kthC
    ((Poly.comp (g := fun p : List Bool × List ℕ => lhsL p.1 p.2) poly_lhsL fst).pair snd)

end CostL

end Lemmata.PolyhedralPPAD.TermE
