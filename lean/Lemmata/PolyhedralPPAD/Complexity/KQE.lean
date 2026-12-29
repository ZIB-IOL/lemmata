module

public import Lemmata.PolyhedralPPAD.Complexity.SignE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integer matrix `kQ` from `E.encode`

With `N(r,x) = nqE l (rk r) (rk x)` (`SignE.nqE_rk`):

* `gqE l = gcd(dA · m, gcd over all code pairs (r, x) of |N(r,x)|)`, a fold of `Nat.gcd` over the
  uniform enumeration of `XV × XV` (`gqE_E`: it is `gQ`);
* `mE l = |O| + |V| + 1` from the lengths of the enumerations of the occurrences and the variables
  (`mE_E`);
* `kxE l rc xc = mE l · N / gqE l` (`kxE_rk`: it is `kX`, by `kX_E`), and `kqE` on the codes of
  `V = XV ⊕ Aux`, zero off `XV × XV` (`kqE_rk`: it is `kQ`).
-/

open Finset

namespace Lemmata.PolyhedralPPAD.KQE

open Lookup Coding LG Asm Ranked EnumLk Complexity AllowE Enum TermE RowsE SignE

/-! ### Folds over a listing -/

/-- The gcd of `F c` over a list of codes. -/
def gcdF (F : List ℕ → ℕ) (L : List (List ℕ)) : ℕ := L.foldl (fun a c => Nat.gcd a (F c)) 0

lemma foldl_gcd (F : List ℕ → ℕ) (L : List (List ℕ)) (a : ℕ) :
    L.foldl (fun a c => Nat.gcd a (F c)) a = Nat.gcd a ((L.map F : Multiset ℕ).gcd) := by
  induction L generalizing a with
  | nil => simp
  | cons c L ih =>
      rw [List.foldl_cons, ih, List.map_cons, ← Multiset.cons_coe, Multiset.gcd_cons,
        Nat.gcd_assoc]
      rfl

lemma lists_coe {Y : Type} [Ranked Y] [Fintype Y] {L : List (List ℕ)}
    (h : Lists (univ : Finset Y) L) : (L : Multiset (List ℕ)) = (univ : Finset Y).val.map rk := by
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 h.1) ?_).2 fun c => ?_
  · exact Multiset.Nodup.map (fun a b e => Ranked.inj e) univ.nodup
  · rw [Multiset.mem_coe, h.2, Multiset.mem_map]
    simp

/-- **A gcd fold over a listing of `univ` is the gcd over `univ`.** -/
theorem gcdF_lists {Y : Type} [Ranked Y] [Fintype Y] {L : List (List ℕ)}
    (h : Lists (univ : Finset Y) L) (F : List ℕ → ℕ) (f : Y → ℕ) (hF : ∀ y, F (rk y) = f y) :
    gcdF F L = (univ : Finset Y).gcd f := by
  rw [gcdF, foldl_gcd, Nat.gcd_zero_left, Finset.gcd_def, ← Multiset.map_coe, lists_coe h,
    Multiset.map_map]
  congr 2
  funext y; exact hF y

theorem length_lists {Y : Type} [Ranked Y] [Fintype Y] {L : List (List ℕ)}
    (h : Lists (univ : Finset Y) L) : L.length = Fintype.card Y := by
  have := congrArg Multiset.card (lists_coe h)
  simpa using this

/-! ### The enumerations of the instance -/

/-- The primary variables `XV` of the instance, uniformly. -/
noncomputable def enumXVA : UEnum EndOfLine.encode
    (fun E => XV (encE E) (progA (encE E).m).nF) :=
  enumXV nFA (fun _ => Size.nA) (Superstring.BitCode.Poly.const _) nFA_eq

/-- Pairs of primary variables, uniformly. -/
noncomputable def enumP : UEnum EndOfLine.encode
    (fun E => XV (encE E) (progA (encE E).m).nF × XV (encE E) (progA (encE E).m).nF) :=
  Enum.prod enumXVA enumXVA

/-- **The gcd `g` from `E.encode`.** -/
noncomputable def gqE (l : List Bool) : ℕ :=
  Nat.gcd (dA * mOf l) (gcdF (fun c => (nqE l (pfst c) (psnd c)).natAbs) (enumP.f l))

/-- **The factor `|O| + |V| + 1` from `E.encode`.** -/
noncomputable def mE (l : List Bool) : ℕ := (enumOA.f l).length + (enumVA.f l).length + 1

/-- **`kX` from `E.encode` and the codes.** -/
noncomputable def kxE (l : List Bool) (rc xc : List ℕ) : ℤ :=
  (mE l : ℤ) * nqE l rc xc / (gqE l : ℤ)

/-- **`kQ` from `E.encode` and the codes of `V = XV ⊕ Aux`.** -/
noncomputable def kqE (l : List Bool) (vc wc : List ℕ) : ℤ :=
  if AllowE.entry vc 0 = 0 ∧ AllowE.entry wc 0 = 0 then kxE l (vc.drop 1) (wc.drop 1) else 0

variable (E : EndOfLine)

theorem gqE_E : gqE E.encode = gQ (encE E) (progA (encE E).m) (recip E) dA := by
  have h := gcdF_lists (lists_univ enumP E)
    (fun c => (nqE E.encode (pfst c) (psnd c)).natAbs)
    (fun rx => (NQ (encE E) (progA (encE E).m) (recip E) dA rx.1 rx.2).natAbs)
    (fun rx => by
      obtain ⟨r, x⟩ := rx
      show (nqE E.encode (pfst (Enum.pc (rk r) (rk x))) (psnd (Enum.pc (rk r) (rk x)))).natAbs = _
      rw [pfst_pc, psnd_pc, nqE_rk])
  unfold gqE
  rw [mOf_encode, h]
  unfold gQ KNorm.gN
  rfl

theorem mE_E : mE E.encode = Fintype.card (Sys (encE E) (progA (encE E).m)).O +
    Fintype.card (Sys (encE E) (progA (encE E).m)).V + 1 := by
  unfold mE
  rw [length_lists (lists_univ enumOA E), length_lists (lists_univ enumVA E)]

/-- **`kX` is computed from `E.encode`.** -/
theorem kxE_rk (r x : XV (encE E) (progA (encE E).m).nF) :
    kxE E.encode (rk r) (rk x) = kX (encE E) (progA (encE E).m) (recip E) r x := by
  rw [kX_E, kxE, mE_E, gqE_E, nqE_rk]

/-- **`kQ` is computed from `E.encode`.** -/
theorem kqE_rk (v w : (Sys (encE E) (progA (encE E).m)).V) :
    kqE E.encode (rk v) (rk w) = kQ (encE E) (progA (encE E).m) (recip E) v w := by
  rcases v with r | a <;> rcases w with x | b
  · show kqE E.encode (0 :: rk r) (0 :: rk x) = _
    simp only [kqE, AllowE.entry, List.getElem?_cons_zero, Option.getD_some, and_self, ↓reduceIte,
      List.drop_succ_cons, List.drop_zero]
    exact kxE_rk E r x
  all_goals
    show kqE E.encode (_ :: _) (_ :: _) = 0
    simp [kqE, AllowE.entry]

end Lemmata.PolyhedralPPAD.KQE
