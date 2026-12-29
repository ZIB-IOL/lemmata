module

public import Lemmata.PolyhedralPPAD.Complexity.NQE
public import Lemmata.PolyhedralPPAD.Complexity.IntPoly

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The cost of `N(r,x)` from codes

`nqM m sg₁ sg₂ rc xc` (`Complexity/NQE.lean`) is `Poly` in all its arguments
(`nqMFn`), on every input, malformed codes included.

* The field-program table (`ptZ`, `avZ`, `scZ`, `csZ`) is an absolute constant. Its rows are
  periodic past `nF0` (`shT_rowI`), and an entry is read only at a slot `s < nA a ≤ NIN + nF0` or
  a scalar `k < NSC`. So `entA` equals the same affine form read from the finite constant lists
  `ptL`, `avL`, `scL`, `csL` at the canonical row `rowI a` (`entA_eq`), which is a list lookup.
* The sums `lsum` are folds of `addInt` (`IntPoly.sumMapFn`); the products are `IntPoly.mulInt`.
  Integers are unary, so all values stay polynomial in the input size.
-/

namespace Lemmata.PolyhedralPPAD.NQE

open Superstring.BitCode Superstring.BitCode.Poly IntPoly GraphData LenE AllowE TermE
open _root_.Lemmata.PolyhedralPPAD.Field

/-! ### Sums -/

/-- **`lsum (n c) (fun i => f (c, i))`.** The body is passed uncurried. -/
theorem lsumFn {γ : Type} [Coded γ] {f : γ × ℕ → ℤ} {n : γ → ℕ} (hf : Poly f) (hn : Poly n) :
    Poly (fun c => lsum (n c) (fun i => f (c, i))) := sumMapFn hf hn

/-! ### Codes and slot data -/

@[fun_prop] theorem xvCFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => xvC (f a)) := by unfold xvC; fun_prop
@[fun_prop] theorem yvCFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => yvC (f a)) := by unfold yvC; fun_prop
@[fun_prop] theorem uvCFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => uvC (f a) (g a)) := by
  unfold uvC
  exact consFn' (const 1) (consFn' (const 0) (pcFn (consFn' hf (const [])) (consFn' hg (const []))))
@[fun_prop] theorem lkCFn {α : Type} [Coded α] {b : α → Bool} {y : α → List ℕ} (hb : Poly b)
    (hy : Poly y) : Poly (fun a => lkC (b a) (y a)) := by
  unfold lkC
  exact Poly.ite hb (consFn' (const 1) (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) hy))))
    (consFn' (const 1) (consFn' (const 1) (consFn' (const 0) hy)))
@[fun_prop] theorem oCFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => oC (f a) (g a)) := by
  unfold oC
  exact vOCFn (consFn' (const 0) (pcFn (consFn' hf (const [])) (consFn' hg (const [])))) (const 1)

attribute [local irreducible] xvC yvC uvC lkC oC in
@[fun_prop] theorem vSCFn {α : Type} [Coded α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => vSC (f a) (g a)) := by
  unfold vSC; fun_prop

attribute [local irreducible] lkC tvC vOC in
@[fun_prop] theorem vTZFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => vTZ (f a)) := by
  unfold vTZ; fun_prop

@[fun_prop] theorem cSZFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => cSZ (f a)) := by unfold cSZ; fun_prop
@[fun_prop] theorem cTZFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => cTZ (f a)) := by unfold cTZ; fun_prop
@[fun_prop] theorem kTZFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => kTZ (f a)) := by unfold kTZ; fun_prop
@[fun_prop] theorem kSZFn {α : Type} [Coded α] {sg₁ sg₂ : α → List ℤ} {f g : α → ℕ}
    (h₁ : Poly sg₁) (h₂ : Poly sg₂) (hf : Poly f) (hg : Poly g) :
    Poly (fun a => kSZ (sg₁ a) (sg₂ a) (f a) (g a)) := by
  unfold kSZ
  simp only [List.getD_eq_getElem?_getD]
  fun_prop

/-! ### One entry of an affine map -/

attribute [local irreducible] vSC vTZ cSZ kSZ cTZ kTZ gpC in
/-- **`entG` with its tables given as uncurried `Poly` functions.** -/
theorem entGFn {α : Type} [Coded α] {m N i : α → ℕ} {pz az sz : α × ℕ → ℤ} {cz : α → ℤ}
    {sg₁ sg₂ : α → List ℤ} {xc : α → List ℕ} (hm : Poly m) (hN : Poly N) (hi : Poly i)
    (hp : Poly pz) (ha : Poly az) (hs : Poly sz) (hc : Poly cz) (h₁ : Poly sg₁) (h₂ : Poly sg₂)
    (hx : Poly xc) :
    Poly (fun c => entG (m c) (N c) (fun s => pz (c, s)) (fun s => az (c, s)) (fun k => sz (c, k))
      (cz c) (sg₁ c) (sg₂ c) (i c) (xc c)) := by
  unfold entG
  have e1 := lsumFn (f := fun q : α × ℕ => pz q * if vSC q.2 (i q.1) = xc q.1 then cSZ q.2 else 0)
    (by fun_prop) hN
  have e2 := lsumFn (f := fun q : α × ℕ => az q *
      lsum (m q.1) (fun i' => if vSC q.2 i' = xc q.1 then cSZ q.2 else 0))
    (mulIntFn ha (lsumFn (f := fun r : (α × ℕ) × ℕ =>
      if vSC r.1.2 r.2 = xc r.1.1 then cSZ r.1.2 else 0) (by fun_prop) (hm.comp fst))) hN
  have e3 := lsumFn (f := fun q : α × ℕ => sz q * if vTZ q.2 = xc q.1 then cTZ q.2 else 0)
    (by fun_prop) (const NSC)
  have e4 := lsumFn (f := fun q : α × ℕ => pz q * kSZ (sg₁ q.1) (sg₂ q.1) q.2 (i q.1))
    (by fun_prop) hN
  have e5 := lsumFn (f := fun q : α × ℕ => az q * lsum (m q.1) (fun i' => kSZ (sg₁ q.1) (sg₂ q.1) q.2 i'))
    (mulIntFn ha (lsumFn (f := fun r : (α × ℕ) × ℕ => kSZ (sg₁ r.1.1) (sg₂ r.1.1) r.1.2 r.2)
      (by fun_prop) (hm.comp fst))) hN
  have e6 := lsumFn (f := fun q : α × ℕ => sz q * kTZ q.2) (by fun_prop) (const NSC)
  have hm' : Poly (fun c => (m c : ℤ)) := natCastIntFn hm
  exact addIntFn (addIntFn (addIntFn (mulIntFn hm' e1) e2) (mulIntFn hm' e3))
    (iteP (eqFn hx (const gpC))
      (addIntFn (addIntFn (addIntFn (mulIntFn hm' e4) e5) (mulIntFn hm' e6)) (mulIntFn hm' hc))
      (const 0))

theorem entG_congr {m N : ℕ} {pz az sz pz' az' sz' : ℕ → ℤ} {cz : ℤ} {sg₁ sg₂ : List ℤ} {i : ℕ}
    {xc : List ℕ} (hp : ∀ s < N, pz s = pz' s) (ha : ∀ s < N, az s = az' s)
    (hs : ∀ k < NSC, sz k = sz' k) :
    entG m N pz az sz cz sg₁ sg₂ i xc = entG m N pz' az' sz' cz sg₁ sg₂ i xc := by
  have e1 : lsum N (fun s => pz s * if vSC s i = xc then cSZ s else 0) =
      lsum N (fun s => pz' s * if vSC s i = xc then cSZ s else 0) :=
    lsum_congr fun s h => by rw [hp s h]
  have e2 : lsum N (fun s => az s * lsum m (fun i' => if vSC s i' = xc then cSZ s else 0)) =
      lsum N (fun s => az' s * lsum m (fun i' => if vSC s i' = xc then cSZ s else 0)) :=
    lsum_congr fun s h => by rw [ha s h]
  have e3 : lsum NSC (fun k => sz k * if vTZ k = xc then cTZ k else 0) =
      lsum NSC (fun k => sz' k * if vTZ k = xc then cTZ k else 0) :=
    lsum_congr fun k h => by rw [hs k h]
  have e4 : lsum N (fun s => pz s * kSZ sg₁ sg₂ s i) = lsum N (fun s => pz' s * kSZ sg₁ sg₂ s i) :=
    lsum_congr fun s h => by rw [hp s h]
  have e5 : lsum N (fun s => az s * lsum m (fun i' => kSZ sg₁ sg₂ s i')) =
      lsum N (fun s => az' s * lsum m (fun i' => kSZ sg₁ sg₂ s i')) :=
    lsum_congr fun s h => by rw [ha s h]
  have e6 : lsum NSC (fun k => sz k * kTZ k) = lsum NSC (fun k => sz' k * kTZ k) :=
    lsum_congr fun k h => by rw [hs k h]
  unfold entG
  rw [e1, e2, e3, e4, e5, e6]

/-! ### The table as constant lists -/

/-- The canonical row: rows past the instructions repeat with period `3`. -/
noncomputable def rowI (a : ℕ) : ℕ := if a < nF0 then a else nF0 + (a - nF0) % 3

lemma rowI_lt (a : ℕ) : rowI a < nF0 + 3 := by
  unfold rowI; split_ifs <;> omega

lemma shT_rowI (a : ℕ) : shT (rowI a) = shT a := by
  unfold rowI
  split_ifs with h
  · rfl
  · unfold shT
    simp only [show ¬ nF0 + (a - nF0) % 3 < nF0 by omega, h, ↓reduceIte]
    congr 2
    simp only [Nat.add_sub_cancel_left, Nat.mod_mod]

/-- The constant list of the rows of a table, on `nC` columns. -/
noncomputable def tabL (T : ℕ → ℕ → ℤ) (nC : ℕ) : List (List ℤ) :=
  (List.range (nF0 + 3)).map fun a => (List.range nC).map (T a)

/-- An entry read from the constant list at the canonical row. -/
noncomputable def tabG (L : List (List ℤ)) (a s : ℕ) : ℤ := (L[rowI a]?.getD [])[s]?.getD 0

lemma tabG_tabL {T : ℕ → ℕ → ℤ} {nC : ℕ} (hT : ∀ a s, T (rowI a) s = T a s) (a s : ℕ)
    (hs : s < nC) : tabG (tabL T nC) a s = T a s := by
  unfold tabG tabL
  rw [List.getElem?_map, List.getElem?_range (rowI_lt a), Option.map_some, Option.getD_some,
    List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some, hT]

noncomputable def csL : List ℤ := (List.range (nF0 + 3)).map csZ

lemma csL_eq (a : ℕ) : csL[rowI a]?.getD 0 = csZ a := by
  unfold csL
  rw [List.getElem?_map, List.getElem?_range (rowI_lt a), Option.map_some, Option.getD_some]
  unfold csZ; rw [shT_rowI]

lemma nA_le (a : ℕ) : nA a ≤ NIN + nF0 := by unfold nA; split_ifs <;> omega

/-- **`entA` from the constant lists.** -/
theorem entA_eq (m : ℕ) (sg₁ sg₂ : List ℤ) (a i : ℕ) (xc : List ℕ) :
    entA m sg₁ sg₂ a i xc = entG m (nA a) (tabG (tabL ptZ (NIN + nF0)) a)
      (tabG (tabL avZ (NIN + nF0)) a) (tabG (tabL scZ NSC) a) (csL[rowI a]?.getD 0)
      sg₁ sg₂ i xc := by
  rw [entA, csL_eq]
  refine entG_congr (fun s hs => ?_) (fun s hs => ?_) (fun k hk => ?_)
  · exact (tabG_tabL (fun a s => by unfold ptZ; rw [shT_rowI]) a s
      (lt_of_lt_of_le hs (nA_le a))).symm
  · exact (tabG_tabL (fun a s => by unfold avZ; rw [shT_rowI]) a s
      (lt_of_lt_of_le hs (nA_le a))).symm
  · exact (tabG_tabL (fun a s => by unfold scZ; rw [shT_rowI]) a k hk).symm

@[fun_prop] theorem rowIFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => rowI (f a)) := by unfold rowI; fun_prop

attribute [local irreducible] rowI in
@[fun_prop] theorem tabGFn {α : Type} [Coded α] (L : List (List ℤ)) {f g : α → ℕ} (hf : Poly f)
    (hg : Poly g) : Poly (fun a => tabG L (f a) (g a)) := by unfold tabG; fun_prop

@[fun_prop] theorem nAFn {α : Type} [Coded α] {f : α → ℕ} (hf : Poly f) :
    Poly (fun a => nA (f a)) := by unfold nA; fun_prop

attribute [local irreducible] rowI tabG nA csL entG in
/-- **One entry of the field program table, from codes.** -/
@[fun_prop] theorem entAFn {α : Type} [Coded α] {m a i : α → ℕ} {sg₁ sg₂ : α → List ℤ}
    {xc : α → List ℕ} (hm : Poly m) (h₁ : Poly sg₁) (h₂ : Poly sg₂) (ha : Poly a) (hi : Poly i)
    (hx : Poly xc) : Poly (fun c => entA (m c) (sg₁ c) (sg₂ c) (a c) (i c) (xc c)) := by
  simp only [entA_eq]
  exact entGFn (pz := fun q : α × ℕ => tabG (tabL ptZ (NIN + nF0)) (a q.1) q.2)
    (az := fun q : α × ℕ => tabG (tabL avZ (NIN + nF0)) (a q.1) q.2)
    (sz := fun q : α × ℕ => tabG (tabL scZ NSC) (a q.1) q.2)
    hm (nAFn ha) hi (by fun_prop) (by fun_prop) (by fun_prop) (getDFn 0 (const csL) (rowIFn ha))
    h₁ h₂ hx

/-! ### `N(r, x)` -/

attribute [local irreducible] oC yvC xvC gpC in
@[fun_prop] theorem lkZFn {α : Type} [Coded α] {m : α → ℕ} {b : α → Bool} {yc xc : α → List ℕ}
    (hm : Poly m) (hb : Poly b) (hy : Poly yc) (hx : Poly xc) :
    Poly (fun c => lkZ (m c) (b c) (yc c) (xc c)) := by
  unfold lkZ
  have hl := lsumFn (f := fun q : α × ℕ => if yc q.1 = oC 0 q.2 then
      (if xc q.1 = (if b q.1 then yvC q.2 else xvC q.2) then 2 else 0) +
        (if xc q.1 = gpC then -1 else 0) else 0)
    (iteP (eqFn (hy.comp fst) (oCFn (const 0) snd))
      (addIntFn (iteP (eqFn (hx.comp fst) (Poly.ite (hb.comp fst) (yvCFn snd) (xvCFn snd)))
        (const 2) (const 0)) (iteP (eqFn (hx.comp fst) (const gpC)) (const (-1)) (const 0)))
      (const 0)) hm
  exact mulIntFn (mulIntFn (mulIntFn (const 2) (const (Asm.dA : ℤ))) (natCastIntFn hm)) hl

attribute [local irreducible] entA lkZ AllowE.entry pfst psnd uvC gpC in
/-- **`N(r, x)` from codes is `Poly`**, on all inputs. -/
@[fun_prop] theorem nqMFn {α : Type} [Coded α] {m : α → ℕ} {sg₁ sg₂ : α → List ℤ}
    {rc xc : α → List ℕ} (hm : Poly m) (h₁ : Poly sg₁) (h₂ : Poly sg₂) (hr : Poly rc)
    (hx : Poly xc) : Poly (fun c => nqM (m c) (sg₁ c) (sg₂ c) (rc c) (xc c)) := by
  unfold nqM
  have hT := lsumFn (f := fun q : α × ℕ => entA (m q.1) (sg₁ q.1) (sg₂ q.1) (nF0 + 2) q.2 (xc q.1))
    (entAFn (hm.comp fst) (h₁.comp fst) (h₂.comp fst) (const _) snd (hx.comp fst)) hm
  have hd : ∀ k : ℕ, Poly (fun c => (rc c).drop k) := fun k => Poly.drop.comp ((const k).pair hr)
  have ha : Poly (fun c => entry (pfst ((rc c).drop 2)) 0) := entryFn (pfstFn (hd 2)) (const 0)
  have hi : Poly (fun c => entry (psnd ((rc c).drop 2)) 0) := entryFn (psndFn (hd 2)) (const 0)
  have hU := subIntFn (mulIntFn (const 2) (entAFn hm h₁ h₂ ha hi hx))
    (mulIntFn (mulIntFn (mulIntFn (const 2) (const (Asm.dA : ℤ))) (natCastIntFn hm))
      (addIntFn (iteP (eqFn hx (uvCFn ha hi)) (const 2) (const 0))
        (iteP (eqFn hx (const gpC)) (const (-1)) (const 0))))
  exact iteP (eqFn (entryFn hr (const 0)) (const 0))
    (iteP (eqFn (entryFn hr (const 1)) (const 0))
      (mulIntFn (const 2) (entAFn hm h₁ h₂ (const _) (entryFn hr (const 2)) hx))
      (iteP (eqFn (entryFn hr (const 2)) (const 0))
        (mulIntFn (const 2) (entAFn hm h₁ h₂ (const _) (entryFn hr (const 3)) hx))
        (mulIntFn (const 2) hT)))
    (iteP (eqFn (entryFn hr (const 1)) (const 0)) hU
      (iteP (eqFn (entryFn hr (const 2)) (const 0)) (lkZFn hm (const false) (hd 3) hx)
        (iteP (eqFn (entryFn hr (const 3)) (const 0)) (lkZFn hm (const true) (hd 4) hx)
          (const 0))))

end Lemmata.PolyhedralPPAD.NQE
