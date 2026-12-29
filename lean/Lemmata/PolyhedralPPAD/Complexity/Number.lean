module

public import Lemmata.PolyhedralPPAD.Complexity.EncParams

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Prefix numberings of encoded coordinate lists

A builder lists the coordinates of its instance as codes. The query
locations come first, in prefix order (`pre`), followed by the remaining coordinates in the
order of a duplicate-free full listing (`all`):

  `ordL pre all = pre ++ all.filter (· ∉ pre)`.

* `mem_ordL`, `nodup_ordL`, `perm_ordL`, `length_ordL`: coverage and injectivity of the listing.
  `getElem_ordL`: the prefix property.
* `posOf l a`: the position of `a` in `l` (the decoder side of the numbering). `posOf_ordL_pre`:
  `pre[k]` sits at position `k`.
* `numOf`: for a finite type `X` with an injective code `c` whose codes are exactly `all`, the
  equivalence `X ≃ Fin |all|`, `x ↦ posOf (ordL pre all) (c x)`. **`numOf_pre`**: if
  `c x = pre[k]` then `x ↦ k`.
* `poly_ordL`, `poly_posOf`: both list operations are `Poly`, with indices bounded by the length.
-/

namespace Lemmata.PolyhedralPPAD.Number

variable {α : Type} [DecidableEq α]

/-- **The prefix listing**: the queries, then the rest of `all`. -/
def ordL (pre all : List α) : List α := pre ++ all.filter fun a => !decide (a ∈ pre)

lemma mem_ordL {pre all : List α} (hsub : ∀ a ∈ pre, a ∈ all) (a : α) :
    a ∈ ordL pre all ↔ a ∈ all := by
  unfold ordL
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact hsub a h
    · exact h
  · intro h
    by_cases hp : a ∈ pre
    · exact Or.inl hp
    · exact Or.inr ⟨h, hp⟩

lemma nodup_ordL {pre all : List α} (hp : pre.Nodup) (ha : all.Nodup) :
    (ordL pre all).Nodup := by
  unfold ordL
  refine List.Nodup.append hp (ha.filter _) ?_
  intro a h1 h2
  simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at h2
  exact h2.2 h1

lemma perm_ordL {pre all : List α} (hp : pre.Nodup) (ha : all.Nodup) (hsub : ∀ a ∈ pre, a ∈ all) :
    (ordL pre all).Perm all :=
  (List.perm_ext_iff_of_nodup (nodup_ordL hp ha) ha).2 (mem_ordL hsub)

lemma length_ordL {pre all : List α} (hp : pre.Nodup) (ha : all.Nodup) (hsub : ∀ a ∈ pre, a ∈ all) :
    (ordL pre all).length = all.length :=
  (perm_ordL hp ha hsub).length_eq

/-- **The prefix property.** -/
lemma getElem_ordL (pre all : List α) (k : ℕ) (hk : k < pre.length) :
    (ordL pre all)[k]'(by unfold ordL; rw [List.length_append]; omega) = pre[k] := by
  unfold ordL
  exact List.getElem_append_left hk

/-- The position of `a` in `l` (`l.length` if absent). -/
def posOf (l : List α) (a : α) : ℕ := l.idxOf a

lemma posOf_lt {l : List α} {a : α} (h : a ∈ l) : posOf l a < l.length := List.idxOf_lt_length_iff.2 h

lemma getElem_posOf {l : List α} {a : α} (h : a ∈ l) : l[posOf l a]'(posOf_lt h) = a :=
  List.getElem_idxOf (posOf_lt h)

lemma posOf_getElem {l : List α} (hl : l.Nodup) (k : ℕ) (hk : k < l.length) : posOf l l[k] = k :=
  hl.idxOf_getElem k hk

lemma posOf_ordL_pre {pre all : List α} (hp : pre.Nodup) (ha : all.Nodup) (k : ℕ)
    (hk : k < pre.length) : posOf (ordL pre all) pre[k] = k := by
  rw [← getElem_ordL pre all k hk]
  exact posOf_getElem (nodup_ordL hp ha) k _

/-! ### The numbering of a finite type -/

variable {X : Type} [Fintype X] (c : X → α) (pre all : List α)

/-- The hypotheses: `c` is injective, `all` lists exactly the codes without repetition, and
`pre` is a duplicate-free list of codes. -/
structure Spec : Prop where
  inj : Function.Injective c
  nodup_all : all.Nodup
  mem_all : ∀ a, a ∈ all ↔ ∃ x, c x = a
  nodup_pre : pre.Nodup
  sub : ∀ a ∈ pre, a ∈ all

variable {c pre all}

lemma Spec.card (h : Spec c pre all) : Fintype.card X = all.length := by
  classical
  rw [← List.toFinset_card_of_nodup h.nodup_all, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ h.inj]
  congr 1
  ext a
  simp [h.mem_all]

lemma Spec.lt (h : Spec c pre all) (x : X) : posOf (ordL pre all) (c x) < all.length := by
  rw [← length_ordL h.nodup_pre h.nodup_all h.sub]
  exact posOf_lt ((mem_ordL h.sub _).2 ((h.mem_all _).2 ⟨x, rfl⟩))

/-- **The induced numbering** `X ≃ Fin |all|`. -/
noncomputable def numOf (h : Spec c pre all) : X ≃ Fin all.length :=
  Equiv.ofBijective (fun x => ⟨posOf (ordL pre all) (c x), h.lt x⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, h.card]
    refine ⟨fun x y hxy => h.inj ?_, rfl⟩
    have hx := getElem_posOf ((mem_ordL h.sub _).2 ((h.mem_all _).2 ⟨x, rfl⟩))
    have hy := getElem_posOf ((mem_ordL h.sub _).2 ((h.mem_all _).2 ⟨y, rfl⟩))
    have hv : posOf (ordL pre all) (c x) = posOf (ordL pre all) (c y) := congrArg Fin.val hxy
    rw [← hx, ← hy]
    simp only [hv]

lemma numOf_val (h : Spec c pre all) (x : X) : (numOf h x).val = posOf (ordL pre all) (c x) := rfl

/-- **Prefix property of the numbering.** -/
theorem numOf_pre (h : Spec c pre all) (x : X) (k : ℕ) (hk : k < pre.length) (hx : c x = pre[k]) :
    (numOf h x).val = k := by
  rw [numOf_val, hx]
  exact posOf_ordL_pre h.nodup_pre h.nodup_all k hk

/-- The coordinate at position `k`: the code there is its code. -/
theorem numOf_symm (h : Spec c pre all) (k : Fin all.length) :
    c ((numOf h).symm k) = (ordL pre all)[k.val]'(by
      rw [length_ordL h.nodup_pre h.nodup_all h.sub]; exact k.isLt) := by
  set x := (numOf h).symm k
  have hk : numOf h x = k := (numOf h).apply_symm_apply k
  have hv := congrArg Fin.val hk
  rw [numOf_val] at hv
  have := getElem_posOf ((mem_ordL h.sub _).2 ((h.mem_all _).2 ⟨x, rfl⟩))
  simp only [hv] at this
  exact this.symm

end Lemmata.PolyhedralPPAD.Number

/-! ### Cost -/

namespace Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly

open Lemmata.PolyhedralPPAD.Number Lemmata.PolyhedralPPAD.Params

variable {α : Type} [Coded α] [DecidableEq α]

/-- **The prefix listing is `Poly`.** -/
theorem poly_ordL : Poly (fun p : List α × List α => ordL p.1 p.2) := by
  unfold ordL
  have hf : Poly (fun p : List α × List α => p.2.filter fun a => !decide (a ∈ p.1)) :=
    filterFn (p := fun c : (List α × List α) × α => !decide (c.2 ∈ c.1.1))
      (not.comp (memFn snd (fst.comp fst))) snd
  exact append.comp (fst.pair hf)

lemma idxOf_getElem_le : ∀ (l : List α) (j : ℕ) (hj : j < l.length), l.idxOf l[j] ≤ j
  | [], j, hj => absurd hj (by simp)
  | b :: l, 0, _ => by simp [List.idxOf_cons_self]
  | b :: l, j + 1, hj => by
      have hj' : j < l.length := by simpa using hj
      rw [List.getElem_cons_succ]
      by_cases h : b = l[j]'hj'
      · rw [← h, List.idxOf_cons_self]; omega
      · rw [List.idxOf_cons_ne _ h]
        have := idxOf_getElem_le l j hj'
        omega

lemma posOf_eq_leastB (l : List α) (a : α) (d : α) :
    posOf l a = leastB l.length (fun i => decide (l[i]?.getD d = a)) := by
  by_cases h : a ∈ l
  · have hlt := posOf_lt h
    obtain ⟨h1, h2⟩ := leastB_spec (n := l.length) (p := fun i => decide (l[i]?.getD d = a))
      (k := posOf l a) hlt (by simp [List.getElem?_eq_getElem hlt, getElem_posOf h])
    have hle : leastB l.length (fun i => decide (l[i]?.getD d = a)) ≤ posOf l a := by
      by_contra hc
      have := h2 (posOf l a) (by omega)
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, getElem_posOf h] at this
      simp at this
    have hl2 : leastB l.length (fun i => decide (l[i]?.getD d = a)) < l.length := by omega
    simp only [List.getElem?_eq_getElem hl2, Option.getD_some, decide_eq_true_eq] at h1
    have : posOf l a ≤ leastB l.length (fun i => decide (l[i]?.getD d = a)) := by
      unfold posOf
      conv_lhs => rw [← h1]
      exact idxOf_getElem_le _ _ hl2
    omega
  · have hp : posOf l a = l.length := List.idxOf_eq_length h
    rw [hp]
    unfold leastB
    have : ((List.range l.length).filter fun i => decide (l[i]?.getD d = a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have hi' := List.mem_range.1 hi
      simp only [List.getElem?_eq_getElem hi', Option.getD_some, decide_eq_true_eq]
      intro he; exact h (he ▸ List.getElem_mem hi')
    rw [this]; rfl

/-- **Positions are `Poly`** (given any default element `d`). -/
theorem poly_posOf (d : α) : Poly (fun p : List α × α => posOf p.1 p.2) := by
  have h := poly_leastB (n := fun p : List α × α => p.1.length)
    (p := fun p i => decide (p.1[i]?.getD d = p.2)) (length.comp fst)
    (eqFn ((getD d).comp ((fst.comp fst).pair snd)) (snd.comp fst))
  convert h using 1
  funext p
  exact posOf_eq_leastB p.1 p.2 d

end Lemmata.PolyhedralPPAD.Superstring.BitCode.Poly
