module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPA

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: the code builders are `Poly`

`fun_prop` forms (`…Fn`) of the cost lemmas of the relocatable-code builders, and new ones for
`xorR`, `xorBR`, `notBR`, `iteBR`, `bitCR`, `constR`, `constWR`, `eqCGR`, `ltCGR`, `gtCGR`,
`trimN`, `iteWR`, `ltWR`, `eqWR`, `muxWR`, `allVR`, `parVR`, `anyVR`.

* `mapFnC`: maps in curried form, so that `fun_prop` can use them.
* `famRFn`, `ofFnFn`: families and `List.ofFn` with members `g a i.val`; `g` is given explicitly.
-/

namespace Lemmata.PolyhedralPPAD
namespace Circ

open Superstring.BitCode Superstring.BitCode.Poly WeakBits

attribute [fun_prop] poly_iteD

variable {α : Type} [Coded α]

@[fun_prop] theorem mapFnC {β γ : Type} [Coded β] [Coded γ] {f : α → γ → β} {xs : α → List γ}
    (hf : Poly (fun q : α × γ => f q.1 q.2)) (hxs : Poly xs) : Poly (fun a => (xs a).map (f a)) :=
  mapFn hf hxs

lemma ofFn_val {β : Type} (K : ℕ) (f : ℕ → β) :
    List.ofFn (fun t : Fin K => f t.val) = (List.range K).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem ofFnFn {β : Type} [Coded β] {g : α → ℕ → β} {K : α → ℕ}
    (hg : Poly (fun q : α × ℕ => g q.1 q.2)) (hK : Poly K) :
    Poly (fun a => List.ofFn (fun i : Fin (K a) => g a i.val)) := by
  simp only [ofFn_val]; fun_prop

theorem famRFn {g : α → ℕ → RC} {K : α → ℕ} (hg : Poly (fun q : α × ℕ => g q.1 q.2))
    (hK : Poly K) : Poly (fun a => famR (fun i : Fin (K a) => g a i.val)) := poly_famR hg hK

@[fun_prop] theorem getDFnL {β : Type} [Coded β] (d : β) {l : α → List β} {i : α → ℕ}
    (hl : Poly l) (hi : Poly i) : Poly (fun a => (l a).getD (i a) d) :=
  (poly_getD d).comp (hl.pair hi)

@[fun_prop] theorem normBFn {f : α → List Bool} (hf : Poly f) : Poly (fun a => normB (f a)) :=
  poly_normB.comp hf
@[fun_prop] theorem decBFn {f : α → List Bool} (hf : Poly f) : Poly (fun a => decB (f a)) :=
  poly_decB.comp hf

section
variable {A B C : α → RC} {x y z : α → ℕ}

@[fun_prop] theorem seqRFn (hA : Poly A) (hB : Poly B) : Poly (fun a => seqR (A a) (B a)) :=
  poly_seqR.comp (hA.pair hB)
@[fun_prop] theorem parRFn (hA : Poly A) (hB : Poly B) : Poly (fun a => parR (A a) (B a)) :=
  poly_parR.comp (hA.pair hB)
@[fun_prop] theorem wireRFn {m : α → List ℕ} (hm : Poly m) : Poly (fun a => wireR (m a)) :=
  poly_wireR.comp hm
@[fun_prop] theorem gateRFn (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun a => gateR (x a) (y a) (z a)) := poly_gateR.comp (hx.pair (hy.pair hz))
@[fun_prop] theorem muxRFn (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun a => muxR (x a) (y a) (z a)) := poly_muxR.comp (hx.pair (hy.pair hz))
@[fun_prop] theorem andBRFn (hA : Poly A) (hB : Poly B) : Poly (fun a => andBR (A a) (B a)) :=
  poly_andBR.comp (hA.pair hB)
@[fun_prop] theorem orBRFn (hA : Poly A) (hB : Poly B) : Poly (fun a => orBR (A a) (B a)) :=
  poly_orBR.comp (hA.pair hB)
@[fun_prop] theorem incRFn (hx : Poly x) : Poly (fun a => incR (x a)) := poly_incR.comp hx
@[fun_prop] theorem decRFn (hx : Poly x) : Poly (fun a => decR (x a)) := poly_decR.comp hx
@[fun_prop] theorem ltRFn {la lb : α → List ℕ} (hx : Poly x) (ha : Poly la) (hb : Poly lb) :
    Poly (fun a => ltR (x a) (la a) (lb a)) := by
  have h := poly_ltR.comp (hx.pair (ha.pair hb))
  rw [Function.comp_def] at h; exact h
@[fun_prop] theorem eqRFn {la lb : α → List ℕ} (hx : Poly x) (ha : Poly la) (hb : Poly lb) :
    Poly (fun a => eqR (x a) (la a) (lb a)) := by
  have h := poly_eqR.comp (hx.pair (ha.pair hb))
  rw [Function.comp_def] at h; exact h
@[fun_prop] theorem allRFn (hx : Poly x) : Poly (fun a => foldR (gateR 0 0 1) (constR true) (x a)) :=
  poly_allR.comp hx
@[fun_prop] theorem anyRFn (hx : Poly x) :
    Poly (fun a => foldR (gateR 1 0 1) (constR false) (x a)) := poly_anyR.comp hx
@[fun_prop] theorem parityRFn (hx : Poly x) :
    Poly (fun a => foldR (xorR 0 1) (constR false) (x a)) := poly_parityR.comp hx

@[fun_prop] theorem xorRFn (hx : Poly x) (hy : Poly y) : Poly (fun a => xorR (x a) (y a)) := by
  unfold xorR; fun_prop
@[fun_prop] theorem xorBRFn (hA : Poly A) (hB : Poly B) : Poly (fun a => xorBR (A a) (B a)) := by
  unfold xorBR; fun_prop
@[fun_prop] theorem notBRFn (hA : Poly A) : Poly (fun a => notBR (A a)) := by
  unfold notBR; fun_prop
@[fun_prop] theorem iteBRFn (hA : Poly A) (hB : Poly B) (hC : Poly C) :
    Poly (fun a => iteBR (A a) (B a) (C a)) := by
  unfold iteBR; fun_prop
@[fun_prop] theorem constRFn {b : α → Bool} (hb : Poly b) : Poly (fun a => constR (b a)) := by
  unfold constR; fun_prop
@[fun_prop] theorem bitCRFn {b : α → Bool} (hx : Poly x) (hb : Poly b) :
    Poly (fun a => bitCR (x a) (b a)) := by
  unfold bitCR; fun_prop
@[fun_prop] theorem trimNFn (hx : Poly x) (hA : Poly A) : Poly (fun a => trimN (x a) (A a)) := by
  unfold trimN; fun_prop

@[fun_prop] theorem constWRFn {bs : α → List Bool} (hbs : Poly bs) (hx : Poly x) :
    Poly (fun a => constWR (bs a) (x a)) := by
  unfold constWR
  exact famRFn (g := fun a i => constR ((bs a).getD i false)) (by fun_prop) hx

@[fun_prop] theorem rangeAddFn (hx : Poly x) (hy : Poly y) :
    Poly (fun a => List.ofFn (fun t : Fin (x a) => y a + t.val)) :=
  ofFnFn (g := fun a t => y a + t) (by fun_prop) hx

section Cmp
variable {M w : α → ℕ} {la : α → List ℕ} {bs : α → List Bool} {c : α → Bool}

@[fun_prop] theorem eqCGRFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hbs : Poly bs)
    (hc : Poly c) : Poly (fun a => eqCGR (M a) (w a) (la a) (bs a) (c a)) := by
  unfold eqCGR; fun_prop
@[fun_prop] theorem ltCGRFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hbs : Poly bs)
    (hc : Poly c) : Poly (fun a => ltCGR (M a) (w a) (la a) (bs a) (c a)) := by
  unfold ltCGR; fun_prop
@[fun_prop] theorem gtCGRFn (hM : Poly M) (hw : Poly w) (hl : Poly la) (hbs : Poly bs)
    (hc : Poly c) : Poly (fun a => gtCGR (M a) (w a) (la a) (bs a) (c a)) := by
  unfold gtCGR; fun_prop

end Cmp

@[fun_prop] theorem iteWRFn (hx : Poly x) (hA : Poly A) (hB : Poly B) (hC : Poly C) :
    Poly (fun a => iteWR (x a) (A a) (B a) (C a)) := by
  unfold iteWR
  refine seqRFn (by fun_prop) (famRFn (g := fun a t => muxR 0 ((A a).2.length + t)
    ((A a).2.length + ((B a).2.length + t))) (by fun_prop) hx)

@[fun_prop] theorem ltWRFn (hx : Poly x) (hA : Poly A) (hB : Poly B) :
    Poly (fun a => ltWR (x a) (A a) (B a)) := by
  unfold ltWR
  have h1 := ofFnFn (g := fun a t => t) (by fun_prop) hx
  fun_prop
@[fun_prop] theorem eqWRFn (hx : Poly x) (hA : Poly A) (hB : Poly B) :
    Poly (fun a => eqWR (x a) (A a) (B a)) := by
  unfold eqWR
  have h1 := ofFnFn (g := fun a t => t) (by fun_prop) hx
  fun_prop

end

end Circ

namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakBits Circ

variable {α : Type} [Coded α] {x y z : α → ℕ}

@[fun_prop] theorem muxWRFn (hx : Poly x) (hy : Poly y) (hz : Poly z) :
    Poly (fun a => muxWR (x a) (y a) (z a)) := by
  unfold muxWR
  exact famRFn (g := fun a t => muxR 0 (y a + t) (y a + (z a + t))) (by fun_prop) hx

theorem allVRFn {g : α → ℕ → RC} (hg : Poly (fun q : α × ℕ => g q.1 q.2)) (hK : Poly x) :
    Poly (fun a => allVR (x a) (fun i => g a i.val)) := by
  unfold allVR; have := famRFn hg hK; fun_prop
theorem parVRFn {g : α → ℕ → RC} (hg : Poly (fun q : α × ℕ => g q.1 q.2)) (hK : Poly x) :
    Poly (fun a => parVR (x a) (fun i => g a i.val)) := by
  unfold parVR; have := famRFn hg hK; fun_prop
theorem anyVRFn {g : α → ℕ → RC} (hg : Poly (fun q : α × ℕ => g q.1 q.2)) (hK : Poly x) :
    Poly (fun a => anyVR (x a) (fun i => g a i.val)) := by
  unfold anyVR; have := famRFn hg hK; fun_prop

end WeakCirc
end Lemmata.PolyhedralPPAD
