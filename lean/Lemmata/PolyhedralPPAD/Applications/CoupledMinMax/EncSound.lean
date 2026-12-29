module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.Encode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Coupled min–max: end-to-end soundness of the encoded instances

Manuscript: `thm:minmax` (example parameters) and `thm:bounded`, composed with `thm:core`.

* `mmE_sound`, `mmB_sound`: for instance data whose source list lists `M` and whose encoded
  rows denote `bandRows R a q`, every solution of the encoded instance with rational witnesses
  decodes (from `MMSound` / `BMMSound`).
* `mmE_pay`, `mmE_grad`, `mmE_con`, `mmB_pay`, `mmB_grad`, `mmB_con`: exact semantics of the
  encoded instance data.
* `dim1_pos`, `dim2_pos`: the constructed instances have positive dimension.
* `enc1E_sound`, `enc1B_sound`, `enc2E_sound`, `enc2B_sound`: the same for the encoded instances
  `mmE1`, `mmB1`, `mmE2`, `mmB2` of any instance listed by `build1 l` / `hardB l`.
* `bDecE`, `bDecF`: the full `thm:bounded` decoders (compute `q = ⌈√d⌉`, rescale, decode), `Poly`.
* **`minmax_encoded`**: the composition with `minmax_core_sound` at one rational gap.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.MinMax

open Complexity (bv QEnt qval)
open Superstring.BitCode
open Asm OutF OutE PDBin

/-! ### Soundness from `MMSound` / `BMMSound` -/

section Generic

variable {n d : ℕ} {src : List ℕ} {Rr : List PRowE} {R : List (ARow (Fin n))}
  {M : Matching (Fin n)} {ρ : ℚ}

lemma mmE_pay (hd : d = n) (hsrc : SrcOK src M) (a : ℚ) (x y : Fin n → ℝ) :
    (mmE a d src Rr).pay x y = payoff (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M x y := by
  subst hd
  have := payG_val hsrc x y (invE (qbOf d))
  rw [qval_invE, bv_qbOf] at this
  exact this

lemma mmB_pay (hd : d = n) (hsrc : SrcOK src M) (a : ℚ) (x y : Fin n → ℝ) :
    (mmB a d src Rr).pay x y = bpayoff (⌈Real.sqrt n⌉₊ : ℝ) M x y := by
  subst hd
  have := bpayG_val hsrc (qbOf d) x y
  rw [bv_qbOf] at this
  exact this

lemma mmE_grad (hd : d = n) (hsrc : SrcOK src M) (a : ℚ) (x y : Fin n → ℝ) (i : Fin n) :
    (mmE a d src Rr).grad x y i = gradX (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M x y i ∧
    (mmE a d src Rr).grad x y (n + i) = gradY (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M x i := by
  subst hd
  have := gradG_val hsrc x y (invE (qbOf d)) i
  rw [qval_invE, bv_qbOf] at this
  exact this

lemma mmB_grad (hd : d = n) (hsrc : SrcOK src M) (a : ℚ) (x y : Fin n → ℝ) (i : Fin n) :
    (mmB a d src Rr).grad x y i = bgradX (⌈Real.sqrt n⌉₊ : ℝ) M x y i ∧
    (mmB a d src Rr).grad x y (n + i) = bgradY (⌈Real.sqrt n⌉₊ : ℝ) M x y i := by
  subst hd
  have := bgradG_val hsrc (qbOf d) x y i
  rw [bv_qbOf] at this
  exact this

/-- The encoded rows denote `bandRows R a q`. -/
def RowsOK (d : ℕ) (Rr : List PRowE) (R : List (ARow (Fin n))) (a : ℚ) : Prop :=
  ∀ qb : List Bool, bv qb ≠ 0 → ∀ x y : Fin n → ℝ,
    gE (bandE d Rr (wnOf a) (wdOf a) qb) x y = gOf (bandRows R (a : ℝ) (bv qb)) x y

lemma mmE_con {a : ℚ} (hR : RowsOK d Rr R a) (x y : Fin n → ℝ) :
    (mmE a d src Rr).con x y = gOf (bandRows R (a : ℝ) 1) x y := by
  have := hR [true] (by decide) x y
  show gE (bandE d Rr (wnOf a) (wdOf a) [true]) x y = _
  simpa using this

lemma mmB_con {a : ℚ} (hd : d = n) (hR : RowsOK d Rr R a) (hn : 0 < n) (x y : Fin n → ℝ) :
    (mmB a d src Rr).con x y = gOf (bandRows R (a : ℝ) (⌈Real.sqrt n⌉₊ : ℝ)) x y := by
  subst hd
  have hq : bv (qbOf d) ≠ 0 := by rw [bv_qbOf]; exact (ceil_sqrt_pos hn).ne'
  have := hR (qbOf d) hq x y
  rw [bv_qbOf] at this
  exact this

/-- **`thm:minmax` soundness of encoded instance data** (example parameters
`γ = 1/q`, `δ = a`, `ε = 4a²`). -/
theorem mmE_sound (hd : d = n) (hn : 0 < n) (hρ : 0 < ρ) (hsrc : SrcOK src M)
    (hR : RowsOK d Rr R (ρ / 128)) {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hs : MMSound R M ρ Sol dec) (xs ys : List QEnt)
    (h : (mmE (ρ / 128) d src Rr).Sol n (ptOf xs n) (ptOf ys n)) : Sol (dec xs) := by
  have hq : (0 : ℝ) < (⌈Real.sqrt n⌉₊ : ℝ) := by exact_mod_cast ceil_sqrt_pos hn
  have hq1 : (1 : ℝ) ≤ (⌈Real.sqrt n⌉₊ : ℝ) := by exact_mod_cast ceil_sqrt_pos hn
  have ha : (0 : ℝ) < (ρ : ℝ) / 128 := by
    have : (0 : ℝ) < ρ := by exact_mod_cast hρ
    positivity
  refine hs (1 / (⌈Real.sqrt n⌉₊ : ℝ)) ((ρ : ℝ) / 128) (by positivity) ha (by nlinarith) xs ys ?_
  have e1 : (fun u v => (mmE (ρ / 128) d src Rr).pay u v) = payoff (1 / (⌈Real.sqrt n⌉₊ : ℝ)) M :=
    funext fun u => funext fun v => mmE_pay hd hsrc _ u v
  have e2 : {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmE (ρ / 128) d src Rr).con p.1 p.2 ≤ 0} =
      {p | gOf (bandRows R ((ρ : ℝ) / 128) 1) p.1 p.2 ≤ 0} := by
    ext p; simp only [Set.mem_setOf_eq]; rw [mmE_con hR]; push_cast; rfl
  have e3 : ((mmE (ρ / 128) d src Rr).eps : ℝ) =
      4 * ((ρ : ℝ) / 128) * (1 / (⌈Real.sqrt n⌉₊ : ℝ)) * (⌈Real.sqrt n⌉₊ : ℝ) * ((ρ : ℝ) / 128) := by
    simp only [MMInst.eps, mmE, qval_qOfRat]; push_cast; field_simp
  have e4 : ((mmE (ρ / 128) d src Rr).del : ℝ) = (ρ : ℝ) / 128 := by
    simp only [MMInst.del, mmE, qval_qOfRat]; push_cast; ring
  have h' := h
  unfold MMInst.Sol at h'
  rw [e1, e2, e3, e4] at h'
  exact h'

/-- **`thm:bounded` soundness of encoded instance data** (`δ = a`, `ε = 2a²`): the minimizer's
witness rescaled by `qbOf d` decodes. -/
theorem mmB_sound (hd : d = n) (hn : 0 < n) (hsrc : SrcOK src M)
    (hR : RowsOK d Rr R (ρ / 128)) {Sol : List Bool → Prop} {dec : List QEnt → List Bool}
    (hs : BMMSound R M ρ Sol dec) (xs ys : List QEnt)
    (h : (mmB (ρ / 128) d src Rr).Sol n (ptOf xs n) (ptOf ys n)) :
    Sol (dec (scaleW (qbOf d) xs)) := by
  refine hs (qbOf d) (by rw [bv_qbOf, hd]) xs ys ?_
  have e1 : (fun u v => (mmB (ρ / 128) d src Rr).pay u v) = bpayoff (⌈Real.sqrt n⌉₊ : ℝ) M :=
    funext fun u => funext fun v => mmB_pay hd hsrc _ u v
  have e2 : {p : (Fin n → ℝ) × (Fin n → ℝ) | (mmB (ρ / 128) d src Rr).con p.1 p.2 ≤ 0} =
      {p | gOf (bandRows R ((ρ : ℝ) / 128) (⌈Real.sqrt n⌉₊ : ℝ)) p.1 p.2 ≤ 0} := by
    ext p; simp only [Set.mem_setOf_eq]; rw [mmB_con hd hR hn]; push_cast; rfl
  have e3 : ((mmB (ρ / 128) d src Rr).eps : ℝ) = 2 * ((ρ : ℝ) / 128) ^ 2 := by
    simp only [MMInst.eps, mmB, qval_qOfRat]; push_cast; ring
  have e4 : ((mmB (ρ / 128) d src Rr).del : ℝ) = (ρ : ℝ) / 128 := by
    simp only [MMInst.del, mmB, qval_qOfRat]; push_cast; ring
  have h' := h
  unfold MMInst.Sol at h'
  rw [e1, e2, e3, e4] at h'
  exact h'

end Generic

/-! ### The hard instances have positive dimension -/

attribute [local irreducible] Asm.QE in
/-- Class (1): `0 < d` (an edge exists: `locE` at a bit, a branch and a field element). -/
theorem dim1_pos (E : EndOfLine) (πE : Fin (instE E).H.ne ≃ Fin (instE E).H.ne)
    (πV : Fin (instE E).H.nv ≃ Fin (instE E).H.nv) : 0 < ((instE E).perm πE πV).H.ne := by
  have e : ((instE E).perm πE πV).H.ne = (instE E).H.ne := rfl
  have hL := (LG.graph E).hL
  rw [e]
  exact Fin.pos (locE E ⟨0, E.n_pos⟩ (⟨0, by omega⟩, fun _ => false, fun _ => false) 0)

attribute [local irreducible] Asm.QE in
/-- Class (2): `0 < d` (`locF` at a bit and a sign position). -/
theorem dim2_pos (E : EndOfLine) : 0 < (outF E).n := by
  have e : (outF E).n = (instF E).n := rfl
  obtain ⟨w⟩ := Fintype.card_pos_iff.1 (encE E).hV
  rw [e]
  exact Fin.pos (locF E ⟨0, E.n_pos⟩ w)

/-! ### The encoded instances of both classes, for an abstract instance -/

lemma srcOK1 {c : MICode} {A : MatchingInstance} (h : Agree1 c A) : SrcOK c.2.2.2.2.1 A.M :=
  ⟨h.len_src, h.src⟩

lemma srcOK2 {c : BCode} {A : FullInstance} (h : BAgree c A) : SrcOK c.2.2.2.1 A.M :=
  ⟨h.len_src, h.src⟩

lemma rowsOK1 {c : MICode} {A : MatchingInstance} (h : Agree1 c A) (a : ℚ) :
    RowsOK c.2.1 (rows1 c) (matchRows A.H) a := fun qb hq x y => by
  have := gE_rows1 h (wnOf a) (wdOf a) qb hq (wdOf_ne a) x y
  rwa [wq_of] at this

lemma rowsOK2 {c : BCode} {A : FullInstance} (h : BAgree c A) (a : ℚ) :
    RowsOK c.1 (rows2 c) (fullRows A) a := fun qb hq x y => by
  have := gE_rows2 h (wnOf a) (wdOf a) qb hq (wdOf_ne a) x y
  rwa [wq_of] at this

section Abstract

attribute [local irreducible] OutE.build1 PDBin.hardB rows1 rows2

variable {l : List Bool} {ρ : ℚ} {Sol : List Bool → Prop} {dec : List QEnt → List Bool}

/-- Class (1), `thm:minmax`: soundness of `mmE1` for any instance `A` that `build1 l` lists. -/
theorem enc1E_sound {A : MatchingInstance} (h : Agree1 (build1 l) A) (hn : 0 < A.H.ne)
    (hρ : 0 < ρ) (hs : MMSound (matchRows A.H) A.M ρ Sol dec) (xs ys : List QEnt)
    (hsol : (mmE1 (ρ / 128) l).Sol (mmE1 (ρ / 128) l).1 (ptOf xs (mmE1 (ρ / 128) l).1)
      (ptOf ys (mmE1 (ρ / 128) l).1)) : Sol (dec xs) := by
  have e : (mmE1 (ρ / 128) l).1 = A.H.ne := h.ne
  rw [e] at hsol
  exact mmE_sound h.ne hn hρ (srcOK1 h) (rowsOK1 h _) hs xs ys hsol

/-- Class (1), `thm:bounded`: soundness of `mmB1`. -/
theorem enc1B_sound {A : MatchingInstance} (h : Agree1 (build1 l) A) (hn : 0 < A.H.ne)
    (hs : BMMSound (matchRows A.H) A.M ρ Sol dec) (xs ys : List QEnt)
    (hsol : (mmB1 (ρ / 128) l).Sol (mmB1 (ρ / 128) l).1 (ptOf xs (mmB1 (ρ / 128) l).1)
      (ptOf ys (mmB1 (ρ / 128) l).1)) :
    Sol (dec (scaleW (qbOf (mmB1 (ρ / 128) l).1) xs)) := by
  have e : (mmB1 (ρ / 128) l).1 = A.H.ne := h.ne
  rw [e] at hsol
  exact mmB_sound h.ne hn (srcOK1 h) (rowsOK1 h _) hs xs ys hsol

/-- Class (2), `thm:minmax`: soundness of `mmE2` for any instance `A` that `hardB l` lists. -/
theorem enc2E_sound {A : FullInstance} (h : BAgree (hardB l) A) (hn : 0 < A.n)
    (hρ : 0 < ρ) (hs : MMSound (fullRows A) A.M ρ Sol dec) (xs ys : List QEnt)
    (hsol : (mmE2 (ρ / 128) l).Sol (mmE2 (ρ / 128) l).1 (ptOf xs (mmE2 (ρ / 128) l).1)
      (ptOf ys (mmE2 (ρ / 128) l).1)) : Sol (dec xs) := by
  have e : (mmE2 (ρ / 128) l).1 = A.n := h.n
  rw [e] at hsol
  exact mmE_sound h.n hn hρ (srcOK2 h) (rowsOK2 h _) hs xs ys hsol

/-- Class (2), `thm:bounded`: soundness of `mmB2`. -/
theorem enc2B_sound {A : FullInstance} (h : BAgree (hardB l) A) (hn : 0 < A.n)
    (hs : BMMSound (fullRows A) A.M ρ Sol dec) (xs ys : List QEnt)
    (hsol : (mmB2 (ρ / 128) l).Sol (mmB2 (ρ / 128) l).1 (ptOf xs (mmB2 (ρ / 128) l).1)
      (ptOf ys (mmB2 (ρ / 128) l).1)) :
    Sol (dec (scaleW (qbOf (mmB2 (ρ / 128) l).1) xs)) := by
  have e : (mmB2 (ρ / 128) l).1 = A.n := h.n
  rw [e] at hsol
  exact mmB_sound h.n hn (srcOK2 h) (rowsOK2 h _) hs xs ys hsol

end Abstract

/-! ### The full bounded-case decoders -/

/-- **Class (1) `thm:bounded` decoder**: rescale the minimizer's witness by the computed
`q = ⌈√d⌉` (`d` from `build1 l`), then decode with `uDecE`. -/
noncomputable def bDecE (p : List Bool × List QEnt) : List Bool :=
  uDecE (p.1, scaleW (qbOf (build1 p.1).2.1) p.2)

/-- **Class (2) `thm:bounded` decoder** (`d` from `hardB l`), then `uDecF`. -/
noncomputable def bDecF (p : List Bool × List QEnt) : List Bool :=
  uDecF (p.1, scaleW (qbOf (hardB p.1).1) p.2)

open Superstring.BitCode.Poly in
attribute [local irreducible] OutE.build1 PDBin.hardB in
theorem poly_bDecE : Poly bDecE := by
  obtain ⟨-, -, -, -, -, -, hb, -, hE, -, -⟩ := core_binary_complete
  have hq := poly_qbOf
  have hs := poly_scaleW
  unfold bDecE
  exact hE.comp (fst.pair (hs.comp ((hq.comp ((fst.comp snd).comp (hb.comp fst))).pair snd)))

open Superstring.BitCode.Poly in
attribute [local irreducible] OutE.build1 PDBin.hardB in
theorem poly_bDecF : Poly bDecF := by
  obtain ⟨-, -, -, -, -, -, -, hb, -, hF, -⟩ := core_binary_complete
  have hq := poly_qbOf
  have hs := poly_scaleW
  unfold bDecF
  exact hF.comp (fst.pair (hs.comp ((hq.comp (fst.comp (hb.comp fst))).pair snd)))

attribute [local irreducible] Asm.QE OutE.build1 PDBin.hardB rows1 rows2 in
/-- **End-to-end hardness of `thm:minmax` (example parameters) and `thm:bounded` for the
encoded LR-LocalMinMax-JC instances, both core classes, one rational gap.** There is
`ρ ∈ (0, 1] ∩ ℚ` (`a = ρ/128`) such that the four instance builders and the four decoders
(`uDecE`, `uDecF` for `thm:minmax`; `bDecE`, `bDecF`, which compute `q = ⌈√d⌉` and rescale,
for `thm:bounded`) are `Poly`, and for every End-of-Line instance `E` the dimension is
positive and every solution of the encoded instance (a local min–max equilibrium of the
circuit payoff on `{g ≤ 0}` with the instance's own `ε`, `δ`) whose points are given by
rational witnesses `xs`, `ys` decodes from the minimizer's witness `xs` to a solution of `E`. -/
theorem minmax_encoded : ∃ ρ : ℚ, 0 < ρ ∧ ρ ≤ 1 ∧
    Poly (mmE1 (ρ / 128)) ∧ Poly (mmB1 (ρ / 128)) ∧ Poly (mmE2 (ρ / 128)) ∧
    Poly (mmB2 (ρ / 128)) ∧ Poly uDecE ∧ Poly uDecF ∧ Poly bDecE ∧ Poly bDecF ∧
    ∀ E : EndOfLine,
      0 < (mmE1 (ρ / 128) E.encode).1 ∧ 0 < (mmB1 (ρ / 128) E.encode).1 ∧
      0 < (mmE2 (ρ / 128) E.encode).1 ∧ 0 < (mmB2 (ρ / 128) E.encode).1 ∧
      (∀ xs ys : List QEnt, (mmE1 (ρ / 128) E.encode).Sol (mmE1 (ρ / 128) E.encode).1
          (ptOf xs (mmE1 (ρ / 128) E.encode).1) (ptOf ys (mmE1 (ρ / 128) E.encode).1) →
        EOLSol E (uDecE (E.encode, xs))) ∧
      (∀ xs ys : List QEnt, (mmB1 (ρ / 128) E.encode).Sol (mmB1 (ρ / 128) E.encode).1
          (ptOf xs (mmB1 (ρ / 128) E.encode).1) (ptOf ys (mmB1 (ρ / 128) E.encode).1) →
        EOLSol E (bDecE (E.encode, xs))) ∧
      (∀ xs ys : List QEnt, (mmE2 (ρ / 128) E.encode).Sol (mmE2 (ρ / 128) E.encode).1
          (ptOf xs (mmE2 (ρ / 128) E.encode).1) (ptOf ys (mmE2 (ρ / 128) E.encode).1) →
        EOLSol E (uDecF (E.encode, xs))) ∧
      (∀ xs ys : List QEnt, (mmB2 (ρ / 128) E.encode).Sol (mmB2 (ρ / 128) E.encode).1
          (ptOf xs (mmB2 (ρ / 128) E.encode).1) (ptOf ys (mmB2 (ρ / 128) E.encode).1) →
        EOLSol E (bDecF (E.encode, xs))) := by
  obtain ⟨-, -, -, -, -, -, -, -, hE, hF, -⟩ := core_binary_complete
  obtain ⟨ρ, hρ, hρ1, h⟩ := minmax_core_sound
  refine ⟨ρ, hρ, hρ1, poly_mmE1 _, poly_mmB1 _, poly_mmE2 _, poly_mmB2 _, hE, hF, poly_bDecE,
    poly_bDecF, fun E => ?_⟩
  obtain ⟨⟨πE, πV, -, ha1, hs1, hb1⟩, ⟨-, ha2, hs2, hb2⟩⟩ := h E
  have hn1 := dim1_pos E πE πV
  have hn2 := dim2_pos E
  have e1 : (mmE1 (ρ / 128) E.encode).1 = ((instE E).perm πE πV).H.ne := ha1.ne
  have e1' : (mmB1 (ρ / 128) E.encode).1 = ((instE E).perm πE πV).H.ne := ha1.ne
  have e2 : (mmE2 (ρ / 128) E.encode).1 = (outF E).n := ha2.n
  have e2' : (mmB2 (ρ / 128) E.encode).1 = (outF E).n := ha2.n
  exact ⟨e1 ▸ hn1, e1' ▸ hn1, e2 ▸ hn2, e2' ▸ hn2,
    fun xs ys hsol => enc1E_sound ha1 hn1 hρ hs1 xs ys hsol,
    fun xs ys hsol => enc1B_sound ha1 hn1 hb1 xs ys hsol,
    fun xs ys hsol => enc2E_sound ha2 hn2 hρ hs2 xs ys hsol,
    fun xs ys hsol => enc2B_sound ha2 hn2 hb2 xs ys hsol⟩

end Lemmata.PolyhedralPPAD.MinMax
