module

public import Lemmata.PolyhedralPPAD.Complexity.WeakCircPE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform generation of the door circuit: the selection chain and `doorR` are `Poly`

* `evalFn` (a polynomial with unary values), **`poly_of_iterP`** (parametric `poly_of_iter`).
* Tag-free index bounds `RCV`: `RCV_self`, `bitSize_RCV`, `RCV.seqR`, `RCV.parR`. The bound is
  additive in the accumulator (unlike `bitSize_parR`).
* `chStep`, `chIt` (the chain over the suffixes of `List.range (n + 2)`, by recursion; the list
  recurrence holds only for `j < n + 2`), `chIt_eq`, `chainR_range`.
* `chStepFn`, **`chItFn`** (via `poly_of_iterP`, invariant: gates `≤ 2S(j+1)`, indices
  `≤ 4S(j+1)`, outputs `≤ S`), **`chainRFn`**, **`selStageRFn`**, **`doorRFn`**, **`poly_doorR`**.
-/

namespace Lemmata.PolyhedralPPAD
namespace WeakCirc

open Superstring.BitCode Superstring.BitCode.Poly WeakEOL WeakBits Circ

/-! ### Generic tools -/

/-- A polynomial with natural coefficients, on a unary argument, is `Poly`. -/
theorem evalFn (P : Polynomial ℕ) : Poly (fun x : ℕ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.add.comp (hp.pair hq)
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    have hpow : Poly (fun x : ℕ => x ^ k) := by
      induction k with
      | zero => simpa using (const 1 : Poly (fun _ : ℕ => (1 : ℕ)))
      | succ k ih =>
        simp only [pow_succ]
        exact Poly.mul.comp (ih.pair Poly.id)
    exact Poly.mul.comp ((const c).pair hpow)

/-- **Parametric `poly_of_iter`**: `F a (w + 1) = s (a, w, F a w)`, `F a 0` is `Poly`, and a `Poly`
cap `B (a, m)` bounds `bitSize (F a j) + j + 1` for `j ≤ m`. -/
theorem poly_of_iterP {α β : Type} [Coded α] [Coded β] {F : α → ℕ → β} {s : α × ℕ × β → β}
    (hs : Poly s) (hF : ∀ a w, F a (w + 1) = s (a, w, F a w)) (h0 : Poly (fun a => F a 0))
    {B : α × ℕ → ℕ} (hB : Poly B)
    (hb : ∀ a m j, j ≤ m → bitSize (F a j) + j + 1 ≤ B (a, m)) :
    Poly (fun p : α × ℕ => F p.1 p.2) := by
  let step : α × ℕ × β → α × ℕ × β := fun q => (q.1, q.2.1 + 1, s q)
  have hstep : Poly step := fst.pair ((Poly.succ.comp (fst.comp snd)).pair hs)
  have hit : ∀ a j, step^[j] (a, 0, F a 0) = (a, j, F a j) := by
    intro a j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp only [step, hF]
  have hc := (cappedIterate hstep).comp (snd.pair ((Poly.add.comp ((Poly.size.comp fst).pair hB)).pair
    (fst.pair ((const 0).pair (h0.comp fst)))))
  convert snd.comp (snd.comp hc) using 1
  funext p
  rcases p with ⟨a, m⟩
  simp only [Function.comp_apply]
  rw [iterate_cappedStep_eq step m _ (a, 0, F a 0) fun j _ hj => by
    rw [hit, bitSize_prod, bitSize_prod, bitSize_nat]; have := hb a m j hj; omega, hit]

/-! ### Tag-free index bounds -/

/-- A reference with tag and index at most `B`. -/
def refV (B : ℕ) (r : Ref) : Prop := r.1 ≤ B ∧ r.2 ≤ B
/-- Every gate type, reference tag and reference index at most `B`. -/
def RCV (B : ℕ) (R : RC) : Prop :=
  (∀ g ∈ R.1, g.1 ≤ B ∧ refV B g.2.1 ∧ refV B g.2.2) ∧ ∀ r ∈ R.2, refV B r

theorem RCV.mono {B B' : ℕ} {R : RC} (h : RCV B R) (hB : B ≤ B') : RCV B' R :=
  ⟨fun g hg => let ⟨a, ⟨b, c⟩, ⟨d, e⟩⟩ := h.1 g hg; ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
   fun r hr => let ⟨a, b⟩ := h.2 r hr; ⟨by omega, by omega⟩⟩

theorem RCV_self (R : RC) : RCV (bitSize R) R := by
  have e : bitSize R = bitSize R.1 + bitSize R.2 := bitSize_prod R.1 R.2
  refine ⟨fun g hg => ?_, fun r hr => ?_⟩
  · have := bitSize_mem hg
    rcases g with ⟨t, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [bitSize_prod, bitSize_nat] at this
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega
  · have := bitSize_mem hr
    rcases r with ⟨a1, a2⟩
    simp only [bitSize_prod, bitSize_nat] at this
    refine ⟨?_, ?_⟩ <;> dsimp only <;> omega

theorem bitSize_RCV {B : ℕ} {R : RC} (h : RCV B R) :
    bitSize R ≤ R.1.length * (5 * B + 6) + R.2.length * (2 * B + 3) + 2 := by
  have h1 := bitSize_list_le (c := 5 * B + 5) R.1 fun g hg => by
    obtain ⟨ht, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := h.1 g hg
    rcases g with ⟨t, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    simp only [bitSize_prod, bitSize_nat] at ht ha1 ha2 hb1 hb2 ⊢; omega
  have h2 := bitSize_list_le (c := 2 * B + 2) R.2 fun r hr => by
    obtain ⟨ha1, ha2⟩ := h.2 r hr
    rcases r with ⟨a1, a2⟩
    simp only [bitSize_prod, bitSize_nat] at ha1 ha2 ⊢; omega
  have : bitSize R = bitSize R.1 + bitSize R.2 := bitSize_prod R.1 R.2
  rw [show 5 * B + 5 + 1 = 5 * B + 6 by omega] at h1
  rw [show 2 * B + 2 + 1 = 2 * B + 3 by omega] at h2
  omega

lemma refV_rsub {B₁ B₂ : ℕ} (h2 : 2 ≤ B₁) {P : List Ref} (hP : ∀ r ∈ P, refV B₁ r) (s : ℕ)
    {r : Ref} (hr : refV B₂ r) : refV (max B₁ (s + B₂)) (rsub P s r) := by
  unfold rsub
  split_ifs with h0 h1
  · rw [List.getD_eq_getElem?_getD]
    cases hk : P[r.2]? with
    | none => exact ⟨le_max_of_le_left (by simpa using h2), Nat.zero_le _⟩
    | some q =>
      have := hP q (List.mem_of_getElem? hk)
      exact ⟨le_max_of_le_left this.1, le_max_of_le_left this.2⟩
  · exact ⟨le_max_of_le_left (by simp; omega), le_max_of_le_right (by have := hr.2; simp; omega)⟩
  · exact ⟨le_max_of_le_right (by have := hr.1; omega), le_max_of_le_right (by have := hr.2; omega)⟩

lemma refV_rsh {B : ℕ} (s : ℕ) {r : Ref} (hr : refV B r) : refV (s + B) (rsh s r) := by
  unfold rsh
  split_ifs
  · exact ⟨by have := hr.1; simp; omega, by have := hr.2; simp; omega⟩
  · exact ⟨by have := hr.1; omega, by have := hr.2; omega⟩

theorem RCV.seqR {B₁ B₂ : ℕ} {R₁ R₂ : RC} (h2 : 2 ≤ B₁) (h₁ : RCV B₁ R₁) (h₂ : RCV B₂ R₂) :
    RCV (max B₁ (R₁.1.length + B₂)) (seqR R₁ R₂) := by
  refine ⟨fun g hg => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact (h₁.mono (le_max_left _ _)).1 g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨ht, ha, hb⟩ := h₂.1 g' hg'
      exact ⟨le_max_of_le_right (by simp only [rgsub]; omega), refV_rsub h2 h₁.2 _ ha,
        refV_rsub h2 h₁.2 _ hb⟩
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact refV_rsub h2 h₁.2 _ (h₂.2 r' hr')

lemma refV_max_right {B s B₁ : ℕ} {r : Ref} (h : refV (s + B) r) : refV (max B₁ (s + B)) r :=
  ⟨le_max_of_le_right h.1, le_max_of_le_right h.2⟩

theorem RCV.parR {B₁ B₂ : ℕ} {R₁ R₂ : RC} (h₁ : RCV B₁ R₁) (h₂ : RCV B₂ R₂) :
    RCV (max B₁ (R₁.1.length + B₂)) (parR R₁ R₂) := by
  refine ⟨fun g hg => ?_, fun r hr => ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact (h₁.mono (le_max_left _ _)).1 g hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      obtain ⟨ht, ha, hb⟩ := h₂.1 g' hg'
      exact ⟨le_max_of_le_right (by simp only [rgsh]; omega), refV_max_right (refV_rsh _ ha),
        refV_max_right (refV_rsh _ hb)⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (h₁.mono (le_max_left _ _)).2 r hr
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
      exact refV_max_right (refV_rsh _ (h₂.2 r' hr'))

/-! ### The selection chain by recursion -/

/-- One step of the selection chain, on candidate `k` and the code `acc` of the rest. -/
def chStep (n N k : ℕ) (acc : RC) : RC :=
  seqR (parR (wireR [M1 n N + k % (n + 2)])
      (parR (seqR (wireR (List.range (width n N))) (RGR n N k)) acc))
    (muxWR (width n N) 1 (RGR n N k).2.length)

/-- The chain over the suffix of length `j` of `List.range (n + 2)`, by recursion on `j`. -/
def chIt (n N : ℕ) : ℕ → RC
  | 0 => wireR (List.range (width n N))
  | j + 1 => chStep n N (n + 1 - j) (chIt n N j)

lemma chainR_cons (n N k : ℕ) (l : List ℕ) : chainR n N (k :: l) = chStep n N k (chainR n N l) :=
  rfl

/-- Within range (`j ≤ n + 2`) `chIt` is the chain over the suffix of length `j`. -/
lemma chIt_eq (n N : ℕ) : ∀ j, j ≤ n + 2 →
    chIt n N j = chainR n N ((List.range j).map (· + (n + 2 - j)))
  | 0, _ => rfl
  | j + 1, hj => by
    rw [chIt, chIt_eq n N j (by omega), List.range_succ_eq_map, List.map_cons, List.map_map,
      chainR_cons]
    congr 2
    · omega
    · apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; omega

lemma chainR_range (n N : ℕ) : chainR n N (List.range (n + 2)) = chIt n N (n + 2) := by
  rw [chIt_eq n N (n + 2) le_rfl]; simp

theorem chStepFn : Poly (fun q : (ℕ × List Bool) × ℕ × RC =>
    chStep q.1.1 (NB q.1.2) (q.1.1 + 1 - q.2.1) q.2.2) := by
  unfold chStep
  have hR : Poly (fun q : (ℕ × List Bool) × ℕ × RC => RGR q.1.1 (NB q.1.2) (q.1.1 + 1 - q.2.1)) :=
    RGRFn (by fun_prop) (by fun_prop) (by fun_prop)
  have hl : Poly (fun q : (ℕ × List Bool) × ℕ × RC =>
      (RGR q.1.1 (NB q.1.2) (q.1.1 + 1 - q.2.1)).2.length) := Poly.length.comp (snd.comp hR)
  fun_prop

/-- **The chain iterate is `Poly`** in unary `n`, binary `N` and unary length `j`. -/
theorem chItFn : Poly (fun p : (ℕ × List Bool) × ℕ => chIt p.1.1 (NB p.1.2) p.2) := by
  -- the three pieces of a step, as functions of `(a, k)`
  have hX : Poly (fun q : (ℕ × List Bool) × ℕ => wireR [M1 q.1.1 (NB q.1.2) + q.2 % (q.1.1 + 2)]) := by
    fun_prop
  have hR : Poly (fun q : (ℕ × List Bool) × ℕ => RGR q.1.1 (NB q.1.2) q.2) :=
    RGRFn (by fun_prop) (by fun_prop) (by fun_prop)
  have hY : Poly (fun q : (ℕ × List Bool) × ℕ =>
      seqR (wireR (List.range (width q.1.1 (NB q.1.2)))) (RGR q.1.1 (NB q.1.2) q.2)) := by fun_prop
  have hZ : Poly (fun q : (ℕ × List Bool) × ℕ =>
      muxWR (width q.1.1 (NB q.1.2)) 1 (RGR q.1.1 (NB q.1.2) q.2).2.length) :=
    muxWRFn (by fun_prop) (by fun_prop) (Poly.length.comp (snd.comp hR))
  obtain ⟨P1, hP1⟩ := Poly.output_size hX
  obtain ⟨P2, hP2⟩ := Poly.output_size hY
  obtain ⟨P3, hP3⟩ := Poly.output_size hZ
  have h0 : Poly (fun a : ℕ × List Bool => chIt a.1 (NB a.2) 0) := by
    show Poly (fun a : ℕ × List Bool => wireR (List.range (width a.1 (NB a.2)))); fun_prop
  -- `S a` bounds the pieces and the start
  let S : ℕ × List Bool → ℕ := fun a =>
    (P1 + P2 + P3).eval (2 * bitSize a + 2) + bitSize (chIt a.1 (NB a.2) 0) + 2
  have hS : Poly S := by
    have e := evalFn (P1 + P2 + P3)
    have hs1 : Poly (fun a : ℕ × List Bool => bitSize a) := Poly.size
    have hs2 : Poly (fun a : ℕ × List Bool => bitSize (chIt a.1 (NB a.2) 0)) := Poly.size.comp h0
    have hs3 : Poly (fun a : ℕ × List Bool => (P1 + P2 + P3).eval (2 * bitSize a + 2)) :=
      e.comp (show Poly (fun a : ℕ × List Bool => 2 * bitSize a + 2) by fun_prop)
    fun_prop
  -- piece bounds for `k ≤ n + 1`
  have piece : ∀ (a : ℕ × List Bool) (k : ℕ), k ≤ a.1 + 1 →
      bitSize (wireR [M1 a.1 (NB a.2) + k % (a.1 + 2)]) ≤ S a ∧
      bitSize (seqR (wireR (List.range (width a.1 (NB a.2)))) (RGR a.1 (NB a.2) k)) ≤ S a ∧
      bitSize (muxWR (width a.1 (NB a.2)) 1 (RGR a.1 (NB a.2) k).2.length) ≤ S a := by
    intro a k hk
    have hsz : bitSize (a, k) ≤ 2 * bitSize a + 2 := by
      rcases a with ⟨n, l⟩
      simp only [bitSize_prod, bitSize_nat] at hk ⊢; omega
    have m1 := eval_mono_nat P1 hsz
    have m2 := eval_mono_nat P2 hsz
    have m3 := eval_mono_nat P3 hsz
    have c1 := hP1 (a, k); have c2 := hP2 (a, k); have c3 := hP3 (a, k)
    dsimp only at m1 m2 m3 c1 c2 c3
    simp only [S, Polynomial.eval_add]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have lenB : ∀ R : RC, R.1.length ≤ bitSize R ∧ R.2.length ≤ bitSize R := fun R => by
    have := length_le_bitSize' R.1; have := length_le_bitSize' R.2
    have : bitSize R = bitSize R.1 + bitSize R.2 := bitSize_prod R.1 R.2
    omega
  have hS2 : ∀ a, 2 ≤ S a := fun a => by simp only [S]; omega
  -- the additive invariant
  have inv : ∀ (a : ℕ × List Bool) (j : ℕ), RCV (4 * S a * (j + 1)) (chIt a.1 (NB a.2) j) ∧
      (chIt a.1 (NB a.2) j).1.length ≤ 2 * S a * (j + 1) ∧ (chIt a.1 (NB a.2) j).2.length ≤ S a := by
    intro a j
    induction j with
    | zero =>
      have h := lenB (chIt a.1 (NB a.2) 0)
      have hS0 : bitSize (chIt a.1 (NB a.2) 0) ≤ S a := by simp only [S]; omega
      exact ⟨(RCV_self _).mono (by omega), by omega, by omega⟩
    | succ j ih =>
      obtain ⟨hA, hA1, hA2⟩ := ih
      obtain ⟨b1, b2, b3⟩ := piece a (a.1 + 1 - j) (by omega)
      set X := wireR [M1 a.1 (NB a.2) + (a.1 + 1 - j) % (a.1 + 2)]
      set Y := seqR (wireR (List.range (width a.1 (NB a.2)))) (RGR a.1 (NB a.2) (a.1 + 1 - j))
      set Z := muxWR (width a.1 (NB a.2)) 1 (RGR a.1 (NB a.2) (a.1 + 1 - j)).2.length
      set A := chIt a.1 (NB a.2) j
      have e : chIt a.1 (NB a.2) (j + 1) = seqR (parR X (parR Y A)) Z := rfl
      rw [e]
      have lX0 : X.1.length = 0 := rfl
      have lX := lenB X; have lY := lenB Y; have lZ := lenB Z
      generalize hV : 4 * S a * (j + 1) = V at hA
      generalize hG : 2 * S a * (j + 1) = G at hA1
      have hV' : 4 * S a * (j + 1 + 1) = V + 4 * S a := by rw [← hV]; ring
      have hG' : 2 * S a * (j + 1 + 1) = G + 2 * S a := by rw [← hG]; ring
      have hVG : G ≤ V := by rw [← hV, ← hG]; nlinarith
      rw [hV', hG']
      have h1 := RCV.parR ((RCV_self Y).mono b2) hA
      have h2 := RCV.parR ((RCV_self X).mono b1) h1
      have := hS2 a
      have h3 := RCV.seqR (by omega) h2 ((RCV_self Z).mono b3)
      simp only [length_parR_1] at h3
      refine ⟨h3.mono (by omega), ?_, ?_⟩
      · simp only [length_seqR_1, length_parR_1]; omega
      · simp only [length_seqR_2]; omega
  refine poly_of_iterP chStepFn (fun a w => rfl) h0
    (B := fun p => 2 * S p.1 * (p.2 + 1) * (20 * S p.1 * (p.2 + 1) + 6) +
      S p.1 * (8 * S p.1 * (p.2 + 1) + 3) + 2 + p.2 + 1)
    (by have := hS.comp (fst : Poly (Prod.fst : (ℕ × List Bool) × ℕ → ℕ × List Bool)); fun_prop)
    fun a m j hj => ?_
  obtain ⟨hA, hA1, hA2⟩ := inv a j
  have hb := bitSize_RCV hA
  have t1 : S a * (j + 1) ≤ S a * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  have t2 : (chIt a.1 (NB a.2) j).1.length * (5 * (4 * S a * (j + 1)) + 6) ≤
      2 * S a * (m + 1) * (20 * S a * (m + 1) + 6) := by
    apply Nat.mul_le_mul
    · nlinarith
    · nlinarith
  have t3 : (chIt a.1 (NB a.2) j).2.length * (2 * (4 * S a * (j + 1)) + 3) ≤
      S a * (8 * S a * (m + 1) + 3) := by
    apply Nat.mul_le_mul hA2; nlinarith
  dsimp only
  omega

/-- **The selection chain is `Poly`** in unary `n`, binary `N`. -/
@[fun_prop] theorem chainRFn {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool}
    (hn : Poly n) (hb : Poly nb) :
    Poly (fun a => chainR (n a) (NB (nb a)) (List.range (n a + 2))) := by
  simp only [chainR_range]
  exact chItFn.comp (show Poly (fun a => ((n a, nb a), n a + 2)) by fun_prop)

/-- **The selection stage is `Poly`.** -/
@[fun_prop] theorem selStageRFn {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool}
    (hn : Poly n) (hb : Poly nb) : Poly (fun a => selStageR (n a) (NB (nb a))) := by
  unfold selStageR
  have hc := chainRFn hn hb
  have hl : Poly (fun a => (chainR (n a) (NB (nb a)) (List.range (n a + 2))).2.length) :=
    Poly.length.comp (snd.comp hc)
  fun_prop

/-- **The door-circuit code is `Poly`** in unary `n`, binary `N`, the colour code and the sign. -/
theorem doorRFn {α : Type} [Coded α] {n : α → ℕ} {nb : α → List Bool} {Rc : α → RC} {sb : α → Bool}
    (hn : Poly n) (hb : Poly nb) (hR : Poly Rc) (hs : Poly sb) :
    Poly (fun a => doorR (n a) (NB (nb a)) (Rc a) (sb a)) := by
  simp only [doorR_eq]
  have h1 := outStageRFn hn hb
  have h2 := colStageRFn hn hb hR
  have h3 := candStageRFn (sb := sb) hn hb hs
  have h4 := selStageRFn hn hb
  fun_prop

/-- **The door circuit is generated in polynomial time**: `doorR n N Rc sb` from unary `n`, the
binary digits of `N`, the colour code `Rc` and the sign bit `sb`. -/
theorem poly_doorR : Poly (fun p : ℕ × List Bool × RC × Bool => doorR p.1 (Complexity.bv p.2.1) p.2.2.1 p.2.2.2) := by
  simp only [← NB_eq]
  exact doorRFn (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end WeakCirc
end Lemmata.PolyhedralPPAD
