module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.CutCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The integer central-cut run on binary codes

Manuscript: Appendix `app:algorithms` and the running-time clause of `thm:perfupper`.

* `zRun_bits`: the stored integers of the run satisfy `|X_i| ≤ (Σ|X₀| + Rₙ)·11^k` and
  `|M_ij| ≤ Rₙ·11^k` (from `qRun_bits` through `zRun_eq`).
* `cRunF Gc`: one cut on codes with a code oracle `Gc` (instance data `I` carried along);
  `cRunF_rep`: its iterates represent `zRun`; `cRunF_norm`: after one step every stored word is
  normalized, so its width is the bit size of its value.
* `runC Gc`: the run with the cap `capC` on the workspace (`cappedStep`); **`poly_runC`**: for a
  `Poly` oracle it is a `Poly` program in `(k, I, P, X₀, M₀)` with `k` in unary;
  **`runC_rep`**: on valid inputs the cap is never reached, so `runC` represents `zRun k`.
-/

namespace Lemmata.PolyhedralPPAD.Performative

open Module
open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open Circ (normB bv_normB length_normB poly_normB)

/-! ### Integer sizes along the run -/

section Bits

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {ι : Type*} [Fintype ι]

/-- **Stored integers of the integer run.** -/
theorem zRun_bits [DecidableEq ι] (b : OrthonormalBasis ι ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : Fintype.card ι = finrank ℝ W) {n m T₀ : ℕ} (hT : 1 ≤ T₀) {Γn : ℤ} {Γd : ℕ}
    (hΓ : 0 < Γd) {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hγ : (((Γn : ℚ) / Γd : ℚ) : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ T₀ + (Fintype.card ι : ℝ) ^ 2 / 2 ^ n ≤ δ) (G : (ι → ℤ) → ι → ℤ)
    (X₀ : ι → ℤ) {Rn : ℤ} (hR : 0 ≤ Rn) (hδr : δ ≤ r / 8) (hδR : δ ≤ (Rn : ℝ) / 2 ^ n)
    (k : ℕ) :
    (∀ i, |(zRun T₀ Γn Γd G X₀ Rn (k + 1)).1 i| ≤ (∑ i, |X₀ i| + Rn) * 11 ^ (k + 1)) ∧
    (∀ i j, |(zRun T₀ Γn Γd G X₀ Rn (k + 1)).2 i j| ≤ Rn * 11 ^ (k + 1)) := by
  have hGm : ∀ x i, ∃ z : ℤ, zOracle n m G x i * 2 ^ m = z :=
    fun x i => ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hRn : ∃ z : ℤ, (Rn : ℚ) / 2 ^ n * 2 ^ n = z := ⟨Rn, div_mul_cancel₀ _ (by positivity)⟩
  have hR' : (0 : ℝ) ≤ (((Rn : ℚ) / 2 ^ n : ℚ) : ℝ) := by push_cast; positivity
  have hδR' : δ ≤ (((Rn : ℚ) / 2 ^ n : ℚ) : ℝ) := by push_cast; exact hδR
  obtain ⟨h1, h2⟩ := qRun_bits b hd hcard hT hr hδ hγ hacc hGm (fun i => (X₀ i : ℚ) / 2 ^ n)
    hRn hR' hδr hδR' k
  rw [← zRun_eq n m T₀ Γn hΓ G X₀ Rn (k + 1)] at h1 h2
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hx : 2 ^ n * ‖toW b (fun i => (X₀ i : ℚ) / 2 ^ n)‖ ≤ ∑ i, |(X₀ i : ℝ)| := by
    have := norm_toW_le b (fun i => (X₀ i : ℚ) / 2 ^ n)
    calc 2 ^ n * ‖toW b (fun i => (X₀ i : ℚ) / 2 ^ n)‖
        ≤ 2 ^ n * ∑ i, |((((X₀ i : ℚ) / 2 ^ n : ℚ)) : ℝ)| := by gcongr
      _ = ∑ i, |(X₀ i : ℝ)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          push_cast
          rw [abs_div, abs_of_pos h2n]; field_simp
  have h11 : (1 : ℝ) ≤ 11 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hsum : (0 : ℝ) ≤ ∑ i, |(X₀ i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hRr : (0 : ℝ) ≤ Rn := by exact_mod_cast hR
  constructor
  · intro i
    obtain ⟨z, hz, hb⟩ := h1 i
    have he : (zRun T₀ Γn Γd G X₀ Rn (k + 1)).1 i = z := by
      have : ((zRun T₀ Γn Γd G X₀ Rn (k + 1)).1 i : ℚ) / 2 ^ n = z / 2 ^ n := hz
      have h2q : (2 : ℚ) ^ n ≠ 0 := by positivity
      exact_mod_cast (div_left_inj' h2q).1 this
    rw [he]
    have : |(z : ℝ)| ≤ (∑ i, |(X₀ i : ℝ)| + Rn) * 11 ^ (k + 1) := by
      refine hb.trans ?_
      push_cast at hx ⊢
      rw [mul_add]
      have : 2 ^ n * ((Rn : ℝ) / 2 ^ n * 11 ^ (k + 1)) = Rn * 11 ^ (k + 1) := by field_simp
      rw [this]; nlinarith
    exact_mod_cast (by push_cast; exact this : ((|z| : ℤ) : ℝ) ≤ (((∑ i, |X₀ i| + Rn) * 11 ^ (k + 1)
      : ℤ) : ℝ))
  · intro i j
    obtain ⟨z, hz, hb⟩ := h2 i j
    have he : (zRun T₀ Γn Γd G X₀ Rn (k + 1)).2 i j = z := by
      have : ((zRun T₀ Γn Γd G X₀ Rn (k + 1)).2 i j : ℚ) / 2 ^ n = z / 2 ^ n := hz
      have h2q : (2 : ℚ) ^ n ≠ 0 := by positivity
      exact_mod_cast (div_left_inj' h2q).1 this
    rw [he]
    have : |(z : ℝ)| ≤ Rn * 11 ^ (k + 1) := by
      refine hb.trans (le_of_eq ?_)
      push_cast; field_simp
    exact_mod_cast this

end Bits

/-! ### The run on codes -/

/-- Parameters `(T₀, Γₙ, Γ_d)` of the cut. -/
abbrev CutPar := ℕ × Word × List Bool
/-- Center and matrix codes. -/
abbrev CState := List Word × List (List Word)

variable {β : Type} [Coded β]

/-- One cut on codes; the oracle `Gc` sees the instance data and the center. -/
def cRunF (Gc : β × List Word → List Word) (s : β × CutPar × CState) : β × CutPar × CState :=
  (s.1, s.2.1, cStep s.2.1.1 s.2.1.2.1 s.2.1.2.2 s.2.2.1 s.2.2.2 (Gc (s.1, s.2.2.1)))

omit [Coded β] in
lemma iterate_cRunF (Gc : β × List Word → List Word) (I : β) (P : CutPar) (S : CState) (j : ℕ) :
    ∃ S' : CState, (cRunF Gc)^[j] (I, P, S) = (I, P, S') := by
  induction j with
  | zero => exact ⟨S, rfl⟩
  | succ j ih =>
    obtain ⟨S', h⟩ := ih
    exact ⟨_, by rw [Function.iterate_succ_apply', h]; rfl⟩

section Rep

variable {d : ℕ}

omit [Coded β] in
/-- **The iterates of `cRunF` represent the integer run.** -/
theorem cRunF_rep [DecidableEq (Fin d)] (Gc : β × List Word → List Word) (I : β) (P : CutPar)
    {G : (Fin d → ℤ) → Fin d → ℤ} (hG : ∀ X v, RepV X v → RepV (Gc (I, X)) (G v))
    {X₀ : Fin d → ℤ} {Rn : ℤ} {S : CState} (hX : RepV S.1 X₀)
    (hM : RepM S.2 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn 0).2) (j : ℕ) :
    ((cRunF Gc)^[j] (I, P, S)).1 = I ∧ ((cRunF Gc)^[j] (I, P, S)).2.1 = P ∧
    RepV ((cRunF Gc)^[j] (I, P, S)).2.2.1 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn j).1 ∧
    RepM ((cRunF Gc)^[j] (I, P, S)).2.2.2 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn j).2 := by
  induction j with
  | zero => exact ⟨rfl, rfl, hX, hM⟩
  | succ j ih =>
    obtain ⟨S', hS'⟩ := iterate_cRunF Gc I P S j
    rw [hS'] at ih
    obtain ⟨-, -, h1, h2⟩ := ih
    rw [Function.iterate_succ_apply', hS']
    have hg := hG _ _ h1
    have := cStep_rep (T₀ := P.1) (Γn := P.2.1) (Γd := P.2.2) h1 h2 hg
    exact ⟨rfl, rfl, this.1, this.2⟩

end Rep

/-! ### Normal forms and sizes -/

/-- A word with no spare digits. -/
def NormW (x : Word) : Prop := width x = Nat.size (val x).natAbs

lemma normW_wnorm (x : Word) : NormW (wnorm x) := by
  rw [NormW, width_wnorm, val_wnorm]

/-- Every word of the state is normalized. -/
def NormS (S : CState) : Prop := (∀ x ∈ S.1, NormW x) ∧ ∀ r ∈ S.2, ∀ x ∈ r, NormW x

lemma normS_cStep (T₀ : ℕ) (Γn : Word) (Γd : List Bool) (X : List Word) (M : List (List Word))
    (g : List Word) : NormS (cStep T₀ Γn Γd X M g) := by
  constructor
  · intro x hx
    simp only [cStep, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact normW_wnorm _
  · intro r hr x hx
    simp only [cStep, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact normW_wnorm _

omit [Coded β] in
theorem cRunF_norm (Gc : β × List Word → List Word) (I : β) (P : CutPar) (S : CState) (j : ℕ) :
    NormS ((cRunF Gc)^[j + 1] (I, P, S)).2.2 := by
  obtain ⟨S', hS'⟩ := iterate_cRunF Gc I P S j
  rw [Function.iterate_succ_apply', hS']
  exact normS_cStep _ _ _ _ _ _

lemma bitSize_list_le {α : Type} [Coded α] (l : List α) (c : ℕ) (h : ∀ x ∈ l, bitSize x ≤ c) :
    bitSize l ≤ l.length * (c + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [bitSize_cons, List.length_cons]
    nlinarith

lemma bitSize_word_le {x : Word} {w : ℕ} (hx : NormW x) (hw : Nat.size (val x).natAbs ≤ w) :
    bitSize x ≤ 4 * w + 2 := by
  have := (width_size x).2
  rw [hx] at this; omega

/-- Workspace bound for a state with `d` entries per row, entries of bit size `≤ w`. -/
def stBound (d w : ℕ) : ℕ := (d * (4 * w + 3) + 1) + (d * (d * (4 * w + 3) + 2) + 1)

theorem bitSize_state_le {d w : ℕ} {S : CState} (hN : NormS S) (h1 : S.1.length = d)
    (h2 : S.2.length = d) (h3 : ∀ r ∈ S.2, r.length = d)
    (hX : ∀ x ∈ S.1, Nat.size (val x).natAbs ≤ w)
    (hM : ∀ r ∈ S.2, ∀ x ∈ r, Nat.size (val x).natAbs ≤ w) : bitSize S ≤ stBound d w := by
  rw [← Prod.eta S, bitSize_prod]
  have hx := bitSize_list_le S.1 (4 * w + 2) fun x hx => bitSize_word_le (hN.1 x hx) (hX x hx)
  have hr : ∀ r ∈ S.2, bitSize r ≤ d * (4 * w + 3) + 1 := by
    intro r hr
    have := bitSize_list_le r (4 * w + 2) fun x hx => bitSize_word_le (hN.2 r hr x hx)
      (hM r hr x hx)
    rw [h3 r hr] at this; exact this
  have hm := bitSize_list_le S.2 (d * (4 * w + 3) + 1) hr
  rw [h1, show 4 * w + 2 + 1 = 4 * w + 3 from rfl] at hx
  rw [h2, show d * (4 * w + 3) + 1 + 1 = d * (4 * w + 3) + 2 from rfl] at hm
  unfold stBound; omega

/-! ### The capped run -/

/-- `Σ|X₀ᵢ| + |M₀₀|` on codes, as a binary natural. -/
def cMass (X : List Word) (M : List (List Word)) : List Bool :=
  lowBits (wadd (wsumR X.length (fun i => wabs (vAt X i))) (wabs (mAt M 0 0)))

/-- The workspace cap after `k` steps: the instance and parameter codes and `stBound` with
entries of at most `size(Σ|X₀| + Rₙ) + 4k` bits. -/
def capC (k : ℕ) (I : β) (P : CutPar) (S : CState) : ℕ :=
  bitSize I + bitSize P + stBound S.1.length ((normB (cMass S.1 S.2)).length + 4 * k)

/-- **The run on codes**: `k` capped steps from `(I, P, S)`. -/
def runC (Gc : β × List Word → List Word) (q : ℕ × β × CutPar × CState) : CState :=
  ((cappedStep (cRunF Gc))^[q.1] (capC q.1 q.2.1 q.2.2.1 q.2.2.2, q.2)).2.2.2

section Poly

theorem poly_cRunF {Gc : β × List Word → List Word} (hGc : Poly Gc) : Poly (cRunF Gc) := by
  unfold cRunF
  have hi : Poly (fun s : β × CutPar × CState => ((s.2.1, (s.2.2, Gc (s.1, s.2.2.1))) : CutIn)) := by
    have := hGc; fun_prop
  have h := poly_cStep.comp hi
  have h2 : Poly (fun s : β × CutPar × CState => s.2.1) := by fun_prop
  exact Poly.fst.pair (h2.pair h)

theorem poly_cMass : Poly (fun S : CState => cMass S.1 S.2) := by
  unfold cMass
  have h : Poly (fun S : CState => wsumR S.1.length (fun i => wabs (vAt S.1 i))) :=
    poly_wsumR (by fun_prop) (by fun_prop)
  fun_prop

attribute [local irreducible] cMass in
theorem poly_capC : Poly (fun q : ℕ × β × CutPar × CState =>
    capC q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold capC
  have hs : Poly (fun p : ℕ × ℕ => stBound p.1 p.2) := by unfold stBound; fun_prop
  have hS : Poly (fun q : ℕ × β × CutPar × CState => q.2.2.2) := by fun_prop
  have hm := poly_cMass.comp hS
  have hw : Poly (fun q : ℕ × β × CutPar × CState =>
      (normB (cMass q.2.2.2.1 q.2.2.2.2)).length + 4 * q.1) := by
    have h4 : Poly (fun q : ℕ × β × CutPar × CState => 4 * q.1) := by fun_prop
    have h5 := Poly.add.comp ((Poly.length.comp (poly_normB.comp hm)).pair h4)
    exact h5
  have hd : Poly (fun q : ℕ × β × CutPar × CState => q.2.2.2.1.length) := by fun_prop
  have hb := hs.comp (hd.pair hw)
  have h1 : Poly (fun q : ℕ × β × CutPar × CState => bitSize q.2.1 + bitSize q.2.2.1) := by
    fun_prop
  exact Poly.add.comp (h1.pair hb)

/-- **The capped run is a polynomial-time program** (`k` in unary). -/
theorem poly_runC {Gc : β × List Word → List Word} (hGc : Poly Gc) : Poly (runC Gc) := by
  unfold runC
  have h := (cappedIterate (poly_cRunF hGc)).comp (fst.pair (poly_capC.pair snd))
  exact (snd.comp (snd.comp h))

end Poly

/-! ### Correctness of the capped run -/

section Main

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ}

lemma size_le_of_abs_le {z : ℤ} {A : ℕ} {s j : ℕ} (hA : A < 2 ^ s)
    (hz : |z| ≤ (A : ℤ) * 11 ^ j) : Nat.size z.natAbs ≤ s + 4 * j := by
  rw [Nat.size_le]
  have h1 : z.natAbs ≤ A * 11 ^ j := by
    have : ((z.natAbs : ℕ) : ℤ) ≤ ((A * 11 ^ j : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hz
    exact_mod_cast this
  calc z.natAbs ≤ A * 11 ^ j := h1
    _ < 2 ^ s * 16 ^ j := by
        have : 11 ^ j ≤ 16 ^ j := Nat.pow_le_pow_left (by norm_num) j
        have h16 : 0 < 16 ^ j := by positivity
        calc A * 11 ^ j ≤ A * 16 ^ j := Nat.mul_le_mul_left _ this
          _ < 2 ^ s * 16 ^ j := Nat.mul_lt_mul_of_pos_right hA h16
    _ = 2 ^ (s + 4 * j) := by rw [pow_add, pow_mul]; norm_num

lemma vAt_of_mem {X : List Word} {x : Word} (hx : x ∈ X) : ∃ i < X.length, vAt X i = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨i, hi, by simp [vAt, hi]⟩

lemma repV_bound {X : List Word} {v : Fin d → ℤ} (h : RepV X v) {B : ℤ}
    (hb : ∀ i, |v i| ≤ B) : ∀ x ∈ X, |val x| ≤ B := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := vAt_of_mem hx
  rw [h.1] at hi
  have := h.2 ⟨i, hi⟩
  simp only at this
  rw [this]; exact hb _

lemma repM_bound {M : List (List Word)} {A : Fin d → Fin d → ℤ} (h : RepM M A) {B : ℤ}
    (hb : ∀ i j, |A i j| ≤ B) : ∀ r ∈ M, ∀ x ∈ r, |val x| ≤ B := by
  intro r hr x hx
  obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.1 hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hi' : i < d := h.1 ▸ hi
  have hrl : r.length = d := h.2.1 r hr
  have hj' : j < d := hrl ▸ hj
  have := h.2.2 ⟨i, hi'⟩ ⟨j, hj'⟩
  simp only [mAt] at this
  rw [List.getD_eq_getElem _ _ hi, hri, List.getD_eq_getElem _ _ hj] at this
  rw [this]; exact hb _ _

lemma val_cMass {X : List Word} {M : List (List Word)} {X₀ : Fin d → ℤ} {Rn : ℤ} (hX : RepV X X₀)
    (hM : val (mAt M 0 0) = Rn) :
    (bv (cMass X M) : ℤ) = ∑ i, |X₀ i| + |Rn| := by
  have hv : val (wadd (wsumR X.length (fun i => wabs (vAt X i))) (wabs (mAt M 0 0))) =
      ∑ i, |X₀ i| + |Rn| := by
    rw [val_add, val_wsumR, hX.1, val_wabs, hM]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [val_wabs, hX.2 i]
  unfold cMass
  rw [lowBits_ok _ (by rw [hv]; positivity), hv]

set_option linter.unusedSectionVars false in
/-- **The capped run on codes represents the integer run** for `k` steps: on valid inputs the
workspace cap `capC` is never reached. -/
theorem runC_rep [DecidableEq (Fin d)] (b : OrthonormalBasis (Fin d) ℝ W) (hd : 0 < finrank ℝ W)
    (hcard : d = finrank ℝ W) {n : ℕ} (P : CutPar) (hT : 1 ≤ P.1) (hΓ : 0 < bv P.2.2)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (hγ : (((val P.2.1 : ℚ) / bv P.2.2 : ℚ) : ℝ) = 1 + 4 * δ / r)
    (hacc : 28 / 2 ^ P.1 + (d : ℝ) ^ 2 / 2 ^ n ≤ δ)
    (Gc : β × List Word → List Word) (I : β) {G : (Fin d → ℤ) → Fin d → ℤ}
    (hG : ∀ X v, RepV X v → RepV (Gc (I, X)) (G v)) {X₀ : Fin d → ℤ} {Rn : ℤ} (hR : 0 ≤ Rn)
    (hδr : δ ≤ r / 8) (hδR : δ ≤ (Rn : ℝ) / 2 ^ n) (S : CState) (hX : RepV S.1 X₀)
    (hM : RepM S.2 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn 0).2) (k : ℕ) :
    RepV (runC Gc (k, I, P, S)).1 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn k).1 ∧
    RepM (runC Gc (k, I, P, S)).2 (zRun P.1 (val P.2.1) (bv P.2.2) G X₀ Rn k).2 := by
  have hd0 : 0 < d := hcard ▸ hd
  have hcard' : Fintype.card (Fin d) = finrank ℝ W := by rw [Fintype.card_fin]; exact hcard
  have hacc' : 28 / 2 ^ P.1 + (Fintype.card (Fin d) : ℝ) ^ 2 / 2 ^ n ≤ δ := by
    rw [Fintype.card_fin]; exact hacc
  -- the mass and its size
  have hM00 : val (mAt S.2 0 0) = Rn := by
    have := hM.2.2 ⟨0, hd0⟩ ⟨0, hd0⟩
    simpa [zRun] using this
  set A : ℕ := bv (cMass S.1 S.2) with hA
  have hAz : (A : ℤ) = ∑ i, |X₀ i| + Rn := by
    rw [hA, val_cMass hX hM00, abs_of_nonneg hR]
  set s := (normB (cMass S.1 S.2)).length with hs
  have hAs : A < 2 ^ s := by rw [hs, length_normB]; exact Nat.lt_size_self _
  -- every iterate stays under the cap
  have hcap : ∀ j, 1 ≤ j → j ≤ k →
      bitSize ((cRunF Gc)^[j] (I, P, S)) ≤ capC k I P S := by
    intro j hj hjk
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨h1, h2, h3, h4⟩ := cRunF_rep Gc I P hG hX hM (j' + 1)
    obtain ⟨hb1, hb2⟩ := zRun_bits (m := 0) b hd hcard' hT hΓ hr hδ hγ hacc' G X₀ hR hδr hδR j'
    have hN := cRunF_norm Gc I P S j'
    rw [← Prod.eta ((cRunF Gc)^[j' + 1] (I, P, S)), h1,
      ← Prod.eta ((cRunF Gc)^[j' + 1] (I, P, S)).2, h2, bitSize_prod, bitSize_prod]
    have hw : ∀ x : Word, |val x| ≤ (A : ℤ) * 11 ^ (j' + 1) →
        Nat.size (val x).natAbs ≤ s + 4 * k := fun x hx =>
      (size_le_of_abs_le hAs hx).trans (by omega)
    have hst := bitSize_state_le (d := d) (w := s + 4 * k) hN h3.1 h4.1 h4.2.1
      (fun x hx => hw x (repV_bound h3 (fun i => by rw [hAz]; exact hb1 i) x hx))
      (fun r hr x hx => hw x (repM_bound h4 (fun i j => by
        rw [hAz]
        have h11 : (0 : ℤ) ≤ 11 ^ (j' + 1) := by positivity
        have hs0 : (0 : ℤ) ≤ ∑ i, |X₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        exact (hb2 i j).trans (mul_le_mul_of_nonneg_right (by linarith) h11)) r hr x hx))
    have hc : capC k I P S = bitSize I + bitSize P + stBound d (s + 4 * k) := by
      unfold capC; rw [hX.1]
    rw [hc]
    omega
  have he := iterate_cappedStep_eq (cRunF Gc) k (capC k I P S) (I, P, S) hcap
  have hrun : runC Gc (k, I, P, S) = ((cRunF Gc)^[k] (I, P, S)).2.2 := by
    unfold runC; simp only; rw [he]
  rw [hrun]
  obtain ⟨-, -, h3, h4⟩ := cRunF_rep Gc I P hG hX hM k
  exact ⟨h3, h4⟩

end Main

end Lemmata.PolyhedralPPAD.Performative
