module

public import Lemmata.SparseEquilibria.Tower
public import Lemmata.SparseEquilibria.RankInfo
public import Lemmata.SparseEquilibria.Coupling

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Replacing the empirical distributions (`thm:finite`)

"Apply these estimates to the repaired table `π̃`, which has rank at most `T`. … By
`eq:pairing`, replacing `Z, W` by `Z₀, W₀` one at a time changes each expected loss `E_{π̃} G_k`
by at most `2D̄T/(8m̄√λ) = C²T/(4√λ)`."

Generic:

* **`pairing_tab`**: `eq:pairing` for a joint table that may have zero marginals (restrict to the
  supports; `Joint.pairing` needs positive marginals);
* `ext e u` (`Function.extend e u 0`) for an injection `e : I → Λ`: `sum_comp_mul_ext`
  (`Σ_x v(e x) u_x = Σ_l v_l (ext e u)_l`), `sum_ext_sq`, `ext_eq_zero`;
* `mform e₁ e₂ v w = Σ_x v(e₁ x) w(e₂ x)` (a matching form `vᵀ D w`), `mform_sub`;
* **`replace_bound`**: for strings over `Λ`, a joint law `μ` of rank at most `T`, injections
  `e₁, e₂` into a block on which every position marginal of both marginals of `μ` is at most `c`:
  `|E_μ mform(Z, W) − E_μ mform(Z₀, W₀)| ≤ 2Tc/√λ`, where `Z₀, W₀` are computed from the row and
  the column marginal of `μ`;
* `mform_sum_left/right` (linearity), **`dev_left`**, **`dev_right`**: a deviation by an
  independent power `w^{⊗λ}` has the expectation of the letter laws,
  `E_{w^{⊗λ} ⊗ q} mform(Z, W) = E_q mform(w, W₀)` (and symmetrically).
-/

open Real Finset Matrix
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD
namespace Lemmata.SparseEquilibria.Exchange

/-! ### `eq:pairing` for tables with zero marginals -/

section Pairing
variable {X Y ι κ : Type*} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]

lemma sum_subtype_of_zero {p : X → Prop} {g : X → ℝ} (hg : ∀ x, ¬p x → g x = 0) :
    ∑ x : {x // p x}, g x = ∑ x, g x := by
  rw [← Fintype.sum_subtype_add_sum_subtype p g]
  have : ∑ x : {x // ¬p x}, g x = 0 := sum_eq_zero fun x _ => hg x.1 x.2
  rw [this, add_zero]

/-- **`eq:pairing` for a joint table**, possibly with zero marginals. -/
theorem pairing_tab {μ : X → Y → ℝ} (h0 : ∀ x y, 0 ≤ μ x y) (h1 : ∑ x, ∑ y, μ x y = 1) {T : ℕ}
    (hr : (Matrix.of μ : Matrix X Y ℝ).rank ≤ T) {D : Matrix ι κ ℝ} (hD : VecContr D)
    {f : X → ι → ℝ} {g : Y → κ → ℝ} {σf σg : ℝ} (hσf : 0 ≤ σf) (hσg : 0 ≤ σg)
    (hf : ∀ u : ι → ℝ, ∑ x, (∑ y, μ x y) * (f x ⬝ᵥ u) ^ 2 ≤ σf * ∑ j, u j ^ 2)
    (hg : ∀ u : κ → ℝ, ∑ y, (∑ x, μ x y) * (g y ⬝ᵥ u) ^ 2 ≤ σg * ∑ k, u k ^ 2) :
    |∑ x, ∑ y, μ x y * (f x ⬝ᵥ D *ᵥ g y)| ≤ T * (√σf * √σg) := by
  set pX : X → Prop := fun x => 0 < ∑ y, μ x y
  set pY : Y → Prop := fun y => 0 < ∑ x, μ x y
  have zX : ∀ x y, ¬pX x → μ x y = 0 := by
    intro x y hx
    have : ∑ y, μ x y = 0 := le_antisymm (not_lt.mp hx) (sum_nonneg fun y _ => h0 x y)
    exact (sum_eq_zero_iff_of_nonneg fun y _ => h0 x y).mp this y (mem_univ y)
  have zY : ∀ x y, ¬pY y → μ x y = 0 := by
    intro x y hy
    have : ∑ x, μ x y = 0 := le_antisymm (not_lt.mp hy) (sum_nonneg fun x _ => h0 x y)
    exact (sum_eq_zero_iff_of_nonneg fun x _ => h0 x y).mp this x (mem_univ x)
  have rowS : ∀ x, ∑ y : {y // pY y}, μ x y = ∑ y, μ x y :=
    fun x => sum_subtype_of_zero fun y hy => zY x y hy
  have colS : ∀ y, ∑ x : {x // pX x}, μ x y = ∑ x, μ x y :=
    fun y => sum_subtype_of_zero fun x hx => zX x y hx
  let J : Joint {x // pX x} {y // pY y} :=
    { μ := fun x y => μ x y
      nonneg := fun x y => h0 x y
      total := by
        rw [sum_subtype_of_zero (g := fun x => ∑ y : {y // pY y}, μ x y) fun x hx => by
          simp [zX x _ hx]]
        simp_rw [rowS]; exact h1
      posX := fun x => by rw [rowS]; exact x.2
      posY := fun y => by rw [colS]; exact y.2 }
  have hJr : J.mat.rank ≤ T := by
    have : J.mat = (Matrix.of μ : Matrix X Y ℝ).submatrix Subtype.val Subtype.val := rfl
    rw [this]; exact (rank_submatrix_le _ _ _).trans hr
  have hP := Joint.pairing J hJr hD (f := fun x => f x) (g := fun y => g y) hσf hσg
    (fun u => by
      change ∑ x : {x // pX x}, (∑ y : {y // pY y}, μ x y) * _ ≤ _
      simp_rw [rowS]
      rw [sum_subtype_of_zero (g := fun x => (∑ y, μ x y) * (f x ⬝ᵥ u) ^ 2) fun x hx => by
        simp [show ∑ y, μ x y = 0 from sum_eq_zero fun y _ => zX x y hx]]
      exact hf u)
    (fun u => by
      change ∑ y : {y // pY y}, (∑ x : {x // pX x}, μ x y) * _ ≤ _
      simp_rw [colS]
      rw [sum_subtype_of_zero (g := fun y => (∑ x, μ x y) * (g y ⬝ᵥ u) ^ 2) fun y hy => by
        simp [show ∑ x, μ x y = 0 from sum_eq_zero fun x _ => zY x y hy]]
      exact hg u)
  have e : ∑ x : {x // pX x}, ∑ y : {y // pY y}, J.μ x y * (f x ⬝ᵥ D *ᵥ g y) =
      ∑ x, ∑ y, μ x y * (f x ⬝ᵥ D *ᵥ g y) := by
    change ∑ x : {x // pX x}, ∑ y : {y // pY y}, μ x y * (f x ⬝ᵥ D *ᵥ g y) = _
    rw [← sum_subtype_of_zero (p := pX) (g := fun x => ∑ y, μ x y * (f x ⬝ᵥ D *ᵥ g y))
      fun x hx => by simp [zX x _ hx]]
    exact sum_congr rfl fun x _ => sum_subtype_of_zero (p := pY)
      (g := fun y => μ x y * (f x ⬝ᵥ D *ᵥ g y)) fun y hy => by simp [zY _ y hy]
  rw [← e]; exact hP

lemma vecContr_one : VecContr (1 : Matrix ι ι ℝ) := fun v => by rw [one_mulVec]

end Pairing

/-! ### Extension by zero along an injection -/

section Ext
variable {I Λ : Type*} [Fintype I] [Fintype Λ]

/-- `u` extended by zero along `e`. -/
def ext (e : I → Λ) (u : I → ℝ) : Λ → ℝ := Function.extend e u 0

omit [Fintype I] [Fintype Λ] in
lemma ext_apply {e : I → Λ} (he : Function.Injective e) (u : I → ℝ) (x : I) :
    ext e u (e x) = u x := he.extend_apply u 0 x

omit [Fintype I] [Fintype Λ] in
lemma ext_eq_zero {e : I → Λ} (u : I → ℝ) {l : Λ} (hl : ¬∃ x, e x = l) : ext e u l = 0 := by
  unfold ext; rw [Function.extend_apply' _ _ _ hl]; rfl

lemma sum_ext {e : I → Λ} (he : Function.Injective e) {F : Λ → ℝ} (u : I → ℝ)
    (hF : ∀ l, ext e u l = 0 → F l = 0) : ∑ l, F l = ∑ x, F (e x) := by
  rw [← sum_subset (subset_univ (univ.map ⟨e, he⟩)) fun l _ hl => hF l (ext_eq_zero u (by
    simpa using hl)), sum_map]
  rfl

lemma sum_comp_mul_ext {e : I → Λ} (he : Function.Injective e) (v : Λ → ℝ) (u : I → ℝ) :
    ∑ x, v (e x) * u x = ∑ l, v l * ext e u l := by
  rw [sum_ext he (F := fun l => v l * ext e u l) u fun l h => by simp [h]]
  simp [ext_apply he]

lemma sum_ext_sq {e : I → Λ} (he : Function.Injective e) (u : I → ℝ) :
    ∑ l, ext e u l ^ 2 = ∑ x, u x ^ 2 := by
  rw [sum_ext he (F := fun l => ext e u l ^ 2) u fun l h => by simp [h]]
  simp [ext_apply he]

end Ext

/-! ### Matching forms and the replacement bound -/

section Replace
variable {I Λ : Type*} [Fintype I] [Fintype Λ]

/-- A matching form `vᵀ D w = Σ_x v(e₁ x) w(e₂ x)`. -/
def mform (e₁ e₂ : I → Λ) (v w : Λ → ℝ) : ℝ := ∑ x, v (e₁ x) * w (e₂ x)

omit [Fintype Λ] in
lemma mform_sub (e₁ e₂ : I → Λ) (v w v' w' : Λ → ℝ) :
    mform e₁ e₂ v w - mform e₁ e₂ v' w' =
      mform e₁ e₂ (v - v') w + mform e₁ e₂ v' (w - w') := by
  unfold mform
  rw [← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring

omit [Fintype Λ] in
lemma mform_eq_dot (e₁ e₂ : I → Λ) (v w : Λ → ℝ) :
    mform e₁ e₂ v w = (fun x => v (e₁ x)) ⬝ᵥ (1 : Matrix I I ℝ) *ᵥ (fun x => w (e₂ x)) := by
  rw [one_mulVec]; rfl

variable {lam : ℕ}

/-- The second-moment hypothesis of `eq:pairing` from a bound on `E (v·ũ)²` for `ũ` supported on
the block. -/
lemma moment_of_ext {e : I → Λ} (he : Function.Injective e) {Blk : Λ → Prop}
    (hB : ∀ x, Blk (e x)) {r : Str Λ lam → ℝ} {F : Str Λ lam → Λ → ℝ} {σ : ℝ}
    (hF : ∀ ũ : Λ → ℝ, (∀ l, ¬Blk l → ũ l = 0) →
      ∑ s, r s * (∑ l, F s l * ũ l) ^ 2 ≤ σ * ∑ l, ũ l ^ 2) (u : I → ℝ) :
    ∑ s, r s * ((fun x => F s (e x)) ⬝ᵥ u) ^ 2 ≤ σ * ∑ x, u x ^ 2 := by
  have hu : ∀ l, ¬Blk l → ext e u l = 0 := by
    intro l hl
    exact ext_eq_zero u fun ⟨x, hx⟩ => hl (hx ▸ hB x)
  have := hF (ext e u) hu
  rw [sum_ext_sq he] at this
  simpa only [dotProduct, sum_comp_mul_ext he] using this

/-- **Replacing the empirical distributions.** For a joint law `μ` of strings of rank at most `T`,
injections `e₁, e₂` into a block `Blk` on which every position marginal of the row and the column
marginal of `μ` is at most `c ≥ 0`: `|E_μ mform(Z, W) − E_μ mform(Z₀, W₀)| ≤ 2Tc/√λ`. -/
theorem replace_bound (hl : 0 < lam) {μ : Str Λ lam → Str Λ lam → ℝ} (hμ : IsJoint μ) {T : ℕ}
    (hT : (tab μ).rank ≤ T) {e₁ e₂ : I → Λ} (he₁ : Function.Injective e₁)
    (he₂ : Function.Injective e₂) {Blk : Λ → Prop} (hB₁ : ∀ x, Blk (e₁ x)) (hB₂ : ∀ x, Blk (e₂ x))
    {c : ℝ} (hc : 0 ≤ c)
    (hpr : ∀ k l, Blk l → ∑ s, rowM μ s * ind k l s ≤ c)
    (hpc : ∀ k l, Blk l → ∑ s, colM μ s * ind k l s ≤ c) :
    |∑ s, ∑ t, μ s t * (mform e₁ e₂ (emp s) (emp t) -
      mform e₁ e₂ (Z0 (rowM μ) s) (Z0 (colM μ) t))| ≤ 2 * T * c / √lam := by
  have hl' : (0 : ℝ) < lam := by exact_mod_cast hl
  have hrr : ∀ s, 0 ≤ rowM μ s := hμ.rowM.1
  have hcc : ∀ s, 0 ≤ colM μ s := hμ.colM.1
  have hcl : 0 ≤ c / lam := div_nonneg hc hl'.le
  -- the two replacements
  have t1 := pairing_tab hμ.1 hμ.2 hT vecContr_one
    (f := fun s x => (emp s - Z0 (rowM μ) s) (e₁ x)) (g := fun t x => emp t (e₂ x)) hcl hc
    (fun u => moment_of_ext he₁ hB₁ (r := rowM μ)
      (F := fun s => emp s - Z0 (rowM μ) s)
      (fun ũ hũ => by simpa using diff_sq_le hrr hl (hpr) hũ) u)
    (fun u => moment_of_ext he₂ hB₂ (r := colM μ) (F := fun t => emp t)
      (fun ũ hũ => emp_sq_le hcc hl hpc hũ) u)
  have t2 := pairing_tab hμ.1 hμ.2 hT vecContr_one
    (f := fun s x => Z0 (rowM μ) s (e₁ x)) (g := fun t x => (emp t - Z0 (colM μ) t) (e₂ x)) hc hcl
    (fun u => moment_of_ext he₁ hB₁ (r := rowM μ) (F := fun s => Z0 (rowM μ) s)
      (fun ũ hũ => Z0_sq_le hrr hl hpr hũ) u)
    (fun u => moment_of_ext he₂ hB₂ (r := colM μ) (F := fun t => emp t - Z0 (colM μ) t)
      (fun ũ hũ => by simpa using diff_sq_le hcc hl (hpc) hũ) u)
  have e : ∑ s, ∑ t, μ s t * (mform e₁ e₂ (emp s) (emp t) -
      mform e₁ e₂ (Z0 (rowM μ) s) (Z0 (colM μ) t)) =
      ∑ s, ∑ t, μ s t * ((fun x => (emp s - Z0 (rowM μ) s) (e₁ x)) ⬝ᵥ
        (1 : Matrix I I ℝ) *ᵥ (fun x => emp t (e₂ x))) +
      ∑ s, ∑ t, μ s t * ((fun x => Z0 (rowM μ) s (e₁ x)) ⬝ᵥ
        (1 : Matrix I I ℝ) *ᵥ (fun x => (emp t - Z0 (colM μ) t) (e₂ x))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [mform_sub, ← mform_eq_dot, ← mform_eq_dot]
    ring
  rw [e]
  have hs : √(c / lam) * √c = c / √lam := by
    rw [sqrt_div' _ hl'.le, div_mul_eq_mul_div, ← sq, sq_sqrt hc]
  calc _ ≤ |∑ s, ∑ t, μ s t * ((fun x => (emp s - Z0 (rowM μ) s) (e₁ x)) ⬝ᵥ
        (1 : Matrix I I ℝ) *ᵥ (fun x => emp t (e₂ x)))| +
      |∑ s, ∑ t, μ s t * ((fun x => Z0 (rowM μ) s (e₁ x)) ⬝ᵥ
        (1 : Matrix I I ℝ) *ᵥ (fun x => (emp t - Z0 (colM μ) t) (e₂ x)))| := abs_add_le _ _
    _ ≤ T * (√(c / lam) * √c) + T * (√c * √(c / lam)) := add_le_add t1 t2
    _ = 2 * T * c / √lam := by rw [mul_comm √c, hs]; ring

omit [Fintype Λ] in
lemma mform_sum_left {S : Type*} [Fintype S] (e₁ e₂ : I → Λ) (a : S → ℝ) (F : S → Λ → ℝ)
    (w : Λ → ℝ) :
    ∑ s, a s * mform e₁ e₂ (F s) w = mform e₁ e₂ (fun l => ∑ s, a s * F s l) w := by
  unfold mform
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring

omit [Fintype Λ] in
lemma mform_sum_right {S : Type*} [Fintype S] (e₁ e₂ : I → Λ) (a : S → ℝ) (v : Λ → ℝ)
    (F : S → Λ → ℝ) :
    ∑ t, a t * mform e₁ e₂ v (F t) = mform e₁ e₂ v (fun l => ∑ t, a t * F t l) := by
  unfold mform
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun t _ => by ring

/-- **A row deviation by an independent power**: `E_{w^{⊗λ} ⊗ q} mform(Z, W) =
E_q mform(w, W₀)` (independence, `E_{w^{⊗λ}} Z = w` and `E_q W = E_q W₀`). -/
theorem dev_left (hl : 0 < lam) (e₁ e₂ : I → Λ) {w : Λ → ℝ} (hw : ∑ l, w l = 1)
    {q : Str Λ lam → ℝ} (hq : ∀ t, 0 ≤ q t) :
    ∑ s : Str Λ lam, ∑ t, powLaw w s * q t * mform e₁ e₂ (emp s) (emp t) =
      ∑ t, q t * mform e₁ e₂ w (Z0 q t) := by
  rw [sum_comm]
  have h1 : ∀ t, ∑ s : Str Λ lam, powLaw w s * q t * mform e₁ e₂ (emp s) (emp t) =
      q t * mform e₁ e₂ w (emp t) := by
    intro t
    have := mform_sum_left e₁ e₂ (powLaw (lam := lam) w) (fun s => emp s) (emp t)
    have hw' : (fun l => ∑ s : Str Λ lam, powLaw w s * emp s l) = w := funext fun l => powLaw_emp hw hl l
    rw [hw'] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  rw [mform_sum_right, mform_sum_right]
  congr 1
  funext l
  exact emp_mean hq l

/-- **A column deviation by an independent power**: `E_{p ⊗ w^{⊗λ}} mform(Z, W) =
E_p mform(Z₀, w)`. -/
theorem dev_right (hl : 0 < lam) (e₁ e₂ : I → Λ) {w : Λ → ℝ} (hw : ∑ l, w l = 1)
    {p : Str Λ lam → ℝ} (hp : ∀ s, 0 ≤ p s) :
    ∑ s, ∑ t : Str Λ lam, p s * powLaw w t * mform e₁ e₂ (emp s) (emp t) =
      ∑ s, p s * mform e₁ e₂ (Z0 p s) w := by
  have h1 : ∀ s, ∑ t : Str Λ lam, p s * powLaw w t * mform e₁ e₂ (emp s) (emp t) =
      p s * mform e₁ e₂ (emp s) w := by
    intro s
    have := mform_sum_right e₁ e₂ (powLaw (lam := lam) w) (emp s) (fun t => emp t)
    have hw' : (fun l => ∑ t : Str Λ lam, powLaw w t * emp t l) = w := funext fun l => powLaw_emp hw hl l
    rw [hw'] at this
    rw [← this, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [h1]
  rw [mform_sum_left, mform_sum_left]
  congr 1
  funext l
  exact emp_mean hp l

end Replace

end Lemmata.SparseEquilibria.Exchange
