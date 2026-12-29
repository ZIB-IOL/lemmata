module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.Oracle
public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.PerfCount

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From rational expected gradients to the residual oracle

The supplied gradient program is queried only at two feasible rational points.
The optional loss of `k` bits accounts for conversion to Euclidean error. The projected
step asks for a further number of bits equal to the binary numerator length of the
step size. All parameter extractors are uniform functions of the solver instance.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec
open scoped RealInnerProductSpace

variable {β : Type} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ}
variable {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {P F : W → W} {X : Set W}
variable {Pc : β × Vec → Vec} {Fc : β × ℕ × Vec → Vec}
variable {C : β → Vec} {M L A D : β → Frac} {k : β → ℕ} {c : W}

/-- The exact projected step with the field approximation substituted for the true field.
`M` gives the regularization, `L` the step length. -/
def step (Pc : β × Vec → Vec) (Fc : β × ℕ × Vec → Vec)
    (C : β → Vec) (M L : β → Frac) (t : β × ℕ × Vec) : Vec :=
  let i := t.1
  let x := t.2.2
  let g := Fc (i, t.2.1 + (L i).1.length, x)
  Pc (i, minus x (scale (L i) (plus g (scale (M i) (minus x (C i))))))

theorem poly_step [Coded β] (hp : Poly Pc) (hf : Poly Fc) (hc : Poly C)
    (hm : Poly M) (hl : Poly L) : Poly (step Pc Fc C M L) := by
  unfold step; simp only; fun_prop

lemma precision {a : ℝ} {j : ℕ} (h : a ≤ 2 ^ j) (m : ℕ) :
    a / 2 ^ (m + j) ≤ 1 / 2 ^ m := by
  rw [pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm a]
  gcongr

lemma Scalar.bound {a : Frac} {l : ℝ} (hl : Scalar a l) : l ≤ 2 ^ a.1.length := by
  rw [hl.2]
  exact (div_le_self (by positivity) (by exact_mod_cast hl.1)).trans
    (by exact_mod_cast (Circ.bv_lt a.1).le)

theorem step_eval (hp : Project b Pc I P)
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    (hf : Eval b Fc I X F) (hc : Represents b (C I) c)
    {μ l : ℝ} (hm : Scalar (M I) μ) (hl : Scalar (L I) l) :
    Eval b (step Pc Fc C M L) I X (pstep P (vreg F μ c) l) := by
  intro m u x hu hx
  obtain ⟨y, hy, he⟩ := hf (m + (L I).1.length) u x hu hx
  refine ⟨_, hp _ _ (hu.sub ((hy.add ((hu.sub hc).smul hm)).smul hl)), ?_⟩
  unfold pstep vreg
  refine (step_err hP hl.nonneg).trans ?_
  rw [add_sub_add_right_eq_sub]
  refine (mul_le_mul_of_nonneg_left he hl.nonneg).trans ?_
  rw [← mul_div_assoc, mul_one]
  exact precision hl.bound m

/-- Plug these two conclusions directly into the code solver. -/
theorem step_spec (hp : Project b Pc I P)
    (hP : ∀ a, P a ∈ X ∧ ∀ w ∈ X, ⟪a - P a, w - P a⟫ ≤ 0)
    (hf : Eval b Fc I X F) (hc : Represents b (C I) c)
    {μ l : ℝ} (hm : Scalar (M I) μ) (hl : Scalar (L I) l) :
    let Gc := residual Pc (step Pc Fc C M L)
    let G := answer (d := d) Gc I
    let S := pstep P (vreg F μ c) l
    (∀ n m Y v, RepV Y v → RepV (Gc ((I, n, m), Y)) (G n m v)) ∧
    (∀ n m (Y : Fin d → ℤ),
      ‖toW b (fun j => (G n m Y j : ℚ) / 2 ^ m) - (toW b (fun i => (Y i : ℚ) / 2 ^ n)
          - S (P (toW b (fun i => (Y i : ℚ) / 2 ^ n))))‖ ≤ (d + 1) / 2 ^ m) :=
  residual_spec hp (fun a => (hP a).1) (step_eval hp hP hf hc hm hl)

def blend (s : Frac) (c x : Vec) : Vec :=
  scale (s.2, addB s.2 s.1) (plus x (scale s c))

@[fun_prop] theorem poly_blend [Coded β] {x : β → Vec} (hd : Poly D) (hc : Poly C) (hx : Poly x) :
    Poly (fun t => blend (D t) (C t) (x t)) := by
  unfold blend; fun_prop

lemma blend_rep {a : Frac} {s : ℝ} (ha : Scalar a s) {u v : Vec} {x : W}
    (hu : Represents b u c) (hv : Represents b v x) : Represents b (blend a u v) (damp s c x) := by
  have hd := ha.1
  refine (hv.add (hu.smul ha)).smul ⟨?_, ?_⟩
  · simp only [bv_addB]; omega
  · simp only [ha.2, bv_addB]
    push_cast
    field_simp


/-- Expected gradients at rational deployment and evaluation points. At precision `m`,
`k` lost bits cover a fixed conversion to the Euclidean representation. -/
def Expected (b : OrthonormalBasis (Fin d) ℝ W) (Ac : β × ℕ × Vec × Vec → Vec) (I : β)
    (X : Set W) (G : W → W → W) (k : ℕ) : Prop :=
  ∀ m u v x y, Represents b u x → Represents b v y → x ∈ X → y ∈ X →
    ∃ z, Represents b (Ac (I, m, u, v)) z ∧ ‖z - G x y‖ ≤ 2 ^ k / 2 ^ m

variable {Ac : β × ℕ × Vec × Vec → Vec} {G : W → W → W}

/-- Absolute Euclidean error needs no conversion. -/
theorem expected_of_norm (h : ∀ (m : ℕ) u v x y, Represents b u x → Represents b v y →
    x ∈ X → y ∈ X → ∃ z, Represents b (Ac (I, m, u, v)) z ∧ ‖z - G x y‖ ≤ 1 / 2 ^ m) :
    Expected b Ac I X G 0 := by
  simpa only [Expected, pow_zero] using h

/-- Coordinatewise absolute error suffices with the bit length of the dimension. -/
theorem expected_of_coordinates (h : ∀ (m : ℕ) u v x y, Represents b u x → Represents b v y →
    x ∈ X → y ∈ X → ∃ z, Represents b (Ac (I, m, u, v)) z ∧
      ∀ i, |⟪b i, z⟫ - ⟪b i, G x y⟫| ≤ 1 / 2 ^ m) :
    Expected b Ac I X G (Nat.size d) := by
  intro m u v x y hu hv hx hy
  obtain ⟨z, hz, he⟩ := h m u v x y hu hv hx hy
  refine ⟨z, hz, ?_⟩
  calc ‖z - G x y‖ = ‖∑ i, ⟪b i, z - G x y⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖⟪b i, z - G x y⟫ • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) / 2 ^ m := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        inner_sub_right] using he i
    _ = d / 2 ^ m := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr; exact_mod_cast (Nat.lt_size_self d).le

lemma Expected.query {j : ℕ} (h : Expected b Ac I X G j) (m : ℕ)
    {u v : Vec} {x y : W} (hu : Represents b u x) (hv : Represents b v y)
    (hx : x ∈ X) (hy : y ∈ X) :
    ∃ z, Represents b (Ac (I, m + j, u, v)) z ∧ ‖z - G x y‖ ≤ 1 / 2 ^ m := by
  obtain ⟨z, hz, he⟩ := h (m+j) u v x y hu hv hx hy
  exact ⟨z, hz, he.trans (precision le_rfl m)⟩

def damped (Ac : β × ℕ × Vec × Vec → Vec) (k : β → ℕ) (D : β → Frac) (C : β → Vec)
    (t : β × ℕ × Vec) : Vec :=
  Ac (t.1, t.2.1 + k t.1, blend (D t.1) (C t.1) t.2.2, t.2.2)

def diagonal (Ac : β × ℕ × Vec × Vec → Vec) (k : β → ℕ) (A D : β → Frac) (C : β → Vec)
    (t : β × ℕ × Vec) : Vec :=
  plus (Ac (t.1, t.2.1 + k t.1, t.2.2, t.2.2))
    (scale (A t.1) (scale (D t.1) (minus t.2.2 (C t.1))))

theorem poly_damped [Coded β] (ha : Poly Ac) (hk : Poly k) (hd : Poly D) (hc : Poly C) :
    Poly (damped Ac k D C) := by unfold damped; fun_prop

theorem poly_diagonal [Coded β] (ha : Poly Ac) (hk : Poly k) (hα : Poly A)
    (hd : Poly D) (hc : Poly C) : Poly (diagonal Ac k A D C) := by
  unfold diagonal; fun_prop

theorem damped_eval (ha : Expected b Ac I X G (k I)) (hX : Convex ℝ X)
    {s : ℝ} (hd : Scalar (D I) s) (hc : Represents b (C I) c) (hcx : c ∈ X) :
    Eval b (damped Ac k D C) I X (fun x => G (damp s c x) x) := by
  intro m u x hu hx
  exact ha.query m (blend_rep hd hc hu) hu (damp_mem hX hd.nonneg hcx hx) hx

theorem diagonal_eval (ha : Expected b Ac I X G (k I)) {α s : ℝ}
    (hα : Scalar (A I) α) (hd : Scalar (D I) s) (hc : Represents b (C I) c) :
    Eval b (diagonal Ac k A D C) I X (fun x => G x x + (α * s) • (x - c)) := by
  intro m u x hu hx
  obtain ⟨z, hz, he⟩ := ha.query m hu hu hx hx
  simp only [mul_smul]
  exact ⟨_, hz.add (((hu.sub hc).smul hd).smul hα), by rwa [add_sub_add_right_eq_sub]⟩

section Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ W]

noncomputable def gradient (e : E ≃L[ℝ] W) (p : Model E) (x y : W) : W :=
  rep e (p.A (e.symm x) (e.symm y))

/-- The expected-gradient assumption measured in the original dual norm. -/
def DualExpected (b : OrthonormalBasis (Fin d) ℝ W) (Ac : β × ℕ × Vec × Vec → Vec) (I : β)
    (e : E ≃L[ℝ] W) (p : Model E) : Prop :=
  ∀ m u v x y, Represents b u (e x) → Represents b v (e y) → x ∈ p.X → y ∈ p.X →
    ∃ f : E →L[ℝ] ℝ, Represents b (Ac (I, m, u, v)) (rep e f) ∧ ‖f - p.A x y‖ ≤ 1 / 2 ^ m

theorem expected_of_dual {e : E ≃L[ℝ] W} {p : Model E} (h : DualExpected b Ac I e p)
    {b₀ : ℝ} (hb : 0 ≤ b₀) (he : ∀ v, ‖v‖ ≤ b₀ * ‖e v‖) {j : ℕ} (hj : b₀ ≤ 2 ^ j) :
    Expected b Ac I (e '' p.X) (gradient e p) j := by
  rintro m u v _ _ hu hv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, he'⟩ := h m u v x y hu hv hx hy
  refine ⟨rep e f, hf, ?_⟩
  simp only [gradient, ContinuousLinearEquiv.symm_apply_apply, ← rep_sub]
  refine (rep_norm_le e hb he _).trans ?_
  calc _ ≤ 2 ^ j * (1 / 2 ^ m) := mul_le_mul hj he' (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem dfield_eval {e : E ≃L[ℝ] W} {p : Model E}
    (h : Expected b Ac I (e '' p.X) (gradient e p) (k I)) (hx : Convex ℝ p.X)
    {s : ℝ} (hd : Scalar (D I) s) {c : E} (hc : Represents b (C I) (e c)) (hcx : c ∈ p.X) :
    Eval b (damped Ac k D C) I (e '' p.X) (repField e (p.dfield s c)) := by
  have he : (fun x => gradient e p (damp s (e c) x) x) = repField e (p.dfield s c) := by
    funext x
    simp [gradient, repField, Model.dfield, damp]
  rw [← he]
  exact damped_eval h (hx.linear_image e.toLinearMap) hd hc ⟨c, hcx, rfl⟩

theorem efield_eval {p : Model W}
    (h : Expected b Ac I p.X (gradient (ContinuousLinearEquiv.refl ℝ W) p) (k I))
    {α s : ℝ} (hα : Scalar (A I) α) (hd : Scalar (D I) s) (hc : Represents b (C I) c) :
    Eval b (diagonal Ac k A D C) I p.X
      (repField (ContinuousLinearEquiv.refl ℝ W) (p.efield α s c)) := by
  let e := ContinuousLinearEquiv.refl ℝ W
  have he : (fun x => gradient e p x x + (α * s) • (x - c)) = repField e (p.efield α s c) := by
    funext x
    apply ext_inner_right ℝ
    intro w
    simp [repField, gradient, Model.efield, inner_add_left, inner_sub_left, inner_smul_left, rep_apply, e]
  rw [← he]
  exact diagonal_eval h hα hd hc

end Chart

/-- Optional adapter for a supplied exact rational retraining map. -/
def retrain (Tc : β × Vec → Vec) (D : β → Frac) (C : β → Vec) (t : β × ℕ × Vec) : Vec :=
  blend (D t.1) (C t.1) (Tc (t.1, t.2.2))

theorem poly_retrain [Coded β] {Tc : β × Vec → Vec} (ht : Poly Tc) (hd : Poly D) (hc : Poly C) :
    Poly (retrain Tc D C) := by unfold retrain; fun_prop

theorem retrain_eval {Tc : β × Vec → Vec} {T : W → W}
    (ht : ∀ u x, Represents b u x → x ∈ X → Represents b (Tc (I, u)) (T x))
    {s : ℝ} (hd : Scalar (D I) s) (hc : Represents b (C I) c) :
    Eval b (retrain Tc D C) I X (Model.smap T s c) := by
  intro m u x hu hx
  exact ⟨_, blend_rep hd hc (ht _ _ hu hx), by simp [Model.smap]⟩

/-- A binary upper bound from one evaluation at zero requested bits. Retaining the
unscaled numerator mass costs at most the length of the returned denominator in extra bits. -/
def boundAt (Fc : β × ℕ × Vec → Vec) (C : β → Vec) (i : β) : List Bool :=
  let v := (Fc (i, 0, C i)).1
  addB [true] (lowBits (wsumR v.length fun j => wabs (vAt v j)))

theorem poly_boundAt [Coded β] (hf : Poly Fc) (hc : Poly C) : Poly (boundAt Fc C) := by
  have hs : Poly (fun v : List Word =>
      addB [true] (lowBits (wsumR v.length fun j => wabs (vAt v j)))) := by
    have h : Poly (fun v : List Word => wsumR v.length fun j => wabs (vAt v j)) :=
      poly_wsumR (by fun_prop) (by fun_prop)
    fun_prop
  have hi : Poly (fun i : β => (i, (0 : ℕ), C i)) := by fun_prop
  exact hs.comp (fst.comp (hf.comp hi))

theorem boundAt_spec (hf : Eval b Fc I X F) (hc : Represents b (C I) c) (hx : c ∈ X) :
    ‖F c‖ ≤ bv (boundAt Fc C I) := by
  obtain ⟨y, hy, he⟩ := hf 0 _ _ hc hx
  let v := (Fc (I, 0, C I)).1
  have hv : val (wsumR v.length fun j => wabs (vAt v j)) =
      ∑ i : Fin d, |val (vAt v i)| := by
    rw [val_wsumR, show v.length = d from hy.len]
    simp only [val_wabs]
  have hm := lowBits_ok _ (by rw [hv]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _ :
    0 ≤ val (wsumR v.length fun j => wabs (vAt v j)))
  rw [hv] at hm
  have hm' : (bv (lowBits (wsumR v.length fun j => wabs (vAt v j))) : ℝ) =
      ∑ i : Fin d, |(val (vAt v i) : ℝ)| := by exact_mod_cast hm
  unfold boundAt
  simp only [bv_addB, show bv [true] = 1 from rfl, Nat.cast_add, Nat.cast_one, ← show
    v = (Fc (I, 0, C I)).1 from rfl, hm']
  refine (norm_le_norm_sub_add (F c) y).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]; simpa using he
  · calc ‖y‖ = ‖∑ i, ⟪b i, y⟫ • b i‖ := by rw [b.sum_repr']
      _ ≤ _ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, hy.coord i, abs_div]
        exact div_le_self (abs_nonneg _) (le_trans (by exact_mod_cast hy.pos) (le_abs_self _))

end Lemmata.PolyhedralPPAD.Performative.Oracle
