module

public import Lemmata.MatmulRank23.Ternary.BlockSections2
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Projections and supported tests (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {A Z B C D : Space K I}
    {x y z w u v : I → K} {i j : I}

/-- A coefficientwise derivation. -/
structure Velocity (K : Type) [Field K] where
  d : K →+ K
  rule : ∀ a b, d (a*b) = d a * b + a * d b

namespace Velocity

open TrivSqZeroExt

abbrev R (K : Type) [Field K] := Polynomial K
abbrev E (K : Type) [Field K] := FractionRing (R K)
abbrev c (K : Type) [Field K] := algebraMap (R K) (E K)
abbrev liftC (K : Type) [Field K] := (c K).comp Polynomial.C
abbrev indet (K : Type) [Field K] := c K Polynomial.X

variable (K : Type) [Field K]

def polynomial : R K →+* TrivSqZeroExt (E K) (E K) where
  toFun x := (c K x, c K (Polynomial.derivative x))
  map_zero' := by
    refine TrivSqZeroExt.ext (map_zero _) ?_
    change c K (Polynomial.derivative 0) = 0
    rw [map_zero,map_zero]
  map_one' := by
    refine TrivSqZeroExt.ext (map_one _) ?_
    change c K (Polynomial.derivative 1) = 0
    rw [Polynomial.derivative_one,map_zero]
  map_add' x y := by
    refine TrivSqZeroExt.ext (map_add _ _ _) ?_
    change c K (Polynomial.derivative (x+y)) = c K (Polynomial.derivative x) + _
    rw [map_add,map_add]
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change c K (Polynomial.derivative (x*y)) =
      c K x * c K (Polynomial.derivative y) + c K (Polynomial.derivative x) * c K y
    rw [Polynomial.derivative_mul,map_add,map_mul,map_mul,add_comm]

theorem invertible (y : nonZeroDivisors (R K)) : IsUnit (polynomial K y.val) := by
  rw [isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
  change c K y.val ≠ 0
  rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  exact nonZeroDivisors.ne_zero y.property

def extended : E K →+* TrivSqZeroExt (E K) (E K) :=
  IsLocalization.lift (invertible K)

theorem extended_c (x : R K) : extended K (c K x) = polynomial K x :=
  IsLocalization.lift_eq _ _

theorem fst_extended (x : E K) : (extended K x).fst = x := by
  have he : (fstHom (E K) (E K) (E K)).toRingHom.comp (extended K) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (R K))
    apply RingHom.ext
    intro x
    change (extended K (c K x)).fst = c K x
    rw [extended_c]
    rfl
  exact DFunLike.congr_fun he x

def onFractions : Velocity (E K) where
  d := (sndHom (E K) (E K)).toAddMonoidHom.comp (extended K).toAddMonoidHom
  rule x y := by
    change (extended K (x*y)).snd = (extended K x).snd * y + x * (extended K y).snd
    rw [map_mul,snd_mul,fst_extended,fst_extended,add_comm]
    rfl

theorem fixed (x : K) : (onFractions K).d (liftC K x) = 0 := by
  change (extended K (c K (Polynomial.C x))).snd = 0
  rw [extended_c]
  change c K (Polynomial.derivative (Polynomial.C x)) = 0
  rw [Polynomial.derivative_C,map_zero]

theorem variable_X : (onFractions K).d (indet K) = 1 := by
  change (extended K (c K Polynomial.X)).snd = 1
  rw [extended_c]
  change c K (Polynomial.derivative Polynomial.X) = 1
  rw [Polynomial.derivative_X,map_one]

end Velocity

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace Velocity

variable (δ : Velocity K)

abbrev vec (p : V K) : V K := fun i => δ.d (p i)
abbrev arr (X : M K) : M K := Matrix.of fun i j => δ.d (X i j)
abbrev word {I : Type} (x : I → K) : I → K := fun i => δ.d (x i)

theorem slope [CharP K 3] {r : K} (hr : δ.d r = 1) (u : K) :
    δ.d (r + u^3) = 1 := by
  have he : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  rw [map_add,hr,pow_succ,pow_two,δ.rule,δ.rule]
  linear_combination u^2 * δ.d u * he

theorem derivative (hp : δ.vec p = 0) (hx : δ.vec x = 0) {r : K} (hr : δ.d r = 1) :
    δ.vec (p + r • x) = x := by
  funext i
  have hv : δ.d (p i) = 0 := congrFun hp i
  have hu : δ.d (x i) = 0 := congrFun hx i
  change δ.d (p i + r * x i) = x i
  rw [map_add,δ.rule,hv,hu,hr,one_mul,mul_zero,zero_add,add_zero]

theorem apart (hp : Apart K p x) (t : K) : Apart K (p+t • x) x := by
  apply Apart.symm
  refine ⟨hp.symm.1,fun h => hp.symm.2 ?_⟩
  simpa only [add_sub_cancel_right] using sub_mem h (smul_mem _ t (mem_span_singleton_self x))

omit [Fintype I] in
theorem positions {F : Type} [Field F] {P : Lines F} (f : F →+* K)
    (h : ∀ t, δ.d (f t) = 0) (hP : finrank F P = 2) :
    ∃ p ∈ grow f P, ∃ x ∈ grow f P, Apart K p x ∧ δ.vec p = 0 ∧ δ.vec x = 0 := by
  have hh := (grow_dim f _).trans hP
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by omega)
  have he : upVec f p ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp0
    exact fun h => hi ((map_eq_zero_iff f f.injective).mp (congrFun h i))
  have ht : ∃ x ∈ P, upVec f x ∉ K ∙ upVec f p := by
    by_contra! h
    have := finrank_mono ((grow_le f).mpr h)
    rw [finrank_span_singleton he] at this
    omega
  obtain ⟨x,hx,hx'⟩ := ht
  exact ⟨_,(grow_le f).mp le_rfl _ hp,_,(grow_le f).mp le_rfl _ hx,⟨he,hx'⟩,
    funext fun _ => h _,funext fun _ => h _⟩

end Velocity

/-- A view in generic position on a differential field. -/
structure Moving (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K)
    extends View a b c P s p q where
  δ : Velocity K
  fixed_a : ∀ i, δ.arr (a i) = 0
  fixed_c : ∀ i, δ.arr (c i) = 0
  fixed_b : ∀ i, δ.arr (b i) = 0
  zero_accel : δ.vec (δ.vec p) = 0
  movement : δ.vec p ∈ P
  independent : Apart K p (δ.vec p)

namespace Velocity

variable (δ : Velocity K)

theorem vec_mul (X : M K) (u : V K) :
    δ.vec (X *ᵥ u) = (δ.arr X) *ᵥ u + X *ᵥ (δ.vec u) := by
  ext i
  simp only [vec,arr,mulVec,dotProduct,map_sum,δ.rule,sum_add_distrib,of_apply,Pi.add_apply]

theorem dot (u v : V K) :
    δ.d (u ⬝ᵥ v) = (δ.vec u) ⬝ᵥ v + u ⬝ᵥ (δ.vec v) := by
  simp only [vec,dotProduct,map_sum,δ.rule,sum_add_distrib]

omit [Fintype I] in
theorem words_arr (h : ∀ i, δ.arr (c i) = 0) :
    δ.word (words c s X) = words c s (δ.arr X) := by
  funext i
  change δ.d (trace (c i * X)) = trace (c i * δ.arr X)
  have he (j k) : δ.d (c i j k) = 0 := Matrix.ext_iff.mpr (h i) j k
  simp only [trace,diag_apply,Matrix.mul_apply,arr,of_apply,map_sum,δ.rule,he,zero_mul,zero_add]

omit [Fintype I] in
theorem word_mul (v w : I → K) : δ.word (v*w) = δ.word v * w + v * δ.word w :=
  funext fun _ => δ.rule _ _

omit [Fintype I] in
theorem word_fan (h : ∀ i, δ.arr (a i) = 0) :
    δ.word (exteriorFan a s p q) = exteriorFan a s (δ.vec p) q + exteriorFan a s p (δ.vec q) := by
  funext i
  rw [Pi.add_apply,exteriorFan_at,exteriorFan_at]
  change δ.d (exteriorFan a s p q i) = _
  rw [exteriorFan_at,δ.dot,δ.vec_mul,h,zero_mulVec,zero_add]

end Velocity

omit [Fintype I] in
theorem perp_vanish (Z : M K) (P : Lines K) :
    Z ∈ perp (byCols P) ↔ ∀ p ∈ P, Z *ᵥ p = 0 := by
  rw [← vanishes,shadow]

omit [Fintype I] in
theorem perp_line (Z : M K) (p : V K) :
    Z ∈ perp (byCols (K ∙ p)) ↔ Z *ᵥ p = 0 := by
  rw [perp_vanish]
  refine ⟨fun h => h _ (mem_span_singleton_self _),fun h x hx => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  rw [mulVec_smul,h,smul_zero]

namespace Moving

variable (H : Moving a b c P s p q)
    {w z ζ : s → K} {v u : V K}

theorem tilt (hz : Z *ᵥ p = 0) :
    H.δ.arr Z *ᵥ p = - Z *ᵥ (H.δ.vec p) := by
  have he := H.δ.vec_mul Z p
  rw [hz,show H.δ.vec 0 = 0 by exact funext fun _ => map_zero _] at he
  rw [neg_mulVec]
  exact eq_neg_of_add_eq_zero_left he.symm

theorem tilted_words (he : ζ * H.fan' v = words c s Z) :
    H.δ.word ζ * H.fan' v =
      words c s (H.δ.arr Z) - (ζ * exteriorFan a s (H.δ.vec p) v + ζ * H.fan' (H.δ.vec v)) := by
  have hm := congrArg H.δ.word he
  rw [H.δ.word_mul,H.δ.words_arr H.fixed_c] at hm
  unfold View.fan' at *
  rw [H.δ.word_fan H.fixed_a,mul_add] at hm
  exact eq_sub_of_add_eq hm

end Moving

theorem left_read (h : Computes a b c s (byCols P)) (hp : p ∈ P) (Y Z : M K) (v : V K) :
    words b s Y ⬝ᵥ (exteriorFan a s p v * words c s Z) = v ⬝ᵥ Y *ᵥ Z *ᵥ p := by
  rw [exteriorFan_apply,(h (dy_cols hp v)).words_dot,dy,vecMulVec_mul,vecMulVec_mul,trace_vecMulVec]
  rw [dotProduct_mulVec,dotProduct_mulVec,dotProduct_comm]

namespace Moving

section

variable (H : Moving a b c P s p q)
    {w z ζ : s → K} {i : s} {v u : V K}

theorem symmetric (Y : M K)
    (hv : ζ * H.fan' v = words c s X) (hu : ζ * H.fan' u = words c s Z)
    (hx : X *ᵥ p = 0) (hz : Z *ᵥ p = 0) :
    words b s Y ⬝ᵥ (H.δ.word ζ * (H.fan' v * H.fan' u)) =
      - (u ⬝ᵥ Y *ᵥ X *ᵥ H.δ.vec p + v ⬝ᵥ Y *ᵥ Z *ᵥ H.δ.vec p) := by
  rw [← mul_assoc,H.tilted_words hv,sub_mul,add_mul,dotProduct_sub,dotProduct_add,
    mul_comm (words _ _ _),mul_assoc ζ,mul_left_comm ζ,mul_assoc ζ,mul_left_comm ζ,hu]
  unfold View.fan'
  rw [left_read H.computes H.hp,left_read H.computes H.movement,left_read H.computes H.hp,
    H.tilt hx,neg_mulVec,mulVec_neg,dotProduct_neg,hz,mulVec_zero,dotProduct_zero]
  abel

/-- Absorb both normalizing factors to restore the derivative of a raw coefficient. -/
def scalar (z : s → K) := (H.fan' q)⁻¹ * ((H.fan' q)⁻¹ * z)

theorem scalar_word (hz : z ∈ H.Z) (v : V K) :
    ∃ Z : M K, H.scalar z * H.fan' v = words c s Z ∧ Z *ᵥ p = 0 := by
  obtain ⟨_,⟨Z,hz,he⟩,ht⟩ := hz v
  refine ⟨Z,?_,(perp_line _ _).mp hz⟩
  apply scale_inj H.live
  rw [he,ht]
  unfold View.m
  rw [ratio_apply]
  funext i
  change H.fan' q i * (((H.fan' q i)⁻¹ * ((H.fan' q i)⁻¹ * z i)) * H.fan' v i) = _
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
  field_simp [H.live i]

theorem scalar_zero (hz : z i = 0) : H.scalar z i = 0 := by
  simp [scalar,hz]

end

variable (H : Moving a b c P s p q)
    {w z ζ x y : s → K} {i : s} {v u : V K}

def probe (v r : V K) : (s → K) →ₗ[K] K :=
  (dotProductBilin K K (words b s (dy v r))).comp
    (scale (exteriorFan a s (H.δ.vec p) q * (H.fan' q)⁻¹))

theorem probe_value (hv : q ⬝ᵥ v = 1) (r : V K) (Z : M K) :
    H.probe v r (scale (H.fan' q) (words c s Z)) = r ⬝ᵥ Z *ᵥ H.δ.vec p := by
  let w := exteriorFan a s (H.δ.vec p) q
  have he : scale (w * (H.fan' q)⁻¹) (scale (H.fan' q) (words c s Z)) = w * words c s Z := by
    funext j
    change (w j * (H.fan' q j)⁻¹) * (H.fan' q j * _) = _
    rw [Pi.mul_apply]
    field_simp [H.live j]
  unfold probe
  rw [LinearMap.comp_apply,he]
  change words b s (dy v r) ⬝ᵥ (w * words c s Z) = _
  unfold w
  rw [left_read H.computes H.movement,dy,dotProduct_mulVec,vecMul_vecMulVec,hv,one_smul]

theorem detect (hv : q ⬝ᵥ v = 1) (hx : x ∈ H.B) :
    x ∈ H.C ↔ ∀ r, H.probe v r x = 0 := by
  constructor
  · intro hx r
    obtain ⟨_,⟨Z,hz,rfl⟩,rfl⟩ := hx
    rw [H.probe_value hv,(perp_vanish _ _).mp hz _ H.movement,dotProduct_zero]
  obtain ⟨_,⟨Z,hz,rfl⟩,rfl⟩ := hx
  intro hr
  refine ⟨_,⟨Z,?_,rfl⟩,rfl⟩
  change Z ∈ perp (byCols P)
  rw [← H.independent.basis H.plane H.hp H.movement,perp_vanish]
  intro y hy
  obtain ⟨t,ht,u,hu,rfl⟩ := mem_sup.mp hy
  have he : Z *ᵥ H.δ.vec p = 0 := dotProduct_eq_zero_iff.mp fun r => by
    rw [dotProduct_comm,← H.probe_value hv];exact hr r
  rw [mulVec_add,(perp_vanish _ _).mp hz _ ht,
    (perp_vanish _ _).mp ((perp_line _ _).mpr he) _ hu,zero_add]

theorem scalar_scale (he : H.scalar z * H.fan' v = words c s Z) :
    z * H.m v = scale (H.fan' q) (words c s Z) := by
  rw [← he]
  unfold scalar View.m
  rw [ratio_apply]
  funext i
  change z i * ((H.fan' q i)⁻¹ * H.fan' v i) =
    H.fan' q i * (((H.fan' q i)⁻¹ * ((H.fan' q i)⁻¹ * z i)) * H.fan' v i)
  field_simp [H.live i]

def diff (z : s → K) := H.δ.word (H.scalar z) * (H.fan' q * H.fan' q)

theorem diff_zero (hz : z i = 0) : H.diff z i = 0 := by
  simp [diff,Velocity.word,H.scalar_zero hz]

theorem formula_derivative (hv : q ⬝ᵥ v = 1) (r : V K)
    (hz : z ∈ H.Z) (hx : x ∈ H.A) (hy : y ∈ H.A) (i : s) :
    words b s (dy (a i *ᵥ p) r) ⬝ᵥ (H.diff z * (x * y)) =
      - (H.fan' q i * H.probe v r (x i • (z*y) + y i • (z*x))) := by
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  obtain ⟨X,hx,hx0⟩ := H.scalar_word hz l
  obtain ⟨Z,hy,hy0⟩ := H.scalar_word hz m
  have he (v : V K) : H.fan' q i * H.m v i = v ⬝ᵥ a i *ᵥ p := by
    rw [mul_comm,← Pi.mul_apply,ratio_mul H.live]
    exact (exteriorFan_at a s p v i).trans (dotProduct_comm _ _)
  have hh : H.diff z * (H.m l * H.m m) = H.δ.word (H.scalar z) * (H.fan' l * H.fan' m) := by
    rw [diff,mul_assoc]
    have h1 (v : V K) : H.fan' q * H.m v = H.fan' v := by rw [mul_comm,ratio_mul H.live]
    rw [mul_mul_mul_comm (H.fan' q),h1,h1]
  rw [hh,H.symmetric _ hx hy hx0 hy0,map_add,map_smul,map_smul,H.scalar_scale hx,
    H.scalar_scale hy,H.probe_value hv,H.probe_value hv,smul_eq_mul,smul_eq_mul,
    mul_add,← mul_assoc,← mul_assoc,he,he,dy,dotProduct_mulVec m (vecMulVec _ _),dotProduct_mulVec l (vecMulVec _ _),
    vecMul_vecMulVec,vecMul_vecMulVec,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,add_comm]

end Moving

end

namespace Skew

abbrev three (B : Space K I) := B.prod (B.prod B)
abbrev Sample (K I : Type) := (I → K) × (I → K) × (I → K)
abbrev vector (i : Axis) : V K := Pi.single i 1

section

variable {m : V K →ₗ[K] (I → K)}

theorem three_dim (B : Space K I) :
    finrank K (three B) = 3 * finrank K B := by
  rw [three,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,
    (Submodule.prodEquiv _ _).finrank_eq,finrank_prod]
  omega

def evaluate (m : V K →ₗ[K] (I → K)) : Sample K I →ₗ[K] (I → K) where
  toFun e := m (vector 0) * e.1 + m (vector 1) * e.2.1 + m (vector 2) * e.2.2
  map_add' := by intros;simp only [Prod.fst_add,Prod.snd_add,mul_add];abel
  map_smul' := by intros;simp only [Prod.smul_fst,Prod.smul_snd,mul_smul_comm,smul_add];rfl

omit [Fintype I] in
theorem evaluate_eq (m : V K →ₗ[K] (I → K)) (B : Space K I) :
    (three B).map (evaluate m) = crossed m.range B := by
  refine le_antisymm ?_ (cross_le.mpr ?_)
  · rintro _ ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,rfl⟩
    exact add_mem (add_mem (crossing (LinearMap.mem_range_self m _) ha)
      (crossing (LinearMap.mem_range_self m _) hb)) (crossing (LinearMap.mem_range_self m _) hc)
  rintro _ ⟨p,rfl⟩ y hy
  refine ⟨(p 0 • y,p 1 • y,p 2 • y),⟨smul_mem _ _ hy,smul_mem _ _ hy,smul_mem _ _ hy⟩,?_⟩
  have he : p 0 • vector 0 + p 1 • vector 1 + p 2 • vector 2 = p := by
    funext j
    fin_cases j <;> simp [vector]
  change m (vector 0) * (p 0 • y) + m (vector 1) * (p 1 • y) +
    m (vector 2) * (p 2 • y) = m p * y
  rw [mul_smul_comm,mul_smul_comm,mul_smul_comm,← smul_mul_assoc,← smul_mul_assoc,
    ← smul_mul_assoc,← add_mul,← add_mul,← map_smul,← map_smul,← map_smul,← map_add,← map_add,he]

abbrev Operator (Z : Space K I) := V K →ₗ[K] Z

def bracket (m : V K →ₗ[K] (I → K)) (f : Operator Z) (p q : V K) :=
  m p * (f q).val - m q * (f p).val

def skewMap (m : V K →ₗ[K] (I → K)) (Z : Space K I) : Operator Z →ₗ[K] Sample K I where
  toFun f := (bracket m f (vector 1) (vector 2),bracket m f (vector 2) (vector 0),
    bracket m f (vector 0) (vector 1))
  map_add' := by intros;apply Prod.ext; · simp [bracket,mul_add];abel
                 apply Prod.ext <;> simp [bracket,mul_add] <;> abel
  map_smul' := by intros;apply Prod.ext; · simp [bracket,smul_sub]
                  apply Prod.ext <;> simp [bracket,smul_sub]

omit [Fintype I] in
theorem in_kernel (m : V K →ₗ[K] (I → K)) (Z : Space K I) :
    (skewMap m Z).range ≤ (evaluate m).ker := by
  rintro _ ⟨f,rfl⟩
  rw [LinearMap.mem_ker]
  simp only [skewMap,evaluate,LinearMap.coe_mk,AddHom.coe_mk,bracket]
  ring

omit [Fintype I] in
theorem in_three (h : crossed m.range Z ≤ B) :
    (skewMap m Z).range ≤ three B := by
  rintro _ ⟨f,rfl⟩
  have he (p q : V K) : bracket m f p q ∈ B := sub_mem
    (h (crossing (LinearMap.mem_range_self m p) (f q).property))
    (h (crossing (LinearMap.mem_range_self m q) (f p).property))
  exact ⟨he _ _,he _ _,he _ _⟩

end

section

variable {m : V K →ₗ[K] (I → K)} {f : Operator Z}

omit [Fintype I] in
theorem extend_basis (R : Lines K) (h : ∀ i, vector i ∈ R) (p : V K) : p ∈ R := by
  have he : (⊤ : Lines K) ≤ R := by
    rw [← (Pi.basisFun K Axis).span_eq]
    exact Submodule.span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ by rw [Pi.basisFun_apply];exact h _
  exact he mem_top

omit [Fintype I] in
theorem right (p : V K) (h : ∀ i, bracket m f p (vector i) ∈ C) (q : V K) :
    bracket m f p q ∈ C := by
  let L : V K →ₗ[K] (I → K) :=
    (scale (m p)).comp (Z.subtype.comp f) - (scale (f p).val).comp m
  have he (v : V K) : L v = bracket m f p v := by
    change m p * (f v).val - (f p).val * m v = m p * (f v).val - m v * (f p).val
    rw [mul_comm (f p).val]
  rw [← he]
  exact extend_basis (C.comap L) (fun i => by rw [Submodule.mem_comap,he];exact h i) _

omit [Fintype I] in
theorem swap (p q : V K) (h : bracket m f p q ∈ C) : bracket m f q p ∈ C := by
  simpa only [bracket,neg_sub] using neg_mem h

omit [Fintype I] in
theorem all_brackets (h : skewMap m Z f ∈ three C) (p q : V K) :
    bracket m f p q ∈ C := by
  have he (i j : Axis) : bracket m f (vector i) (vector j) ∈ C := by
    fin_cases i <;> fin_cases j
    · simp [bracket]
    · exact h.2.2
    · exact swap _ _ h.2.1
    · exact swap _ _ h.2.2
    · simp [bracket]
    · exact h.1
    · exact h.2.1
    · exact swap _ _ h.1
    · simp [bracket]
  exact right _ (fun i => swap _ _ (right _ (he i) _)) _

theorem kernel_vector (hd : finrank K Z = 2) (f : Operator Z) :
    ∃ p ∈ f.ker, p ≠ 0 := by
  have hh := f.finrank_range_add_finrank_ker
  have := f.range.finrank_le
  rw [dimV] at hh
  exact nonzero_of_dim (by omega)

theorem skew_injective (hd : finrank K Z = 2) (hi : Function.Injective m)
    (hc : Clean m.range Z) : Function.Injective (skewMap m Z) := by
  intro g h he
  apply sub_eq_zero.mp
  let f := g - h
  have hf : skewMap m Z f = 0 := (map_sub (skewMap m Z) g h).trans (sub_eq_zero.mpr he)
  change f = 0
  obtain ⟨p,hp,hp0⟩ := kernel_vector hd f
  have hm : m p ≠ 0 := fun h => hp0 (hi (h.trans (map_zero _).symm))
  have hs : skewMap m Z f ∈ three (⊥ : Space K I) := hf.symm ▸ zero_mem _
  apply LinearMap.ext
  intro q
  exact Subtype.ext (by
    by_contra hn
    have hh := hc _ (LinearMap.mem_range_self m p) hm _ (f q).property hn
    have he := all_brackets hs p q
    rw [Submodule.mem_bot,bracket,LinearMap.mem_ker.mp hp,Submodule.coe_zero,mul_zero,sub_zero] at he
    exact hh he)

end

variable {m : V K →ₗ[K] (I → K)}

theorem dependence (hd : finrank K Z = 2) (hi : Function.Injective m)
    (hc : Clean m.range Z) (hl : crossed m.range Z ≤ B) (ht : C ≤ B)
    (hb : finrank K B = 5) (hh : finrank K C = 2)
    (hg : 4 + finrank K (crossed m.range C) ≤ finrank K (crossed m.range B)) :
    ∃ f : Operator Z, f ≠ 0 ∧ ∀ p q, bracket m f p q ∈ C := by
  let R := (skewMap m Z).range
  let F := (evaluate m).ker
  have he : finrank K R = 6 := by
    unfold R
    rw [LinearMap.finrank_range_of_inj (skew_injective hd hi hc)]
    change finrank K (V K →ₗ[K] Z) = 6
    rw [Module.finrank_linearMap K K,dimV,hd]
  have hsub : R ⊔ three C ⊓ F ≤ three B ⊓ F :=
    sup_le (le_inf (in_three hl) (in_kernel _ _))
      (inf_le_inf (Submodule.prod_mono ht (Submodule.prod_mono ht ht)) le_rfl)
  have hec := dim_map (evaluate m) (three C)
  have heb := dim_map (evaluate m) (three B)
  rw [evaluate_eq,three_dim,hh] at hec
  rw [evaluate_eq,three_dim,hb] at heb
  have hm := finrank_mono hsub
  have hu := finrank_sup_add_finrank_inf_eq R (three C ⊓ F)
  have hf : 0 < finrank K ↥(R ⊓ (three C ⊓ F)) := by
    unfold F at *
    omega
  obtain ⟨_,⟨⟨f,rfl⟩,hf,_⟩,hf0⟩ := nonzero_of_dim hf
  exact ⟨f,fun he => hf0 (by rw [he,map_zero]),all_brackets hf⟩

end Skew

/-- Either a multiplier times the two conductor words gives C, or
one conductor word times a plane of multipliers gives C. -/
def Factors (A Z C : Space K I) : Prop :=
  (∃ x ∈ A, x ≠ 0 ∧ action Z x = C) ∨ ∃ z ∈ Z, z ≠ 0 ∧ C ≤ action A z

theorem factors (m : V K →ₗ[K] (I → K)) (hd : finrank K Z = 2) (hi : Function.Injective m)
    (hc : Clean m.range Z) (hl : crossed m.range Z ≤ B) (ht : C ≤ B)
    (hb : finrank K B = 5) (hh : finrank K C = 2)
    (hg : 4 + finrank K (crossed m.range C) ≤ finrank K (crossed m.range B)) :
    Factors m.range Z C := by
  obtain ⟨f,hf,hs⟩ := Skew.dependence hd hi hc hl ht hb hh hg
  have hk (p : V K) (hp : p ∈ f.ker) (q : V K) : m p * (f q).val ∈ C := by
    have hh := hs p q
    rwa [Skew.bracket,LinearMap.mem_ker.mp hp,Submodule.coe_zero,mul_zero,sub_zero] at hh
  by_cases hu : Function.Surjective f
  · obtain ⟨p,hp,hp0⟩ := Skew.kernel_vector hd f
    have hm : m p ≠ 0 := fun h => hp0 (hi (h.trans (map_zero _).symm))
    refine Or.inl ⟨_,LinearMap.mem_range_self m p,hm,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨q,hq⟩ := hu ⟨z,hz⟩
      change m p * z ∈ C
      simpa only [hq] using hk p hp q
    have hk' : Z ⊓ (scale (m p)).ker = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun z hz => by_contra fun hn =>
        hc _ (LinearMap.mem_range_self m p) hm _ hz.1 hn hz.2
    have he := dim_map (scale (m p)) Z
    rw [hk',finrank_bot] at he
    unfold action
    omega
  obtain ⟨q,hq⟩ : ∃ q, f q ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let z := (f q).val
  have hz : z ≠ 0 := fun he => hq (Subtype.ext he)
  let A := f.ker.map m
  have ha : 2 ≤ finrank K A := by
    have ht := f.finrank_range_add_finrank_ker
    have hh : finrank K f.range < finrank K Z := by
      exact (finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hu))).trans_eq
        (finrank_top _ _)
    rw [dimV] at ht
    unfold A
    rw [dim_inj _ _ hi]
    omega
  have he : action A z ≤ C := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change z * m p ∈ C
    rw [mul_comm]
    exact hk p hp q
  have hz' : A ⊓ (scale z).ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro y ⟨⟨p,hp,rfl⟩,hy⟩
    by_contra hn
    exact hc.symm _ (f q).property hz _ (LinearMap.mem_range_self m p) hn hy
  have hm := dim_map (scale z) A
  rw [hz',finrank_bot] at hm
  have he' := Submodule.eq_of_le_of_finrank_le he (by unfold action;omega)
  exact Or.inr ⟨_,(f q).property,hz,he'.ge.trans
    (Submodule.map_mono (show A ≤ m.range from fun _ ⟨v,_,hv⟩ => ⟨v,hv⟩))⟩

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace View

variable (H : View a b c P s p q)

theorem separate_inside (hd : 4 ≤ finrank K H.D)
    (hs : Disjoint (spots H.D) (spots H.C)) :
    H.D.comap (words b s) ⊔ perp (hull b sᶜ) = ⊤ := by
  let T := H.D.comap (words b s)
  have he := dim_map (words b s) T
  have hh : T.map (words b s) = H.D := Submodule.map_comap_eq_self H.left
  rw [hh] at he
  have hbot : T ⊓ perp (hull b sᶜ) = ⊥ := by
    let R := perp (byCols P)
    have hl := full_rows_dim (normal_line H.plane) (perp_cols P).le
    have hc := (H.formula.cycle.cycle.computes (Set.Subset.refl (active c R))).left_dim
    have hdim : width b (active c R) + finrank K (perp (hull b (active c R))) = 9 := perp_dim _
    rw [perp_cols,rows_dim,normal_line H.plane] at hl
    have ht : perp (hull b (active c R)) = ⊥ := Submodule.finrank_eq_zero.mp (by
      unfold R at *
      rw [perp_cols] at *
      omega)
    apply le_antisymm _ bot_le
    rw [← ht]
    intro Y hy
    refine mem_perp_hull.mpr ?_
    intro i hi
    by_cases h : i ∈ s
    · by_contra hn
      have hw : words b s Y ∈ H.D := hy.1
      exact Set.disjoint_left.mp hs (show (⟨i,h⟩ : s) ∈ spots H.D from ⟨_,hw,hn⟩)
        ((H.hit_C _).mpr hi)
    exact mem_perp_hull.mp hy.2 i h
  have hm := finrank_sup_add_finrank_inf_eq T (perp (hull b sᶜ))
  rw [hbot,finrank_bot] at hm
  have ht := Submodule.finrank_le (T ⊔ perp (hull b sᶜ))
  rw [dimM] at ht
  have := ncard_parts s
  have := H.size
  have := H.length
  have := width_le b sᶜ
  have hw : width b sᶜ + finrank K (perp (hull b sᶜ)) = 9 := perp_dim _
  apply Submodule.eq_top_of_finrank_eq
  rw [dimM]
  change finrank K ↥(T ⊔ perp (hull b sᶜ)) = 9
  omega

/-- Four independent tests missing the labels see every multiplier. -/
theorem surround (hd : 4 ≤ finrank K H.D)
    (hs : Disjoint (spots H.D) (spots H.C)) {u : s → K} (hu : u ∈ H.A) (hu0 : u ≠ 0) :
    ∃ d ∈ H.D, u * d ≠ 0 := by
  by_contra! h
  obtain ⟨v,rfl⟩ := hu
  have hv : v ≠ 0 := fun h => hu0 (by rw [h,map_zero])
  obtain ⟨Z,hZ,hz⟩ := nonzero_of_dim (A := perp (hull c s)) (by rw [H.inner.1];decide)
  have he (Y : M K) : dy p v * Y * Z = 0 := by
    obtain ⟨Y,hY,Y',hY',rfl⟩ := mem_sup.mp (show Y ∈ H.D.comap (words b s) ⊔ perp (hull b sᶜ)
      by rw [H.separate_inside hd hs];exact mem_top)
    have h1 : dy p v * Y = 0 := by
      rw [← (H.computes (dy_cols H.hp v)).factor,← exteriorFan_apply,← ratio_mul H.live v,
        mul_right_comm,h _ hY,zero_mul,map_zero]
    have h2 : Y' * Z = 0 := by
      have hZ' : seen c Z ⊆ sᶜ := fun i hi hs => hi (mem_perp_hull.mp hZ i hs)
      rw [← (H.formula.cycle.cycle.gives hZ').factor_right]
      have ht : words b sᶜ Y' = 0 := funext fun i => mem_perp_hull.mp hY' _ i.property
      rw [ht,zero_mul,map_zero]
    rw [Matrix.mul_add,h1,zero_add,Matrix.mul_assoc,h2,Matrix.mul_zero]
  obtain ⟨r,hr⟩ := dual_vector hv
  apply hz
  ext i j
  have hh := he (dy r (Pi.single i 1))
  rw [dy,dy,vecMulVec_mul_vecMulVec,hr,one_smul,vecMulVec_mul] at hh
  have ht := dy_inj H.hp0 (hh.trans (vecMulVec_zero _).symm)
  simpa using congrFun ht j

end View

end

/-- Four classes, each having at most one projective pair of factors. -/
def Groups (A C : Space K I) (g : I → Fin 4) :=
  ∀ i j, Hit C i → Hit C j → g i = g j → ¬Pair A i j ∧ ¬Pair C i j

omit [Fintype I] in
theorem joined {g : I → Fin 4} (h : Groups A C (g := g)) (h1 : (1 : I → K) ∈ A)
    (hi : Hit C i) (hj : Hit C j) (he : g i = g j) : ¬Pair (crossed A C) i j := by
  obtain ⟨ha,hc⟩ := h i j hi hj he
  obtain ⟨r,hr⟩ := hi.shared (fun h => hc ⟨hi,h⟩)
  let W := (LinearMap.proj j - r • (LinearMap.proj i : (I → K) →ₗ[K] K)).ker
  have hw : crossed A C ≤ W := by
    refine cross_le.mpr ?_
    intro x hx c hc
    change x j * c j - r * (x i * c i) = 0
    rw [hit_eq h1 ha _ hx,hr _ hc]
    ring
  rintro ⟨_,w,hw',hw0⟩
  have hh : w j - r * w i = 0 := hw hw'.1
  exact hw0 (by rw [sub_eq_zero.mp hh,show w i = 0 from hw'.2,mul_zero])

/-- Once a product has dimension four, no coupling remains between
the four groups. -/
theorem masked (A : Space K I) (g : I → Fin 4) (hd : 4 ≤ finrank K A)
    (hg : ∀ i j, Hit A i → Hit A j → g i = g j → ¬Pair A i j) (d : Fin 4)
    (w : I → K) (hw : w ∈ A) :
    (fun i => if g i = d then w i else 0) ∈ A := by
  obtain ⟨x,_,hx⟩ := nonzero_of_dim (A := A) (by omega)
  obtain ⟨k,_⟩ := Function.ne_iff.mp hx
  have hpt (r : Fin 4) : ∃ i : I, ∀ j : I, Hit A j → g j = r → Hit A i ∧ g i = r := by
    by_cases h : ∃ j, Hit A j ∧ g j = r
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun _ _ _ => hj⟩
    exact ⟨k,fun i hi he => False.elim (h ⟨i,hi,he⟩)⟩
  choose p hp using hpt
  have hh (i : I) : ∃ r : K, ∀ x ∈ A, x i = r * x (p (g i)) := by
    by_cases h : Hit A i
    · obtain ⟨hi,he⟩ := hp (g i) _ h rfl
      exact hi.shared (fun hs => hg _ i hi h he ⟨hi,hs⟩)
    exact ⟨0,fun x hx => by rw [zero_mul];exact by_contra fun hn => h ⟨x,hx,hn⟩⟩
  choose r hr using hh
  let L : (Fin 4 → K) →ₗ[K] (I → K) := LinearMap.pi fun i => r i • LinearMap.proj (g i)
  have he : A = L.range := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro z hz
      exact ⟨z ∘ p,funext fun i => (hr i _ hz).symm⟩
    have := L.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at this
    omega
  rw [he]
  refine ⟨fun j => if j = d then w (p j) else 0,?_⟩
  funext i
  change r i * (if g i = d then w (p (g i)) else 0) = _
  split
  · exact (hr i _ hw).symm
  rw [mul_zero]

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

structure Parallel (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K)
    extends View a b c P s p q where
  free : Free toView.A toView.C
  g : I → Fin 4
  groups : Groups toView.A toView.C (fun i : s => g i)
  four : 4 ≤ finrank K (crossed toView.A toView.C)

namespace Parallel

section

variable (H : Parallel a b c P s p q)
    {w z : s → K} {d : Fin 4}

abbrev packet (r : Fin 4) := {i ∈ labels c P s | H.g i = r}
abbrev F := crossed H.A H.C

theorem at_point {d : Fin 4} (hi : i ∈ H.packet d) : atLine a p (H.packet d) :=
  ⟨_,H.point ⟨_,hi.1.1⟩,fun j hj => H.ordered _ ⟨j,hj.1.1⟩
    (H.groups ⟨_,hi.1.1⟩ ⟨_,hj.1.1⟩ ((H.hit_C _).mpr hi.1.2) ((H.hit_C _).mpr hj.1.2)
      (hi.2.trans hj.2.symm)).1⟩

theorem shape' (d : Fin 4) : oneImage a P (H.packet d) ∨ oneForm a P (H.packet d) := by
  rcases (H.packet d).eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact Or.inr ⟨0,by simp [h]⟩
  exact H.shape _ (fun _ h => h.1.1) (H.at_point hi)

def mask (d : Fin 4) : (s → K) →ₗ[K] (s → K) :=
  scale (fun i => if H.g i = d then 1 else 0)

theorem mask_apply (d : Fin 4) (w : s → K) (i : s) :
    H.mask d w i = if H.g i = d then w i else 0 := by
  change (if H.g i = d then (1:K) else 0) * w i = _
  split <;> simp only [one_mul,zero_mul]

theorem isolate (d : Fin 4) (hw : w ∈ H.F) : H.mask d w ∈ H.F := by
  have hh (i : s) (h : Hit H.F i) : Hit H.C i :=
    hit_cross (Z := H.A) (by rwa [cross_comm])
  rw [show H.mask d w = _ from funext (H.mask_apply d w)]
  exact masked H.F _ H.four (fun _ _ hi hj he => joined H.groups ⟨_,H.unit⟩
    (hh _ hi) (hh _ hj) he) _ _ hw

theorem in_F (v : V K) (hw : w ∈ exteriorTests c s P) :
    words a s (dy p v) * w ∈ H.F := by
  rw [F,View.C,H.tests_cross,← exteriorFan_apply]
  exact mult_mem _ _ hw

theorem zero_F (Y : M K) (hw : w ∈ H.F) : words b s Y ⬝ᵥ w = 0 := by
  rw [F,View.C,H.tests_cross] at hw
  exact H.computes.exterior_orth H.hp _ ⟨Y,rfl⟩ _ hw

omit [Fintype I] in
theorem zero_outside (hw : w ∈ exteriorTests c s P) (i : s)
    (hi : i.val ∉ labels c P s) : w i = 0 := by
  obtain ⟨Z,hz,rfl⟩ := hw
  exact by_contra fun hn => hi ⟨i.property,Z,hz,hn⟩

theorem decomposition {x : V K} (hx : x ∈ P) (d : Fin 4) :
    ∃ r : s → K, ∀ v : V K, ∃ t : K, ∀ i : s, i.val ∈ H.packet d →
      words a s (dy x v) i = r i * words a s (dy p v) i + t * words a s (dy p q) i := by
  rcases H.shape' d with ⟨L,hL,h⟩|⟨X,h⟩
  · have hh (i : s) : ∃ t : K, i.val ∈ H.packet d → t • (a i *ᵥ p) = a i *ᵥ x := by
      by_cases hi : i.val ∈ H.packet d
      · obtain ⟨t,ht⟩ := direction_multiple hL (h _ hi _ H.hp) (H.nonzero i) (h _ hi _ hx)
        exact ⟨t,fun _ => ht⟩
      exact ⟨0,fun h => False.elim (hi h)⟩
    choose r hr using hh
    refine ⟨r,fun v => ⟨0,fun i hi => ?_⟩⟩
    rw [zero_mul,add_zero]
    change trace (a i * dy x v) = r i * trace (a i * dy p v)
    rw [dy,dy,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,← hr i hi,
      smul_dotProduct,smul_eq_mul]
  rcases (H.packet d).eq_empty_or_nonempty with h0 | ⟨j,hj⟩
  · exact ⟨0,fun _ => ⟨0,by simp [h0]⟩⟩
  have he (j : I) (hj : j ∈ H.packet d) : ∃ r : K, ∀ u ∈ P, ∀ v,
      trace (a j * dy u v) = r * trace (X * dy u v) := by
    obtain ⟨r,hr⟩ := h j hj
    exact ⟨r,fun u hu v => by
      rw [dy,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,← hr u hu,
        smul_dotProduct,smul_eq_mul]⟩
  obtain ⟨r,hr⟩ := he j hj
  have hz : trace (X * dy p q) ≠ 0 := by
    have hh : trace (a j * dy p q) ≠ 0 := H.live ⟨j,hj.1.1⟩
    rw [hr _ H.hp] at hh
    exact right_ne_zero_of_mul hh
  refine ⟨0,fun v => ⟨trace (X * dy x v) / trace (X * dy p q),fun i hi => ?_⟩⟩
  obtain ⟨t,ht⟩ := he _ hi
  rw [Pi.zero_apply,zero_mul,zero_add]
  change trace (a i * dy x v) = _ * trace (a i * dy p q)
  rw [ht _ hx,ht _ H.hp,mul_left_comm _ t,div_mul_cancel₀ _ hz]

theorem mixed (hx : x ∈ P) : ∃ r : s → K, ∀ v : V K, ∀ w ∈ exteriorTests c s P,
    words a s (dy x v) * w - r * (words a s (dy p v) * w) ∈ H.F := by
  choose r hr using H.decomposition hx
  refine ⟨fun i => r (H.g i) i,fun v w hw => ?_⟩
  choose t ht using fun d => hr d v
  let f := words a s (dy p q) * w
  suffices hh : words a s (dy x v) * w - (fun i : s => r (H.g i) i) * (words a s (dy p v) * w)
      = ∑ d, t d • (H.mask d f) from
    hh ▸ sum_mem fun d _ => smul_mem _ _ (H.isolate d (H.in_F _ hw))
  funext i
  rw [Finset.sum_apply,sum_eq_single (H.g i)]
  · rw [Pi.smul_apply,H.mask_apply,ite_eq_left rfl,smul_eq_mul]
    by_cases hi : i.val ∈ labels c P s
    · simp only [Pi.sub_apply,Pi.mul_apply,f,ht (H.g i) _ ⟨hi,rfl⟩]
      ring
    simp [f,zero_outside hw i hi]
  · intro j _ hj
    rw [Pi.smul_apply,H.mask_apply,ite_eq_right (Ne.symm hj),smul_zero]
  simp

theorem dot_mul' (u v w : s → K) : (u * v) ⬝ᵥ w = u ⬝ᵥ (v * w) := by
  simp only [dotProduct,Pi.mul_apply,mul_assoc]

theorem separate (hx : x ∈ P) (Y : M K) (v : V K) (hw : w ∈ exteriorTests c s P)
    (d : Fin 4) :
    words b s Y ⬝ᵥ H.mask d (words a s (dy x v) * w) = 0 := by
  obtain ⟨r,hr⟩ := H.mixed hx
  have he (v : V K) (z : s → K) (hz : z ∈ exteriorTests c s P) :
      (words b s Y * r) ⬝ᵥ (H.fan' v * z) = 0 := by
    have hh := H.zero_F Y (hr v z hz)
    have ht := H.computes.exterior_zero hx hx v _ (LinearMap.mem_range_self (words b s) Y) _ hz
    rw [exteriorFan_apply] at ht
    rw [dotProduct_sub,ht,zero_sub,neg_eq_zero] at hh
    unfold View.fan'
    rw [exteriorFan_apply,dot_mul']
    exact hh
  have hm := H.isolate d (H.in_F v hw)
  rw [F,View.C,H.tests_cross] at hm
  have ht := mult_orth (K ∙ (words b s Y * r)) (exteriorTests c s P) H.fan'
    (by
      intro v x hx w hw
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
      rw [smul_dotProduct,he _ _ hw,smul_zero]) _ (mem_span_singleton_self _) _ hm
  have hh := H.zero_F Y (H.isolate d (hr v w hw))
  rw [map_sub,dotProduct_sub] at hh
  rw [sub_eq_zero.mp hh]
  refine Eq.trans ?_ ht
  rw [dot_mul',mask]
  congr 1
  exact mul_left_comm _ _ _

theorem nonzero_packet (hi : i ∈ H.packet d) :
    ∃ Z ∈ perp (byCols P), H.packet d ⊆ seen c Z := by
  obtain ⟨Z,hz,hi'⟩ := hi.1.2
  refine ⟨Z,hz,fun j hj => ?_⟩
  have hh := (H.groups ⟨j,hj.1.1⟩ ⟨i,hi.1.1⟩ ((H.hit_C _).mpr hj.1.2)
    ((H.hit_C _).mpr hi.1.2) (hj.2.trans hi.2.symm)).2
  intro hn
  apply hh
  refine ⟨(H.hit_C _).mpr hj.1.2,_,⟨⟨_,⟨Z,hz,rfl⟩,rfl⟩,?_⟩,mul_ne_zero (H.live _) hi'⟩
  change _ * trace (c j * Z) = 0
  rw [hn,mul_zero]

theorem matrix_sep (Y : M K) (hz : Z ∈ perp (byCols P)) (d : Fin 4)
    (hx : X ∈ byCols P) :
    (words b (H.packet d) Y) ⬝ᵥ (words a (H.packet d) X * words c (H.packet d) Z) = 0 := by
  let t := H.packet d
  let L : M K →ₗ[K] K := (dotProductBilin K K (words b t Y)).comp
    ((scale (words c t Z)).comp (words a t))
  rw [mul_comm]
  suffices hh : byCols P ≤ L.ker from hh hx
  refine cols_le_iff.mpr ?_
  intro x hx v
  let f := fun i : I => trace (b i * Y) * (trace (a i * dy x v) * trace (c i * Z))
  have he : t.toFinset = s.toFinset.filter (· ∈ t) := by
    ext i
    simp only [Set.mem_toFinset,mem_filter]
    exact ⟨fun hi => ⟨hi.1.1,hi⟩,And.right⟩
  change (words b t Y) ⬝ᵥ (words c t Z * words a t (dy x v)) = 0
  rw [mul_comm,dotProduct]
  change ∑ i : t, f i = 0
  rw [← sum_subtype (p := (· ∈ t)) t.toFinset (fun i => Set.mem_toFinset) f,
    he,sum_filter,sum_subtype (p := (· ∈ s)) _ (fun i => Set.mem_toFinset)
      (fun i => if i ∈ t then f i else 0)]
  refine Eq.trans ?_ (H.separate hx Y v (w := words c s Z) ⟨_,hz,rfl⟩ d)
  apply sum_congr rfl
  intro i _
  rw [H.mask_apply]
  by_cases hi : i.val ∈ labels c P s
  · simp only [t,packet,Set.mem_ofPred_eq,hi,true_and]
    split
    · rfl
    rw [mul_zero]
  have hn := zero_outside (s := s) (w := words c s Z) ⟨_,hz,rfl⟩ i hi
  have hi' : i.val ∉ t := fun ht => hi ht.1
  rw [ite_eq_right hi',Pi.mul_apply,hn,mul_zero]
  simp

theorem estimate (hi : i ∈ H.packet d) :
    width b (H.packet d) + readWidth a (byCols P) (H.packet d) ≤ (H.packet d).ncard := by
  obtain ⟨Z,hz,hz'⟩ := H.nonzero_packet hi
  have hn (i : H.packet d) : words c (H.packet d) Z i ≠ 0 := hz' i.property
  rw [← read_rank,readWidth,← dim_inj (((byCols P).map (words a (H.packet d)))) _ (scale_inj hn),
    ← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,rfl⟩ _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
  have he := H.matrix_sep Y hz d hx
  rw [mul_comm] at he
  exact he

end

variable (H : Parallel a b c P s p q) {d : Fin 4}
include H

theorem intact (ha : atLine a p t) (hl : byCols P ≤ hull c (s \ t)) :
    width c (s \ t) = 8 := by
  by_contra ht
  have hm := width_mono c (Set.sdiff_subset : s \ t ⊆ s)
  have := H.short
  obtain ⟨Z,hz,hn⟩ := outside (A := perp (hull c (s \ t))) (B := perp (hull c s))
    (by have := dim_perp_hull c (s \ t);rw [H.inner.1];omega)
  rw [mem_perp_hull] at hn
  push Not at hn
  obtain ⟨i,hi,hzi⟩ := hn
  have hit : i ∈ t := by_contra fun h => hzi (mem_perp_hull.mp hz i ⟨hi,h⟩)
  obtain ⟨L,hL,hav⟩ := ha
  let w := scale (H.fan' q) (words c s Z)
  have hw : w ∈ H.C := ⟨_,⟨Z,perp_anti hl hz,rfl⟩,rfl⟩
  have hw0 : w ≠ 0 := fun h => mul_ne_zero (H.live ⟨i,hi⟩) hzi (congrFun h ⟨i,hi⟩)
  obtain ⟨j,hj,hj'⟩ := H.free ⟨i,hi⟩ w hw hw0
  have hjt : j.val ∈ t := by
    by_contra h
    exact hj' (show H.fan' q j * trace (c j*Z) = 0 by
      rw [mem_perp_hull.mp hz _ ⟨j.property,h⟩,mul_zero])
  exact H.one L hL ⟨i,hi⟩ j (hav _ hit) (hav _ hjt) hj

theorem ceiling (hi : i ∈ H.packet d) : (H.packet d).ncard ≤ 3 := by
  have hL : H.packet d ⊆ s := fun _ h => h.1.1
  rcases H.shape' d with ⟨L,hl,h⟩|h
  · let t := Side.face a P s L
    have ht : H.packet d ⊆ t := fun j hj => ⟨hL hj,h _ hj⟩
    have he := H.intact (t := t) ⟨L,hl,fun _ hi => hi.2 _ H.hp⟩ (H.short_block hl rfl)
    have hw := H.square_count hl (show Side.face a P s L = t from rfl)
    have hu := column_ruling_dim hl (H.long_block hl (show Side.face a P s L = t from rfl))
    have hj : rectangle P (rightDirs (missing b s t)) < hull c t := by
      refine lt_of_le_not_ge (H.computes.supported_rect H.plane t) ?_
      intro hsub
      exact inactive.mpr (by rw [perp_perp];exact (hsub (mem_hull c (ht hi))).1) hi.1.2
    have hh := finrank_lt_finrank_of_lt hj
    rw [rect_dim H.plane] at hh
    have hh' : 2 * count b s t < width c t := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hu) hh
    have := count_sum c s t
    have := width_le c t
    have := Set.ncard_mono ht
    omega
  obtain ⟨hl,hh⟩ := Edge.one_read H.formula H.plane H.active_eq.le hL (Edge.one_read_of_one_form h)
  rw [H.intact (H.at_point hi) hl,H.size] at hh
  omega

theorem rank_cap (d : Fin 4) : width b (H.packet d) ≤ 1 := by
  rcases (H.packet d).eq_empty_or_nonempty with h0 | ⟨i,hi⟩
  · have := width_le b (H.packet d)
    rw [h0,Set.ncard_empty] at *
    omega
  have he := H.estimate hi
  by_cases hn : readWidth a (byCols P) (H.packet d) ≤ 1
  · have ht : H.packet d ⊆ s := fun _ h => h.1.1
    have hh : readWidth a (byCols P) (H.packet d) ≠ 0 := fun h =>
      (read_zero _ _ _).mp h hi (H.active_eq.ge hi.1.1)
    obtain ⟨hl,hh'⟩ := Edge.one_read H.formula H.plane H.active_eq.le ht hn
    rw [H.intact (H.at_point hi) hl,H.size] at hh'
    omega
  have := H.ceiling hi
  omega

theorem impossible : False := by
  have hp : labels c P s = H.packet 0 ∪ H.packet 1 ∪ H.packet 2 ∪ H.packet 3 := by
    ext i
    simp only [Set.mem_union,packet,Set.mem_ofPred_eq]
    generalize H.g i = g
    fin_cases g <;> simp
  have he := H.label_width
  rw [hp] at he
  have := width_union b (H.packet 0 ∪ H.packet 1 ∪ H.packet 2) (H.packet 3)
  have := width_union b (H.packet 0 ∪ H.packet 1) (H.packet 2)
  have := width_union b (H.packet 0) (H.packet 1)
  have := H.rank_cap 0
  have := H.rank_cap 1
  have := H.rank_cap 2
  have := H.rank_cap 3
  omega

end Parallel

theorem Plot.unpacked (H : Plot a b c P s p q) {g : s → Fin 4} (h : Groups H.A H.C g) : False := by
  let G := fun i : I => if hi : i ∈ s then g ⟨i,hi⟩ else 0
  have he : (fun i : s => G i) = g := by
    funext i
    exact dite_eq_left i.property
  exact Parallel.impossible (⟨H.toView,H.free,G,he.symm ▸ h,H.crossing_bound⟩ :
    Parallel a b c P s p q)

theorem Plot.varies (H : Plot a b c P s p q) :
    ∃ i j : s, Hit H.C i ∧ Hit H.C j ∧ ¬Pair H.C i j ∧ Pair H.A i j := by
  by_contra ht
  apply H.unpacked (g := fun i => H.ray i)
  intro i j hi hj he
  obtain ⟨w,hw,hw',he'⟩ := H.zero (H.ray i)
  have hn : ¬Pair H.C i j := fun h =>
    hw' (h.sparse H.dim_C hw ((he' i).mpr (Or.inr rfl)) ((he' j).mpr (Or.inr he.symm)))
  exact ⟨fun h => ht ⟨i,j,hi,hj,hn,h⟩,hn⟩

end

omit [Fintype I] in
theorem hit_action (hi : Hit (action A x) i) : Hit A i ∧ x i ≠ 0 := by
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := hi
  exact ⟨⟨z,hz,right_ne_zero_of_mul h⟩,left_ne_zero_of_mul h⟩

omit [Fintype I] in
theorem action_sub {x : I → K} (hx : x ∈ Z) : action A x ≤ crossed A Z := by
  rintro _ ⟨y,hy,rfl⟩
  change x * y ∈ _
  exact mul_comm y x ▸ crossing hy hx

theorem action_size (h : Clean A Z) (hz : z ∈ Z) (hz0 : z ≠ 0) :
    finrank K (action A z) = finrank K A := by
  have he : A ⊓ (scale z).ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
    by_contra fun hn => h.symm _ hz hz0 _ hx.1 hn hx.2
  have hh := dim_map (scale z) A
  rwa [he,finrank_bot,add_zero] at hh

omit [Fintype I] in
theorem exchange (A Z : Space K I) (x : I → K) :
    action (crossed A Z) x ≤ crossed A (action Z x) := by
  rw [action,map_le_iff_le_comap,cross_le]
  intro y hy z hz
  exact show x * (y*z) ∈ crossed A (action Z x) by
    rw [mul_left_comm]
    exact crossing hy (show x * z ∈ action Z x from ⟨z,hz,rfl⟩)

theorem one_root (h : Clean A Z) (hz : finrank K Z = 2)
    (ht : finrank K (crossed A Z) ≤ finrank K A + 1) (hi : Hit Z i) (hj : Hit Z j)
    (ha : Pair A i j) : Pair Z i j := by
  by_contra hh
  obtain ⟨z,hz,hz',hzi⟩ := can_kill hz i
  have hzj : z j = 0 := by_contra fun hn => hh ⟨hi,z,⟨hz,hzi⟩,hn⟩
  have he : Pair (crossed A Z) i j := ⟨hit_mult ha.1 hi le_rfl,
    hit_mult ha.2 hj (silenced _ _ _)⟩
  have hl : action A z ≤ crossed A Z ⊓ silent i ⊓ silent j := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨action_sub hz ⟨_,hx,rfl⟩,show z i*x i = 0 by rw [hzi,zero_mul]⟩,
      show z j*x j = 0 by rw [hzj,zero_mul]⟩
  have := finrank_mono hl
  have := he.loss
  have := action_size h hz hz'
  omega

theorem local_nonzero (h1 : (1 : I → K) ∈ A) (hr : Reads A B C D)
    (hs : Stable A D) (hi : Hit D i) (hx : x ∈ A) (he : action B x ≤ crossed A C) :
    x i = 0 := by
  obtain ⟨k,hk,hk'⟩ := hr
  obtain ⟨w,hw,hwi,hw0⟩ := hs.project_hit h1 hi
  obtain ⟨z,hz,hz'⟩ := hk' _ _ hw hwi (fun h => hw0 (h ▸ rfl))
  have hl : crossed A C ≤ ((dotProductBilin K K w).comp (scale k)).ker := by
    apply cross_le.mpr
    intro x hx c hc
    change w ⬝ᵥ (k * (x*c)) = 0
    rw [mul_left_comm]
    simpa only [dotProduct,Pi.mul_apply,mul_assoc,mul_left_comm,mul_comm]
      using hk _ (hs (crossing hx hw)) _ hc
  have he' : w ⬝ᵥ (k * (x*z)) = 0 := hl (he ⟨z,hz,rfl⟩)
  suffices hh : x i * (w ⬝ᵥ (k*z)) = 0 from (mul_eq_zero.mp hh).resolve_right hz'
  refine Eq.trans ?_ he'
  rw [dotProduct,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : Pair A i j
  · rw [hwi _ hj,zero_mul,zero_mul,mul_zero]
  rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,hit_eq h1 hj _ hx]
  ring

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

structure Duo (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K)
    extends Plot a b c P s p q where
  dim_Z : finrank K toView.Z = 2

namespace Duo

variable (H : Duo a b c P s p q)
    {x y z w : s → K} {i j : s}

theorem four : 4 ≤ finrank K H.D := by
  have := H.lower_bound
  have := H.dim_Z
  omega

theorem advance : H.D ≤ crossed H.A H.D := by
  intro d hd
  simpa only [one_mul] using crossing (show (1 : s → K) ∈ H.A from ⟨_,H.unit⟩) hd

theorem step : 4 + finrank K (crossed H.A H.C) ≤ finrank K (crossed H.A H.B) :=
  (Nat.add_le_add_right (H.four.trans (finrank_mono H.advance)) _).trans H.gap

theorem steady (ht : 5 ≤ finrank K (crossed H.A H.C)) : Stable H.A H.D := by
  have := H.gap
  have := H.max_B
  have := H.four
  exact (Submodule.eq_of_le_of_finrank_le H.advance (by omega)).ge

theorem smooth : Clean H.A H.Z := H.clean H.free H.crossing_bound

theorem no_horizontal (hx : x ∈ H.A) (hx0 : x ≠ 0) (he : action H.Z x = H.C) : False := by
  have hb : crossed H.A H.Z = H.B := by
    refine Submodule.eq_of_le_of_finrank_le H.product ?_
    by_contra ht
    obtain ⟨i,j,hi,hj,hh,ha⟩ := H.varies
    rw [← he] at hi hj hh
    obtain ⟨hi,hxi⟩ := hit_action hi
    obtain ⟨hj,hxj⟩ := hit_action hj
    have := H.dim_B
    have := H.dim_A
    exact hh (pair_scale (one_root H.smooth H.dim_Z (by omega) hi hj ha) hxi hxj)
  have he' : action H.B x ≤ crossed H.A H.C := by
    rw [← hb,← he]
    exact exchange _ _ _
  have hs : Stable H.A H.D := by
    have hz : H.B ⊓ (scale x).ker = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro b hb'
      obtain ⟨v,rfl⟩ := hx
      have hv : v ≠ 0 := fun h => hx0 (by rw [h,map_zero])
      have h := H.fill_scaled _ hb'.1 _ hv hb'.2
      obtain ⟨z,hz,rfl⟩ := he.ge h
      funext i
      have hxi : H.m v i * (H.m v i * z i) = 0 := congrFun (LinearMap.mem_ker.mp hb'.2) i
      rcases mul_eq_zero.mp hxi with h|h
      · change H.m v i * z i = 0
        rw [h,zero_mul]
      exact h
    have hh := finrank_mono he'
    have hm := dim_map (scale x) H.B
    rw [hz,finrank_bot,H.dim_B] at hm
    exact H.steady (by unfold action at hh;omega)
  have h0 (i : s) (hi : Hit H.D i) : x i = 0 :=
    local_nonzero (A := H.A) ⟨_,H.unit⟩ H.reads hs hi hx he'
  have hdis : Disjoint (spots H.D) (spots H.C) := Set.disjoint_left.mpr fun i hi hj =>
    (hit_action (show Hit (action H.Z x) i by rw [he];exact hj)).2 (h0 i hi)
  obtain ⟨d,hd,hnd⟩ := H.surround H.four hdis hx hx0
  apply hnd
  funext i
  rw [Pi.mul_apply]
  by_cases h : d i = 0
  · rw [h,mul_zero];rfl
  rw [h0 _ ⟨d,hd,h⟩,zero_mul];rfl

theorem vertical : ∃ z ∈ H.Z, z ≠ 0 ∧ H.C ≤ action H.A z := by
  exact (factors H.m H.dim_Z H.injective H.smooth H.product H.sub H.dim_B H.dim_C H.step).resolve_left
    (by rintro ⟨_,hx,hx0,he⟩;exact H.no_horizontal hx hx0 he)

end Duo

theorem zw (H : View a b c P s p q) {z x : s → K} (hz : z ∈ H.Z) (hx : x ∈ H.A) :
    z * x ∈ H.B := by
  rw [mul_comm]
  exact H.product (crossing hx hz)

namespace Moving

variable (H : Moving a b c P s p q)
    {w z ζ x y u v : s → K}

/-- A quadric on the support of a conductor word has every
polar linear form mapping that word into the label code. -/
theorem polar (hz : z ∈ H.Z) (hx : x ∈ H.A) (hy : y ∈ H.A)
    (hu : u ∈ H.A) (hv : v ∈ H.A) (he : z * (x*y) = z * (u*v)) (i : s) :
    z * (x i • y + y i • x - (u i • v + v i • u)) ∈ H.C := by
  obtain ⟨f,hf⟩ := dual_vector H.hq
  have hh : H.diff z * (x*y) = H.diff z * (u*v) := by
    funext j
    simp only [Pi.mul_apply]
    by_cases hj : z j = 0
    · rw [H.diff_zero hj,zero_mul,zero_mul]
    exact congrArg (_ * ·) (mul_left_cancel₀ hj (congrFun he j))
  rw [mul_sub,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,mul_smul_comm]
  refine (H.detect hf (sub_mem (add_mem (smul_mem _ _ (zw H.toView hz hy))
      (smul_mem _ _ (zw H.toView hz hx)))
    (add_mem (smul_mem _ _ (zw H.toView hz hv)) (smul_mem _ _ (zw H.toView hz hu))))).mpr ?_
  intro r
  have ht := H.formula_derivative hf r hz hx hy i
  rw [hh,H.formula_derivative hf _ hz hu hv,neg_inj] at ht
  rw [map_sub,sub_eq_zero,(mul_left_cancel₀ (H.live i) ht)]

end Moving

namespace Duo

variable (H : Duo a b c P s p q)
    {r z x y u v : s → K}

theorem radical (M : Moving a b c P s p q) (hx : x ∈ H.A) (hy : y ∈ H.A)
    (hu : u ∈ H.A) (hv : v ∈ H.A) (he : ∀ z ∈ H.Z, z * (x*y) = z * (u*v)) (i : s) :
    x i • y + y i • x = u i • v + v i • u := by
  let r := x i • y + y i • x - (u i • v + v i • u)
  have hr : r ∈ H.A := sub_mem (add_mem (smul_mem _ _ hy) (smul_mem _ _ hx))
    (add_mem (smul_mem _ _ hv) (smul_mem _ _ hu))
  have hl : action H.Z r ≤ H.C := by
    rintro _ ⟨z,hz,rfl⟩
    change r*z ∈ H.C
    rw [mul_comm]
    exact M.polar hz hx hy hu hv (he _ hz) i
  by_contra hn
  have hr0 : r ≠ 0 := sub_ne_zero.mpr hn
  exact H.no_horizontal hr hr0 (Submodule.eq_of_le_of_finrank_le hl (by
    rw [action_size H.smooth.symm hr hr0,H.dim_Z,H.dim_C]))

end Duo

end

omit [Fintype I] in
theorem extract (hxy : Apart K x y) :
    ∃ l : (I → K) →ₗ[K] K, l x = 1 ∧ l y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy.symm.1
  have hi : y i ≠ 0 := hi
  let l := fun j : I => LinearMap.proj j - (y j / y i) • (LinearMap.proj i : (I → K) →ₗ[K] K)
  obtain ⟨j,hj⟩ : ∃ j, l j x ≠ 0 := by
    by_contra! h
    apply hxy.symm.2
    refine mem_span_singleton.mpr ⟨x i / y i,funext fun j => ?_⟩
    have hj : x j - y j / y i * x i = 0 := h j
    rw [Pi.smul_apply,smul_eq_mul,sub_eq_zero.mp hj,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm]
  have hy : l j y = 0 := by
    change y j - y j / y i * y i = 0
    rw [div_mul_cancel₀ _ hi,sub_self]
  exact ⟨(l j x)⁻¹ • l j,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hj],
    by rw [LinearMap.smul_apply,hy,smul_zero]⟩

omit [Fintype I] in
theorem equal_polar [CharP K 3] (hxy : Apart K x y)
    (hp : ∀ i, x i • v + v i • x = y i • u + u i • y) : v ∈ K ∙ y := by
  obtain ⟨l,hx,hy⟩ := extract hxy
  have he : l v • x + v = l u • y := by
    funext i
    have hh := congrArg l (hp i)
    simp only [map_add,map_smul,smul_eq_mul,hx,hy,mul_one,mul_zero,add_zero] at hh
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (l v),hh,mul_comm]
  have hh := congrArg l he
  rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,mul_one,smul_zero,← two_mul] at hh
  have hn : (2 : K) ≠ 0 := by
    intro h
    have he : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    have : (1:K) = 0 := by linear_combination he - h
    exact one_ne_zero this
  rw [(mul_eq_zero.mp hh).resolve_left hn,zero_smul,zero_add] at he
  exact mem_span_singleton.mpr ⟨_,he.symm⟩

omit [Fintype I] in
theorem clean_apart (h : Clean A Z) (hz : z ∈ Z) (hw : w ∈ Z) (hzw : Apart K z w)
    (hx : x ∈ A) (hy : y ∈ A) (hxy : z*x = w*y) (hn : z*x ≠ 0) : Apart K x y := by
  have hx0 : x ≠ 0 := fun h => hn (by rw [h,mul_zero])
  refine ⟨hx0,?_⟩
  rintro ht
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
  apply h.symm _ (sub_mem hz (smul_mem _ r hw)) _ _ hx hx0
  · rw [sub_mul,smul_mul_assoc,hxy,mul_smul_comm,sub_self]
  · exact sub_ne_zero.mpr fun he => hzw.symm.2 (mem_span_singleton.mpr ⟨_,he.symm⟩)

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

namespace Duo

variable [CharP K 3] (H : Duo a b c P s p q)
    (M : Moving a b c P s p q) {z w x y u v : s → K}
include M

theorem single_relation (hz : z ∈ H.Z) (hw : w ∈ H.Z) (hzw : Apart K z w)
    (hx : x ∈ H.A) (hy : y ∈ H.A) (hxy : z*x = w*y) (hn : z*x ≠ 0)
    (hu : u ∈ H.A) (hv : v ∈ H.A) (huv : z*u = w*v) : v ∈ K ∙ y := by
  apply equal_polar (clean_apart H.smooth hz hw hzw hx hy hxy hn)
  intro i
  apply H.radical M hx hv hy hu
  intro t ht
  obtain ⟨r,s,rfl⟩ := hzw.expand H.dim_Z hz hw ht
  have he : z * (x*v) = z * (y*u) := by
    rw [← mul_assoc,hxy,mul_right_comm w y,← huv,← mul_assoc z y,mul_right_comm z u]
  have hf : w * (x*v) = w * (y*u) := by
    rw [← mul_assoc,← mul_assoc,mul_right_comm w x,← huv,← hxy,mul_right_comm z u]
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,he,hf]

theorem total_product (hz : z ∈ H.Z) (hw : w ∈ H.Z) (hzw : Apart K z w) :
    action H.A z ⊔ action H.A w = H.B ∧
    ∃ x ∈ H.A, ∃ y ∈ H.A, Apart K x y ∧ z*x = w*y ∧ z*x ≠ 0 := by
  have hl : action H.A z ⊔ action H.A w ≤ H.B :=
    sup_le ((action_sub hz).trans H.product) ((action_sub hw).trans H.product)
  have he := finrank_sup_add_finrank_inf_eq (action H.A z) (action H.A w)
  rw [action_size H.smooth hz hzw.1,action_size H.smooth hw hzw.symm.1,H.dim_A] at he
  have := finrank_mono hl
  have := H.dim_B
  obtain ⟨d,hd,hd'⟩ := nonzero_of_dim (A := action H.A z ⊓ action H.A w) (by omega)
  obtain ⟨⟨x,hx,rfl⟩,y,hy,hy'⟩ := hd
  change w*y = z*x at hy'
  refine ⟨Submodule.eq_of_le_of_finrank_le hl ?_,x,hx,y,hy,
    clean_apart H.smooth hz hw hzw hx hy hy'.symm hd',hy'.symm,hd'⟩
  have hs : action H.A z ⊓ action H.A w ≤ K ∙ (z*x) := by
    rintro _ ⟨⟨u,hu,rfl⟩,v,hv,hv'⟩
    change w*v = z*u at hv'
    obtain ⟨r,hr⟩ := mem_span_singleton.mp
      (H.single_relation M hz hw hzw hx hy hy'.symm hd' hu hv hv'.symm)
    refine mem_span_singleton.mpr ⟨r,?_⟩
    change r • (z*x) = z*u
    rw [← hv',← hy',← hr,mul_smul_comm]
  have hh := finrank_mono hs
  change z * x ≠ 0 at hd'
  rw [finrank_span_singleton hd'] at hh
  omega

end Duo

end

end Lemmata.MatmulRank23.Ternary.Splice
