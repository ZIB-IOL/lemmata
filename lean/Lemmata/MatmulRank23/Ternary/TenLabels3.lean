module

public import Lemmata.MatmulRank23.Ternary.TenLabels2

/-!
# Ten positions in a physical six-space (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

open Border

namespace Ordinary

variable {κ η : V F₃} {o : I} {τ : I → F₃}
    (h : Ordinary a b c s P Q κ η o τ i X)
include h

theorem plane_image :
    (extent a b c s X).range = rectangle (normal (F₃ ∙ η)) (F₃ ∙ (κ ᵥ* X)) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro Z hZ
    obtain ⟨z,rfl⟩ := mem_rows_ray.mp hZ.2
    have hz := dot_at_line.mp ((dy_cols_iff h.nonzero).mp hZ.1)
    have he := h.external X z
    rw [hz,zero_smul,add_zero] at he
    exact ⟨dy z κ,he⟩
  rw [rect_dim (plane_normal (finrank_span_singleton h.eta)),finrank_span_singleton h.nonzero]
  exact h.site.image.dim.trans h.pair.le

theorem dimension : finrank F₃ (extent a b c s X).range = 2 := by
  rw [h.plane_image,rect_dim (plane_normal (finrank_span_singleton h.eta)),
    finrank_span_singleton h.nonzero]

theorem kernel : (extent a b c s X).ker = perp (hull b (part a P i)) :=
  h.site.image.exact_ker (h.dimension.trans h.pair.symm)

theorem direction (Y : M F₃) :
    extent a b c s X Y ∈ byRows (F₃ ∙ (κ ᵥ* X)) ∧ η ᵥ* extent a b c s X Y = 0 := by
  have he := h.plane_image.le (LinearMap.mem_range_self _ Y)
  exact ⟨he.2,(col_zero (normal_normal (F₃ ∙ η))).mpr he.1⟩

theorem distinguished : ∃ u : V F₃, η ⬝ᵥ u = 1 ∧ condense a c sᶜ τ X = dy u (κ ᵥ* X) := by
  obtain ⟨z,hz⟩ := dual_vector h.eta
  obtain ⟨y,hy⟩ := mem_rows_ray.mp (h.direction (dy z κ)).1
  have he := (h.direction (dy z κ)).2
  rw [hy,dy_project'] at he
  have hy₀ := (smul_eq_zero.mp he).resolve_right h.nonzero
  have hp := h.external X z
  rw [probe,hy,hz,one_smul] at hp
  refine ⟨z-y,by rw [dotProduct_sub,hz,hy₀,sub_zero],?_⟩
  rw [dy,sub_vecMulVec]
  exact eq_sub_of_add_eq' hp

theorem projected_output (Y : M F₃) :
    remains a (trimmed b τ o) c (sᶜ \ {o}) X Y ∈ byRows (F₃ ∙ (κ ᵥ* X)) := by
  obtain ⟨u,_,hu⟩ := h.distinguished
  rw [h.residual,hu]
  exact add_mem (h.direction Y).1 (smul_mem _ _ (dy_rows (Submodule.mem_span_singleton_self _) u))

theorem contracted (Y : M F₃) :
    η ᵥ* remains a (trimmed b τ o) c (sᶜ \ {o}) X Y = trace (b o * Y) • (κ ᵥ* X) := by
  obtain ⟨u,hu,he⟩ := h.distinguished
  rw [h.residual,he,vecMul_add,(h.direction Y).2,zero_add,vecMul_smul,dy_project',hu,one_smul]

theorem common (hz : ∀ i' ∈ part a P i, b i' *ᵥ z = 0) :
    dy z (κ ᵥ* X) = (η ⬝ᵥ z) • condense a c sᶜ τ X := by
  have he := h.external X z
  have hy : dy z κ ∈ perp (hull b (part a P i)) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    rw [dy,mul_vecMulVec,hz j hj,zero_vecMulVec,trace_zero]
  rw [probe,LinearMap.mem_ker.mp (h.kernel.ge hy),zero_add] at he
  exact he.symm

theorem normalized (hz : ∀ i' ∈ part a P i, b i' *ᵥ z = 0) (hn : z ≠ 0) : η ⬝ᵥ z ≠ 0 := by
  intro he
  have hh := h.common hz
  rw [he,zero_smul] at hh
  exact h.nonzero (dy_inj hn (hh.trans (vecMulVec_zero z).symm))

end Ordinary

namespace Missing

variable {κ η : V F₃} {o : I} {τ : I → F₃}
    (h : Missing a b c s P Q κ η o τ i X)
include h

theorem in_square : X ∈ rectangle Q (normal P) :=
  ⟨(col_zero h.norm).mp h.vanish,h.site.rows⟩

theorem dimension : finrank F₃ (extent a b c s X).range = 2 := by
  exact le_antisymm (h.site.image.dim.trans h.pair.le)
    ((h.missing_lb h.in_square h.site.outer).trans (finrank_mono (h.contained h.in_square.1)))

theorem kernel : (extent a b c s X).ker = perp (hull b (part a P i)) :=
  h.site.image.exact_ker (h.dimension.trans h.pair.symm)

theorem same : (remains a (trimmed b τ o) c (sᶜ \ {o}) X).range =
    (extent a b c s X).range :=
  Submodule.eq_of_le_of_finrank_le (h.contained h.in_square.1)
    (h.dimension.le.trans (h.missing_lb h.in_square h.site.outer))

theorem rank_two : finrank F₃ (remains a (trimmed b τ o) c (sᶜ \ {o}) X).range = 2 := by
  rw [h.same,h.dimension]

theorem special : condense a c sᶜ τ X ∈ (remains a (trimmed b τ o) c (sᶜ \ {o}) X).range :=
  h.same.ge (h.ambient h.in_square.1)

theorem common (hz : ∀ i' ∈ part a P i, b i' *ᵥ z = 0) (hn : η ⬝ᵥ z ≠ 0) :
    condense a c sᶜ τ X = 0 := by
  have he := h.external X z
  have hy : dy z κ ∈ perp (hull b (part a P i)) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    rw [dy,mul_vecMulVec,hz j hj,zero_vecMulVec,trace_zero]
  rw [probe,LinearMap.mem_ker.mp (h.kernel.ge hy),zero_add,h.vanish,dy,vecMulVec_zero] at he
  exact (smul_eq_zero.mp he).resolve_left hn

theorem kills (hz : ∀ i' ∈ part a P i, b i' *ᵥ z = 0) (hn : η ⬝ᵥ z ≠ 0) (r : V F₃) :
    remains a (trimmed b τ o) c (sᶜ \ {o}) X (dy z r) = 0 := by
  have hy : dy z r ∈ perp (hull b (part a P i)) := by
    refine mem_perp_hull.mpr fun j hj => ?_
    rw [dy,mul_vecMulVec,hz j hj,zero_vecMulVec,trace_zero]
  rw [h.residual,h.common hz hn,smul_zero,add_zero]
  exact LinearMap.mem_ker.mp (h.kernel.ge hy)

end Missing

end

section

variable {X Y Z D E F : M F₃} {P Q L R : Lines F₃}
    {p q r x y z u v w : V F₃} {i j k l : Axis}

theorem apart_slide (hp : Apart F₃ p q) (t : F₃) : Apart F₃ p (q - t • p) := by
  refine ⟨hp.1,fun hz => hp.2 ?_⟩
  simpa using add_mem hz (smul_mem _ t (Submodule.mem_span_singleton_self p))

theorem through_vertex {f : M F₃ →ₗ[F₃] F₃}
    (hQ : finrank F₃ Q = 2) (hP : finrank F₃ P = 2)
    (hp : p ∈ Q) (hq : q ∈ Q) (hx : x ∈ P) (hy : y ∈ P)
    (hp' : Apart F₃ p q) (hx' : Apart F₃ x y) (ha : f (dy p x) = 0) :
    (∃ p q x y, TriangleFrame (rectangle Q P ⊓ f.ker) p q x y) ∨
    ∃ q y, q ∈ Q ∧ y ∈ P ∧ Apart F₃ p q ∧ Apart F₃ x y ∧
      FourVertices (rectangle Q P ⊓ f.ker) (dy p x) (dy q y)
        (dy (p+q) (x+y)) (dy (p-q) (x-y)) := by
  by_cases hv : f (dy p y) = 0
  · left
    by_cases hw : f (dy q x) = 0
    · exact ⟨p,q,x,y,hp',hx',⟨dy_rect hp hx,ha⟩,⟨dy_rect hq hx,hw⟩,⟨dy_rect hp hy,hv⟩⟩
    let d := f (dy q y) / f (dy q x)
    refine ⟨p,q,y-d • x,x,hp',(apart_slide hx' d).symm,
      ⟨dy_rect hp (sub_mem hy (smul_mem _ _ hx)),?_⟩,
      ⟨dy_rect hq (sub_mem hy (smul_mem _ _ hx)),?_⟩,⟨dy_rect hp hx,ha⟩⟩
    · change f (dy p (y-d • x)) = 0
      rw [show dy p (y-d • x) = dy p y - d • dy p x by
        rw [dy,vecMulVec_sub,vecMulVec_smul],map_sub,map_smul,hv,ha,smul_zero,sub_zero]
    change f (dy q (y-d • x)) = 0
    rw [show dy q (y-d • x) = dy q y - d • dy q x by
      rw [dy,vecMulVec_sub,vecMulVec_smul],map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hw,
      sub_self]
  let d := f (dy q y) / f (dy p y)
  let z := q - d • p
  have hz : z ∈ Q := sub_mem hq (smul_mem _ _ hp)
  have he : f (dy z y) = 0 := by
    rw [show dy z y = dy q y - d • dy p y by
      rw [dy,show z = q - d • p from rfl,sub_vecMulVec,smul_vecMulVec],
      map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]
  by_cases hw : f (dy z x) = 0
  · exact Or.inl ⟨z,p,x,y,(apart_slide hp' d).symm,hx',
      ⟨dy_rect hz hx,hw⟩,⟨dy_rect hp hx,ha⟩,⟨dy_rect hz hy,he⟩⟩
  let e := -f (dy p y) / f (dy z x)
  have hf := (apart_slide hp' d).rescale (div_ne_zero (neg_ne_zero.mpr hv) hw)
  refine Or.inr ⟨e • z,y,smul_mem _ _ hz,hy,hf,hx',rectangle_vertices hQ hP hp
    (smul_mem _ _ hz) hx hy hf hx' ha ?_ hv ?_⟩
  · rw [show dy (e • z) y = e • dy z y from smul_vecMulVec _ _ _,map_smul,he,smul_zero]
  rw [show dy (e • z) x = e • dy z x from smul_vecMulVec _ _ _,map_smul,smul_eq_mul]
  exact div_mul_cancel₀ _ hw

/-- A rank-one matrix in a hyperplane of the square either yields
a triangle or can serve as the first of four projective vertices.
Use the same coordinates before and after the pivot operation. -/
theorem square_vertex {S : Family F₃}
    (hQ : finrank F₃ Q = 2) (hP : finrank F₃ P = 2)
    (hs : S ≤ rectangle Q P) (hd : finrank F₃ S = 3) (ha : X ∈ S) (hr : X.rank = 1) :
    (∃ p q x y, TriangleFrame S p q x y) ∨
    ∃ p x q y, X = dy p x ∧ q ∈ Q ∧ x ∈ P ∧ y ∈ P ∧
      Apart F₃ p q ∧ Apart F₃ x y ∧
      FourVertices S (dy p x) (dy q y) (dy (p+q) (x+y)) (dy (p-q) (x-y)) := by
  obtain ⟨p,x,hp₀,hx₀,rfl⟩ := as_dy hr
  have hp := (dy_cols_iff hx₀).mp (hs ha).1
  have hx := (dy_rows_iff hp₀).mp (hs ha).2
  obtain ⟨q,hq,hq₀⟩ := outside (A := Q) (B := F₃ ∙ p)
    (by rw [hQ,finrank_span_singleton hp₀];decide)
  obtain ⟨y,hy,hy₀⟩ := outside (A := P) (B := F₃ ∙ x)
    (by rw [hP,finrank_span_singleton hx₀];decide)
  obtain ⟨f,he,_⟩ := hyperplane_functional hQ hP hs hd
  rw [he] at ha
  have hv := through_vertex (f := f) hQ hP hp hq hx hy ⟨hp₀,hq₀⟩ ⟨hx₀,hy₀⟩ ha.2
  rw [← he] at hv
  refine hv.imp_right ?_
  rintro ⟨q,y,hq,hy,hm,hn,hc⟩
  exact ⟨p,x,q,y,rfl,hq,hx,hy,hm,hn,hc⟩

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- The same nine positions occur at a symmetric square in two ways. With ten
positions we remove a pivot and adjust the second list. With nine we use the
original list. In both cases the labels on the atom remain unchanged. -/
structure SquareSection (I : Type) [Fintype I] where
  a : I → M F₃
  b : I → M F₃
  c : I → M F₃
  s : Set I
  P : Lines F₃
  Q : Lines F₃
  p : V F₃
  q : V F₃
  x : V F₃
  y : V F₃
  r : V F₃
  t : V F₃
  u : V F₃
  v : V F₃
  short : Apart F₃ x y
  second : q ∈ Q
  left : x ∈ normal P
  right : y ∈ normal P
  rp : r ⬝ᵥ p = 1
  rq : r ⬝ᵥ q = 0
  tp : t ⬝ᵥ p = 0
  tq : t ⬝ᵥ q = 1
  xu : x ⬝ᵥ u = 1
  xv : x ⬝ᵥ v = 0
  yu : y ⬝ᵥ u = 0
  yv : y ⬝ᵥ v = 1
  points : FourVertices (perp (hull c s)) (dy p x) (dy q y)
    (dy (p+q) (x+y)) (dy (p-q) (x-y))
  atom : Atomic c a b (dy p x)
  sites : Set I
  labels : I → M F₃
  formula : Formula a b c
  size : sites.ncard = 9
  within : seen c (dy p x) ⊆ sites
  agrees : ∀ i ∈ seen c (dy p x), labels i = b i
  computes : Computes c a labels sites (perp (hull c s))
  spans : ∀ ⦃X : M F₃⦄, X ∈ rectangle Q (normal P) → X ∉ perp (hull c s) →
    perp (hull c s) ⊔ F₃ ∙ X = rectangle Q (normal P)
  vanish : ∀ i, twoVanish (trace (c i * dy p x)) (trace (c i * dy q y))
    (trace (c i * dy (p+q) (x+y))) (trace (c i * dy (p-q) (x-y)))

/-- The ten-position case after removing its pivot. -/
structure Mirror (I : Type) [Fintype I] extends SquareSection I where
  κ : V F₃
  η : V F₃
  o : I
  τ : I → F₃
  base : Pivot a b c s P Q κ η o τ
  J : Axis → I
  X : Axis → M F₃
  trio : Trio a b c s P J X
  removed : sites = sᶜ \ {o}
  adjusted : labels = trimmed b τ o
  kp : κ ⬝ᵥ p = 0
  atom_zero : ∀ ⦃i⦄, i ∈ seen c (dy p x) → τ i = 0

theorem Pivot.classify {κ η : V F₃} {o : I} {τ : I → F₃} (h : Pivot a b c s P Q κ η o τ) :
    (∃ p q x y, TriangleFrame (perp (hull c s)) p q x y) ∨ Nonempty (Mirror I) := by
  obtain ⟨A,hA,hR,hw⟩ := h.atom
  rcases square_vertex h.core.cols h.plane h.core.sub h.triple hA hR with
    hf|⟨p,x,q',y',rfl,hq',hx,hy',hpq,hxy,hc⟩
  · exact Or.inl hf
  obtain ⟨r,t,hpr,hqr,hpt,hqt⟩ := dual_two hpq
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_two hxy
  obtain ⟨J,D,hd⟩ := h.trio
  rw [dotProduct_comm] at hpr hqr hpt hqt

  have ha : Atomic c a b (dy p x) := ⟨h.formula.cycle.cycle,h.count,hR,hw⟩
  have hk : κ ⬝ᵥ p = 0 := by
    have hh := h.projected hc.inside.1
    rw [dy_project'] at hh
    exact (smul_eq_zero.mp hh).resolve_right hxy.1
  have inner (i) (hi : i ∈ seen c (dy p x)) : i ∈ sᶜ := fun he => hi (mem_perp_hull.mp hc.inside.1 i he)
  have hz (i) (hi : i ∈ seen c (dy p x)) : τ i = 0 := by
    have he := h.scalar i (inner i hi)
    rw [ha.kill_b hk hi] at he
    exact (smul_eq_zero.mp he.symm).resolve_right h.eta
  refine Or.inr ⟨⟨⟨a,b,c,s,P,Q,p,q',x,y',r,t,u,v,
    hxy,hq',hx,hy',hpr,hqr,hpt,hqt,hxu,hxv,hyu,hyv,hc,ha,sᶜ \ {o},
    trimmed b τ o,h.formula,h.nine,?_,?_,h.retained_opt,fun _ => h.square_complete,
    h.core.two_vanish hc (fun i _ => ha.nz_all_a i)⟩,κ,η,o,τ,h,J,D,hd,rfl,rfl,hk,hz⟩⟩
  · intro i hi
    refine ⟨inner i hi,fun he => ?_⟩
    have ht := hz i hi
    rw [show i = o from he,h.unit] at ht
    exact one_ne_zero ht
  · intro i hi
    rw [trimmed,hz i hi,zero_smul,sub_zero]

end

section

variable {I E : Type} [Fintype I] [AddCommGroup E] [Module F₃ E] [FiniteDimensional F₃ E]
  {s : Set I} {f : I → E} {g : E → I → F₃} {i j : I}

structure Resolution (s : Set I) (f : I → E) (g : E → I → F₃) : Prop where
  size : s.ncard = finrank F₃ E
  expr : ∀ z, ∑ i ∈ s.toFinset, g z i • f i = z

namespace Resolution

variable (h : Resolution s f g)
include h

theorem unique (u v : I → F₃)
    (huv : ∑ i ∈ s.toFinset, u i • f i = ∑ i ∈ s.toFinset, v i • f i) (hi : i ∈ s) :
    u i = v i := by
  let L := Fintype.linearCombination F₃ (fun i : s => f i)
  have he (u : I → F₃) : L (fun i : s => u i) = ∑ i ∈ s.toFinset, u i • f i := by
    rw [show L = _ from rfl,Fintype.linearCombination_apply]
    exact (Finset.sum_subtype s.toFinset (fun j => Set.mem_toFinset)
      (fun j => u j • f j)).symm
  have hd : finrank F₃ (s → F₃) = finrank F₃ E := by
    rw [Module.finrank_pi,← h.size,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  have hl : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
      (fun z => ⟨_,(he (g z)).trans (h.expr z)⟩)
  exact congrFun (hl ((he u).trans (huv.trans (he v).symm))) ⟨i,hi⟩

theorem independent (u : I → F₃) (hu : ∑ i ∈ s.toFinset, u i • f i = 0)
    (hi : i ∈ s) : u i = 0 :=
  h.unique u 0 (by simpa using hu) hi

theorem coordinate (hi : i ∈ s) (hj : j ∈ s) :
    g (f j) i = if i = j then 1 else 0 := by
  refine h.unique _ (fun i => if i = j then 1 else 0) ?_ hi
  rw [h.expr,sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj)]
  · simp
  intro k _ hkj
  simp [hkj]

omit [FiniteDimensional F₃ E] in
theorem agree {V : Type} [AddCommGroup V] [Module F₃ V]
    (A B : E →ₗ[F₃] V) (he : ∀ i ∈ s, A (f i) = B (f i)) (z : E) : A z = B z := by
  rw [← h.expr z,map_sum,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,he i (Set.mem_toFinset.mp hi)]

theorem scale {A : Module.End F₃ E} {d : I → F₃}
    (he : ∀ z, A z = ∑ i ∈ s.toFinset, (d i * g z i) • f i) (hi : i ∈ s) :
    A (f i) = d i • f i := by
  rw [he,sum_eq_single_of_mem i (Set.mem_toFinset.mpr hi)]
  · rw [h.coordinate hi hi,ite_eq_left rfl,mul_one]
  intro j hj hji
  rw [h.coordinate (Set.mem_toFinset.mp hj) hi,ite_eq_right hji,mul_zero,zero_smul]

omit [FiniteDimensional F₃ E] in
theorem commute {A B : Module.End F₃ E} {d e : I → F₃}
    (ha : ∀ i ∈ s, A (f i) = d i • f i) (hb : ∀ i ∈ s, B (f i) = e i • f i) (z : E) :
    A (B z) = B (A z) := by
  refine h.agree (A.comp B) (B.comp A) (fun i hi => ?_) z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,hb i hi,map_smul,ha i hi,map_smul,hb i hi,
    smul_comm]

omit [FiniteDimensional F₃ E] in
theorem cube {A : Module.End F₃ E} {d : I → F₃}
    (ha : ∀ i ∈ s, A (f i) = d i • f i) (z : E) : A (A (A z)) = A z := by
  have ht (x : F₃) : x * (x * x) = x := by revert x;decide
  refine h.agree (A.comp (A.comp A)) A (fun i hi => ?_) z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ha i hi,map_smul,map_smul,ha i hi,
    map_smul,ha i hi,← mul_smul,←mul_smul,mul_assoc,ht]

theorem pulls {A : Module.End F₃ E} {d : I → F₃}
    (ha : ∀ i ∈ s, A (f i) = d i • f i) (hi : i ∈ s) (z : E) :
    g (A z) i = d i * g z i := by
  refine h.unique _ (fun j => d j * g z j) ?_ hi
  rw [h.expr,← h.expr z,map_sum]
  simp only [h.expr]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul,ha j (Set.mem_toFinset.mp hj),←mul_smul,mul_comm]

end Resolution

end

namespace SquareSection

variable {I : Type} [Fintype I] (h : SquareSection I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev A := dy h.p h.x
abbrev B := dy h.q h.y
abbrev C := dy h.p h.y + dy h.q h.x
abbrev S := seen h.c h.A
abbrev H := perp (hull h.c h.s)
abbrev R := h.sites \ h.S
abbrev b' := h.labels
abbrev f (Y : M F₃) (i : I) := trace (h.c i * Y)
abbrev M₀ (Y : M F₃) := remains h.a h.b' h.c h.sites Y

theorem A_in : h.A ∈ h.H := h.points.inside.1
theorem B_in : h.B ∈ h.H := h.points.inside.2.1

theorem plus : dy (h.p+h.q) (h.x+h.y) = h.A + h.B + h.C := by
  unfold A B C dy
  rw [add_vecMulVec,vecMulVec_add,vecMulVec_add]
  abel

theorem minus : dy (h.p-h.q) (h.x-h.y) = h.A + h.B - h.C := by
  unfold A B C dy
  rw [sub_vecMulVec,vecMulVec_sub,vecMulVec_sub]
  abel

theorem C_in : h.C ∈ h.H := by
  have he := h.points.inside.2.2.1
  rw [h.plus] at he
  simpa using sub_mem he (add_mem h.A_in h.B_in)

theorem same_b (hi : i ∈ h.S) : h.b' i = h.b i := h.agrees i hi

theorem sub : h.S ⊆ h.sites := h.within

theorem six : h.R.ncard = 6 := by
  have hh : h.S.ncard = 3 := h.atom.weight
  rw [R,Set.ncard_sdiff h.sub,h.size,hh]

end SquareSection

namespace Mirror

open SquareSection

variable {I : Type} [Fintype I] (h : Mirror I)

abbrev Zeta (Y : M F₃) := condense h.a h.c h.sᶜ h.τ Y

theorem error_eq (X : M F₃) :
    h.M₀ X = remains h.a (trimmed h.b h.τ h.o) h.c (h.sᶜ \ {h.o}) X := by
  rw [M₀,b',h.removed,h.adjusted]

theorem kq : h.κ ⬝ᵥ h.q = 0 := by
  have ha := h.base.projected h.B_in
  rw [B,dy_project'] at ha
  exact (smul_eq_zero.mp ha).resolve_right h.short.symm.1

end Mirror

namespace SquareSection

variable {I : Type} [Fintype I] (h : SquareSection I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev e (i : I) := h.a i *ᵥ h.u
def coord (z : V F₃) (i : I) := h.f h.A i * ((h.r ᵥ* h.b i) ⬝ᵥ z)
abbrev coeff (X : M F₃) (i : I) := h.f X i / h.f h.A i
abbrev d := h.coeff h.C

def atomMap (X : M F₃) : Module.End F₃ (V F₃) where
  toFun z := probe h.a h.b h.c h.S X h.r z *ᵥ h.u
  map_add' z w := by rw [probe_add,add_mulVec]
  map_smul' t z := by rw [probe_right,smul_mulVec,RingHom.id_apply]

abbrev D := h.atomMap h.C

theorem atomMap_apply (X : M F₃) (z : V F₃) :
    h.atomMap X z = probe h.a h.b h.c h.S X h.r z *ᵥ h.u := rfl

theorem atomMap_scale (X : M F₃) (i : I) (hi : i ∈ h.S) :
    h.atomMap X (h.e i) = h.coeff X i • h.e i := by
  rw [h.atomMap_apply,e,h.atom.probe_focus h.rp h.xu hi,smul_mulVec]

theorem basis : Resolution h.S h.e h.coord := by
  constructor
  · rw [Module.finrank_pi]
    exact h.atom.weight
  intro z
  have he := probe_full (r := h.r) (z := z) h.formula (Set.Subset.refl h.S)
  rw [probe_sum,A,dy_project',h.rp,one_smul] at he
  have ht := congrArg (· *ᵥ h.u) he
  rw [sum_mulVec,dy_project,h.xu,one_smul] at ht
  simp only [smul_mulVec] at ht
  exact ht

theorem D_e (i : I) (hi : i ∈ h.S) : h.D (h.e i) = h.d i • h.e i :=
  h.atomMap_scale h.C i hi

theorem D_pulls (hi : i ∈ h.S) (z : V F₃) : h.coord (h.D z) i = h.d i * h.coord z i :=
  h.basis.pulls h.D_e hi z

theorem atom_coeff (hi : i ∈ h.S) : h.coeff h.B i = h.d i * h.d i - 1 := by
  have hh := h.vanish i
  rw [h.plus,h.minus,mul_add,mul_sub,mul_add,trace_sub,trace_add,trace_add] at hh
  have hcalc : ∀ a b d : F₃, twoVanish a b (a+b+d) (a+b-d) →
      a ≠ 0 → b*a = d*d - a*a := by unfold twoVanish;decide
  have hn : h.f h.A i ≠ 0 := hi
  unfold d coeff
  field_simp
  simpa only [pow_two] using hcalc _ _ _ hh hi

theorem at_B (z : V F₃) : h.atomMap h.B z = h.D (h.D z) - z := by
  refine h.basis.agree (h.atomMap h.B) (h.D.comp h.D - LinearMap.id) (fun i hi => ?_) z
  rw [h.atomMap_scale h.B i hi,h.atom_coeff hi,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,h.D_e i hi,map_smul,h.D_e i hi,sub_smul,one_smul,←mul_smul]

theorem atom_right (X : M F₃) (z : V F₃) :
    probe h.a h.b' h.c h.S X h.t z = 0 := by
  refine probe_zero fun i hi => Or.inr (Or.inl ?_)
  rw [h.same_b hi,h.atom.kill_b h.tp hi]

theorem atom_left (X : M F₃) (z : V F₃) :
    probe h.a h.b' h.c h.S X h.r z = dy (h.atomMap X z) h.x := by
  have he : probe h.a h.b' h.c h.S X h.r z = probe h.a h.b h.c h.S X h.r z := by
    rw [probe_sum,probe_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [h.same_b (Set.mem_toFinset.mp hi)]
  rw [he,h.atomMap_apply]
  have hm : probe h.a h.b h.c h.S X h.r z ∈ byRows (F₃ ∙ h.x) := by
    have hh : hull h.a h.S ≤ byRows (F₃ ∙ h.x) := by
      refine hull_le.mpr fun i hi => ?_
      obtain ⟨v,hv⟩ := h.atom.dy_a hi
      exact mem_rows_ray.mpr ⟨v,hv.symm⟩
    exact hh (hull_mono _ Set.inter_subset_left probe_mem)
  obtain ⟨v,hv⟩ := mem_rows_ray.mp hm
  rw [hv,dy_project,h.xu,one_smul]

end SquareSection

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

abbrev PairV := V F₃ × V F₃
abbrev PairEnd := Module.End F₃ PairV
abbrev VecEnd := Module.End F₃ (V F₃)

namespace SquareSection

variable (h : SquareSection I)

def wrap : M F₃ →ₗ[F₃] PairV where
  toFun X := (X *ᵥ h.u,X *ᵥ h.v)
  map_add' X Y := by rw [add_mulVec,add_mulVec];rfl
  map_smul' t X := by rw [smul_mulVec,smul_mulVec];rfl

def feed : PairV →ₗ[F₃] M F₃ where
  toFun zw := dy zw.1 h.r + dy zw.2 h.t
  map_add' X Y := by simp only [Prod.fst_add,Prod.snd_add,dy,add_vecMulVec];abel
  map_smul' t X := by simp only [Prod.smul_fst,Prod.smul_snd,dy,smul_vecMulVec,smul_add];rfl

def total (X : M F₃) : PairEnd := h.wrap.comp ((extent h.a h.b' h.c h.R X).comp h.feed)
def product (X : M F₃) : PairEnd := h.wrap.comp ((LinearMap.mulRight F₃ X).comp h.feed)
def err (X : M F₃) : PairEnd := h.wrap.comp ((h.M₀ X).comp h.feed)

theorem wrap_eq (X : M F₃) : h.wrap X = (X *ᵥ h.u,X *ᵥ h.v) := rfl
theorem feed_eq (z w : V F₃) : h.feed (z,w) = dy z h.r + dy w h.t := rfl

theorem total_eq (X : M F₃) (q : PairV) :
    h.total X q = h.wrap (extent h.a h.b' h.c h.R X (h.feed q)) := rfl

theorem product_eq (X : M F₃) (q : PairV) :
    h.product X q = h.wrap (h.feed q * X) := rfl

theorem err_eq (X : M F₃) (q : PairV) :
    h.err X q = h.wrap (h.M₀ X (h.feed q)) := rfl

theorem wrap_dy (z x : V F₃) :
    h.wrap (dy z x) = ((x ⬝ᵥ h.u) • z,(x ⬝ᵥ h.v) • z) := by
  rw [h.wrap_eq,dy_project,dy_project]

theorem wrap_dy_x (z : V F₃) : h.wrap (dy z h.x) = (z,0) := by
  rw [h.wrap_dy,h.xu,h.xv,one_smul,zero_smul]

theorem wrap_dy_y (z : V F₃) : h.wrap (dy z h.y) = (0,z) := by
  rw [h.wrap_dy,h.yu,h.yv,one_smul,zero_smul]

theorem wrap_feed (X : M F₃) (z w : V F₃) :
    h.product X (z,w) = h.wrap (dy z (h.r ᵥ* X)) + h.wrap (dy w (h.t ᵥ* X)) := by
  rw [h.product_eq,h.feed_eq,add_mul,map_add,dy,vecMulVec_mul,vecMulVec_mul]

end SquareSection

end

namespace SquareSection

variable {I : Type} [Fintype I] (h : SquareSection I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem split (Y Z : M F₃) :
    extent h.a h.b' h.c h.sites Y Z = extent h.a h.b' h.c h.R Y Z +
      extent h.a h.b' h.c h.S Y Z := by
  rw [extent_sum,extent_sum,extent_sum,←Finset.sum_union]
  · congr 1
    ext i
    simp only [Set.mem_toFinset,mem_union,R,Set.mem_sdiff]
    exact ⟨fun hi => by by_cases hs : i ∈ h.S <;> tauto,fun hi => hi.elim And.left (fun hi => h.sub hi)⟩
  simp [Finset.disjoint_left,R]

theorem atom_feed (Y : M F₃) (z w : V F₃) :
    extent h.a h.b' h.c h.S Y (h.feed (z,w)) = dy (h.atomMap Y z) h.x := by
  rw [h.feed_eq,map_add]
  exact (congrArg₂ (· + ·) (h.atom_left Y z) (h.atom_right Y w)).trans (add_zero _)

theorem split_total (Y : M F₃) (z w : V F₃) :
    h.err Y (z,w) = h.product Y (z,w) - (h.total Y (z,w) + (h.atomMap Y z,0)) := by
  rw [h.err_eq,M₀,remains_apply,map_sub,h.split,map_add,h.atom_feed,h.wrap_dy_x,h.product_eq,
    h.total_eq]

theorem total_inner (hy : Y ∈ h.H) (z w : V F₃) :
    h.total Y (z,w) = h.product Y (z,w) - (h.atomMap Y z,0) := by
  have he := h.split_total Y z w
  rw [h.err_eq,gives_remains.mp (h.computes hy),map_zero] at he
  exact eq_sub_of_add_eq (sub_eq_zero.mp he.symm).symm

theorem at_C (z w : V F₃) : h.total h.C (z,w) = (w-h.D z,z) := by
  rw [h.total_inner h.C_in,h.wrap_feed,C,vecMul_add,vecMul_add,dy_project',dy_project',
    dy_project',dy_project',h.rp,h.rq,h.tp,h.tq,zero_smul,one_smul,zero_smul,one_smul,add_zero,
    zero_add,h.wrap_dy_x,h.wrap_dy_y]
  simp [D,C]

theorem at_B' (z w : V F₃) : h.total h.B (z,w) = (z - h.D (h.D z),w) := by
  rw [h.total_inner h.B_in,h.at_B,h.wrap_feed,B,dy_project',dy_project',
    h.rq,h.tq,zero_smul,one_smul,h.wrap_dy_y]
  simp [dy]

def liftC : PairEnd where
  toFun z := (z.2,z.1+h.D z.2)
  map_add' X Y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
    congr 1
    abel
  map_smul' t X := by apply Prod.ext <;> simp [smul_add]

abbrev indices (s : Set I) := s.toFinset
abbrev vec (i : I) := h.wrap (h.a i)
def input (q : PairV) (i : I) := trace (h.b' i * h.feed (h.liftC q))
def response (q : PairV) (i : I) := h.f h.C i * h.input q i
def K (X : M F₃) : PairEnd := (h.total X).comp h.liftC
abbrev weight (X : M F₃) (i : I) := h.f X i / h.f h.C i

theorem liftC_eq (z w : V F₃) : h.liftC (z,w) = (w,z + h.D w) := rfl
theorem K_eq (X : M F₃) (q : PairV) : h.K X q = h.total X (h.liftC q) := rfl

theorem K_sum (X : M F₃) (q : PairV) :
    h.K X q = ∑ i ∈ (indices h.R), (h.f X i * h.input q i) • h.vec i := by
  rw [h.K_eq,h.total_eq,extent_sum,map_sum]
  simp only [map_smul]
  rfl

theorem retained_basis : Resolution h.R h.vec h.response := by
  constructor
  · rw [h.six,Module.finrank_prod,Module.finrank_pi]
    rfl
  rintro ⟨z,w⟩
  change _ = (z,w)
  rw [← show h.K h.C (z,w) = ∑ i ∈ (indices h.R), h.response (z,w) i • h.vec i from h.K_sum _ _,
    h.K_eq,h.liftC_eq,h.at_C,add_sub_cancel_right]

theorem retained_nz (hi : i ∈ h.R) : h.f h.C i ≠ 0 := by
  intro he
  have hh := h.retained_basis.coordinate hi hi
  simp [response,he] at hh

theorem K_scale (X : M F₃) (i : I) (hi : i ∈ h.R) :
    h.K X (h.vec i) = h.weight X i • h.vec i := by
  refine h.retained_basis.scale (fun q => ?_) hi
  rw [h.K_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [weight,response,← mul_assoc,div_mul_cancel₀ _ (h.retained_nz (by simpa [indices] using hj))]

abbrev L := h.K h.B

theorem K_cube (X : M F₃) (q : PairV) : h.K X (h.K X (h.K X q)) = h.K X q :=
  h.retained_basis.cube (h.K_scale X) q

theorem K_comm (X Y : M F₃) (q : PairV) : h.K X (h.K Y q) = h.K Y (h.K X q) :=
  h.retained_basis.commute (h.K_scale X) (h.K_scale Y) q

theorem L_eq (z w : V F₃) : h.L (z,w) = (w-h.D (h.D w),z+h.D w) := by
  rw [L,h.K_eq,h.liftC_eq,h.at_B']

theorem K_at (X : M F₃) (z w : V F₃) :
    h.K X (w-h.D z,z) = h.total X (z,w) := by
  rw [h.K_eq,h.liftC_eq,sub_add_cancel]

theorem L_comm (X : M F₃) (z w : V F₃) :
    h.L (h.total X (z,w)) = h.total X (w,z-h.D (h.D z)+h.D w) := by
  rw [← h.K_at X z w,L,h.K_comm,← show h.L = h.K h.B from rfl,h.L_eq,
    sub_add_cancel,h.K_eq,h.liftC_eq]

theorem first_at (X : M F₃) (z : V F₃) :
    h.L (h.total X (z,0)) = h.total X (0,z-h.D (h.D z)) := by
  rw [h.L_comm,map_zero,add_zero]

theorem second_at (X : M F₃) (z : V F₃) :
    h.L (h.total X (0,z)) = h.total X (z,0) + h.total X (0,h.D z) := by
  rw [h.L_comm,map_zero,map_zero,sub_zero,zero_add,← map_add]
  simp

end SquareSection

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

def NW (T : PairEnd) : VecEnd := (LinearMap.fst _ _ _).comp (T.comp (LinearMap.inl _ _ _))
def NE (T : PairEnd) : VecEnd := (LinearMap.fst _ _ _).comp (T.comp (LinearMap.inr _ _ _))
def SW (T : PairEnd) : VecEnd := (LinearMap.snd _ _ _).comp (T.comp (LinearMap.inl _ _ _))
def SE (T : PairEnd) : VecEnd := (LinearMap.snd _ _ _).comp (T.comp (LinearMap.inr _ _ _))

theorem first_pair (T : PairEnd) (z : V F₃) : T (z,0) = (NW T z,SW T z) := rfl
theorem second_pair (T : PairEnd) (z : V F₃) : T (0,z) = (NE T z,SE T z) := rfl

theorem pair_formula (T : PairEnd) (z w : V F₃) :
    T (z,w) = (NW T z + NE T w,SW T z + SE T w) := by
  calc T (z,w)
    _ = T ((z,0) + (0,w)) := by simp
    _ = _ := by rw [map_add,first_pair,second_pair];rfl

namespace SquareSection

variable (h : SquareSection I)

theorem west (X : M F₃) (z : V F₃) :
    NW (h.total X) z + h.D (SW (h.total X) z) = SE (h.total X) (z-h.D (h.D z)) := by
  have he := h.first_at X z
  rw [first_pair,second_pair,h.L_eq] at he
  exact congrArg Prod.snd he

theorem north (X : M F₃) (z : V F₃) :
    NW (h.total X) z + NE (h.total X) (h.D z) = SE (h.total X) z - h.D (h.D (SE (h.total X) z)) := by
  have he := h.second_at X z
  rw [first_pair,second_pair,second_pair,h.L_eq] at he
  exact congrArg Prod.fst he.symm

theorem skew_total (X : M F₃) (z : V F₃) :
    NE (h.total X) z + h.D (SE (h.total X) z) = SW (h.total X) z + SE (h.total X) (h.D z) := by
  have he := h.second_at X z
  rw [first_pair,second_pair,second_pair,h.L_eq] at he
  exact congrArg Prod.snd he

end SquareSection

end

namespace SquareSection

variable {I : Type} [Fintype I] (h : SquareSection I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev left0 (X : M F₃) := (h.r ᵥ* X) ⬝ᵥ h.u
abbrev left1 (X : M F₃) := (h.r ᵥ* X) ⬝ᵥ h.v
abbrev right0 (X : M F₃) := (h.t ᵥ* X) ⬝ᵥ h.u
abbrev right1 (X : M F₃) := (h.t ᵥ* X) ⬝ᵥ h.v
def skew (X : M F₃) := h.right0 X - h.left1 X

theorem err_first (X : M F₃) (z : V F₃) :
    h.err X (z,0) = (h.left0 X • z - (NW (h.total X) z + h.atomMap X z),
      h.left1 X • z - SW (h.total X) z) := by
  rw [h.split_total,h.wrap_feed,h.wrap_dy,h.wrap_dy,smul_zero,smul_zero,
    first_pair,Prod.mk_add_mk,Prod.mk_add_mk,add_zero,add_zero,add_zero]
  rfl

theorem err_second (X : M F₃) (z : V F₃) :
    h.err X (0,z) = (h.right0 X • z - NE (h.total X) z,
      h.right1 X • z - SE (h.total X) z) := by
  rw [h.split_total,h.wrap_feed,h.wrap_dy,h.wrap_dy,smul_zero,smul_zero,map_zero,
    second_pair,Prod.mk_add_mk,Prod.mk_add_mk,zero_add,zero_add,add_zero,add_zero]
  rfl

theorem skew_err (X : M F₃) (z : V F₃) :
    NE (h.err X) z + h.D (SE (h.err X) z) =
      SW (h.err X) z + SE (h.err X) (h.D z) + h.skew X • z := by
  change (h.err X (0,z)).1 + h.D (h.err X (0,z)).2 =
    (h.err X (z,0)).2 + (h.err X (0,h.D z)).2 + _ • z
  rw [h.err_first,h.err_second,h.err_second,skew,sub_smul]
  simp only [map_sub,map_smul]
  have he := h.skew_total X z
  rw [show NE (h.total X) z = _ from eq_sub_of_add_eq he]
  abel

def index (i : I) : V F₃ →ₗ[F₃] F₃ where
  toFun z := h.coord z i
  map_add' x y := by unfold coord;rw [dotProduct_add,mul_add]
  map_smul' t z := by unfold coord;rw [dotProduct_smul,mul_smul_comm];rfl

theorem index_e (hi : i ∈ h.S) (hj : j ∈ h.S) :
    h.index i (h.e j) = if i = j then 1 else 0 := h.basis.coordinate hi hj

theorem index_D (hi : i ∈ h.S) (z : V F₃) :
    h.index i (h.D z) = h.d i * h.index i z := h.D_pulls hi z

theorem index_atom (hi : i ∈ h.S) (X : M F₃) (z : V F₃) :
    h.index i (h.atomMap X z) = h.coeff X i * h.index i z :=
  h.basis.pulls (h.atomMap_scale X) hi z

theorem index_eq (he : ∀ i ∈ h.S, h.index i x = h.index i y) : x = y := by
  rw [← h.basis.expr x,← h.basis.expr y]
  refine sum_congr rfl fun i hi => ?_
  exact congrArg (· • h.e i) (he i (Set.mem_toFinset.mp hi))

theorem index_zero (he : ∀ i ∈ h.S, h.index i x = 0) : x = 0 :=
  h.index_eq fun i hi => (he i hi).trans (map_zero _).symm

theorem skew_diag (X : M F₃) (hi : i ∈ h.S) :
    h.index i (NE (h.err X) (h.e i)) =
      h.index i (SW (h.err X) (h.e i)) + h.skew X := by
  have he := congrArg (h.index i) (h.skew_err X (h.e i))
  rw [map_add,map_add,map_add,h.index_D hi,h.D_e i hi,map_smul,map_smul,map_smul,
    h.index_e hi hi,ite_eq_left rfl,smul_eq_mul,smul_eq_mul,mul_one] at he
  linear_combination he

theorem scalar_cross (a b U V W N : F₃) (hne : a ≠ b)
    (h1 : U + a * W = N - b * (b * N))
    (h2 : U + b * V = N - a * (a * N))
    (h3 : V + a * N = W + b * N) :
    U = (a*b)*N ∧ V = b*N ∧ W = a*N := by
  have he : a*a + b*b + a*b = 1 := by clear h1 h2 h3;revert a b;decide
  have hv : V = b*N := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h1 - h2 + a * h3
  rw [hv] at h2 h3
  exact ⟨by linear_combination h2 - N * he,hv,by linear_combination -h3⟩

theorem total_cross (X : M F₃) (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j) :
    h.index i (NW (h.total X) (h.e j)) = (h.d i * h.d j) * h.index i (SE (h.total X) (h.e j)) ∧
    h.index i (NE (h.total X) (h.e j)) = h.d j * h.index i (SE (h.total X) (h.e j)) ∧
    h.index i (SW (h.total X) (h.e j)) = h.d i * h.index i (SE (h.total X) (h.e j)) := by
  apply scalar_cross _ _ _ _ _ _ hd
  · have he := congrArg (h.index i) (h.west X (h.e j))
    simp only [map_add,map_sub,h.index_D hi,h.D_e j hj,map_smul,smul_eq_mul] at he
    exact he
  · have he := congrArg (h.index i) (h.north X (h.e j))
    simp only [map_add,map_sub,h.index_D hi,h.D_e j hj,map_smul,smul_eq_mul] at he
    exact he
  have he := congrArg (h.index i) (h.skew_total X (h.e j))
  simp only [map_add,h.index_D hi,h.D_e j hj,map_smul,smul_eq_mul] at he
  exact he

theorem err_cross (X : M F₃) (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j) :
    h.index i (NW (h.err X) (h.e j)) = (h.d i * h.d j) * h.index i (SE (h.err X) (h.e j)) ∧
    h.index i (NE (h.err X) (h.e j)) = h.d j * h.index i (SE (h.err X) (h.e j)) ∧
    h.index i (SW (h.err X) (h.e j)) = h.d i * h.index i (SE (h.err X) (h.e j)) := by
  let z := h.e j
  change h.index i ((h.err X (z,0)).1) = h.d i * h.d j * h.index i ((h.err X (0,z)).2) ∧
    h.index i ((h.err X (0,z)).1) = h.d j * h.index i ((h.err X (0,z)).2) ∧
    h.index i ((h.err X (z,0)).2) = h.d i * h.index i ((h.err X (0,z)).2)
  have he : i ≠ j := fun hh => hd (hh ▸ rfl)
  obtain ⟨hu,hv,hw⟩ := h.total_cross X hi hj hd
  rw [h.err_first,h.err_second]
  simp only [map_sub,map_smul,map_add,h.index_atom hi,z,h.index_e hi hj,ite_eq_right he,
    smul_zero,mul_zero,zero_sub,add_zero,hu,hv,hw,mul_neg,true_and]

theorem skew_zero (hx : X ∈ h.H) : h.skew X = 0 := by
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite h.S)).mp
    (by rw [show h.S.ncard = 3 from h.atom.weight];decide)
  have he := h.skew_diag X hi
  change h.index i (h.err X (0,h.e i)).1 = h.index i (h.err X (h.e i,0)).2 + h.skew X at he
  rw [h.err_eq,h.err_eq,gives_remains.mp (h.computes hx),
    gives_remains.mp (h.computes hx),map_zero] at he
  simpa using he.symm

theorem skew_add (X Y : M F₃) : h.skew (X+Y) = h.skew X + h.skew Y := by
  simp only [skew,right0,left1,vecMul_add,add_dotProduct]
  abel

theorem skew_scale (X : M F₃) (α : F₃) : h.skew (α • X) = α * h.skew X := by
  simp only [skew,right0,left1,vecMul_smul,smul_dotProduct,smul_eq_mul,mul_sub]

theorem skew_of_square (hx : X ∈ rectangle h.Q (normal h.P)) (hm : h.skew X = 0) : X ∈ h.H := by
  by_contra hn
  have he := h.spans hx hn
  have hp : dy h.q h.x ∈ rectangle h.Q (normal h.P) := dy_rect h.second h.left
  obtain ⟨Y,hY,Z,hZ,hyz⟩ := Submodule.mem_sup.mp (he.ge hp)
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hZ
  have ho : h.skew (dy h.q h.x) = 1 := by
    rw [skew,right0,left1,dy_project',dy_project',h.tq,h.rq,one_smul,zero_smul,h.xu,zero_dotProduct,
      sub_zero]
  rw [←hyz,h.skew_add,h.skew_zero hY,h.skew_scale,hm,mul_zero,add_zero] at ho
  exact zero_ne_one ho

end SquareSection

section

open SquareSection

namespace Mirror

variable {I : Type} [Fintype I] (h : Mirror I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

structure Parallel (X : M F₃) (α β : F₃) : Prop where
  live : α ≠ 0 ∨ β ≠ 0
  tie : ∀ z, β • NE (h.err X) z = α • SE (h.err X) z
  ne : ∀ z, h.η ⬝ᵥ NE (h.err X) z = 0
  sw : ∀ z, h.η ⬝ᵥ SW (h.err X) z = 0
  se : ∀ z, h.η ⬝ᵥ SE (h.err X) z = 0

theorem single_center (hp : h.Parallel X α β) (hj : j ∈ h.S) (hd : β * h.d j ≠ α) :
    h.D (SE (h.err X) (h.e j)) = h.d j • SE (h.err X) (h.e j) := by
  refine h.index_eq fun i hi => ?_
  rw [h.index_D hi,map_smul,smul_eq_mul]
  by_cases hh : h.d i = h.d j
  · rw [hh]
  have he := congrArg (h.index i) (hp.tie (h.e j))
  rw [map_smul,map_smul,(h.err_cross X hi hj hh).2.1,smul_eq_mul,smul_eq_mul,←mul_assoc] at he
  have hn : h.index i (SE (h.err X) (h.e j)) = 0 := by
    by_contra ht
    exact hd (mul_right_cancel₀ ht he)
  rw [hn,mul_zero,mul_zero]

theorem contracted_D (hp : h.Parallel X α β) (z : V F₃) :
    h.η ⬝ᵥ h.D (SE (h.err X) z) = h.skew X * (h.η ⬝ᵥ z) := by
  have he := congrArg (h.η ⬝ᵥ ·) (h.skew_err X z)
  rwa [dotProduct_add,dotProduct_add,dotProduct_add,hp.ne,hp.sw,hp.se,zero_add,zero_add,zero_add,
    dotProduct_smul,smul_eq_mul] at he

theorem no_parallel (hp : h.Parallel X α β) : h.skew X = 0 := by
  by_contra hn
  have he (z : V F₃) : β * (h.η ⬝ᵥ h.D z) = α * (h.η ⬝ᵥ z) := by
    rw [← h.basis.expr z,map_sum,dotProduct_sum,dotProduct_sum,Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Set.mem_toFinset.mp hj
    rw [map_smul,h.D_e j hj',dotProduct_smul,dotProduct_smul]
    by_cases hd : β * h.d j = α
    · rw [dotProduct_smul,smul_eq_mul,smul_eq_mul,← hd]
      ring
    have hh := h.contracted_D hp (h.e j)
    rw [h.single_center hp hj' hd,dotProduct_smul,hp.se,smul_zero] at hh
    have hz := (mul_eq_zero.mp hh.symm).resolve_left hn
    rw [dotProduct_smul,hz,smul_zero,smul_zero,mul_zero,mul_zero]
  obtain ⟨z,hz⟩ := dual_vector h.base.eta
  have hh := he (SE (h.err X) z)
  rw [h.contracted_D hp,hp.se,hz,mul_one,mul_zero] at hh
  have hb := (mul_eq_zero.mp hh).resolve_right hn
  have ha := he z
  rw [hz,mul_one,hb,zero_mul] at ha
  exact hp.live.elim (fun h => h ha.symm) (fun h => h hb)

abbrev line (X : M F₃) := h.κ ᵥ* X
abbrev project (m : Axis) := h.line (h.X m)
abbrev thinnest (m : Axis) := width h.b (Border.part h.a h.P (h.J m)) = 2
abbrev broad (m : Axis) := width h.b (Border.part h.a h.P (h.J m)) = 3
abbrev regular (m : Axis) := Ordinary h.a h.b h.c h.s h.P h.Q h.κ h.η h.o h.τ (h.J m) (h.X m)
abbrev flat (m : Axis) := Missing h.a h.b h.c h.s h.P h.Q h.κ h.η h.o h.τ (h.J m) (h.X m)

theorem project_live (m : Axis) : h.project m ∈ normal h.P :=
  row_block_mem (h.trio.lift m).rows _

theorem regular_or_flat (hm : h.thinnest m) : h.regular m ∨ h.flat m := by
  by_cases hh : h.project m = 0
  · exact Or.inr ⟨h.base,h.trio.lift m,hm,hh⟩
  exact Or.inl ⟨h.base,h.trio.lift m,hm,hh⟩

theorem test_split (hz : z ∈ normal h.P) : z = (z ⬝ᵥ h.u) • h.x + (z ⬝ᵥ h.v) • h.y := by
  obtain ⟨a,b,rfl⟩ := h.short.expand h.base.plane h.left h.right hz
  simp only [add_dotProduct,smul_dotProduct,h.xu,h.xv,h.yu,h.yv,smul_eq_mul,mul_one,mul_zero,
    add_zero,zero_add]

theorem test_live (hz : z ∈ normal h.P) (hn : z ≠ 0) : z ⬝ᵥ h.u ≠ 0 ∨ z ⬝ᵥ h.v ≠ 0 := by
  by_contra! hh
  have he := h.test_split hz
  rw [hh.1,hh.2,zero_smul,zero_smul,add_zero] at he
  exact hn he

theorem no_fold (hne : m ≠ n) (β : F₃) : h.X m + β • h.X n ∉ h.H := by
  obtain ⟨i,hi,him,hin⟩ := h.trio.pivot m
  intro hh
  have he := mem_perp_hull.mp hh i hi
  rw [mul_add,Matrix.mul_smul,trace_add,trace_smul,hin _ hne.symm,smul_zero,add_zero] at he
  exact him he

theorem no_tilt (hne : m ≠ n) (hl : h.project m + β • h.project n = 0) :
    h.skew (h.X m + β • h.X n) ≠ 0 := by
  intro hs
  refine h.no_fold hne β (h.skew_of_square ⟨?_,?_⟩ hs)
  · apply (col_zero h.base.norm).mp
    rw [vecMul_add,vecMul_smul]
    exact hl
  exact add_mem (h.trio.lift m).rows (smul_mem _ _ (h.trio.lift n).rows)

theorem projected_tie (hm : h.regular m) (hn : h.regular n)
    (hl : h.project m + β • h.project n = 0) :
    h.Parallel (h.X m + β • h.X n) (h.project n ⬝ᵥ h.u) (h.project n ⬝ᵥ h.v) := by
  let Y := h.X m + β • h.X n
  have he (Z : M F₃) : h.η ᵥ* h.M₀ Y Z = 0 := by
    rw [h.error_eq,show Y = _ from rfl,remains_add,remains_smul,vecMul_add,vecMul_smul,
      hm.contracted,hn.contracted,smul_comm β,← smul_add,hl,smul_zero]
  have hu (z : PairV) : h.η ⬝ᵥ (h.err Y z).1 = 0 ∧ h.η ⬝ᵥ (h.err Y z).2 = 0 := by
    rw [h.err_eq,h.wrap_eq]
    simp only [dotProduct_mulVec,he,zero_dotProduct,and_self]
  refine ⟨h.test_live (h.project_live n) hn.nonzero,?_,fun z => (hu (0,z)).1,
    fun z => (hu (z,0)).2,fun z => (hu (0,z)).2⟩
  intro z
  let Z := h.feed (0,z)
  have hh : h.M₀ Y Z ∈ byRows (F₃ ∙ h.project n) := by
    rw [h.error_eq,show Y = _ from rfl,remains_add,remains_smul]
    refine add_mem ?_ (smul_mem _ _ (hn.projected_output Z))
    obtain ⟨v,hv⟩ := mem_rows_ray.mp (hm.projected_output Z)
    rw [hv]
    apply dy_rows
    change h.project m ∈ F₃ ∙ h.project n
    rw [eq_neg_of_add_eq_zero_left hl]
    exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨v,hv⟩ := mem_rows_ray.mp hh
  change _ • (h.wrap (h.M₀ Y Z)).1 = _ • (h.wrap (h.M₀ Y Z)).2
  rw [hv,h.wrap_dy]
  exact smul_comm _ _ _

theorem distinct (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    Apart F₃ (h.project n) (h.project m) := by
  refine ⟨hn.nonzero,fun hv => ?_⟩
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hv
  have hl : h.project m + (-d) • h.project n = 0 := by rw [neg_smul,hd,add_neg_cancel]
  exact h.no_tilt he hl (h.no_parallel (h.projected_tie hm hn hl))

theorem single_flat (hm : h.project m = 0) (hn : h.project n = 0) : m = n := by
  by_contra he
  have h1 : h.skew (h.X n) ≠ 0 := by
    intro hz
    exact (h.trio.lift n).outer (h.skew_of_square
      ⟨(col_zero h.base.norm).mp hn,(h.trio.lift n).rows⟩ hz)
  let d := -h.skew (h.X m) / h.skew (h.X n)
  apply h.no_tilt (β := d) he (by rw [hm,hn,smul_zero,add_zero])
  rw [h.skew_add,h.skew_scale,div_mul_cancel₀ _ h1,add_neg_cancel]

abbrev tail (X : M F₃) :=
  ∑ i ∈ indices h.R, (h.f X i * h.τ i) • h.vec i

theorem packed (X : M F₃) :
    h.wrap (h.Zeta X) = h.f X h.o • h.vec h.o + h.tail X := by
  rw [Zeta,condense,map_sum,← Finset.add_sum_erase _ _ (a := h.o)
    (by simpa using h.base.pivot),Finset.erase_eq]
  rw [map_smul,h.base.unit,mul_one]
  congr 1
  unfold tail
  symm
  have hh : indices h.R ⊆ (indices h.sᶜ \ {h.o}) := by
    intro i hi
    simp [indices,R,h.removed,S] at hi ⊢
    tauto
  have ht := Finset.sum_subset (f := fun i => (h.f X i * h.τ i) • h.vec i)
    hh (by
      intro i hi hn
      have hs : i ∈ h.S := by
        simp [indices,R,h.removed] at hi hn
        tauto
      rw [h.atom_zero hs,mul_zero,zero_smul])
  rw [ht]
  simp only [map_smul]

theorem K_tail (X : M F₃) : h.K X (h.tail h.C) = h.tail X := by
  rw [tail,tail,map_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ∈ h.R := by simpa [indices] using hi
  rw [map_smul,h.K_scale X i hi',← mul_smul,weight,mul_comm (h.f h.C i * h.τ i),←mul_assoc,
    div_mul_cancel₀ _ (h.retained_nz hi')]

theorem packed_main (X : M F₃) :
    h.wrap (h.Zeta X) = h.f X h.o • h.vec h.o - h.f h.C h.o • h.K X (h.vec h.o) := by
  have he := h.packed h.C
  rw [Zeta,h.base.relation h.C_in,map_zero] at he
  rw [h.packed,←h.K_tail,eq_neg_of_add_eq_zero_right he.symm,map_neg,map_smul,sub_eq_add_neg]

abbrev β₀ := h.weight h.B h.o
abbrev good := h.f h.C h.o ≠ 0

theorem scalar_on_pivot (hc : h.good) (hx : h.wrap (h.Zeta X) = 0) :
    h.K X (h.vec h.o) = h.weight X h.o • h.vec h.o := by
  rw [h.packed_main,sub_eq_zero] at hx
  apply smul_right_injective PairV hc
  change _ • _ = _ • _
  rw [←hx,←mul_smul,weight,mul_comm (h.f h.C h.o),div_mul_cancel₀ _ hc]

theorem scalar_on_packed (hc : h.good) (hx : h.wrap (h.Zeta X) = 0) (Y : M F₃) :
    h.K X (h.wrap (h.Zeta Y)) = h.weight X h.o • h.wrap (h.Zeta Y) := by
  rw [h.packed_main Y,map_sub,map_smul,map_smul,h.K_comm,h.scalar_on_pivot hc hx,
    map_smul,smul_sub,smul_comm (h.f Y h.o),smul_comm (h.f h.C h.o)]

theorem L_packed (hc : h.good) (Y : M F₃) :
    h.L (h.wrap (h.Zeta Y)) = h.β₀ • h.wrap (h.Zeta Y) := by
  exact h.scalar_on_packed hc (X := h.B) (by rw [Zeta,h.base.relation h.B_in,map_zero]) Y

theorem dead_off_pivot (hc : ¬ h.good) (hi : i ∈ h.sᶜ \ {h.o}) :
    h.τ i = 0 := by
  by_cases hh : i ∈ h.S
  · exact h.atom_zero hh
  have he := h.packed h.C
  rw [Zeta,h.base.relation h.C_in,map_zero,show h.f h.C h.o = 0 from not_ne_iff.mp hc,
    zero_smul,zero_add] at he
  have hi' : i ∈ h.R := ⟨h.removed.ge hi,hh⟩
  have ha := h.retained_basis.independent (fun j => h.f h.C j * h.τ j) he.symm hi'
  exact (mul_eq_zero.mp ha).resolve_left (h.retained_nz hi')

theorem only_pivot (hc : ¬ h.good) (X : M F₃) :
    h.Zeta X = h.f X h.o • h.a h.o := by
  rw [Zeta,condense,sum_eq_single_of_mem h.o (by simpa using h.base.pivot)]
  · rw [h.base.unit,mul_one]
  intro i hi he
  rw [h.dead_off_pivot hc ⟨by simpa using hi,he⟩,mul_zero,zero_smul]

theorem project_eta (hm : h.regular m) :
    h.η ᵥ* h.Zeta (h.X m) = h.project m := by
  obtain ⟨z,hz,he⟩ := hm.distinguished
  rw [Zeta,he,dy_project',hz,one_smul]

theorem two_good (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) : h.good := by
  by_contra hc
  have ha := h.project_eta hm
  have hb := h.project_eta hn
  rw [h.only_pivot (not_ne_iff.mpr hc),vecMul_smul] at ha hb
  have hv : h.f (h.X n) h.o ≠ 0 := by
    intro hh
    rw [hh,zero_smul] at hb
    exact hn.nonzero hb.symm
  apply (h.distinct hm hn he).2
  exact Submodule.mem_span_singleton.mpr
    ⟨h.f (h.X m) h.o / h.f (h.X n) h.o,by rw [←hb,←ha,←mul_smul,div_mul_cancel₀ _ hv]⟩

abbrev ax (m : Axis) := h.project m ⬝ᵥ h.u
abbrev ay (m : Axis) := h.project m ⬝ᵥ h.v
abbrev slope (m : Axis) := h.ax m / h.ay m
abbrev basepoint (m : Axis) := h.β₀ - h.slope m

theorem ax_live (hm : h.regular m) : h.ax m ≠ 0 ∨ h.ay m ≠ 0 :=
  h.test_live (h.project_live m) hm.nonzero

theorem coord_point (hc : h.good) (hz : h.η ⬝ᵥ z = 1)
    (he : h.Zeta (h.X m) = dy z (h.project m)) :
    h.L (h.ax m • z,h.ay m • z) = h.β₀ • (h.ax m • z,h.ay m • z) ∧ z ≠ 0 := by
  have hh := h.L_packed hc (h.X m)
  rw [he,h.wrap_dy] at hh
  exact ⟨hh,fun hf => by rw [hf,dotProduct_zero] at hz;exact zero_ne_one hz⟩

theorem ay_live (hc : h.good) (hm : h.regular m) : h.ay m ≠ 0 := by
  obtain ⟨z,hz,he⟩ := hm.distinguished
  obtain ⟨hl,hn⟩ := h.coord_point hc hz (m := m) he
  intro hh
  have ht := congrArg Prod.snd hl
  rw [h.L_eq,hh,zero_smul,map_zero,map_zero,sub_zero,add_zero,Prod.smul_snd] at ht
  simp only [smul_zero] at ht
  exact (h.ax_live hm).resolve_right (not_ne_iff.mpr hh) ((smul_eq_zero.mp ht).resolve_right hn)

theorem slope_mul (hc : h.good) (hm : h.regular m) : h.slope m * h.ay m = h.ax m :=
  div_mul_cancel₀ _ (h.ay_live hc hm)

theorem normalized_pair (hc : h.good) (hm : h.regular m) (z : V F₃) :
    h.ay m • (h.slope m • z,z) = (h.ax m • z,h.ay m • z) := by
  apply Prod.ext
  · rw [Prod.smul_fst]
    exact (mul_smul (h.ay m) (h.slope m) z).symm.trans (by rw [mul_comm,h.slope_mul hc hm])
  rfl

theorem point_eigen (hc : h.good) (hm : h.regular m) (hz : h.η ⬝ᵥ z = 1)
    (he : h.Zeta (h.X m) = dy z (h.project m)) :
    h.D z = h.basepoint m • z ∧ h.basepoint m ≠ h.slope m := by
  obtain ⟨hl,hn⟩ := h.coord_point hc hz he
  rw [← h.normalized_pair hc hm z,map_smul,smul_comm h.β₀] at hl
  have ht := smul_right_injective PairV (h.ay_live hc hm) hl
  change h.L (h.slope m • z,z) = h.β₀ • (h.slope m • z,z) at ht
  rw [h.L_eq] at ht
  have hD : h.D z = h.basepoint m • z := by
    have hh := congrArg Prod.snd ht
    rw [Prod.smul_snd] at hh
    rw [basepoint,sub_smul]
    exact eq_sub_of_add_eq' hh
  have hh := congrArg Prod.fst ht
  rw [Prod.smul_fst] at hh
  change z - h.D (h.D z) = h.β₀ • h.slope m • z at hh
  rw [hD,map_smul,hD,←mul_smul,←mul_smul] at hh
  have hs : (1 - h.basepoint m * h.basepoint m) = h.β₀ * h.slope m :=
    smul_left_injective F₃ hn (by dsimp only;rw [sub_smul,one_smul];exact hh)
  have hc' : ∀ a s : F₃, 1-(a-s)*(a-s) = a*s → a-s ≠ s := by decide
  exact ⟨hD,hc' _ _ hs⟩

abbrev ray (α : F₃) := α • h.x + h.y

theorem ray_form (hc : h.good) (hm : h.regular m) :
    h.project m = h.ay m • h.ray (h.slope m) := by
  rw [ray,smul_add,←mul_smul,mul_comm,h.slope_mul hc hm]
  exact h.test_split (h.project_live m)

theorem slope_distinct (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    h.slope m ≠ h.slope n := by
  have hc := h.two_good hm hn he
  intro hh
  apply (h.distinct hm hn he).2
  exact Submodule.mem_span_singleton.mpr ⟨h.ay m / h.ay n,
    by rw [h.ray_form hc hm,h.ray_form hc hn,←mul_smul,div_mul_cancel₀ _ (h.ay_live hc hn),hh]⟩

theorem different (hc : h.good) (hm : h.regular m) : h.basepoint m ≠ h.slope m := by
  obtain ⟨z,hz,he⟩ := hm.distinguished
  exact (h.point_eigen hc hm hz he).2

theorem complement (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    h.basepoint m = h.slope n := by
  have hc := h.two_good hm hn he
  have ht : ∀ a s t : F₃, s ≠ t → a-s ≠ s → a-t ≠ t → a-s = t := by decide
  exact ht _ _ _ (h.slope_distinct hm hn he) (h.different hc hm) (h.different hc hn)

theorem no_three (hm : h.regular m) (hn : h.regular n) (ho : h.regular o)
    (hs : Sep m n o) : False := by
  have ht := h.complement hm hn hs.ij
  have hu := h.complement hm ho hs.ik
  exact h.slope_distinct hn ho hs.jk (ht.symm.trans hu)

end Mirror

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

open Border

namespace Trio

variable {J : Axis → I} {A : Axis → M F₃} (h : Trio a b c s P J A)
    {m n o : Axis}
include h

theorem size_three (m : Axis) : 3 ≤ (part a P (J m)).ncard := by
  have he := (h.lift m).live
  have := h.at_least he
  have := (h.split he.1).1
  have := h.nonzero_read he
  omega

theorem size_four (hm : width b (part a P (J m)) = 3) : 4 ≤ (part a P (J m)).ncard := by
  have he := (h.lift m).live
  have := (h.split he.1).1
  have := h.nonzero_read he
  omega

theorem sep (hn : m ≠ n) : J n ∉ part a P (J m) :=
  fun hi => Set.disjoint_left.mp (h.disjoint m n hn) hi (h.point (h.lift n).live.1)

theorem only_broad (hm : width b (part a P (J m)) = 3) (hn : m ≠ n) :
    width b (part a P (J n)) = 2 := by
  obtain ⟨o,hs⟩ := Sep.third hn
  exact (h.bound n).resolve_right (fun ht =>
    h.two_large (h.lift m).live (h.lift n).live (h.lift o).live
    (h.sep hs.ij) (h.sep hs.ik) (h.sep hs.jk) (h.size_four hm) (h.size_four ht))

theorem common_pair (hm : width b (part a P (J m)) = 3) :
    ∃ z : V F₃, z ≠ 0 ∧ ∀ n : Axis, m ≠ n → ∀ i ∈ part a P (J n), b i *ᵥ z = 0 := by
  obtain ⟨z,hz⟩ := (h.lift m).evaluator
  exact ⟨z,hz.nonzero,fun _ hn _ hi => hz.vanish hm (h.opposite hn.symm (mem_hull b hi))⟩

end Trio

end

section

open SquareSection

namespace Mirror

variable {I : Type} [Fintype I] (h : Mirror I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem projected_part (hm : h.flat m) (hz : h.Zeta (h.X m) = 0) :
    hull h.b (Border.part h.a h.P (h.J m)) ≤ byCols h.Q := by
  refine hull_le.mpr fun i hi => (col_zero h.base.norm).mp
    (dotProduct_eq_zero _ (fun z => ?_))
  have he := h.base.external (h.X m) z
  unfold Zeta at hz
  rw [hz,smul_zero,add_zero,hm.vanish,dy,vecMulVec_zero] at he
  have hh : dy z h.κ ∈ perp (hull h.b (Border.part h.a h.P (h.J m))) :=
    hm.kernel.le (LinearMap.mem_ker.mpr he)
  have ht := mem_perp_hull.mp hh i hi
  rwa [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec] at ht

theorem flat_good (hm : h.flat m) (hz : h.Zeta (h.X m) = 0) : h.good := by
  intro hc
  let G := Border.part h.a h.P (h.J m)
  let N := h.sᶜ \ {h.o}
  have hh : hull h.b (G ∪ N) ≤ byCols h.Q := by
    refine hull_le.mpr fun i hi => hi.elim (fun h₁ => h.projected_part hm hz (mem_hull _ h₁))
      (fun h₂ => (col_zero h.base.norm).mp ?_)
    rw [h.base.scalar _ h₂.1,h.dead_off_pivot (not_ne_iff.mpr hc) h₂,zero_smul]
  have hs := h.base.formula.cycle.physical h.base.count h.base.core.cols hh
  have hn := ncard_parts (G ∪ N)
  have hd : Disjoint G N := Set.disjoint_left.mpr fun i hi hj => hj.1 (h.base.sub _ hi)
  have ht : 3 ≤ G.ncard := h.trio.size_three m
  have hu : N.ncard = 9 := h.base.nine
  rw [Set.ncard_union_eq hd] at hn
  have := h.base.count
  omega

abbrev kills (m : Axis) (z : V F₃) : Prop :=
  ∀ i ∈ Border.part h.a h.P (h.J m), h.b i *ᵥ z = 0

theorem kills_scale (hk : h.kills m z) (α : F₃) : h.kills m (α • z) :=
  fun i hi => by rw [mulVec_smul,hk _ hi,smul_zero]

theorem kills_eigen (hc : h.good) (hm : h.regular m) (hk : h.kills m z) (hz : z ≠ 0) :
    h.D z = h.basepoint m • z := by
  have hn := hm.normalized hk hz
  let w := (h.η ⬝ᵥ z)⁻¹ • z
  have hw : h.η ⬝ᵥ w = 1 := by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  have he : h.Zeta (h.X m) = dy w (h.project m) := by
    have hh := hm.common (h.kills_scale hk ((h.η ⬝ᵥ z)⁻¹))
    rw [hw,one_smul] at hh
    exact hh.symm
  have ht := (h.point_eigen hc hm hw he).1
  unfold w at ht
  rw [map_smul,smul_comm (h.basepoint m)] at ht
  exact smul_right_injective (V F₃) (inv_ne_zero hn) ht

theorem no_common_kill (hm : h.regular m) (hn : h.regular n) (he : m ≠ n)
    (hk : h.kills m z) (hl : h.kills n z) (hz : z ≠ 0) : False := by
  have hc := h.two_good hm hn he
  have hh := (h.kills_eigen hc hm hk hz).symm.trans (h.kills_eigen hc hn hl hz)
  rw [h.complement hm hn he] at hh
  exact h.different hc hn (smul_left_injective F₃ hz hh.symm)

theorem no_mixed_kill (hm : h.regular m) (hn : h.flat n)
    (hk : h.kills m z) (hl : h.kills n z) (hz : z ≠ 0) : False := by
  have he := hm.normalized hk hz
  have hc := h.flat_good hn (hn.common hl he)
  have ht := h.kills_eigen hc hm hk hz
  have hr : h.err (h.X n) (z,0) = 0 := by
    rw [h.err_eq,h.error_eq,h.feed_eq,dy,dy,zero_vecMulVec,add_zero]
    exact (congrArg h.wrap (hn.kills hl he h.r)).trans (map_zero _)
  have hs : h.err (h.X n) (0,z) = 0 := by
    rw [h.err_eq,h.error_eq,h.feed_eq,dy,zero_vecMulVec,zero_add]
    exact (congrArg h.wrap (hn.kills hl he h.t)).trans (map_zero _)
  have hh := h.skew_err (h.X n) z
  rw [ht,map_smul] at hh
  change (h.err _ (0,z)).1 + h.D (h.err _ (0,z)).2 =
    (h.err _ (z,0)).2 + _ • (h.err _ (0,z)).2 + _ • z at hh
  rw [hr,hs] at hh
  have hv : h.skew (h.X n) • z = 0 := by simpa using hh.symm
  exact hn.site.outer (h.skew_of_square hn.in_square ((smul_eq_zero.mp hv).resolve_right hz))

end Mirror

end

namespace Mirror

variable {I : Type} [Fintype I] (h : Mirror I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem all_two (m : Axis) : h.thinnest m := by
  refine (h.trio.bound m).resolve_right (fun hb => ?_)
  obtain ⟨n,hn⟩ := exists_ne m
  obtain ⟨o,hs⟩ := Sep.third hn.symm
  obtain ⟨z,hz,hk⟩ := h.trio.common_pair hb
  have hn' := hk n hs.ij
  have ho' := hk o hs.ik
  rcases h.regular_or_flat (h.trio.only_broad hb hs.ij) with hr|hr <;>
    rcases h.regular_or_flat (h.trio.only_broad hb hs.ik) with ht|ht
  · exact h.no_common_kill hr ht hs.jk hn' ho' hz
  · exact h.no_mixed_kill hr ht hn' ho' hz
  · exact h.no_mixed_kill ht hr ho' hn' hz
  exact hs.jk (h.single_flat hr.vanish ht.vanish)

theorem other (hm : h.flat m) (he : m ≠ n) : h.regular n :=
  (h.regular_or_flat (h.all_two n)).resolve_right fun hn => he (h.single_flat hm.vanish hn.vanish)

theorem exactly_two : ∃ m n o, Sep m n o ∧ h.regular m ∧ h.regular n ∧ h.flat o := by
  have hh : ∃ o, h.flat o := by
    by_contra! hno
    have hr (m : Axis) := (h.regular_or_flat (h.all_two m)).resolve_right (hno m)
    exact h.no_three (hr 0) (hr 1) (hr 2) ⟨by decide,by decide,by decide⟩
  obtain ⟨o,ho⟩ := hh
  obtain ⟨m,hm⟩ := exists_ne o
  obtain ⟨n,hs⟩ := Sep.third hm.symm
  exact ⟨m,n,o,hs.rot,h.other ho hs.ij,h.other ho hs.ik,ho⟩

theorem always_good : h.good := by
  obtain ⟨_,_,_,hs,hm,hn,_⟩ := h.exactly_two
  exact h.two_good hm hn hs.ij

end Mirror

namespace SquareRank

abbrev Bin := F₃ × F₃
abbrev Plane := Submodule F₃ PairV
abbrev View := PairV →ₗ[F₃] Bin

def Along (d : F₃) (x : Bin) : Prop := x.1 = d * x.2

section

variable {V : Plane} {a b d : F₃} {x : Bin}

theorem Along.smul (hx : Along d x) (t : F₃) : Along d (t • x) := by
  rw [Along,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,hx]
  ring

theorem Along.of_smul (hx : Along d (a • x)) (ha : a ≠ 0) : Along d x := by
  rw [Along,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,mul_left_comm] at hx
  exact mul_left_cancel₀ ha hx

theorem Along.eq (ha : Along a x) (hb : Along b x) (hn : x ≠ 0) : a = b := by
  apply mul_right_cancel₀ _ (ha.symm.trans hb)
  intro he
  exact hn (Prod.ext (by rw [ha,he,mul_zero];rfl) he)

structure Block (V : Plane) where
  center : F₃
  out : View
  col : Bin → PairV
  mem : ∀ t, col t ∈ V
  test : ∀ d, (∀ t, Along d (out (col t))) → out (col (1,-d)) ≠ 0

namespace Block

variable {A B C : Block V}

structure Cross (A B : Block V) : Prop where
  ray : ∀ t, Along B.center (A.out (B.col t))
  zero : A.out (B.col (1,-A.center)) = 0

def Clear (A B : Block V) : Prop := ∀ t, A.out (B.col t) = 0

theorem live (A : Block V) : ∃ t, A.out (A.col t) ≠ 0 := by
  by_contra! hh
  exact A.test 0 (fun t => by rw [hh];simp [Along]) (hh _)

end Block

end

variable {V : Plane} {x y z : PairV} {a b d : F₃} {L K : View} {A B C : Block V}

structure Split (V : Plane) (x y : PairV) : Prop where
  decompose : ∀ ⦃z⦄, z ∈ V → ∃ a b : F₃, z = a • x + b • y

theorem split (hd : finrank F₃ V ≤ 2) (hx : x ∈ V) (hy : y ∈ V)
    (hx₀ : x ≠ 0) (he : L x = 0) (hn : L y ≠ 0) : Split V x y := by
  have ha : Apart F₃ x y := by
    refine ⟨hx₀,fun hh => ?_⟩
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hh
    exact hn (by rw [map_smul,he,smul_zero])
  have hl : F₃ ∙ x ⊔ F₃ ∙ y ≤ V :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have he' : finrank F₃ V = 2 := le_antisymm hd (ha.dim.ge.trans (finrank_mono hl))
  exact ⟨fun _ hz => ha.expand he' hx hy hz⟩

theorem Split.flip (h : Split V x y) : Split V y x := by
  constructor
  intro z hz
  obtain ⟨a,b,rfl⟩ := h.decompose hz
  exact ⟨b,a,add_comm _ _⟩

theorem Split.only (h : Split V x y) (hx : L x = 0) (hy : L y ≠ 0)
    (hz : z ∈ V) (he : L z = 0) : ∃ t : F₃, z = t • x := by
  obtain ⟨a,b,rfl⟩ := h.decompose hz
  rw [map_add,map_smul,hx,smul_zero,zero_add,map_smul] at he
  rw [(smul_eq_zero.mp he).resolve_right hy,zero_smul,add_zero]
  exact ⟨_,rfl⟩

theorem Split.view (h : Split V x y) (hx : L x = 0) (hz : z ∈ V) :
    ∃ t : F₃, L z = t • L y := by
  obtain ⟨a,b,rfl⟩ := h.decompose hz
  rw [map_add,map_smul,hx,smul_zero,zero_add,map_smul]
  exact ⟨_,rfl⟩

theorem Split.transfer (h : Split V x y) (hx : L x = 0) (hz : z ∈ V)
    (he : L z ≠ 0) (ha : Along d (L z)) : Along d (L y) := by
  obtain ⟨t,ht⟩ := h.view hx hz
  rw [ht] at he ha
  exact ha.of_smul (fun h => he (by rw [h,zero_smul]))

theorem Split.one_clear (h : Split V x y) (hx : C.out x = 0)
    (hca : C.Cross A) (hcb : C.Cross B) (hd : A.center ≠ B.center) : C.Clear A ∨ C.Clear B := by
  by_cases ha : C.Clear A
  · exact Or.inl ha
  right
  intro t
  by_contra hn
  unfold Block.Clear at ha
  push Not at ha
  obtain ⟨s,hs⟩ := ha
  have he := h.transfer hx (A.mem s) hs (hca.ray s)
  have he' := h.transfer hx (B.mem t) hn (hcb.ray t)
  obtain ⟨b,hb⟩ := h.view hx (B.mem t)
  exact hd (he.eq he' (fun hh => hn (by rw [hb,hh,smul_zero])))

theorem graph_zero (h : Split V x y) (hx : C.out x = 0) (hy : C.out y ≠ 0)
    (hr : Along C.center (A.out y)) (hca : C.Cross A) (hab : A.Cross B)
    (hcb : C.Clear B) (hb : Along A.center (B.out x)) : False := by
  have ht : ∀ t, Along A.center (B.out (B.col t)) := by
    intro t
    obtain ⟨s,hs⟩ := h.only hx hy (B.mem t) (hcb t)
    rw [hs,map_smul]
    exact hb.smul s
  have hn := B.test _ ht
  obtain ⟨s,hs⟩ := h.only hx hy (B.mem (1,-A.center)) (hcb _)
  have hh : A.out x = 0 := by
    have hz := hab.zero
    rw [hs,map_smul] at hz
    refine (smul_eq_zero.mp hz).resolve_left (fun h => hn ?_)
    rw [hs,h,zero_smul,map_zero]
  have hv : ∀ t, Along C.center (A.out (A.col t)) := by
    intro t
    obtain ⟨r,hr'⟩ := h.view hh (A.mem t)
    rw [hr']
    exact hr.smul _
  obtain ⟨u,hu⟩ := h.only hx hy (A.mem _) hca.zero
  exact A.test _ hv (by rw [hu,map_smul,hh,smul_zero])

theorem graph (hd : finrank F₃ V ≤ 2) (hx : x ∈ V)
    (hc : C.out x = 0) (ha : Along B.center (A.out x)) (hb : Along A.center (B.out x))
    (hca : C.Cross A) (hcb : C.Cross B) (hab : A.Cross B) (hba : B.Cross A)
    (hac : A.Cross C) (hbc : B.Cross C) (he : A.center ≠ B.center) : x = 0 := by
  by_contra hn
  obtain ⟨t,ht⟩ := C.live
  have h := split hd hx (C.mem t) hn hc ht
  rcases h.one_clear hc hca hcb he with h₁|h₂
  · exact graph_zero h hc ht (hbc.ray t) hcb hba h₁ ha
  exact graph_zero h hc ht (hac.ray t) hca hab h₂ hb

theorem Split.restrict (h : Split V x y) (hx : B.out x = 0) (hy : B.out y ≠ 0)
    (hy' : A.out y = 0) (ht : B.Clear A) (hca : C.Cross A)
    (ha : Along C.center (A.out x)) : C.out x = 0 := by
  have hh : ∀ t, Along C.center (A.out (A.col t)) := by
    intro t
    obtain ⟨r,hr⟩ := h.flip.view hy' (A.mem t)
    rw [hr]
    exact ha.smul _
  have hn := A.test _ hh
  obtain ⟨r,hr⟩ := h.only hx hy (A.mem (1,-C.center)) (ht _)
  have he := hca.zero
  rw [hr,map_smul] at he
  refine (smul_eq_zero.mp he).resolve_left (fun h => hn ?_)
  rw [hr,h,zero_smul,map_zero]

theorem Split.limit (h : Split V x y) (hx : B.out x = 0) (hy : B.out y ≠ 0)
    (hy' : A.out y = 0) (ht : B.Clear A) (hca : C.Cross A)
    (ha : Along C.center (A.out (a • x + b • y))) : a • C.out x = 0 := by
  rw [map_add,map_smul,map_smul,hy',smul_zero,add_zero] at ha
  by_cases hn : a = 0
  · rw [hn,zero_smul]
  rw [h.restrict hx hy hy' ht hca (ha.of_smul hn),smul_zero]

theorem absent (hd : finrank F₃ V ≤ 2) (hab : A.Clear B) (hba : B.Clear A)
    (hca : C.Cross A) (hcb : C.Cross B) (hac : A.Cross C) (hbc : B.Cross C) : False := by
  obtain ⟨u,hu⟩ := A.live
  obtain ⟨v,hv⟩ := B.live
  obtain ⟨w,hw⟩ := C.live
  have hn : A.col u ≠ 0 := fun h => hu (by rw [h,map_zero])
  have h := split hd (A.mem u) (B.mem v) hn (hba _) hv
  obtain ⟨a,b,he⟩ := h.decompose (C.mem w)
  have ha := hac.ray w
  have hb := hbc.ray w
  rw [he] at ha hb
  rw [add_comm] at hb
  exact hw (by
    rw [he,map_add,map_smul,map_smul,h.limit (hba _) hv (hab _) hba hca ha,
      h.flip.limit (hab _) hu (hba _) hab hcb hb,add_zero])

end SquareRank

section

open SquareSection

namespace Mirror

section

variable {I : Type} [Fintype I] (h : Mirror I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}  {w₁ w₂ : PairV}

open SquareRank

abbrev space (X : M F₃) := (h.M₀ X).range.map h.wrap

def view (i : I) : View where
  toFun z := (h.index i z.1,h.index i z.2)
  map_add' x y := by simp
  map_smul' t x := by simp

def col (X : M F₃) (i : I) (t : Bin) : PairV :=
  h.err X (t.1 • h.e i,t.2 • h.e i)

theorem view_eq (i : I) (z w : V F₃) :
    h.view i (z,w) = (h.index i z,h.index i w) := rfl

theorem col_mem (X : M F₃) (i : I) (t : Bin) : h.col X i t ∈ h.space X :=
  ⟨_,LinearMap.mem_range_self _ _,rfl⟩

theorem view_col (X : M F₃) (i j : I) (a b : F₃) :
    h.view i (h.col X j (a,b)) =
    (a * h.index i (NW (h.err X) (h.e j)) + b * h.index i (NE (h.err X) (h.e j)),
     a * h.index i (SW (h.err X) (h.e j)) + b * h.index i (SE (h.err X) (h.e j))) := by
  rw [col,pair_formula,h.view_eq]
  simp only [map_add,map_smul,smul_eq_mul]

theorem test (hm : h.flat m) (hi : i ∈ h.S) (d : F₃)
    (ht : ∀ t, Along d (h.view i (h.col (h.X m) i t))) :
    h.view i (h.col (h.X m) i (1,-d)) ≠ 0 := by
  intro he
  have hh := ht (0,1)
  rw [Along,h.view_col] at hh
  rw [h.view_col] at he
  have hu := congrArg Prod.snd he
  simp only [Prod.snd_zero,zero_mul,one_mul,zero_add] at hu hh
  apply hm.site.outer
  refine h.skew_of_square hm.in_square ?_
  linear_combination hh - hu - h.skew_diag (h.X m) hi

def block (hm : h.flat m) (hi : i ∈ h.S) : Block (h.space (h.X m)) :=
  ⟨h.d i,h.view i,h.col (h.X m) i,h.col_mem _ _,h.test hm hi⟩

theorem block_dim (hm : h.flat m) : finrank F₃ (h.space (h.X m)) ≤ 2 := by
  rw [space,h.error_eq]
  exact (Submodule.finrank_map_le _ _).trans hm.rank_two.le

theorem view_col_cross (X : M F₃) (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j)
    (a b : F₃) :
    h.view i (h.col X j (a,b)) =
      ((a*h.d i+b) * h.d j * h.index i (SE (h.err X) (h.e j)),
       (a*h.d i+b) * h.index i (SE (h.err X) (h.e j))) := by
  obtain ⟨hu,hv,hw⟩ := h.err_cross X hi hj hd
  rw [h.view_col,hu,hv,hw]
  congr 1 <;> ring

theorem block_cross (hm : h.flat m) (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j) :
    (h.block hm hi).Cross (h.block hm hj) := by
  constructor
  · rintro ⟨a,b⟩
    change Along (h.d j) (h.view i (h.col (h.X m) j (a,b)))
    rw [Along,h.view_col_cross _ hi hj hd]
    dsimp only
    ring
  change h.view i (h.col (h.X m) j (1,-h.d i)) = 0
  rw [h.view_col_cross _ hi hj hd,one_mul,add_neg_cancel,zero_mul,zero_mul]
  rfl

theorem block_clear (hm : h.flat m) (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j)
    (he : h.index i (SE (h.err (h.X m)) (h.e j)) = 0) :
    (h.block hm hi).Clear (h.block hm hj) := by
  rintro ⟨a,b⟩
  change h.view i (h.col (h.X m) j (a,b)) = 0
  rw [h.view_col_cross _ hi hj hd,he,mul_zero,mul_zero]
  rfl

theorem beta_sum (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    h.β₀ = h.slope m + h.slope n :=
  eq_add_of_sub_eq' (h.complement hm hn he)

theorem index_slope (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    ∃ i ∈ h.S, h.d i = h.slope m := by
  obtain ⟨z,hz,hz'⟩ := hn.distinguished
  have hh := (h.point_eigen h.always_good hn hz hz').1
  rw [h.complement hn hm he.symm] at hh
  by_contra! hno
  have hh' : z = 0 := by
    refine h.index_zero fun i hi => ?_
    have ht := congrArg (h.index i) hh
    rw [h.index_D hi,map_smul,smul_eq_mul] at ht
    by_contra hc
    exact hno i hi (mul_right_cancel₀ hc ht)
  rw [hh',dotProduct_zero] at hz
  exact zero_ne_one hz

theorem graph_relation (he : h.L w₁ = h.β₀ • w₁) :
    w₁.1 = h.β₀ • w₁.2 - h.D w₁.2 ∧ w₁.2 - h.D (h.D w₁.2) = h.β₀ • w₁.1 := by
  obtain ⟨z,w⟩ := w₁
  rw [h.L_eq] at he
  exact ⟨eq_sub_of_add_eq (congrArg Prod.snd he),congrArg Prod.fst he⟩

theorem graph_view (he : h.L w₁ = h.β₀ • w₁) (hi : i ∈ h.S) :
    Along (h.β₀ - h.d i) (h.view i w₁) := by
  change h.index i w₁.1 = _ * h.index i w₁.2
  rw [(h.graph_relation he).1,map_sub,map_smul,h.index_D hi,smul_eq_mul,sub_mul]

theorem graph_dead (he : h.L w₁ = h.β₀ • w₁) (hi : i ∈ h.S)
    (hd : h.d i = - h.β₀) : h.view i w₁ = 0 := by
  have hz : h.index i w₁.2 = 0 := by
    have hh := congrArg (h.index i) (h.graph_relation he).2
    rw [(h.graph_relation he).1,map_sub,map_smul,map_sub,map_smul,h.index_D hi,h.index_D hi,
      hd,smul_eq_mul,smul_eq_mul] at hh
    have hs : ∀ a z : F₃, z - -a * (-a*z) = a * (a*z - -a*z) → z = 0 := by decide
    exact hs _ _ hh
  refine Prod.ext ?_ hz
  rw [h.graph_view he hi,show (h.view i w₁).2 = 0 from hz,mul_zero]
  rfl

def Extra := ∃ i ∈ h.S, h.d i = - h.β₀

theorem last_value (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) (d : F₃) :
    d = h.slope m ∨ d = h.slope n ∨ d = - h.β₀ := by
  have hh : ∀ a b d : F₃, a ≠ b → d = a ∨ d = b ∨ d = - (a+b) := by decide
  rw [h.beta_sum hm hn he]
  exact hh _ _ _ (h.slope_distinct hm hn he)

theorem third_ne (hm : h.regular m) : -h.β₀ ≠ h.slope m := by
  have hh : ∀ a b : F₃, a - b ≠ b → -a ≠ b := by decide
  exact hh _ _ (h.different h.always_good hm)

theorem missing_zero (hm : h.regular m) (hn : h.regular n) (he : m ≠ n)
    (ho : h.flat o) (hh : h.Extra) : h.wrap (h.Zeta (h.X o)) = 0 := by
  obtain ⟨i,hi,hi'⟩ := h.index_slope hm hn he
  obtain ⟨j,hj,hj'⟩ := h.index_slope hn hm he.symm
  obtain ⟨k,hk,hk'⟩ := hh
  have hij : h.d i ≠ h.d j := by rw [hi',hj'];exact h.slope_distinct hm hn he
  have hki : h.d k ≠ h.d i := by rw [hk',hi'];exact h.third_ne hm
  have hkj : h.d k ≠ h.d j := by rw [hk',hj'];exact h.third_ne hn
  have hp := h.L_packed h.always_good (h.X o)
  have hs : h.wrap (h.Zeta (h.X o)) ∈ h.space (h.X o) := by
    rw [space,h.error_eq]
    exact ⟨_,ho.special,rfl⟩
  refine graph (h.block_dim ho) hs (h.graph_dead hp hk hk') ?_ ?_
    (h.block_cross ho hk hi hki) (h.block_cross ho hk hj hkj) (h.block_cross ho hi hj hij)
    (h.block_cross ho hj hi hij.symm) (h.block_cross ho hi hk hki.symm)
    (h.block_cross ho hj hk hkj.symm) hij
  · have hv := h.graph_view hp hi
    rw [hi',←show h.basepoint m = h.β₀ - h.slope m from rfl,h.complement hm hn he,←hj'] at hv
    exact hv
  have hv := h.graph_view hp hj
  rw [hj',←show h.basepoint n = h.β₀ - h.slope n from rfl,h.complement hn hm he.symm,←hi'] at hv
  exact hv

end

variable {I : Type} [Fintype I] (h : Mirror I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem unique_d {k : I} (hi : i ∈ h.S) (hj : j ∈ h.S) (hk : k ∈ h.S)
    (hij : h.d i ≠ h.d j) (hik : h.d i ≠ h.d k) (hjk : h.d j ≠ h.d k) :
    ∀ l ∈ h.S, h.d l = h.d i → l = i := by
  have hp : i ∉ ({j,k} : Set I) := by
    intro he
    rcases (show i = j ∨ i = k by simpa using he) with rfl|rfl
    · exact hij rfl
    exact hik rfl
  have hq : j ≠ k := fun he => hjk (he ▸ rfl)
  have he : ({i,j,k} : Set I) = h.S := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hi (Set.insert_subset hj (Set.singleton_subset_iff.mpr hk))) ?_
    rw [Set.ncard_insert_of_notMem hp,Set.ncard_pair hq]
    exact h.atom.weight.le
  intro l hl hd
  rw [←he] at hl
  rcases (show l = i ∨ l = j ∨ l = k by simpa using hl) with rfl|rfl|rfl
  · rfl
  · exact (hij hd.symm).elim
  exact (hik hd.symm).elim

theorem simple_eigen (hi : i ∈ h.S) (hu : ∀ l ∈ h.S, h.d l = h.d i → l = i)
    (hz : h.D z = h.d i • z) : z = h.index i z • h.e i := by
  apply h.index_eq
  intro j hj
  rw [map_smul,h.index_e hj hi,smul_eq_mul]
  by_cases hn : j = i
  · simp [hn]
  rw [ite_eq_right hn,mul_zero]
  have he := congrArg (h.index j) hz
  rw [h.index_D hj,map_smul,smul_eq_mul] at he
  by_contra ht
  exact hn (hu j hj (mul_right_cancel₀ ht he))

theorem scalar_packed (hm : h.regular m) (hi : i ∈ h.S) (hd : h.d i = h.basepoint m)
    (hu : ∀ l ∈ h.S, h.d l = h.d i → l = i) :
    ∃ a : F₃, a ≠ 0 ∧ h.wrap (h.Zeta (h.X m)) = a • (h.slope m • h.e i,h.e i) := by
  obtain ⟨z,hz,he⟩ := hm.distinguished
  have hD := (h.point_eigen h.always_good hm hz he).1
  rw [←hd] at hD
  have ht := h.simple_eigen hi hu hD
  have hn : h.index i z ≠ 0 := by
    intro h₀
    rw [h₀,zero_smul] at ht
    rw [ht,dotProduct_zero] at hz
    exact zero_ne_one hz
  refine ⟨h.ay m * h.index i z,mul_ne_zero (h.ay_live h.always_good hm) hn,?_⟩
  rw [Zeta,he,h.wrap_dy,mul_smul]
  change (h.ax m • z,h.ay m • z) = _
  rw [←h.normalized_pair h.always_good hm z]
  apply congrArg (h.ay m • ·)
  apply Prod.ext
  · rw [Prod.smul_fst]
    exact (congrArg (h.slope m • ·) ht).trans (smul_comm _ _ _)
  exact ht

theorem eigen_entry (hi : i ∈ h.S) (hj : j ∈ h.S) (hd : h.d i ≠ h.d j)
    (ht : h.d i ≠ - h.β₀)
    (he : h.total X (h.e j,h.β₀ • h.e j) = (z,α • h.e j)) :
    h.index i (SE (h.err X) (h.e j)) = 0 := by
  have hn : i ≠ j := fun hh => hd (hh ▸ rfl)
  have he' := congrArg (fun w : PairV => h.index i w.2) he
  rw [pair_formula] at he'
  simp only [map_add,map_smul,h.index_e hi hj,ite_eq_right hn,smul_eq_mul,mul_zero,
    (h.total_cross X hi hj hd).2.2,← add_mul] at he'
  have ht' := (mul_eq_zero.mp he').resolve_left (fun hh => ht (eq_neg_of_add_eq_zero_left hh))
  change h.index i (h.err X (0,h.e j)).2 = 0
  rw [h.err_second]
  simp only [map_sub,map_smul,h.index_e hi hj,ite_eq_right hn,smul_zero,ht',sub_zero]

theorem missing_clear (hm : h.regular m) (hn : h.regular n) (he : m ≠ n)
    (ho : h.flat o) (hh : h.Extra) (hi : i ∈ h.S) (hj : j ∈ h.S)
    (hi' : h.d i = h.slope m) (hj' : h.d j = h.slope n) :
    (h.block ho hi).Clear (h.block ho hj) := by
  obtain ⟨k,hk,hk'⟩ := hh
  have hij : h.d i ≠ h.d j := by rw [hi',hj'];exact h.slope_distinct hm hn he
  have hik : h.d i ≠ h.d k := by rw [hk',hi'];exact (h.third_ne hm).symm
  have hjk : h.d j ≠ h.d k := by rw [hk',hj'];exact (h.third_ne hn).symm
  have hu := h.unique_d hj hi hk hij.symm hjk hik
  obtain ⟨a,ha,ha'⟩ := h.scalar_packed hm hj (hj'.trans (h.complement hm hn he).symm) hu
  have ht := h.scalar_on_packed h.always_good (h.missing_zero hm hn he ho ⟨k,hk,hk'⟩) (h.X m)
  rw [ha',map_smul,smul_comm (h.weight _ _)] at ht
  have ht' := smul_right_injective PairV ha ht
  change h.K _ _ = _ • _ at ht'
  rw [h.K_eq,h.liftC_eq,h.D_e j hj,←add_smul,hj',← h.beta_sum hm hn he] at ht'
  refine h.block_clear ho hi hj hij (h.eigen_entry (α := h.weight (h.X o) h.o)
    (z := h.weight (h.X o) h.o • h.slope m • h.e j) hi hj hij (by rwa [←hk']) ht')

theorem no_extra : ¬ h.Extra := by
  obtain ⟨m,n,o,hs,hm,hn,ho⟩ := h.exactly_two
  obtain ⟨i,hi,hi'⟩ := h.index_slope hm hn hs.ij
  obtain ⟨j,hj,hj'⟩ := h.index_slope hn hm hs.ij.symm
  rintro ⟨k,hk,hk'⟩
  have hik : h.d i ≠ h.d k := by rw [hk',hi'];exact (h.third_ne hm).symm
  have hjk : h.d j ≠ h.d k := by rw [hk',hj'];exact (h.third_ne hn).symm
  exact SquareRank.absent (h.block_dim ho)
    (h.missing_clear hm hn hs.ij ho ⟨k,hk,hk'⟩ hi hj hi' hj')
    (h.missing_clear hn hm hs.ij.symm ho ⟨k,hk,hk'⟩ hj hi hj' hi')
    (h.block_cross ho hk hi hik.symm) (h.block_cross ho hk hj hjk.symm)
    (h.block_cross ho hi hk hik) (h.block_cross ho hj hk hjk)

theorem centers (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) (hi : i ∈ h.S) :
    h.d i = h.slope m ∨ h.d i = h.slope n :=
  (h.last_value hm hn he _).imp_right fun hh =>
    hh.resolve_right (fun hs => h.no_extra ⟨i,hi,hs⟩)

abbrev chooseTest (w : V F₃) (m : Axis) := dy w (h.ray (h.slope m))

theorem ray_u (α : F₃) : h.ray α ⬝ᵥ h.u = α := by
  rw [ray,add_dotProduct,smul_dotProduct,h.xu,h.yu,smul_eq_mul,mul_one,add_zero]

theorem ray_v (α : F₃) : h.ray α ⬝ᵥ h.v = 1 := by
  rw [ray,add_dotProduct,smul_dotProduct,h.xv,h.yv,smul_zero,zero_add]

theorem ray_nz (α : F₃) : h.ray α ≠ 0 := by
  intro he
  have hh := h.ray_v α
  rw [he,zero_dotProduct] at hh
  exact zero_ne_one hh

theorem skew_sub (X Y : M F₃) : h.skew (X-Y) = h.skew X - h.skew Y := by
  simp only [skew,right0,left1,vecMul_sub,sub_dotProduct]
  abel

theorem skew_test (w : V F₃) (m : Axis) :
    h.skew (h.chooseTest w m) = (h.t ⬝ᵥ w) * h.slope m - h.r ⬝ᵥ w := by
  rw [skew,right0,left1,chooseTest,dy_project',dy_project',smul_dotProduct,smul_dotProduct,
    h.ray_u,h.ray_v,smul_eq_mul,smul_eq_mul,mul_one]

theorem adjusted_coordinates (α β : F₃) :
    ∃ w, h.κ ⬝ᵥ w = 1 ∧ h.t ⬝ᵥ w = α ∧ h.r ⬝ᵥ w = β := by
  obtain ⟨z,hz⟩ := dual_vector h.base.knz
  refine ⟨z + (α - h.t ⬝ᵥ z) • h.q + (β - h.r ⬝ᵥ z) • h.p,?_⟩
  simp only [dotProduct_add,dotProduct_smul,h.rp,h.rq,h.tp,h.tq,h.kp,h.kq,hz,smul_eq_mul,
    mul_one,mul_zero,add_zero,add_sub_cancel,and_self]

theorem adjust_two (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) :
    ∃ w, h.κ ⬝ᵥ w = 1 ∧
      h.skew (h.chooseTest w m) = h.skew (h.X m) / h.ay m ∧
      h.skew (h.chooseTest w n) = h.skew (h.X n) / h.ay n := by
  let a := h.skew (h.X m) / h.ay m
  let b := h.skew (h.X n) / h.ay n
  let d := (a-b) / (h.slope m - h.slope n)
  obtain ⟨w,hw,ht,hr⟩ := h.adjusted_coordinates d (d*h.slope m - a)
  refine ⟨w,hw,?_⟩
  rw [h.skew_test,h.skew_test,ht,hr,sub_sub_cancel]
  have hv : d * (h.slope m - h.slope n) = a-b :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (h.slope_distinct hm hn he))
  exact ⟨rfl,by change _ = b;linear_combination -hv⟩

structure Ready (w : V F₃) (m : Axis) : Prop where
  regular : h.regular m
  test : Ordinary h.a h.b h.c h.s h.P h.Q h.κ h.η h.o h.τ (h.J m) (h.chooseTest w m)
  one : h.κ ⬝ᵥ w = 1

theorem ray_k (hw : h.κ ⬝ᵥ w = 1) (m : Axis) : h.κ ᵥ* h.chooseTest w m = h.ray (h.slope m) := by
  rw [chooseTest,dy_project',hw,one_smul]

theorem ready (hm : h.regular m) (hw : h.κ ⬝ᵥ w = 1)
    (hy : h.skew (h.chooseTest w m) = h.skew (h.X m) / h.ay m) :
    h.Ready w m := by
  have hr : h.chooseTest w m ∈ byRows (normal h.P) :=
    dy_rows (add_mem (smul_mem _ _ h.left) h.right) w
  have hh : h.X m - h.ay m • h.chooseTest w m ∈ h.H := by
    refine h.skew_of_square ⟨(col_zero h.base.norm).mp ?_,
      sub_mem hm.site.rows (smul_mem _ _ hr)⟩ ?_
    · rw [vecMul_sub,vecMul_smul,h.ray_k hw,←h.ray_form h.always_good hm]
      exact sub_self _
    rw [h.skew_sub,h.skew_scale,hy,mul_comm,div_mul_cancel₀ _ (h.ay_live h.always_good hm),
      sub_self]
  have hn : h.κ ᵥ* h.chooseTest w m ≠ 0 := by rw [h.ray_k hw];exact h.ray_nz _
  refine ⟨hm,⟨h.base,⟨h.base.toWall,hm.site.live,hr,fun he => hn (h.base.projected he),?_⟩,
    hm.pair,hn⟩,hw⟩
  intro i hi
  refine hm.site.subset ⟨hi.1,fun hz => ?_⟩
  have he := mem_perp_hull.mp hh i hi.1
  rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hz,zero_sub,neg_eq_zero] at he
  exact hi.2 ((smul_eq_zero.mp he).resolve_left (h.ay_live h.always_good hm))

theorem prepare : ∃ w m n, m ≠ n ∧ h.Ready w m ∧ h.Ready w n := by
  obtain ⟨m,n,_,hs,hm,hn,_⟩ := h.exactly_two
  obtain ⟨w,hw,h₁,h₂⟩ := h.adjust_two hm hn hs.ij
  exact ⟨w,m,n,hs.ij,h.ready hm hw h₁,h.ready hn hw h₂⟩

abbrev sample (w : V F₃) (m : Axis) := h.total (h.chooseTest w m)
abbrev action (w : V F₃) (m : Axis) := h.K (h.chooseTest w m)
abbrev value (w : V F₃) (m : Axis) := h.err (h.chooseTest w m)

theorem sample_product (w : V F₃) (m : Axis) (l : PairV) :
    h.product (h.chooseTest w m) l =
      (h.slope m • (h.feed l *ᵥ w),h.feed l *ᵥ w) := by
  rw [h.product_eq,chooseTest]
  rw [show h.feed l * dy w (h.ray (h.slope m)) = dy (h.feed l *ᵥ w) (h.ray (h.slope m)) by
    rw [dy,mul_vecMulVec]]
  rw [h.wrap_dy,h.ray_u,h.ray_v,one_smul]

theorem value_rows (hm : h.Ready w m) (l : PairV) :
    (h.value w m l).1 = h.slope m • (h.value w m l).2 := by
  obtain ⟨z,hz⟩ := mem_rows_ray.mp (hm.test.projected_output (h.feed l))
  rw [h.ray_k hm.one] at hz
  rw [value,h.err_eq,h.error_eq,hz,h.wrap_dy,h.ray_u,h.ray_v,one_smul]

theorem sample_relation (hm : h.Ready w m) (z : V F₃) :
    NE (h.sample w m) z = h.slope m • SE (h.sample w m) z := by
  have he := h.value_rows hm (0,z)
  rw [value,h.split_total,h.sample_product,second_pair,map_zero,Prod.mk_add_mk,add_zero,add_zero,
    Prod.fst_sub,Prod.snd_sub,smul_sub] at he
  exact sub_right_inj.mp he

theorem value_contract (hm : h.Ready w m) (l : PairV) :
    h.η ⬝ᵥ (h.value w m l).2 = trace (h.b h.o * h.feed l) := by
  rw [value,h.err_eq,h.wrap_eq]
  change h.η ⬝ᵥ (h.M₀ _ _ *ᵥ h.v) = _
  rw [dotProduct_mulVec,h.error_eq,hm.test.contracted,h.ray_k hm.one,smul_dotProduct,h.ray_v,smul_eq_mul,
    mul_one]

theorem same_bottom (hm : h.Ready w m) (hn : h.Ready w n) (l : PairV) :
    h.η ⬝ᵥ (h.sample w m l).2 = h.η ⬝ᵥ (h.sample w n l).2 := by
  obtain ⟨z,u⟩ := l
  have he := (h.value_contract hm (z,u)).trans (h.value_contract hn (z,u)).symm
  rw [value,value,h.split_total,h.split_total,h.sample_product,h.sample_product,
    Prod.snd_sub,Prod.snd_sub,Prod.snd_add,Prod.snd_add,add_zero,add_zero,
    dotProduct_sub,dotProduct_sub] at he
  exact sub_right_inj.mp he

theorem sample_preserves (hm : h.Ready w m) (hj : j ∈ h.S) (hd : h.d j ≠ h.slope m) :
    h.D (SE (h.sample w m) (h.e j)) = h.d j • SE (h.sample w m) (h.e j) := by
  refine h.index_eq fun i hi => ?_
  rw [h.index_D hi,map_smul,smul_eq_mul]
  by_cases hh : h.d i = h.d j
  · rw [hh]
  have he := congrArg (h.index i) (h.sample_relation hm (h.e j))
  rw [sample,(h.total_cross _ hi hj hh).2.1,map_smul,smul_eq_mul] at he
  have hn : h.index i (SE (h.sample w m) (h.e j)) = 0 := by
    by_contra ht
    exact hd (mul_right_cancel₀ ht he)
  rw [hn,mul_zero,mul_zero]

theorem sample_left (hm : h.Ready w m) (z : V F₃) :
    SW (h.sample w m) z =
      h.slope m • SE (h.sample w m) z + h.D (SE (h.sample w m) z) - SE (h.sample w m) (h.D z) := by
  apply eq_sub_of_add_eq
  rw [← h.sample_relation hm z]
  exact (h.skew_total _ z).symm

theorem sample_opposite (hm : h.Ready w m) (hj : j ∈ h.S) (hd : h.d j ≠ h.slope m) :
    SW (h.sample w m) (h.e j) = h.slope m • SE (h.sample w m) (h.e j) := by
  rw [h.sample_left hm,h.D_e j hj,map_smul,h.sample_preserves hm hj hd,add_sub_cancel_right]

theorem sample_own (hm : h.Ready w m) (hj : j ∈ h.S) (hd : h.d j = h.slope m) :
    SW (h.sample w m) (h.e j) = h.D (SE (h.sample w m) (h.e j)) := by
  rw [h.sample_left hm,h.D_e j hj,map_smul,hd,add_sub_cancel_left]

theorem eta_D_right (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (z : V F₃) :
    h.η ⬝ᵥ h.D (SE (h.sample w m) z) = h.slope n * (h.η ⬝ᵥ SE (h.sample w m) z) := by
  rw [←h.basis.expr z,map_sum,map_sum,dotProduct_sum,dotProduct_sum,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Set.mem_toFinset.mp hj
  rw [map_smul,map_smul,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_left_comm (h.slope n)]
  apply congrArg (h.coord z j * ·)
  rcases h.centers hm.regular hn.regular he hj' with hd|hd
  · rw [←h.sample_own hm hj' hd]
    have hk : h.d j ≠ h.slope n := hd ▸ h.slope_distinct hm.regular hn.regular he
    have hu := h.same_bottom hm hn (h.e j,0)
    change h.η ⬝ᵥ SW (h.sample w m) (h.e j) = h.η ⬝ᵥ SW (h.sample w n) (h.e j) at hu
    have hv := h.same_bottom hm hn (0,h.e j)
    change h.η ⬝ᵥ SE (h.sample w m) (h.e j) = h.η ⬝ᵥ SE (h.sample w n) (h.e j) at hv
    rw [hu,hv,h.sample_opposite hn hj' hk,dotProduct_smul,smul_eq_mul]
  have hk : h.d j ≠ h.slope m := hd ▸ h.slope_distinct hn.regular hm.regular he.symm
  rw [h.sample_preserves hm hj' hk,dotProduct_smul,smul_eq_mul,hd]

theorem D_squared (hm : h.regular m) (hn : h.regular n) (he : m ≠ n) (z : V F₃) :
    h.D (h.D z) = (h.slope m + h.slope n) • h.D z - (h.slope m * h.slope n) • z := by
  refine h.index_eq fun i hi => ?_
  rw [h.index_D hi,h.index_D hi,map_sub,map_smul,map_smul,h.index_D hi,smul_eq_mul,smul_eq_mul]
  rcases h.centers hm hn he hi with hd|hd <;> rw [hd] <;> ring

theorem eta_D_left (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (z : V F₃) :
    h.η ⬝ᵥ h.D (SW (h.sample w m) z) = h.slope n * (h.η ⬝ᵥ SW (h.sample w m) z) := by
  rw [h.sample_left hm,map_sub,map_add,map_smul,h.D_squared hm.regular hn.regular he]
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,h.eta_D_right hm hn he,smul_eq_mul]
  ring

theorem eta_D_total (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (l : PairV) :
    h.η ⬝ᵥ h.D (h.sample w m l).2 = h.slope n * (h.η ⬝ᵥ (h.sample w m l).2) := by
  obtain ⟨z,u⟩ := l
  rw [pair_formula]
  simp only [map_add,dotProduct_add,h.eta_D_right hm hn he,h.eta_D_left hm hn he,mul_add]

theorem eta_D_action (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (l : PairV) :
    h.η ⬝ᵥ h.D (h.action w m l).2 = h.slope n * (h.η ⬝ᵥ (h.action w m l).2) :=
  h.eta_D_total hm hn he (h.liftC l)

theorem action_mix_zero (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (l : PairV) :
    h.η ⬝ᵥ (h.action w m (h.action w n l)).2 = 0 := by
  have ha := h.eta_D_action hm hn he (h.action w n l)
  have hb := h.eta_D_action hn hm he.symm (h.action w m l)
  rw [action,action,h.K_comm] at hb
  by_contra ht
  exact h.slope_distinct hm.regular hn.regular he (mul_right_cancel₀ ht (hb.symm.trans ha))

theorem action_zero (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) (l : PairV) :
    h.η ⬝ᵥ (h.action w m l).2 = 0 := by
  have hh := h.same_bottom hm hn (h.liftC (h.action w m (h.action w m l)))
  change h.η ⬝ᵥ (h.action w m (h.action w m (h.action w m l))).2 =
    h.η ⬝ᵥ (h.action w n (h.action w m (h.action w m l))).2 at hh
  rw [h.action_mix_zero hn hm he.symm,action,h.K_cube] at hh
  exact hh

theorem packed_point (hm : h.Ready w m) :
    h.η ⬝ᵥ (h.wrap (h.Zeta (h.chooseTest w m))).2 = 1 ∧
    h.D (h.wrap (h.Zeta (h.chooseTest w m))).2 =
      h.basepoint m • (h.wrap (h.Zeta (h.chooseTest w m))).2 := by
  obtain ⟨z,hz,he⟩ := hm.test.distinguished
  rw [h.ray_k hm.one] at he
  have hh := h.L_packed h.always_good (h.chooseTest w m)
  rw [Zeta,he,h.wrap_dy,h.ray_v,h.ray_u,one_smul] at hh ⊢
  refine ⟨hz,?_⟩
  have ht := (h.graph_relation hh).1
  change h.slope m • z = h.β₀ • z - h.D z at ht
  change h.D z = _
  rw [basepoint,sub_smul]
  exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.mp ht)

theorem pivot_law (hm : h.Ready w m) (hn : h.Ready w n) (he : m ≠ n) :
    h.η ⬝ᵥ (h.vec h.o).2 ≠ 0 ∧
    h.η ⬝ᵥ h.D (h.vec h.o).2 = h.slope n * (h.η ⬝ᵥ (h.vec h.o).2) := by
  obtain ⟨hh,ht⟩ := h.packed_point hm
  have ha := congrArg (h.η ⬝ᵥ ·) ht
  have hp := h.action_zero hm hn he (h.vec h.o)
  have hq := h.eta_D_action hm hn he (h.vec h.o)
  rw [hp,mul_zero] at hq
  rw [action] at hp hq
  rw [h.complement hm.regular hn.regular he] at ha
  rw [h.packed_main,Prod.snd_sub,Prod.smul_snd,Prod.smul_snd] at hh ha
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,hp,smul_zero,sub_zero,smul_eq_mul] at hh
  rw [map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,hq,
    smul_zero,sub_zero,dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,hp,
    smul_zero,sub_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm (h.slope n)] at ha
  have hv := mul_ne_zero_iff.mp (show h.f (h.chooseTest w m) h.o * (h.η ⬝ᵥ (h.vec h.o).2) ≠ 0 by rw [hh];exact one_ne_zero)
  exact ⟨hv.2,mul_left_cancel₀ hv.1 ha⟩

include h in
theorem impossible : False := by
  obtain ⟨w,m,n,he,hm,hn⟩ := h.prepare
  obtain ⟨ha,hb⟩ := h.pivot_law hm hn he
  have hc := (h.pivot_law hn hm he.symm).2
  exact h.slope_distinct hm.regular hn.regular he (mul_right_cancel₀ ha (hc.symm.trans hb))

end Mirror

end

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Pivot

variable {κ η : V F₃} {o : I} {τ : I → F₃}
    (h : Pivot a b c s P Q κ η o τ)
include h

theorem triangle : ∃ p q x y, TriangleFrame (perp (hull c s)) p q x y := by
  rcases h.classify with hf|he
  · exact hf
  obtain ⟨hc⟩ := he
  exact hc.impossible.elim

end Pivot

structure Corner (I : Type) [Fintype I] where
  a : I → M F₃
  b : I → M F₃
  c : I → M F₃
  s : Set I
  P : Lines F₃
  Q : Lines F₃
  κ : V F₃
  η : V F₃
  o : I
  τ : I → F₃
  base : Pivot a b c s P Q κ η o τ
  J : Axis → I
  X : Axis → M F₃
  trio : Trio a b c s P J X
  p : V F₃
  q : V F₃
  x : V F₃
  y : V F₃
  r : V F₃
  t : V F₃
  u : V F₃
  v : V F₃
  rp : r ⬝ᵥ p = 1
  rq : r ⬝ᵥ q = 0
  tp : t ⬝ᵥ p = 0
  tq : t ⬝ᵥ q = 1
  xu : x ⬝ᵥ u = 1
  xv : x ⬝ᵥ v = 0
  yu : y ⬝ᵥ u = 0
  yv : y ⬝ᵥ v = 1
  face : TriangleFrame (perp (hull c s)) p q x y

theorem Wall.corner (h : Wall a b c s P) : Nonempty (Corner I) := by
  obtain ⟨Q,κ,η,o,τ,hb⟩ := h.choose_pivot
  obtain ⟨p,q,x,y,hc⟩ := hb.triangle
  obtain ⟨r,t,hpr,hqr,hpt,hqt⟩ := dual_two hc.px
  obtain ⟨u,v,hxu,hyu,hxv,hyv⟩ := dual_two hc.qy
  obtain ⟨J,D,hd⟩ := h.trio
  rw [dotProduct_comm] at hpr hqr hpt hqt
  exact ⟨⟨a,b,c,s,P,Q,κ,η,o,τ,hb,J,D,hd,p,q,x,y,r,t,u,v,
    hpr,hqr,hpt,hqt,hxu,hxv,hyu,hyv,hc⟩⟩

end

end Lemmata.MatmulRank23.Ternary.Cp
