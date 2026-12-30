module

public import Lemmata.MatmulRank23.Ternary.TenLabels3

/-!
# A triangle in ten positions
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cp

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

namespace Corner

variable {I : Type} [Fintype I] (h : Corner I) {i j : I} {m n o : Axis}
    {Z X Y : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev A := dy h.p h.x
abbrev B := dy h.q h.x
abbrev C := dy h.p h.y
abbrev mixed := seen h.c h.A
abbrev extraB := triExtra h.c h.A h.B
abbrev extraC := triExtra h.c h.A h.C
abbrev total := triSupport h.c h.A h.B h.C
abbrev H := perp (hull h.c h.s)
abbrev b' := trimmed h.b h.τ h.o
abbrev f (Y : M F₃) (i : I) := trace (h.c i * Y)
abbrev Zeta (Y : M F₃) := condense h.a h.c h.sᶜ h.τ Y
abbrev M₀ (Y : M F₃) := remains h.a h.b' h.c (h.sᶜ \ {h.o}) Y

theorem second : h.q ∈ h.Q := (dy_cols_iff h.face.qy.1).mp (h.base.core.sub h.face.hor).1
theorem left : h.x ∈ normal h.P := (dy_rows_iff h.face.px.1).mp (h.base.core.sub h.face.center).2
theorem right : h.y ∈ normal h.P := (dy_rows_iff h.face.px.1).mp (h.base.core.sub h.face.ver).2

theorem data : TriangleData h.c h.a h.b h.A h.B h.C :=
  ⟨h.base.formula.cycle.cycle,h.base.count,h.p,h.q,h.x,h.y,h.face.px,h.face.qy,rfl,rfl,rfl⟩

theorem subset : h.total ⊆ h.sᶜ := by
  have ha := h.base.core.scope
  exact Set.union_subset (Set.union_subset ((seen_active _ h.face.center).trans ha)
    ((seen_active _ h.face.hor).trans ha)) (Set.union_subset ((seen_active _ h.face.center).trans ha)
    ((seen_active _ h.face.ver).trans ha))

theorem ten : h.total.ncard = 10 :=
  le_antisymm ((Set.ncard_mono h.subset).trans h.base.ten.le) h.data.panel_ten

theorem full : h.total = h.sᶜ := Set.eq_of_subset_of_ncard_le h.subset (h.base.ten.trans h.ten.symm).le

theorem pure : triPure h.c h.A h.B h.C :=
  h.data.pure_ten h.base.core h.face.hor h.face.ver h.subset
    (fun _ hi => h.data.panel_clean h.ten.le hi)

theorem seven : width h.b (triPair h.c h.A h.B) = 7 :=
  (h.data.panel_pure_full h.pure h.ten.le).trans (by rw [←show h.total = triSupport h.c h.A h.B h.C from rfl,h.full,h.base.core.wide])

theorem exact_frame : ExactTriangle h.c h.a h.b h.A h.B h.C :=
  h.data.exact_of_size h.pure (by
    rw [h.seven,h.ten]
    exact Nat.add_le_add_right h.data.varying 7)

theorem numbers : h.mixed.ncard = 7 ∧ h.extraB.ncard = 2 ∧ h.extraC.ncard = 1 := by
  have he := h.pure.card
  have hb := h.data.flip.panel_margin
  have hc := h.data.panel_margin
  rw [triPair_flip,flip_width,h.seven,triPair_size] at hb
  rw [triPair_size] at hc
  have := h.data.varying
  have := h.exact_frame.branches
  have := h.ten
  unfold total at *
  unfold mixed extraB extraC
  omega

theorem emB (hi : i ∈ h.extraB) : i ∈ h.sᶜ := h.subset (Or.inl (Or.inr hi.1))
theorem emC (hi : i ∈ h.extraC) : i ∈ h.sᶜ := h.subset (Or.inr (Or.inr hi.1))
theorem inner (hi : i ∈ h.mixed) : i ∈ h.sᶜ := h.subset (Or.inl (Or.inl hi))

theorem off (hi : i ∈ h.sᶜ) (hn : i ∉ h.mixed) : i ∈ h.extraB ∨ i ∈ h.extraC := by
  rcases h.full.ge hi with h₁|h₂
  · exact Or.inl ⟨h₁.resolve_left hn,hn⟩
  exact Or.inr ⟨h₂.resolve_left hn,hn⟩

theorem B_A (hi : i ∈ h.extraB) : h.f h.A i = 0 := not_ne_iff.mp hi.2
theorem C_A (hi : i ∈ h.extraC) : h.f h.A i = 0 := not_ne_iff.mp hi.2
theorem B_C (hi : i ∈ h.extraB) : h.f h.C i = 0 :=
  by_contra fun hh => Set.disjoint_left.mp h.pure hi ⟨hh,hi.2⟩
theorem C_B (hi : i ∈ h.extraC) : h.f h.B i = 0 :=
  by_contra fun hh => Set.disjoint_left.mp h.pure ⟨hh,hi.2⟩ hi

theorem independent_B (hi : i ∈ h.extraB) (hj : j ∈ h.extraB)
    (he : i ≠ j) (hd : h.a i = α • h.a j) : False := by
  refine h.data.panel_change_at h.ten.le (h.full.ge (h.emB hi))
    (h.data.formula.pair_move he hd (h.f h.B i / h.f h.B j))
    (fun k hk => by simp [hk]) ?_ ?_ ?_
  · rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
      show trace (h.c i * h.A) = 0 from h.B_A hi,show trace (h.c j * h.A) = 0 from h.B_A hj,smul_zero,sub_zero]
  · rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
      smul_eq_mul,div_mul_cancel₀ _ hj.1,sub_self]
  rw [ite_eq_left rfl,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
    show trace (h.c i * h.C) = 0 from h.B_C hi,show trace (h.c j * h.C) = 0 from h.B_C hj,smul_zero,sub_zero]

theorem kp : h.κ ⬝ᵥ h.p = 0 := by
  have ha := h.base.projected h.face.center
  rw [dy_project'] at ha
  exact (smul_eq_zero.mp ha).resolve_right h.face.qy.1

theorem kq : h.κ ⬝ᵥ h.q = 0 := by
  have ha := h.base.projected h.face.hor
  rw [dy_project'] at ha
  exact (smul_eq_zero.mp ha).resolve_right h.face.qy.1

theorem pure_C (hi : i ∈ h.extraC) : h.b i ∈ byCols (F₃ ∙ h.p) := by
  have he := h.exact_frame.pure_b hi
  rwa [A,cPart_dy h.face.qy.1] at he

theorem C_shape (hi : i ∈ h.extraC) : h.b i = dy h.p (h.r ᵥ* h.b i) := by
  have he := h.pure_C hi
  rw [←fan_image] at he
  obtain ⟨z,hz⟩ := he
  change dy h.p z = h.b i at hz
  rw [←hz,dy_project',h.rp,one_smul]

theorem C_tau (hi : i ∈ h.extraC) : h.τ i = 0 := by
  have ht := h.base.scalar i (h.emC hi)
  rw [h.C_shape hi,dy_project',h.kp,zero_smul] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_right h.base.eta

theorem pure_B (hi : i ∈ h.extraB) : h.a i ∈ byRows (F₃ ∙ h.x) := by
  have he := h.exact_frame.dual.pure_b (i := i) (by rw [triExtra_flip];exact hi)
  rw [←flip_cols]
  rw [show h.Aᵀ = dy h.x h.p from Matrix.transpose_vecMulVec _ _,cPart_dy h.face.px.1] at he
  exact he

theorem toward_center (ho : h.o ∈ h.extraB) (ht : ∀ i ∈ h.mixed, h.τ i = 0) : False := by
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ h.extraB, j ≠ h.o := by
    have hh := Set.ncard_sdiff_singleton_of_mem ho
    rw [h.numbers.2.1] at hh
    obtain ⟨j,hj⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (h.extraB \ {h.o}).ncard by omega)
    exact ⟨j,hj.1,hj.2⟩
  have he : h.extraB = {h.o,j} :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset ho (Set.singleton_subset_iff.mpr hj))
      (by rw [Set.ncard_pair hj'.symm,h.numbers.2.1])).symm
  have hs : h.Zeta h.B = h.f h.B h.o • h.a h.o +
      (h.f h.B j * h.τ j) • h.a j := by
    calc h.Zeta h.B
      _ = ∑ i ∈ ({h.o,j} : Finset I), (h.f h.B i * h.τ i) • h.a i := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro i hi
          have hh : i ∈ h.extraB := by simpa [he] using hi
          simpa using h.emB hh
        intro i hi hn
        by_cases hh : i ∈ h.mixed
        · rw [ht i hh,mul_zero,zero_smul]
        have hv : i ∈ h.extraC := (h.off (by simpa using hi) hh).resolve_left
          (by simpa [he] using hn)
        rw [h.C_tau hv,mul_zero,zero_smul]
      _ = _ := by rw [sum_pair hj'.symm,h.base.unit,mul_one]
  rw [Zeta,h.base.relation h.face.hor] at hs
  have hn : h.f h.B h.o ≠ 0 := ho.1
  refine h.independent_B ho hj hj'.symm
    (α := (h.f h.B h.o)⁻¹ * -(h.f h.B j * h.τ j)) ?_
  rw [mul_smul,neg_smul,←eq_neg_of_add_eq_zero_left hs.symm,inv_smul_smul₀ hn]

include h in
theorem exchange : ∃ H : Corner I, H.o ∈ H.mixed := by
  by_cases ho : h.o ∈ h.mixed
  · exact ⟨h,ho⟩
  have hb : h.o ∈ h.extraB := (h.off h.base.pivot ho).resolve_right (fun hi =>
    zero_ne_one ((h.C_tau hi).symm.trans h.base.unit))
  obtain ⟨i,hi,ht⟩ : ∃ i ∈ h.mixed, h.τ i ≠ 0 := by
    by_contra! hh
    exact h.toward_center hb hh
  have hp : Pivot h.a h.b h.c h.s h.P h.Q h.κ (h.τ i • h.η) i (fun j => h.τ j / h.τ i) := by
    refine ⟨h.base.toWall,h.base.core,h.base.norm,h.base.knz,smul_ne_zero ht h.base.eta,
      h.inner hi,div_self ht,fun j hj => ?_⟩
    rw [h.base.scalar j hj,←mul_smul,div_mul_cancel₀ _ ht]
  exact ⟨{ h with o := i,τ := fun j => h.τ j / h.τ i,η := h.τ i • h.η,base := hp },hi⟩

end Corner

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

structure Tri (I : Type) [Fintype I] extends Corner I where
  center : o ∈ seen c (dy p x)
  g : I
  l : I
  k : I
  sep : g ≠ l
  armB : triExtra c (dy p x) (dy q x) = {g,l}
  armC : triExtra c (dy p x) (dy p y) = {k}

theorem Wall.triangle (h : Wall a b c s P) : Nonempty (Tri I) := by
  obtain ⟨H⟩ := h.corner
  obtain ⟨H,hp⟩ := H.exchange
  obtain ⟨g,l,hgl,hB⟩ := Set.ncard_eq_two.mp H.numbers.2.1
  obtain ⟨k,hC⟩ := Set.ncard_eq_one.mp H.numbers.2.2
  exact ⟨⟨H,hp,g,l,k,hgl,hB,hC⟩⟩

end

namespace Tri

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem G : h.g ∈ h.extraB := h.armB.ge (Set.mem_insert _ _)
theorem L : h.l ∈ h.extraB := h.armB.ge (by simp)
theorem F : h.k ∈ h.extraC := h.armC.ge rfl
theorem gk : h.g ≠ h.k := by
  intro he
  exact Set.disjoint_left.mp h.pure h.G (he.symm ▸ h.F)
theorem lk : h.l ≠ h.k := by
  intro he
  exact Set.disjoint_left.mp h.pure h.L (he.symm ▸ h.F)
theorem gn : h.g ∉ h.mixed := h.G.2
theorem ln : h.l ∉ h.mixed := h.L.2
theorem kn : h.k ∉ h.mixed := h.F.2

abbrev W := h.mixed → F₃
abbrev pivot : h.mixed := ⟨h.o,h.center⟩
abbrev A₀ := words h.c h.mixed h.A
abbrev val (X : M F₃) := h.A₀ * words h.c h.mixed X
abbrev Y := h.val h.B
abbrev Z := h.val h.C
abbrev T : h.W := h.A₀ * (fun i : h.mixed => h.τ i)
abbrev top := (evalColumn h.u).comp (synth h.a h.mixed)
abbrev bot := (evalColumn h.v).comp (synth h.a h.mixed)
abbrev U := h.f h.B h.g • (h.a h.g *ᵥ h.u)
abbrev V₁ := h.f h.B h.l • (h.a h.l *ᵥ h.u)
abbrev D := h.f h.C h.k • (h.a h.k *ᵥ h.u)
abbrev C₁ := h.f h.C h.k • (h.a h.k *ᵥ h.v)
abbrev T₁ := h.t ᵥ* h.b' h.g
abbrev T₂ := h.t ᵥ* h.b' h.l
abbrev C' := h.r ᵥ* h.b h.k
abbrev pure₁ (X : M F₃) := h.f X h.g / h.f h.B h.g
abbrev pure₂ (X : M F₃) := h.f X h.l / h.f h.B h.l
abbrev pureF (X : M F₃) := h.f X h.k / h.f h.C h.k

def enter (u : V F₃) : V F₃ →ₗ[F₃] h.W where
  toFun z := h.A₀ * words h.b' h.mixed (dy z u)
  map_add' x y := by rw [dy,add_vecMulVec,map_add,mul_add]
  map_smul' t z := by rw [dy,smul_vecMulVec,map_smul,mul_smul_comm];rfl

abbrev leftIn := h.enter h.r
abbrev rightIn := h.enter h.t

theorem dim : finrank F₃ h.W = 7 := by
  unfold W
  rw [Module.finrank_pi,Set.fintypeCard_eq_ncard]
  exact h.numbers.1

theorem val_A : h.val h.A = 1 := by
  ext i
  have hh : h.A₀ i ≠ 0 := i.property
  exact (by decide : ∀ t : F₃, t ≠ 0 → t * t = 1) _ hh

theorem enter_eq (w z : V F₃) (i : h.mixed) :
    h.enter w z i = h.A₀ i * ((w ᵥ* h.b' i) ⬝ᵥ z) := by
  change h.A₀ i * trace (h.b' i * dy z w) = _
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem enter_zero (w z : V F₃) : h.enter w z h.pivot = 0 := by
  rw [h.enter_eq]
  change h.A₀ h.pivot * ((w ᵥ* h.b' h.o) ⬝ᵥ z) = 0
  rw [Corner.b',h.base.erase,vecMul_zero,zero_dotProduct,mul_zero]

theorem T_live : h.T h.pivot ≠ 0 := by
  change h.f h.A h.o * h.τ h.o ≠ 0
  rw [h.base.unit,mul_one]
  exact h.center

theorem T_eq (X : M F₃) : h.val X * h.T =
    fun i : h.mixed => h.f X i * h.τ i := by
  funext i
  have he : h.A₀ i * h.A₀ i = 1 := congrFun h.val_A i
  change (h.A₀ i * h.f X i) * (h.A₀ i * h.τ i) = _
  rw [mul_mul_mul_comm,he,one_mul]

theorem enter_val (X : M F₃) (w z : V F₃) : h.val X * h.enter w z =
    fun i : h.mixed => h.f X i * ((w ᵥ* h.b' i) ⬝ᵥ z) := by
  funext i
  have he : h.A₀ i * h.A₀ i = 1 := congrFun h.val_A i
  rw [Pi.mul_apply,h.enter_eq]
  change (h.A₀ i * h.f X i) * _ = _
  rw [mul_mul_mul_comm,he,one_mul]

end Tri

section

open SquareSection

namespace Tri

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev drive (X : M F₃) (w : I → F₃) :=
  ∑ i ∈ SquareSection.indices h.sᶜ, (h.f X i * w i) • h.a i
abbrev read (w z : V F₃) (i : I) := (w ᵥ* h.b' i) ⬝ᵥ z

theorem drive_main (X : M F₃) (w z : V F₃) :
    h.M₀ X (dy z w) = dy z (w ᵥ* X) - h.drive X (h.read w z) := by
  rw [Corner.M₀,remains_apply,show dy z w * X = dy z (w ᵥ* X) from vecMulVec_mul _ _ _]
  congr 1
  change probe h.a h.b' h.c _ _ w z = _
  rw [probe_sum]
  refine sum_subset ?_ ?_
  · intro i hi
    simp [SquareSection.indices] at hi ⊢
    exact hi.1
  intro i hi hn
  obtain rfl : i = h.o := by simp [SquareSection.indices] at hi hn;exact hn hi
  rw [Corner.b',h.base.erase,vecMul_zero,zero_dotProduct,mul_zero,zero_smul]

theorem split_set : SquareSection.indices h.sᶜ =
    SquareSection.indices h.mixed ∪ ({h.g,h.l,h.k} : Finset I) := by
  ext i
  simp only [SquareSection.indices,Set.mem_toFinset,mem_union,mem_insert,mem_singleton]
  constructor
  · intro hi
    by_cases hn : i ∈ h.mixed
    · exact Or.inl hn
    rcases h.off hi hn with hb|hc
    · have he := h.armB.le hb
      exact Or.inr (by simp at he;tauto)
    exact Or.inr (Or.inr (Or.inr (h.armC.le hc)))
  rintro (hh|rfl|rfl|rfl)
  · exact h.inner hh
  · exact h.emB h.G
  · exact h.emB h.L
  exact h.emC h.F

theorem split_sum (X : M F₃) (w : I → F₃) :
    h.drive X w = synth h.a h.mixed (fun i => h.f X i * w i) +
      ((h.f X h.g * w h.g) • h.a h.g + (h.f X h.l * w h.l) • h.a h.l +
        (h.f X h.k * w h.k) • h.a h.k) := by
  rw [drive,h.split_set,sum_union]
  · rw [sum_insert (by simp [h.sep,h.gk]),sum_pair h.lk,←add_assoc ((h.f _ h.g * _) • _)]
    congr 1
    rw [synth,Fintype.linearCombination_apply]
    exact Finset.sum_subtype _ (fun i => Set.mem_toFinset) (fun i => (h.f X i * w i) • h.a i)
  simp [Finset.disjoint_left,SquareSection.indices]
  exact fun _ ha => ⟨fun e => h.gn (e ▸ ha),fun e => h.ln (e ▸ ha),fun e => h.kn (e ▸ ha)⟩

end Tri

end

namespace Tri

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem arm_bot (hi : i ∈ h.extraB) : h.a i *ᵥ h.v = 0 := by
  obtain ⟨z,hz⟩ := mem_rows_ray.mp (h.pure_B hi)
  rw [hz,dy_project,h.xv,zero_smul]

theorem signed {a b d : F₃} (hn : b ≠ 0) : (a*d) • z = ((a/b)*d) • b • z := by
  rw [←mul_smul,mul_right_comm (a/b),div_mul_cancel₀ _ hn]

theorem drive_top (X : M F₃) (w : I → F₃) :
    h.drive X w *ᵥ h.u = h.top (fun i => h.f X i * w i) +
      ((h.pure₁ X * w h.g) • h.U + (h.pure₂ X * w h.l) • h.V₁ +
        (h.pureF X * w h.k) • h.D) := by
  rw [h.split_sum,add_mulVec,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec]
  rw [signed (b := h.f h.B h.g) h.G.1,signed (a := h.f _ h.l) (b := h.f h.B h.l) h.L.1,
    signed (a := h.f _ h.k) (b := h.f h.C h.k) h.F.1]
  rfl

theorem drive_bot (X : M F₃) (w : I → F₃) :
    h.drive X w *ᵥ h.v = h.bot (fun i => h.f X i * w i) + (h.pureF X * w h.k) • h.C₁ := by
  rw [h.split_sum,add_mulVec,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    h.arm_bot h.G,h.arm_bot h.L,smul_zero,smul_zero,add_zero,zero_add]
  rw [signed (a := h.f _ h.k) (b := h.f h.C h.k) h.F.1]
  rfl

theorem C_read (w z : V F₃) : h.read w z h.k = (w ⬝ᵥ h.p) * (h.C' ⬝ᵥ z) := by
  rw [read,Corner.b',trimmed,h.C_tau h.F,zero_smul,sub_zero,h.C_shape h.F,
    dy_project',smul_dotProduct,smul_eq_mul]

theorem pureA : h.pure₁ h.A = 0 ∧ h.pure₂ h.A = 0 ∧ h.pureF h.A = 0 := by
  simp only [pure₁,pure₂,pureF,h.B_A h.G,h.B_A h.L,h.C_A h.F,zero_div,and_self]

theorem pureB : h.pure₁ h.B = 1 ∧ h.pure₂ h.B = 1 ∧ h.pureF h.B = 0 := by
  simp only [pure₁,pure₂,pureF,div_self (show h.f h.B h.g ≠ 0 from h.G.1),
    div_self (show h.f h.B h.l ≠ 0 from h.L.1),h.C_B h.F,zero_div,and_self]

theorem pureC : h.pure₁ h.C = 0 ∧ h.pure₂ h.C = 0 ∧ h.pureF h.C = 1 := by
  simp only [pure₁,pure₂,pureF,h.B_C h.G,h.B_C h.L,zero_div,
    div_self (show h.f h.C h.k ≠ 0 from h.F.1),and_self]

theorem projected_top (hx : X ∈ h.H) (w z : V F₃) :
    h.top (h.val X * h.enter w z) +
      ((h.pure₁ X * h.read w z h.g) • h.U + (h.pure₂ X * h.read w z h.l) • h.V₁ +
        (h.pureF X * h.read w z h.k) • h.D) = ((w ᵥ* X) ⬝ᵥ h.u) • z := by
  have he : h.M₀ X (dy z w) = 0 := gives_remains.mp (h.base.retained_opt hx) _
  rw [h.drive_main,sub_eq_zero] at he
  rw [h.enter_val,←show h.drive X (h.read w z) *ᵥ h.u = _ from h.drive_top X (h.read w z),
    ← he,dy_project]

theorem projected_bot (hx : X ∈ h.H) (w z : V F₃) :
    h.bot (h.val X * h.enter w z) + (h.pureF X * h.read w z h.k) • h.C₁ =
        ((w ᵥ* X) ⬝ᵥ h.v) • z := by
  have he : h.M₀ X (dy z w) = 0 := gives_remains.mp (h.base.retained_opt hx) _
  rw [h.drive_main,sub_eq_zero] at he
  rw [h.enter_val,←show h.drive X (h.read w z) *ᵥ h.v = _ from h.drive_bot X (h.read w z),
    ← he,dy_project]

theorem projected_A (w z : V F₃) :
    h.top (h.enter w z) = (w ⬝ᵥ h.p) • z ∧ h.bot (h.enter w z) = 0 := by
  have ha : h.A ∈ h.H := h.face.center
  have ht := h.projected_top ha w z
  have hb := h.projected_bot ha w z
  rw [h.val_A,one_mul,h.pureA.1,h.pureA.2.1,h.pureA.2.2,Corner.A,dy_project',
    smul_dotProduct,h.xu,smul_eq_mul,mul_one] at ht
  rw [h.val_A,one_mul,h.pureA.2.2,Corner.A,dy_project',smul_dotProduct,h.xv] at hb
  exact ⟨by simpa using ht,by simpa using hb⟩

theorem projected_B (w z : V F₃) :
    h.top (h.Y * h.enter w z) + (h.read w z h.g • h.U + h.read w z h.l • h.V₁) =
      (w ⬝ᵥ h.q) • z ∧ h.bot (h.Y * h.enter w z) = 0 := by
  have ha : h.B ∈ h.H := h.face.hor
  have ht := h.projected_top ha w z
  have hb := h.projected_bot ha w z
  rw [h.pureB.1,h.pureB.2.1,h.pureB.2.2,show w ᵥ* h.B = (w ⬝ᵥ h.q) • h.x from dy_project' _ _ _,
    smul_dotProduct,h.xu,smul_eq_mul,mul_one] at ht
  rw [h.pureB.2.2,show w ᵥ* h.B = (w ⬝ᵥ h.q) • h.x from dy_project' _ _ _,
    smul_dotProduct,h.xv] at hb
  exact ⟨by simpa [Y] using ht,by simpa [Y] using hb⟩

theorem projected_C (w z : V F₃) :
    h.top (h.Z * h.enter w z) + ((w ⬝ᵥ h.p)*(h.C' ⬝ᵥ z)) • h.D = 0 ∧
    h.bot (h.Z * h.enter w z) + ((w ⬝ᵥ h.p)*(h.C' ⬝ᵥ z)) • h.C₁ = (w ⬝ᵥ h.p) • z := by
  have ha : h.C ∈ h.H := h.face.ver
  have ht := h.projected_top ha w z
  have hb := h.projected_bot ha w z
  rw [h.pureC.1,h.pureC.2.1,h.pureC.2.2,show w ᵥ* h.C = (w ⬝ᵥ h.p) • h.y from dy_project' _ _ _,
    smul_dotProduct,h.yu,h.C_read] at ht
  rw [h.pureC.2.2,show w ᵥ* h.C = (w ⬝ᵥ h.p) • h.y from dy_project' _ _ _,
    smul_dotProduct,h.yv,h.C_read] at hb
  exact ⟨by simpa [Z] using ht,by simpa [Z] using hb⟩

theorem left_top (z : V F₃) : h.top (h.leftIn z) = z :=
  (h.projected_A _ _).1.trans (by rw [h.rp,one_smul])

theorem left_bot (z : V F₃) : h.bot (h.leftIn z) = 0 := (h.projected_A _ _).2
theorem right_top (z : V F₃) : h.top (h.rightIn z) = 0 :=
  (h.projected_A _ _).1.trans (by rw [h.tp,zero_smul])
theorem right_bot (z : V F₃) : h.bot (h.rightIn z) = 0 := (h.projected_A _ _).2

theorem B_right (z : V F₃) :
    h.top (h.Y * h.rightIn z) + ((h.T₁ ⬝ᵥ z) • h.U + (h.T₂ ⬝ᵥ z) • h.V₁) = z :=
  (h.projected_B _ _).1.trans (by rw [h.tq,one_smul])

theorem C_left_top (z : V F₃) : h.top (h.Z * h.leftIn z) + (h.C' ⬝ᵥ z) • h.D = 0 := by
  have he := (h.projected_C h.r z).1
  rwa [h.rp,one_mul] at he

theorem C_left (z : V F₃) : h.bot (h.Z * h.leftIn z) + (h.C' ⬝ᵥ z) • h.C₁ = z := by
  have he := (h.projected_C h.r z).2
  rwa [h.rp,one_smul,one_mul] at he

theorem C_right_top (z : V F₃) : h.top (h.Z * h.rightIn z) = 0 := by
  have he := (h.projected_C h.t z).1
  rwa [h.tp,zero_mul,zero_smul,add_zero] at he

theorem C_right (z : V F₃) : h.bot (h.Z * h.rightIn z) = 0 := by
  have he := (h.projected_C h.t z).2
  rwa [h.tp,zero_mul,zero_smul,add_zero,zero_smul] at he

theorem drive_tau (X : M F₃) : h.drive X h.τ = h.Zeta X := rfl

theorem tau_bot (X : M F₃) : h.Zeta X *ᵥ h.v = h.bot (h.val X * h.T) := by
  rw [← h.drive_tau,h.drive_bot,h.T_eq,h.C_tau h.F,mul_zero,zero_smul,add_zero]

theorem tau_top (X : M F₃) :
    h.Zeta X *ᵥ h.u = h.top (h.val X * h.T) +
      ((h.pure₁ X * h.τ h.g) • h.U + (h.pure₂ X * h.τ h.l) • h.V₁) := by
  rw [← h.drive_tau,h.drive_top,h.T_eq,h.C_tau h.F,mul_zero,zero_smul,add_zero]

theorem left_off (z : V F₃) : h.leftIn z h.pivot = 0 := h.enter_zero _ _
theorem right_off (z : V F₃) : h.rightIn z h.pivot = 0 := h.enter_zero _ _

theorem A_zero : h.Zeta h.A = 0 := h.base.relation h.face.center
theorem B_zero : h.Zeta h.B = 0 := h.base.relation h.face.hor
theorem C_zero : h.Zeta h.C = 0 := h.base.relation h.face.ver

theorem top_T : h.top h.T = 0 := by
  have he := h.tau_top h.A
  rw [h.A_zero,zero_mulVec,h.val_A,one_mul,h.pureA.1,h.pureA.2.1,zero_mul,zero_mul,zero_smul,
    zero_smul,add_zero,add_zero] at he
  exact he.symm

theorem bot_T : h.bot h.T = 0 := by
  have he := h.tau_bot h.A
  rw [h.A_zero,zero_mulVec,h.val_A,one_mul] at he
  exact he.symm

theorem B_top_T :
    h.top (h.Y * h.T) + (h.τ h.g • h.U + h.τ h.l • h.V₁) = 0 := by
  have he := h.tau_top h.B
  rw [h.B_zero,zero_mulVec,h.pureB.1,h.pureB.2.1,one_mul,one_mul] at he
  exact he.symm

theorem B_bot_T : h.bot (h.Y * h.T) = 0 := by
  have he := h.tau_bot h.B
  rw [h.B_zero,zero_mulVec] at he
  exact he.symm

theorem C_top_T : h.top (h.Z * h.T) = 0 := by
  have he := h.tau_top h.C
  rw [h.C_zero,zero_mulVec,h.pureC.1,h.pureC.2.1,zero_mul,zero_mul,zero_smul,zero_smul,
    add_zero,add_zero] at he
  exact he.symm

theorem C_bot_T : h.bot (h.Z * h.T) = 0 := by
  have he := h.tau_bot h.C
  rw [h.C_zero,zero_mulVec] at he
  exact he.symm

abbrev plane := h.bot.range
abbrev rel := h.bot.ker ⊓ h.top.ker

theorem pair_dim (x : V F₃) : finrank F₃ (F₃ ∙ x) ≤ 1 :=
  (finrank_span_le_card ({x} : Set _)).trans (by simp)

theorem right_live : ∃ z, h.rightIn z ≠ 0 := by
  by_contra! hh
  have he : (⊤ : Lines F₃) ≤ F₃ ∙ h.U ⊔ F₃ ∙ h.V₁ := by
    intro z _
    have hz := h.B_right z
    rw [hh,mul_zero,map_zero,zero_add] at hz
    rw [←hz]
    exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self _)))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
  have ht := (finrank_mono he).trans (dim_join _ _)
  rw [finrank_top,dimV] at ht
  have := pair_dim h.U
  have := pair_dim h.V₁
  omega

theorem rel_lower : 2 ≤ finrank F₃ h.rel := by
  obtain ⟨z,hz⟩ := h.right_live
  have ha : Apart F₃ (h.rightIn z) h.T := by
    refine ⟨hz,fun hh => ?_⟩
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hh
    exact h.T_live (by rw [←ht,Pi.smul_apply,h.right_off,smul_zero])
  have hs : F₃ ∙ h.rightIn z ⊔ F₃ ∙ h.T ≤ h.rel :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr ⟨h.right_bot _,h.right_top _⟩)
      ((span_singleton_le_iff_mem _ _).mpr ⟨h.bot_T,h.top_T⟩)
  exact ha.dim.ge.trans (finrank_mono hs)

theorem projected_full : h.bot.ker.map h.top = ⊤ := by
  refine top_unique fun z _ => ⟨h.leftIn z,h.left_bot z,h.left_top z⟩

theorem joint : h.plane ⊔ F₃ ∙ h.C₁ = ⊤ := by
  refine top_unique fun z _ => Submodule.mem_sup.mpr ?_
  exact ⟨_,LinearMap.mem_range_self _ _,_,smul_mem _ _ (mem_span_singleton_self _),h.C_left z⟩

theorem rank_pair : finrank F₃ h.plane = 2 ∧ finrank F₃ h.rel = 2 := by
  have hl := dim_join h.plane (F₃ ∙ h.C₁)
  rw [h.joint,finrank_top,dimV] at hl
  have := pair_dim h.C₁
  have := h.rel_lower
  have he := dim_map h.top h.bot.ker
  rw [h.projected_full,finrank_top,dimV] at he
  have hh := LinearMap.finrank_range_add_finrank_ker h.bot
  rw [h.dim] at hh
  unfold plane rel at *
  omega

theorem outside : h.C₁ ∉ h.plane := by
  intro hi
  have he := h.joint
  rw [sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr hi)] at he
  have hh := h.rank_pair.1
  rw [he,finrank_top,dimV] at hh
  contradiction

theorem C₁_ne : h.C₁ ≠ 0 := fun hh => h.outside (hh.symm ▸ zero_mem _)

theorem scalar_zero (ha : α • h.C₁ ∈ h.plane) : α = 0 := by
  by_contra hn
  exact h.outside ((smul_mem_iff _ hn).mp ha)

theorem kills_plane (hz : z ∈ h.plane) : h.C' ⬝ᵥ z = 0 := by
  refine h.scalar_zero ?_
  rw [eq_sub_of_add_eq' (h.C_left z)]
  exact sub_mem hz (LinearMap.mem_range_self _ _)

theorem C_one : h.C' ⬝ᵥ h.C₁ = 1 := by
  apply sub_eq_zero.mp
  apply h.scalar_zero
  rw [sub_smul,one_smul,eq_sub_of_add_eq' (h.C_left h.C₁),sub_right_comm,sub_self,zero_sub]
  exact neg_mem (LinearMap.mem_range_self _ _)

theorem in_plane : z ∈ h.plane ↔ h.C' ⬝ᵥ z = 0 := by
  refine ⟨h.kills_plane,fun he => ?_⟩
  have hh := h.C_left z
  rw [he,zero_smul,add_zero] at hh
  exact ⟨_,hh⟩

abbrev lower (z : V F₃) := h.Z * h.leftIn z

theorem lower_eq (z : V F₃) : h.bot (h.lower z) = z - (h.C' ⬝ᵥ z) • h.C₁ :=
  eq_sub_of_add_eq (h.C_left z)

theorem plane_section (hz : z ∈ h.plane) : h.bot (h.lower z) = z := by
  rw [h.lower_eq,h.kills_plane hz,zero_smul,sub_zero]

end

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

theorem right_rel (z : V F₃) : h.rightIn z ∈ h.rel := ⟨h.right_bot _,h.right_top _⟩
theorem T_rel : h.T ∈ h.rel := ⟨h.bot_T,h.top_T⟩

theorem rel_basis (hz : h.rightIn z ≠ 0) : Apart F₃ (h.rightIn z) h.T := by
  refine ⟨hz,fun hh => ?_⟩
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hh
  exact h.T_live (by rw [←ht,Pi.smul_apply,h.right_off,smul_zero])

theorem expand_rel (hz : h.rightIn z ≠ 0) (hf : f ∈ h.rel) :
    ∃ a b : F₃, f = a • h.rightIn z + b • h.T :=
  (h.rel_basis hz).expand h.rank_pair.2 (h.right_rel _) h.T_rel hf

theorem expand_off (hz : h.rightIn z ≠ 0) (hf : f ∈ h.rel) (hp : f h.pivot = 0) :
    f ∈ F₃ ∙ h.rightIn z := by
  obtain ⟨a,b,rfl⟩ := h.expand_rel hz hf
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h.right_off,smul_zero,zero_add] at hp
  rw [(smul_eq_zero.mp hp).resolve_right h.T_live,zero_smul,add_zero]
  exact smul_mem _ _ (mem_span_singleton_self _)

theorem subtract (hf : h.bot f = 0) : f - h.leftIn (h.top f) ∈ h.rel := by
  constructor
  · apply LinearMap.mem_ker.mpr;rw [map_sub,hf,h.left_bot,sub_zero]
  apply LinearMap.mem_ker.mpr;rw [map_sub,h.left_top,sub_self]

theorem expand_bot (hf : h.bot f = 0) :
    ∃ z, ∃ a : F₃, f = h.leftIn (h.top f) + (h.rightIn z + a • h.T) := by
  obtain ⟨z,hz⟩ := h.right_live
  obtain ⟨a,b,he⟩ := h.expand_rel hz (h.subtract hf)
  exact ⟨a • z,b,by rw [map_smul,←he,add_sub_cancel]⟩

theorem Y_closed (hf : h.bot f = 0) : h.bot (h.Y * f) = 0 := by
  obtain ⟨z,a,he⟩ := h.expand_bot hf
  rw [he,mul_add,mul_add,mul_smul_comm,map_add,map_add,map_smul,h.B_bot_T,
    (h.projected_B h.r _).2,(h.projected_B h.t _).2,smul_zero,add_zero,add_zero]

theorem Z_closed (hf : f ∈ h.rel) : h.Z * f ∈ h.rel := by
  obtain ⟨z,hz⟩ := h.right_live
  obtain ⟨a,b,rfl⟩ := h.expand_rel hz hf
  rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact add_mem (smul_mem _ _ ⟨h.C_right _,h.C_right_top _⟩)
    (smul_mem _ _ ⟨h.C_bot_T,h.C_top_T⟩)

def liftY : VecEnd := h.bot.comp ((scale h.Y).comp ((scale h.Z).comp h.leftIn))

theorem lift_bot (f : h.W) : h.bot (h.Y * f) = h.liftY (h.bot f) := by
  have he := h.Y_closed (f := f - h.lower (h.bot f)) (by
    rw [map_sub,h.plane_section (LinearMap.mem_range_self _ f),sub_self])
  rw [mul_sub,map_sub] at he
  exact sub_eq_zero.mp he

theorem joint_top (hf : h.bot f = 0) (hf' : h.bot (h.Z * f) = 0) :
    h.top f = (h.C' ⬝ᵥ h.top f) • h.C₁ := by
  have hh : h.bot (h.Z * (f - h.leftIn (h.top f))) = 0 := (h.Z_closed (h.subtract hf)).1
  rw [mul_sub,map_sub,hf',zero_sub,neg_eq_zero] at hh
  have he := h.C_left (h.top f)
  rw [hh,zero_add] at he
  exact he.symm

theorem joint_Y (hf : f ∈ h.rel) :
    h.top (h.Y * f) = (h.C' ⬝ᵥ h.top (h.Y * f)) • h.C₁ := by
  refine h.joint_top (h.Y_closed hf.1) ?_
  rw [mul_left_comm]
  exact h.Y_closed (h.Z_closed hf).1

def delta₀ (z : V F₃) := h.C' ⬝ᵥ h.top (h.Y * h.rightIn z)
def delta : V F₃ := fun i => h.delta₀ (Pi.single i 1)

theorem delta_dot (z : V F₃) : h.delta ⬝ᵥ z = h.delta₀ z := by
  have he : z = ∑ i : Axis, z i • Pi.single i (1 : F₃) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc h.delta ⬝ᵥ z
    _ = ∑ i : Axis, h.delta₀ (Pi.single i 1) * z i := rfl
    _ = h.delta₀ (∑ i : Axis, z i • Pi.single i 1) := by
      simp only [delta₀,map_sum,Finset.mul_sum,mul_smul_comm,map_smul,dotProduct_sum,
        dotProduct_smul,smul_eq_mul]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := congrArg _ he.symm

theorem decompose (z : V F₃) :
    z = (h.delta ⬝ᵥ z) • h.C₁ + ((h.T₁ ⬝ᵥ z) • h.U + (h.T₂ ⬝ᵥ z) • h.V₁) := by
  rw [h.delta_dot,delta₀,←h.joint_Y (h.right_rel z)]
  exact (h.B_right z).symm

end Tri

section

open SquareSection

namespace Tri

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

abbrev stalk (i : Axis) := ![h.C₁,h.U,h.V₁] i
abbrev cog (i : Axis) := ![h.delta,h.T₁,h.T₂] i
abbrev measure (z : V F₃) (i : Axis) := h.cog i ⬝ᵥ z

theorem basis : Resolution Set.univ h.stalk h.measure := by
  constructor
  · rw [Set.ncard_univ,dimV,Nat.card_eq_fintype_card]
    rfl
  intro z
  have he : SquareSection.indices (Set.univ : Set Axis) = Finset.univ := by ext;simp [SquareSection.indices]
  unfold SquareSection.indices at he
  rw [he,Fin.sum_univ_three,add_assoc]
  exact (h.decompose z).symm

theorem pair_dot (i j : Axis) : h.cog i ⬝ᵥ h.stalk j = if i = j then 1 else 0 :=
  by
    have he := h.basis.coordinate (Set.mem_univ i) (Set.mem_univ j)
    by_cases hn : i = j <;> simpa [measure,hn] using he

theorem delta_C : h.delta ⬝ᵥ h.C₁ = 1 := h.pair_dot 0 0
theorem delta_U : h.delta ⬝ᵥ h.U = 0 := h.pair_dot 0 1
theorem delta_V : h.delta ⬝ᵥ h.V₁ = 0 := h.pair_dot 0 2
theorem T₁_C : h.T₁ ⬝ᵥ h.C₁ = 0 := h.pair_dot 1 0
theorem T₁_U : h.T₁ ⬝ᵥ h.U = 1 := h.pair_dot 1 1
theorem T₁_V : h.T₁ ⬝ᵥ h.V₁ = 0 := h.pair_dot 1 2
theorem T₂_C : h.T₂ ⬝ᵥ h.C₁ = 0 := h.pair_dot 2 0
theorem T₂_U : h.T₂ ⬝ᵥ h.U = 0 := h.pair_dot 2 1
theorem T₂_V : h.T₂ ⬝ᵥ h.V₁ = 1 := h.pair_dot 2 2

theorem disjoint (he : α • h.C₁ + (β • h.U + γ • h.V₁) = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have ha := congrArg (h.delta ⬝ᵥ ·) he
  have hb := congrArg (h.T₁ ⬝ᵥ ·) he
  have hc := congrArg (h.T₂ ⬝ᵥ ·) he
  simp only [dotProduct_add,dotProduct_smul,h.delta_C,h.delta_U,h.delta_V,h.T₁_C,h.T₁_U,h.T₁_V,
    h.T₂_C,h.T₂_U,h.T₂_V,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add,dotProduct_zero] at ha hb hc
  exact ⟨ha,hb,hc⟩

end Tri

end

namespace Tri

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

abbrev omega₁ := h.rightIn h.C₁
abbrev beta := h.leftIn h.C₁

theorem T_first : h.top (h.Y * h.T) = 0 ∧ h.τ h.g = 0 ∧ h.τ h.l = 0 := by
  have he := h.B_top_T
  rw [h.joint_Y h.T_rel] at he
  obtain ⟨ha,hb,hc⟩ := h.disjoint he
  exact ⟨by rw [h.joint_Y h.T_rel,ha,zero_smul],hb,hc⟩

theorem Zeta_top (X : M F₃) : h.Zeta X *ᵥ h.u = h.top (h.val X * h.T) := by
  rw [h.tau_top,h.T_first.2.1,h.T_first.2.2,mul_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero]

theorem omega_off : h.omega₁ h.pivot = 0 := h.right_off _
theorem beta_off : h.beta h.pivot = 0 := h.left_off _
theorem top_omega : h.top h.omega₁ = 0 := h.right_top _
theorem bot_omega : h.bot h.omega₁ = 0 := h.right_bot _
theorem top_beta : h.top h.beta = h.C₁ := h.left_top _
theorem bot_beta : h.bot h.beta = 0 := h.left_bot _

theorem Y_omega : h.top (h.Y * h.omega₁) = h.C₁ := by
  have he := h.B_right h.C₁
  rw [h.T₁_C,h.T₂_C,zero_smul,zero_smul,add_zero,add_zero] at he
  exact he

theorem omega_ne : h.omega₁ ≠ 0 := by
  intro he
  have hz := h.Y_omega
  rw [he,mul_zero,map_zero] at hz
  exact h.C₁_ne hz.symm

theorem off (hf : h.bot f = 0) (ht : h.top f = 0) (hp : f h.pivot = 0) :
    ∃ a : F₃, f = a • h.omega₁ := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
    (h.expand_off h.omega_ne (show f ∈ h.rel from ⟨hf,ht⟩) hp)
  exact ⟨a,ha.symm⟩

theorem right_eq (z : V F₃) : h.rightIn z = (h.delta ⬝ᵥ z) • h.omega₁ := by
  obtain ⟨d,hd⟩ := h.off (h.right_bot z) (h.right_top z) (h.right_off z)
  have he := h.joint_Y (h.right_rel z)
  change h.top (h.Y * h.rightIn z) = h.delta₀ z • h.C₁ at he
  rw [← h.delta_dot,hd,mul_smul_comm,map_smul,h.Y_omega] at he
  rw [hd,smul_left_injective F₃ h.C₁_ne he]

abbrev y₀ := h.Y h.pivot
abbrev z₀ := h.Z h.pivot

theorem omega_split : ∃ α : F₃, h.Y * h.omega₁ = h.beta + α • h.omega₁ := by
  obtain ⟨a,ha⟩ := h.off (f := h.Y * h.omega₁ - h.beta)
    (by rw [map_sub,h.Y_closed h.bot_omega,h.bot_beta,sub_zero])
    (by rw [map_sub,h.Y_omega,h.top_beta,sub_self])
    (by rw [Pi.sub_apply,Pi.mul_apply,h.omega_off,h.beta_off,mul_zero,sub_zero])
  exact ⟨a,sub_eq_iff_eq_add'.mp ha⟩

theorem Z_omega : ∃ z : F₃, h.Z * h.omega₁ = z • h.omega₁ :=
  h.off (h.C_right _) (h.C_right_top _) (by rw [Pi.mul_apply,h.omega_off,mul_zero])

theorem YT : ∃ a : F₃, h.Y * h.T = h.y₀ • h.T + a • h.omega₁ := by
  obtain ⟨a,ha⟩ := h.off (f := h.Y * h.T - h.y₀ • h.T)
    (by rw [map_sub,h.B_bot_T,map_smul,h.bot_T,smul_zero,sub_zero])
    (by rw [map_sub,h.T_first.1,map_smul,h.top_T,smul_zero,sub_zero])
    (by rw [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,y₀,sub_self])
  exact ⟨a,sub_eq_iff_eq_add'.mp ha⟩

theorem ZT : h.Z * h.T = h.z₀ • h.T := by
  obtain ⟨a,ha⟩ := h.off (f := h.Z * h.T - h.z₀ • h.T)
    (by rw [map_sub,h.C_bot_T,map_smul,h.bot_T,smul_zero,sub_zero])
    (by rw [map_sub,h.C_top_T,map_smul,h.top_T,smul_zero,sub_zero])
    (by rw [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,z₀,sub_self])
  have ht : h.Y * h.T ∈ h.rel := ⟨h.B_bot_T,h.T_first.1⟩
  have he : h.top (h.Z * (h.Y * h.T)) = 0 := (h.Z_closed ht).2
  rw [mul_left_comm,sub_eq_iff_eq_add'.mp ha,mul_add,mul_smul_comm,mul_smul_comm,map_add,
    map_smul,map_smul,h.T_first.1,h.Y_omega,smul_zero,zero_add] at he
  rw [sub_eq_iff_eq_add'.mp ha,(smul_eq_zero.mp he).resolve_right h.C₁_ne,zero_smul,add_zero]

abbrev z₁ : F₃ := h.Z_omega.choose
abbrev y₁ : F₃ := h.omega_split.choose
theorem Zω : h.Z * h.omega₁ = h.z₁ • h.omega₁ := h.Z_omega.choose_spec
theorem Yω : h.Y * h.omega₁ = h.beta + h.y₁ • h.omega₁ := h.omega_split.choose_spec

theorem Zbeta : h.Z * h.beta = h.z₁ • h.beta := by
  have he := congrArg (h.Y * ·) h.Zω
  rw [mul_left_comm,h.Yω,mul_add,mul_smul_comm,h.Zω,mul_smul_comm,h.Yω,smul_add,
    smul_comm h.y₁] at he
  exact add_right_cancel he

theorem D_eq : h.D = -h.z₁ • h.C₁ := by
  have he := h.C_left_top h.C₁
  rw [h.C_one,one_smul] at he
  change h.top (h.Z * h.beta) + h.D = 0 at he
  rw [h.Zbeta,map_smul,h.top_beta] at he
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right he

theorem joint_expansion (hf : h.bot f = 0) (hh : h.bot (h.Z * f) = 0) (hp : f h.pivot = 0) :
    ∃ a : F₃, f = (h.C' ⬝ᵥ h.top f) • h.beta + a • h.omega₁ := by
  obtain ⟨a,ha⟩ := h.off (f := f - (h.C' ⬝ᵥ h.top f) • h.beta)
    (by rw [map_sub,map_smul,hf,h.bot_beta,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,h.top_beta];exact sub_eq_zero.mpr (h.joint_top hf hh))
    (by rw [Pi.sub_apply,hp,Pi.smul_apply,h.beta_off,smul_zero,sub_zero])
  exact ⟨a,sub_eq_iff_eq_add'.mp ha⟩

theorem support_joint (hf : h.bot f = 0) (hh : h.bot (h.Z * f) = 0) (hp : f h.pivot = 0) :
    h.Z * f = h.z₁ • f := by
  obtain ⟨a,ha⟩ := h.joint_expansion hf hh hp
  conv_lhs => rw [ha,mul_add,mul_smul_comm,mul_smul_comm,h.Zbeta,h.Zω]
  conv_rhs => rw [ha,smul_add]
  rw [smul_comm (h.C' ⬝ᵥ h.top f),smul_comm a]

abbrev point (d : h.W) := h.bot (d * h.omega₁)

theorem beta_point (d : h.W) : h.bot (d * h.beta) =
    h.liftY (h.point d) - h.y₁ • h.point d := by
  have he := h.lift_bot (d * h.omega₁)
  rw [mul_left_comm,h.Yω,mul_add,mul_smul_comm,map_add,map_smul] at he
  exact eq_sub_of_add_eq he

theorem T_fixed (d : h.W) : h.Z * (d * h.T) = h.z₀ • (d * h.T) := by
  rw [mul_left_comm,h.ZT,mul_smul_comm]

theorem T_axis (hf : h.bot (d * h.T) = 0) :
    h.top (d * h.T) = (h.C' ⬝ᵥ h.top (d * h.T)) • h.C₁ :=
  h.joint_top hf (by rw [h.T_fixed,map_smul,hf,smul_zero])

theorem T_shared (hf : h.bot (d * h.T) = 0) (hn : h.top (d * h.T) ≠ 0) :
    h.z₀ = h.z₁ := by
  let f := d * h.T - d h.pivot • h.T
  have he : h.Z * f = h.z₀ • f := by
    unfold f
    rw [mul_sub,h.T_fixed,mul_smul_comm,h.ZT,smul_sub,smul_comm h.z₀ (d h.pivot)]
  have hg : h.bot f = 0 := by unfold f;rw [map_sub,map_smul,h.bot_T,hf,smul_zero,sub_zero]
  have hp : f h.pivot = 0 := by unfold f;rw [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sub_self]
  have hm := h.support_joint hg (by rw [he,map_smul,hg,smul_zero]) hp
  have hl : f ≠ 0 := by
    intro hh
    have hu := congrArg h.top hh
    unfold f at hu
    rw [map_sub,map_smul,map_zero,h.top_T,smul_zero,sub_zero] at hu
    exact hn hu
  exact smul_left_injective F₃ hl (he.symm.trans hm)

theorem T_slack (hf : h.bot (d * h.T) = 0) (ht : h.top (d * h.T) = 0) :
    ∃ a : F₃, d * h.T = d h.pivot • h.T + a • h.omega₁ := by
  obtain ⟨a,ha⟩ := h.off (f := d * h.T - d h.pivot • h.T)
    (by rw [map_sub,map_smul,h.bot_T,hf,smul_zero,sub_zero])
    (by rw [map_sub,map_smul,h.top_T,ht,smul_zero,sub_zero])
    (by rw [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sub_self])
  exact ⟨a,sub_eq_iff_eq_add'.mp ha⟩

abbrev fixed := h.Y * h.T = h.y₀ • h.T

theorem point_fixed (hf : h.bot (d * h.T) = 0)
    (hp : h.point d ≠ 0) : h.fixed := by
  obtain ⟨a,ha⟩ := h.YT
  have he := h.Y_closed hf
  rw [mul_left_comm,ha,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,
    hf,smul_zero,zero_add] at he
  rw [(smul_eq_zero.mp he).resolve_right hp,zero_smul,add_zero] at ha
  exact ha

theorem fixed_eig (hh : h.fixed) (d : h.W) :
    h.liftY (h.bot (d * h.T)) = h.y₀ • h.bot (d * h.T) := by
  rw [← h.lift_bot,mul_left_comm,hh,mul_smul_comm,map_smul]

theorem fixed_word (hh : h.fixed) (hf : h.bot (d * h.T) = 0) (ht : h.top (d * h.T) = 0) :
    d * h.T = d h.pivot • h.T := by
  obtain ⟨a,ha⟩ := h.T_slack hf ht
  have he : h.top (h.Y * (d * h.T)) = 0 := by
    rw [mul_left_comm,hh,mul_smul_comm,map_smul,ht,smul_zero]
  rw [ha,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_smul,map_smul,h.T_first.1,h.Y_omega,
    smul_zero,zero_add] at he
  rw [ha,(smul_eq_zero.mp he).resolve_right h.C₁_ne,zero_smul,add_zero]

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev group (m : Axis) := Border.part h.a h.P (h.J m)
abbrev hand (m : Axis) := hull h.b (h.group m)
abbrev outsideMap (m : Axis) := hull h.b (h.s \ h.group m)
abbrev watch (m : Axis) (z : V F₃) := Evaluator (h.hand m) (h.outsideMap m) z
abbrev cell (m : Axis) := SectionAt h.a h.b h.c h.s h.P (h.J m) (h.X m)
abbrev small (m : Axis) := width h.b (h.group m) = 2
abbrev broad (m : Axis) := width h.b (h.group m) = 3
abbrev ordinary (m : Axis) := Ordinary h.a h.b h.c h.s h.P h.Q h.κ h.η h.o h.τ (h.J m) (h.X m)
abbrev flat (m : Axis) := Missing h.a h.b h.c h.s h.P h.Q h.κ h.η h.o h.τ (h.J m) (h.X m)
abbrev line (X : M F₃) := h.κ ᵥ* X
abbrev proj (m : Axis) := h.line (h.X m)
abbrev leading (X : M F₃) := h.line X ⬝ᵥ h.u
abbrev coeff (X : M F₃) := h.line X ⬝ᵥ h.v
abbrev firstEntry (X : M F₃) := (h.r ᵥ* X) ⬝ᵥ h.v
abbrev level (X : M F₃) := (h.t ᵥ* X) ⬝ᵥ h.v
abbrev eff (X : M F₃) := h.firstEntry X - h.pureF X
abbrev shift (X : M F₃) := h.Zeta X *ᵥ h.v
abbrev pin (X : M F₃) := h.point (h.val X)
abbrev ext (m : Axis) := extent h.a h.b h.c h.s (h.X m)
abbrev eval (m : Axis) (z : V F₃) := (h.ext m).comp (fan z)
abbrev readBot (m : Axis) (z : V F₃) := (evalColumn h.v).comp (h.eval m z)

def finite (m : Axis) := h.small m ∧ h.coeff (h.X m) ≠ 0
def infinite (m : Axis) := h.ordinary m ∧ h.coeff (h.X m) = 0
def visible (m : Axis) := h.finite m ∨ h.flat m

theorem finite_ord (hm : h.finite m) : h.ordinary m :=
  ⟨h.base,h.trio.lift m,hm.1,
    fun he => hm.2 (by rw [coeff,line,he,zero_dotProduct])⟩

theorem pick (hm : h.small m) : h.ordinary m ∨ h.flat m := by
  by_cases hh : h.proj m = 0
  · exact Or.inr ⟨h.base,h.trio.lift m,hm,hh⟩
  exact Or.inl ⟨h.base,h.trio.lift m,hm,hh⟩

theorem classify (hm : h.small m) : h.visible m ∨ h.infinite m := by
  rcases h.pick hm with ho|hf
  · by_cases he : h.coeff (h.X m) = 0
    · exact Or.inr ⟨ho,he⟩
    exact Or.inl (Or.inl ⟨hm,he⟩)
  exact Or.inl (Or.inr hf)

theorem exact_rank (hm : h.small m) : finrank F₃ (h.ext m).range = 2 :=
  (h.pick hm).elim (fun ho => ho.dimension) (fun hf => hf.dimension)

theorem boundary (hm : h.small m) : finrank F₃ (h.ext m).range = finrank F₃ (h.hand m) :=
  (h.exact_rank hm).trans hm.symm

abbrev compBottom (X : M F₃) (z : V F₃) :=
  ((evalColumn h.v).comp ((h.M₀ X).comp (fan z)))
abbrev pivotCost (z w : V F₃) := (w ᵥ* h.b h.o) ⬝ᵥ z

theorem M_bottom (X : M F₃) (w z : V F₃) :
    h.compBottom X z w =
      ((w ᵥ* X) ⬝ᵥ h.v) • z - (h.bot (h.val X * h.enter w z) +
        (h.pureF X * ((w ⬝ᵥ h.p) * (h.C' ⬝ᵥ z))) • h.C₁) := by
  change h.M₀ X (dy z w) *ᵥ h.v = _
  rw [h.drive_main,sub_mulVec,dy_project,h.drive_bot,h.C_read,h.enter_val]

theorem M_r (X : M F₃) (z : V F₃) : h.compBottom X z h.r =
    h.firstEntry X • z - (h.bot (h.val X * h.leftIn z) +
      (h.pureF X * (h.C' ⬝ᵥ z)) • h.C₁) := by
  rw [h.M_bottom,h.rp,one_mul]

theorem M_t (X : M F₃) (z : V F₃) :
    h.compBottom X z h.t = h.level X • z - (h.delta ⬝ᵥ z) • h.pin X := by
  rw [h.M_bottom,h.tp,zero_mul,mul_zero,zero_smul,add_zero]
  change _ - h.bot (h.val X * h.rightIn z) = _
  rw [h.right_eq,mul_smul_comm,map_smul]

theorem pin_in (X : M F₃) : h.pin X ∈ h.plane := LinearMap.mem_range_self _ _
theorem shift_in (X : M F₃) : h.shift X ∈ h.plane := by
  rw [shift,h.tau_bot]
  exact LinearMap.mem_range_self _ _

theorem M_k (X : M F₃) (z : V F₃) :
    h.compBottom X z h.κ = h.coeff X • z := by
  have he := h.base.external X z
  change h.M₀ X (dy z h.κ) *ᵥ h.v = _
  rw [Corner.M₀,h.base.residual,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec,
    h.base.beta]
  exact (congrArg (· *ᵥ h.v) he).trans (dy_project _ _ _)

theorem read_bot (m : Axis) (z w : V F₃) :
    h.readBot m z w = h.compBottom (h.X m) z w - h.pivotCost z w • h.shift (h.X m) := by
  change extent h.a h.b h.c h.s (h.X m) (dy z w) *ᵥ h.v =
    h.M₀ (h.X m) (dy z w) *ᵥ h.v - _
  rw [Corner.M₀,h.base.residual,add_mulVec,smul_mulVec,dy,mul_vecMulVec,trace_vecMulVec,
    dotProduct_comm,dotProduct_mulVec,add_sub_cancel_right]

theorem pivot_eta (z : V F₃) : h.pivotCost z h.κ = h.η ⬝ᵥ z := by
  rw [pivotCost,h.base.beta]

theorem read_k (m : Axis) (z : V F₃) : h.readBot m z h.κ =
    h.coeff (h.X m) • z - (h.η ⬝ᵥ z) • h.shift (h.X m) := by
  rw [h.read_bot,h.M_k,h.pivot_eta]

theorem display_r (m : Axis) (z : V F₃) :
    h.C' ⬝ᵥ h.readBot m z h.r = h.eff (h.X m) * (h.C' ⬝ᵥ z) := by
  rw [h.read_bot,h.M_r,dotProduct_sub,dotProduct_sub,dotProduct_add,dotProduct_smul,
    dotProduct_smul,h.C_one,dotProduct_smul,h.kills_plane (h.shift_in _),smul_zero,
    h.kills_plane (LinearMap.mem_range_self _ _),zero_add,sub_zero,smul_eq_mul,smul_eq_mul,
    mul_one,eff,sub_mul]

theorem display_t (m : Axis) (z : V F₃) :
    h.C' ⬝ᵥ h.readBot m z h.t = h.level (h.X m) * (h.C' ⬝ᵥ z) := by
  rw [h.read_bot,h.M_t,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,h.kills_plane (h.shift_in _),h.kills_plane (h.pin_in _),
    smul_zero,smul_zero,sub_zero,sub_zero,smul_eq_mul]

theorem display_k (m : Axis) (z : V F₃) :
    h.C' ⬝ᵥ h.readBot m z h.κ = h.coeff (h.X m) * (h.C' ⬝ᵥ z) := by
  rw [h.read_k,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    h.kills_plane (h.shift_in _),smul_zero,sub_zero,smul_eq_mul]

theorem M_center (X : M F₃) :
    h.compBottom X h.C₁ h.r = h.eff X • h.C₁ -
      (h.liftY (h.pin X) - h.y₁ • h.pin X) := by
  rw [h.M_r,h.C_one,mul_one,eff,sub_smul]
  change _ - (h.bot (h.val X * h.beta) + _) = _
  rw [h.beta_point,pin]
  abel

theorem long_dual : ∃ z, h.r ⬝ᵥ z = 0 ∧ h.t ⬝ᵥ z = 0 ∧ h.κ ⬝ᵥ z = 1 := by
  obtain ⟨z,hz⟩ := dual_vector h.base.knz
  refine ⟨z - (h.r ⬝ᵥ z) • h.p - (h.t ⬝ᵥ z) • h.q,?_⟩
  simp [dotProduct_sub,dotProduct_smul,h.rp,h.rq,h.tp,h.tq,h.kp,h.kq,hz]

abbrev stem := h.long_dual.choose
theorem rs : h.r ⬝ᵥ h.stem = 0 := h.long_dual.choose_spec.1
theorem ts : h.t ⬝ᵥ h.stem = 0 := h.long_dual.choose_spec.2.1
theorem ks : h.κ ⬝ᵥ h.stem = 1 := h.long_dual.choose_spec.2.2
abbrev rows3 := ![h.r,h.t,h.κ]
abbrev cols3 := ![h.p,h.q,h.stem]

theorem dual_basic (i j : Axis) : h.rows3 i ⬝ᵥ h.cols3 j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · exact h.rp
  · exact h.rq
  · exact h.rs
  · exact h.tp
  · exact h.tq
  · exact h.ts
  · exact h.kp
  · exact h.kq
  exact h.ks

theorem cols_basis : LinearIndependent F₃ h.cols3 :=
  dual_free (p := h.rows3) (fun i j => by rw [dotProduct_comm,h.dual_basic];simp [eq_comm])

theorem row_split (z : V F₃) :
    z = (z ⬝ᵥ h.p) • h.r + (z ⬝ᵥ h.q) • h.t + (z ⬝ᵥ h.stem) • h.κ := by
  apply sub_eq_zero.mp
  apply basis_zero h.cols_basis
  intro i
  rw [dotProduct_comm,sub_dotProduct,add_dotProduct,add_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct]
  fin_cases i <;> simp [cols3,h.rp,h.rq,h.rs,h.tp,h.tq,h.ts,h.kp,h.kq,h.ks]

theorem short_split (hz : z ∈ normal h.P) : z = (z ⬝ᵥ h.u) • h.x + (z ⬝ᵥ h.v) • h.y := by
  obtain ⟨a,b,rfl⟩ := h.face.qy.expand h.base.plane h.left h.right hz
  simp [add_dotProduct,smul_dotProduct,h.xu,h.xv,h.yu,h.yv]

theorem level_H (hx : X ∈ h.H) : h.level X = 0 := by
  have he := h.M_t X h.U
  have ht : h.compBottom X h.U h.t = 0 :=
    (congrArg (· *ᵥ h.v) (gives_remains.mp (h.base.retained_opt hx) (dy h.U h.t))).trans
      (zero_mulVec _)
  rw [ht,h.delta_U,zero_smul,sub_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_right (fun hh => by
    have := h.T₁_U
    rw [hh,dotProduct_zero] at this
    exact zero_ne_one this)

theorem level_add (X D₀ : M F₃) : h.level (X+D₀) = h.level X + h.level D₀ := by
  rw [level,vecMul_add,add_dotProduct]

theorem level_scale (X : M F₃) (α : F₃) : h.level (α • X) = α * h.level X := by
  rw [level,vecMul_smul,smul_dotProduct,smul_eq_mul]

theorem level_outer (hx : X ∈ byRows (normal h.P)) (hl : h.line X = 0) (ho : X ∉ h.H) :
    h.level X ≠ 0 := by
  intro hh
  have he := h.base.square_complete ⟨(col_zero h.base.norm).mp hl,hx⟩ ho
  obtain ⟨U,hU,Z,hZ,hz⟩ := Submodule.mem_sup.mp (he.ge (dy_rect h.second h.right))
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hZ
  have hu : h.level (dy h.q h.y) = 1 := by rw [level,dy_project',h.tq,one_smul,h.yv]
  rw [←hz,h.level_add,h.level_H hU,h.level_scale,hh,mul_zero,zero_add] at hu
  exact zero_ne_one hu

theorem flat_level (hm : h.flat m) : h.level (h.X m) ≠ 0 :=
  h.level_outer hm.site.rows hm.vanish hm.site.outer

theorem tilt (he : m ≠ n) (α : F₃) (hl : h.proj m + α • h.proj n = 0) :
    h.level (h.X m + α • h.X n) ≠ 0 := by
  refine h.level_outer (add_mem (h.trio.lift m).rows (smul_mem _ _ (h.trio.lift n).rows))
    (by rw [line,vecMul_add,vecMul_smul];exact hl) ?_
  obtain ⟨i,hi,him,hin⟩ := h.trio.pivot m
  intro hh
  have hv := mem_perp_hull.mp hh i hi
  rw [mul_add,Matrix.mul_smul,trace_add,trace_smul,hin _ he.symm,smul_zero,add_zero] at hv
  exact him hv

theorem one_flat (hm : h.flat m) (hn : h.flat n) : m = n := by
  by_contra he
  let d := -h.level (h.X m) / h.level (h.X n)
  have hl : h.proj m + d • h.proj n = 0 := by
    rw [proj,proj,line,line,hm.vanish,hn.vanish,smul_zero,add_zero]
  apply h.tilt he d hl
  rw [h.level_add,h.level_scale,div_mul_cancel₀ _ (h.flat_level hn),add_neg_cancel]

theorem projected (m : Axis) : h.proj m = h.leading (h.X m) • h.x + h.coeff (h.X m) • h.y :=
  h.short_split (row_block_mem (h.trio.lift m).rows _)

theorem tail (hm : h.ordinary m) :
    ∃ k : V F₃, h.η ⬝ᵥ k = 1 ∧ h.Zeta (h.X m) = dy k (h.proj m) :=
  hm.distinguished

theorem k_in (hm : h.finite m) (hk : h.Zeta (h.X m) = dy z (h.proj m)) : z ∈ h.plane := by
  have he := h.shift_in (h.X m)
  rw [shift,hk,dy_project] at he
  exact (smul_mem_iff _ hm.2).mp he

theorem k_not_in (hm : h.finite m) :
    h.η ⬝ᵥ h.shift (h.X m) = h.coeff (h.X m) := by
  obtain ⟨k,hk,he⟩ := h.tail (h.finite_ord hm)
  rw [shift,he,dy_project,dotProduct_smul,hk,smul_eq_mul,mul_one]

theorem ordinary_out (hm : h.ordinary m) (z w : V F₃) :
    h.η ⬝ᵥ h.readBot m z w = 0 := by
  have he := (hm.direction (dy z w)).2
  change h.η ⬝ᵥ (extent _ _ _ _ _ (dy z w) *ᵥ h.v) = 0
  rw [dotProduct_mulVec,he,zero_dotProduct]

theorem ordinary_read (hm : h.ordinary m) (z w : V F₃) :
    h.η ⬝ᵥ h.compBottom (h.X m) z w = h.pivotCost z w * h.coeff (h.X m) := by
  change h.η ⬝ᵥ (h.M₀ (h.X m) (dy z w) *ᵥ h.v) = _
  rw [dotProduct_mulVec,Corner.M₀,hm.contracted,smul_dotProduct,smul_eq_mul,dy,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]

theorem ord_eval (hm : h.ordinary m) (z w : V F₃) :
    ∃ u, h.eval m z w = dy u (h.proj m) :=
  mem_rows_ray.mp (hm.direction (dy z w)).1

theorem ord_comp (hm : h.ordinary m) (z w : V F₃) :
    ∃ u, h.M₀ (h.X m) (dy z w) = dy u (h.proj m) :=
  mem_rows_ray.mp (hm.projected_output (dy z w))

theorem inf_ray (hm : h.infinite m) : h.proj m = h.leading (h.X m) • h.x := by
  rw [h.projected,hm.2,zero_smul,add_zero]

theorem inf_lead (hm : h.infinite m) : h.leading (h.X m) ≠ 0 := by
  intro he
  have hh := h.inf_ray hm
  rw [he,zero_smul] at hh
  exact hm.1.nonzero hh

theorem inf_shift (hm : h.infinite m) : h.shift (h.X m) = 0 := by
  obtain ⟨k,_,he⟩ := h.tail hm.1
  change h.Zeta _ *ᵥ h.v = 0
  rw [he,dy_project]
  exact (congrArg (· • k) hm.2).trans (zero_smul _ _)

theorem inf_top (hm : h.infinite m) : h.top (h.val (h.X m) * h.T) ≠ 0 := by
  obtain ⟨k,hk,he⟩ := h.tail hm.1
  rw [← h.Zeta_top,he,dy_project]
  exact smul_ne_zero (h.inf_lead hm)
    (fun h => by rw [h,dotProduct_zero] at hk;exact zero_ne_one hk)

theorem inf_shared (hm : h.infinite m) : h.z₀ = h.z₁ :=
  h.T_shared ((h.tau_bot _).symm.trans (h.inf_shift hm)) (h.inf_top hm)

theorem inf_axis (hm : h.infinite m) : h.Zeta (h.X m) *ᵥ h.u ∈ F₃ ∙ h.C₁ := by
  have he := h.T_axis ((h.tau_bot _).symm.trans (h.inf_shift hm))
  rw [h.Zeta_top]
  exact Submodule.mem_span_singleton.mpr ⟨_,he.symm⟩

theorem inf_zero (hm : h.infinite m) (z w : V F₃) : h.compBottom (h.X m) z w = 0 := by
  obtain ⟨q,hq⟩ := h.ord_comp hm.1 z w
  change h.M₀ _ (dy _ _) *ᵥ h.v = 0
  rw [hq,dy_project]
  exact (congrArg (· • q) hm.2).trans (zero_smul _ _)

theorem inf_level (hm : h.infinite m) : h.level (h.X m) = 0 := by
  have he := h.inf_zero hm h.U h.t
  rw [h.M_t,h.delta_U,zero_smul,sub_zero] at he
  exact (smul_eq_zero.mp he).resolve_right (fun hh => by
    have := h.T₁_U
    rw [hh,dotProduct_zero] at this
    exact zero_ne_one this)

theorem inf_pin (hm : h.infinite m) : h.pin (h.X m) = 0 := by
  have he := h.inf_zero hm h.C₁ h.t
  rw [h.M_t,h.delta_C,one_smul,h.inf_level hm,zero_smul,zero_sub,neg_eq_zero] at he
  exact he

theorem one_inf (hm : h.infinite m) (hn : h.infinite n) : m = n := by
  by_contra he
  let d := -h.leading (h.X m) / h.leading (h.X n)
  have hl : h.proj m + d • h.proj n = 0 := by
    rw [h.inf_ray hm,h.inf_ray hn,←mul_smul,div_mul_cancel₀ _ (h.inf_lead hn),neg_smul,
      add_neg_cancel]
  exact h.tilt he d hl (by rw [h.level_add,h.level_scale,h.inf_level hm,h.inf_level hn,mul_zero,
    zero_add])

abbrev imageBot (m : Axis) := (h.ext m).range.map (evalColumn h.v)

theorem delta_ne : h.delta ≠ 0 := by
  intro hh
  have he := h.delta_C
  rw [hh,zero_dotProduct] at he
  exact zero_ne_one he

theorem flat_bot_mem (hm : h.flat m) (z w : V F₃) :
    h.compBottom (h.X m) z w ∈ h.imageBot m :=
  ⟨_,hm.same.le (LinearMap.mem_range_self _ _),rfl⟩

theorem flat_plane (hm : h.flat m) : h.imageBot m = normal (F₃ ∙ h.delta) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro z hz
    have hh := h.flat_bot_mem hm ((h.level (h.X m))⁻¹ • z) h.t
    rwa [h.M_t,dotProduct_smul,dot_at_line.mp hz,smul_zero,zero_smul,sub_zero,
      smul_inv_smul₀ (h.flat_level hm)] at hh
  rw [plane_normal (finrank_span_singleton h.delta_ne)]
  exact (Submodule.finrank_map_le _ _).trans hm.dimension.le

theorem flat_pin (hm : h.flat m) : h.delta ⬝ᵥ h.pin (h.X m) = h.level (h.X m) := by
  have he := dot_at_line.mp ((h.flat_plane hm).le (h.flat_bot_mem hm h.C₁ h.t))
  rw [h.M_t,h.delta_C,one_smul,dotProduct_sub,dotProduct_smul,h.delta_C,smul_eq_mul,
    mul_one] at he
  exact (sub_eq_zero.mp he).symm

theorem flat_pin_ne (hm : h.flat m) : h.pin (h.X m) ≠ 0 := by
  intro he
  have hh := h.flat_pin hm
  rw [he,dotProduct_zero] at hh
  exact h.flat_level hm hh.symm

theorem flat_read (hm : h.flat m) (z w : V F₃) :
    h.delta ⬝ᵥ h.readBot m z w = 0 :=
  dot_at_line.mp <| (h.flat_plane hm).le ⟨_,LinearMap.mem_range_self _ _,rfl⟩

theorem flat_coeff (hm : h.flat m) : h.coeff (h.X m) = 0 := by
  rw [coeff,line,hm.vanish,zero_dotProduct]

theorem visible_small (hm : h.visible m) : h.small m := hm.elim And.left (fun h => h.pair)

theorem flat_ker (hm : h.flat m) : (h.ext m).range ⊓ (evalColumn h.v).ker = ⊥ := by
  have he := dim_map (evalColumn h.v) (h.ext m).range
  change finrank F₃ (h.imageBot m) + _ = _ at he
  rw [h.flat_plane hm,plane_normal (finrank_span_singleton h.delta_ne),h.exact_rank hm.pair] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem flat_recover (hm : h.flat m) (hx : X ∈ (h.ext m).range) (he : X *ᵥ h.v = 0) : X = 0 :=
  (Submodule.mem_bot _).mp ((h.flat_ker hm).le ⟨hx,he⟩)

theorem vanish_iff (hm : h.visible m) (z w : V F₃) :
    h.readBot m z w = 0 ↔ h.eval m z w = 0 := by
  change h.eval m z w *ᵥ h.v = 0 ↔ _
  refine ⟨fun he => ?_,fun hh => by rw [hh,zero_mulVec]⟩
  rcases hm with hm|hm
  · obtain ⟨q,hq⟩ := h.ord_eval (h.finite_ord hm) z w
    rw [hq,dy_project] at he
    rw [hq,(smul_eq_zero.mp he).resolve_left hm.2,dy,zero_vecMulVec]
  exact h.flat_recover hm (LinearMap.mem_range_self _ _) he

theorem flat_Zeta (hm : h.flat m) (hz : h.shift (h.X m) = 0) :
    h.Zeta (h.X m) = 0 := h.flat_recover hm (hm.same.le hm.special) hz

theorem flat_fixed (hm : h.flat m) (hz : h.shift (h.X m) = 0) :
    h.fixed ∧ h.val (h.X m) * h.T = h.val (h.X m) h.pivot • h.T := by
  have he : h.bot (h.val (h.X m) * h.T) = 0 := (h.tau_bot _).symm.trans hz
  have ht := h.point_fixed he (h.flat_pin_ne hm)
  refine ⟨ht,h.fixed_word ht he ?_⟩
  rw [← h.Zeta_top,h.flat_Zeta hm hz,zero_mulVec]

abbrev blind (m : Axis) (z : V F₃) := normal ((h.outsideMap m).map (evalColumn z))

theorem watching (m : Axis) : ∃ z, h.watch m z := (h.trio.lift m).evaluator

theorem watch_kernel (hm : h.small m) (hz : h.watch m z) :
    finrank F₃ (h.eval m z).ker = 1 := by
  rw [eval,(h.trio.lift m).image.along_ker (h.boundary hm)]
  exact normal_line (hz.rank.trans hm)

theorem watch_nonzero (hm : h.small m) (hz : h.watch m z) :
    ∃ w, h.eval m z w = 0 ∧ w ≠ 0 :=
  nonzero_of_dim (A := (h.eval m z).ker) (by rw [h.watch_kernel hm hz];decide)

theorem blind_dim (hm : h.small m) (hz : h.watch m z) : 2 ≤ finrank F₃ (h.blind m z) := by
  have he := hz.opposite
  have ht := normal_dim ((h.outsideMap m).map (evalColumn z))
  change finrank F₃ (h.hand m) = 2 at hm
  unfold blind
  omega

theorem blind_le (he : m ≠ n) (z : V F₃) : h.blind m z ≤ (h.eval n z).ker := by
  intro w hw
  refine (h.trio.lift n).image.bound (mem_perp'.mpr fun Y hy => ?_)
  have hg := hw _ (Submodule.mem_map_of_mem (f := evalColumn z) (h.trio.opposite he.symm hy))
  change trace (Y * dy z w) = 0
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact hg

theorem distinct_blind (hm : h.small m) (hz : h.watch m z) (he : h.eval m z w = 0)
    (hn : w ≠ 0) : w ∉ h.blind m z := by
  intro hw
  have hh : w ∈ normal ((h.hand m).map (evalColumn z)) :=
    ((h.trio.lift m).image.along_ker (h.boundary hm) z).le (LinearMap.mem_ker.mpr he)
  apply hn
  obtain ⟨d,hd⟩ := dual_vector hz.nonzero
  refine dotProduct_eq_zero w fun v => ?_
  have hd' : dy v d ∈ h.hand m ⊔ h.outsideMap m := hz.full.ge (Submodule.mem_top)
  obtain ⟨Y,hY,X,hX,hxy⟩ := Submodule.mem_sup.mp hd'
  have hy : w ⬝ᵥ (Y *ᵥ z) = 0 := hh _ (Submodule.mem_map_of_mem (f := evalColumn z) hY)
  have hx : w ⬝ᵥ (X *ᵥ z) = 0 := hw _ (Submodule.mem_map_of_mem (f := evalColumn z) hX)
  have hs : dy v d *ᵥ z = v := by rw [dy_project,dotProduct_comm,hd,one_smul]
  rw [← hs,←hxy,add_mulVec,dotProduct_add,hy,hx,add_zero]

theorem watch_dim (hm : h.visible m) (hz : h.watch m z) :
    finrank F₃ (h.readBot m z).range = 2 := by
  have he : (h.readBot m z).ker = (h.eval m z).ker := by
    ext w
    rw [LinearMap.mem_ker,LinearMap.mem_ker,h.vanish_iff hm]
  have hh := (h.readBot m z).finrank_range_add_finrank_ker
  rw [he,h.watch_kernel (h.visible_small hm) hz,dimV] at hh
  omega

theorem blind_exact {P : Lines F₃} (hm : h.small m) (hz : h.watch m z)
    (hl : h.blind m z ≤ P) (hh : P ≠ ⊤) : P = h.blind m z := by
  have hv := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hh)
  rw [finrank_top,dimV] at hv
  exact (Submodule.eq_of_le_of_finrank_le hl ((Nat.le_of_lt_succ hv).trans (h.blind_dim hm hz))).symm

def displayed (X : M F₃) (w : V F₃) : F₃ :=
  (w ⬝ᵥ h.p) * h.eff X + (w ⬝ᵥ h.q) * h.level X + (w ⬝ᵥ h.stem) * h.coeff X

theorem display (m : Axis) (z w : V F₃) :
    h.C' ⬝ᵥ h.readBot m z w = h.displayed (h.X m) w * (h.C' ⬝ᵥ z) := by
  conv_lhs => rw [h.row_split w]
  rw [map_add,map_add,map_smul,map_smul,map_smul,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,h.display_r,h.display_t,h.display_k,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,displayed]
  ring

theorem display_live (hm : h.visible m) (hz : h.C' ⬝ᵥ z ≠ 0) :
    ∃ w, h.C' ⬝ᵥ h.readBot m z w ≠ 0 := by
  rcases hm with hm|hm
  · exact ⟨h.κ,by rw [h.display_k];exact mul_ne_zero hm.2 hz⟩
  exact ⟨h.t,by rw [h.display_t];exact mul_ne_zero (h.flat_level hm) hz⟩

theorem only_out (hm : h.visible m) (hz : h.watch m z) : h.C' ⬝ᵥ z ≠ 0 := by
  intro hh
  have he : (h.readBot m z).range ≤ h.plane := by
    rintro _ ⟨w,rfl⟩
    rw [h.in_plane,h.display,hh,mul_zero]
  have he' := Submodule.eq_of_le_of_finrank_eq he ((h.watch_dim hm hz).trans h.rank_pair.1.symm)
  rcases hm with hm|hm
  · obtain ⟨k,hk,hz'⟩ := h.tail (h.finite_ord hm)
    obtain ⟨w,rfl⟩ := he'.ge (h.k_in hm hz')
    exact zero_ne_one ((h.ordinary_out (h.finite_ord hm) z w).symm.trans hk)
  have hu : h.pin (h.X m) ∈ (h.readBot m z).range := he'.ge (h.pin_in _)
  obtain ⟨w,hw⟩ := hu
  have ht := h.flat_read hm z w
  rw [hw,h.flat_pin hm] at ht
  exact h.flat_level hm ht

def form (v : V F₃) : V F₃ →ₗ[F₃] F₃ where
  toFun x := v ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem blind_iff (hm : h.small m) (hz : h.watch m z) (hout : h.C' ⬝ᵥ z ≠ 0)
    (hn : h.visible n) (he : m ≠ n) (w : V F₃) :
    h.displayed (h.X n) w = 0 ↔ w ∈ h.blind m z := by
  let G := (form h.C').comp (h.readBot n z)
  have hi : h.blind m z ≤ G.ker := by
    intro w hw
    have hh := (h.vanish_iff hn _ _).mpr (h.blind_le he z hw)
    change h.C' ⬝ᵥ h.readBot n z w = 0
    rw [hh,dotProduct_zero]
  have ht : G.ker ≠ ⊤ := by
    intro ht
    obtain ⟨v,hv⟩ := h.display_live hn hout
    exact hv (show G v = 0 from ht.ge Submodule.mem_top)
  rw [← h.blind_exact hm hz hi ht,LinearMap.mem_ker]
  change _ ↔ h.C' ⬝ᵥ h.readBot n z w = 0
  rw [h.display,mul_eq_zero,or_iff_left hout]

theorem compare (hm : h.visible m) (hz : h.watch m z)
    (hn : h.visible n) (he : m ≠ n) (w : V F₃) :
    h.C' ⬝ᵥ h.readBot n z w = 0 ↔ w ∈ h.blind m z := by
  have hh := h.only_out hm hz
  rw [h.display,mul_eq_zero,or_iff_left hh]
  exact h.blind_iff (h.visible_small hm) hz hh hn he w

theorem oppose (hm : h.visible m) (hz : h.watch m z)
    (hn : h.visible n) (he : m ≠ n) (hw : h.C' ⬝ᵥ h.readBot n z w = 0) :
    h.readBot n z w = 0 :=
  (h.vanish_iff hn _ _).mpr (h.blind_le he z ((h.compare hm hz hn he _).mp hw))

theorem force (hm : h.visible m) (hz : h.watch m z)
    (hn : h.visible n) (he : m ≠ n) (hw : h.C' ⬝ᵥ h.readBot n z w = 0) (hw₀ : w ≠ 0) :
    h.readBot m z w ≠ 0 := by
  intro hh
  exact h.distinct_blind (h.visible_small hm) hz ((h.vanish_iff hm _ _).mp hh) hw₀
    ((h.compare hm hz hn he w).mp hw)

theorem no_three_visible (hs : Sep m n o) (hm : h.visible m) (hn : h.visible n) (ho : h.visible o) :
    False := by
  obtain ⟨z,hz⟩ := h.watching m
  obtain ⟨y,hy⟩ := h.watching n
  obtain ⟨w,hw,hw₀⟩ := h.watch_nonzero (h.visible_small hm) hz
  have ht := (h.vanish_iff hm _ _).mpr hw
  have hh : h.displayed (h.X m) w = 0 := by
    have hu := h.display m z w
    rw [ht,dotProduct_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_right (h.only_out hm hz)
  have he := (h.blind_iff (h.visible_small hn) hy (h.only_out hn hy) hm hs.ij.symm w).mp hh
  have hv := (h.blind_iff (h.visible_small hn) hy (h.only_out hn hy) ho hs.jk w).mpr he
  exact h.distinct_blind (h.visible_small hm) hz hw hw₀
    ((h.blind_iff (h.visible_small hm) hz (h.only_out hm hz) ho hs.ik w).mp hv)

structure Silent (z : V F₃) (m : Axis) : Prop where
  small : h.small m
  one : h.η ⬝ᵥ z = 1
  off : ∀ w, h.eval m z w = 0

theorem Silent.nz {h : Tri I} (hm : h.Silent z m) : z ≠ 0 := by
  intro he
  have hh := hm.one
  rw [he,dotProduct_zero] at hh
  exact zero_ne_one hh

theorem pair_silent (hb : h.broad o) (hs : Sep o m n) :
    ∃ z, h.Silent z m ∧ h.Silent z n := by
  have hm := h.trio.only_broad hb hs.ij
  have hn := h.trio.only_broad hb hs.ik
  obtain ⟨x,hx,hkx⟩ := h.trio.common_pair hb
  have hk : h.η ⬝ᵥ x ≠ 0 := by
    rcases h.pick hm with h₁|h₁
    · exact h₁.normalized (hkx _ hs.ij) hx
    rcases h.pick hn with h₂|h₂
    · exact h₂.normalized (hkx _ hs.ik) hx
    exact (hs.jk (h.one_flat h₁ h₂)).elim
  let z := (h.η ⬝ᵥ x)⁻¹ • x
  have hz : h.η ⬝ᵥ z = 1 := by rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hk]
  have hv (l : Axis) (hl : o ≠ l) (w : V F₃) : h.eval l z w = 0 := by
    refine (h.trio.lift l).image.bound (mem_perp_hull.mpr fun i hi => ?_)
    change trace (h.b i * dy z w) = 0
    rw [dy,mul_vecMulVec,mulVec_smul,hkx _ hl _ hi,smul_zero,zero_vecMulVec,trace_zero]
  exact ⟨z,⟨hm,hz,hv _ hs.ij⟩,⟨hn,hz,hv _ hs.ik⟩⟩

theorem silent_tail (hm : h.Silent z m) : h.Zeta (h.X m) = dy z (h.proj m) := by
  have he := h.base.external (h.X m) z
  change h.eval m z h.κ + _ = _ at he
  rw [hm.off,zero_add,hm.one,one_smul] at he
  exact he

theorem silent_shift (hm : h.Silent z m) : h.shift (h.X m) = h.coeff (h.X m) • z := by
  rw [shift,h.silent_tail hm,dy_project]

theorem silent_read (hm : h.Silent z m) (w : V F₃) : h.readBot m z w = 0 :=
  (congrArg (· *ᵥ h.v) (hm.off w)).trans (zero_mulVec _)

theorem silent_flat (hm : h.Silent z m) (hf : h.flat m) : z ∈ h.plane := by
  have he := h.silent_read hm h.t
  rw [h.read_bot,h.M_t,h.silent_shift hm,h.flat_coeff hf,zero_smul,smul_zero,sub_zero,
    sub_eq_zero] at he
  apply (smul_mem_iff h.plane (h.flat_level hf)).mp
  rw [he]
  exact smul_mem _ _ (h.pin_in _)

theorem silent_plane (hm : h.Silent z m) (hv : h.visible m) : z ∈ h.plane :=
  hv.elim (fun h₁ => h.k_in h₁ (h.silent_tail hm)) (h.silent_flat hm)

theorem silent_visible (hm : h.Silent z m) (hz : z ∈ h.plane) : h.visible m := by
  refine (h.classify hm.small).resolve_right (fun hi => ?_)
  have he := h.inf_axis hi
  rw [h.silent_tail hm,dy_project] at he
  have hh := (smul_mem_iff _ (h.inf_lead hi)).mp he
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hh
  have ht := h.scalar_zero (ha.symm ▸ hz)
  exact hm.nz (by rw [←ha,ht,zero_smul])

theorem common_plane (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n) : z ∈ h.plane := by
  rcases h.classify hm.small with hm'|hm'
  · exact h.silent_plane hm hm'
  rcases h.classify hn.small with hn'|hn'
  · exact h.silent_plane hn hn'
  exact (he (h.one_inf hm' hn')).elim

theorem packed_add (X D₀ : M F₃) (α : F₃) :
    h.Zeta (X + α • D₀) = h.Zeta X + α • h.Zeta D₀ := by
  simp only [Corner.Zeta,condense,mul_add,Matrix.mul_smul,trace_add,trace_smul,add_mul,
    smul_mul_assoc,add_smul,smul_assoc,sum_add_distrib,smul_sum]

theorem silent_mix (hm : h.Silent z m) (hn : h.Silent z n) (α : F₃) :
    h.Zeta (h.X m + α • h.X n) = dy z (h.proj m + α • h.proj n) := by
  rw [h.packed_add,h.silent_tail hm,h.silent_tail hn,dy,dy,dy,vecMulVec_add,vecMulVec_smul]

theorem silent_cancel (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n)
    (hh : h.coeff (h.X m) + α * h.coeff (h.X n) = 0) : h.proj m + α • h.proj n = 0 := by
  let X := h.X m + α • h.X n
  let q := h.proj m + α • h.proj n
  have hz : h.Zeta X = dy z q := h.silent_mix hm hn _
  have hv : q ⬝ᵥ h.v = 0 := by rw [add_dotProduct,smul_dotProduct,smul_eq_mul];exact hh
  have hf : h.bot (h.val X * h.T) = 0 := by rw [← h.tau_bot,hz,dy_project,hv,zero_smul]
  have hu := h.T_axis hf
  rw [← h.Zeta_top,hz,dy_project] at hu
  have ht := h.scalar_zero (hu ▸ smul_mem _ (q ⬝ᵥ h.u) (h.common_plane hm hn he))
  rw [ht,zero_smul] at hu
  have hx := (smul_eq_zero.mp hu).resolve_right hm.nz
  have hq : q ∈ normal h.P := add_mem (row_block_mem (h.trio.lift m).rows _)
    (smul_mem _ _ (row_block_mem (h.trio.lift n).rows _))
  change q = 0
  rw [h.short_split hq,hx,hv,zero_smul,zero_smul,add_zero]

theorem tilt_zero (hm : h.Silent z m) (hn : h.Silent z n)
    (hh : h.proj m + α • h.proj n = 0) :
    h.compBottom (h.X m + α • h.X n) z h.t = 0 := by
  let D := h.X m + α • h.X n
  have he : probe h.a h.b h.c h.s D h.t z = 0 := by
    have hu : probe h.a h.b h.c h.s D h.t z =
        probe h.a h.b h.c h.s (h.X m) h.t z + α • probe h.a h.b h.c h.s (h.X n) h.t z := by
      unfold D
      simp only [probe_sum,mul_add,Matrix.mul_smul,trace_add,trace_smul,add_mul,smul_mul_assoc,
        add_smul,smul_assoc,sum_add_distrib,smul_sum]
    rw [hu]
    change h.eval m z h.t + α • h.eval n z h.t = 0
    rw [hm.off,hn.off,smul_zero,add_zero]
  have hv : h.Zeta D = 0 := by rw [h.silent_mix hm hn,hh,dy,vecMulVec_zero]
  unfold Corner.Zeta at hv
  change h.M₀ D (dy z h.t) *ᵥ h.v = 0
  rw [Corner.M₀,h.base.residual,hv,smul_zero,add_zero]
  exact (congrArg (· *ᵥ h.v) he).trans (zero_mulVec _)

theorem silent_fixed_aux (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n)
    (hf : h.finite n) : h.delta ⬝ᵥ z ≠ 0 ∧ h.fixed := by
  let d := -h.coeff (h.X m) / h.coeff (h.X n)
  have hc : h.coeff (h.X m) + d * h.coeff (h.X n) = 0 := by
    rw [div_mul_cancel₀ _ hf.2,add_neg_cancel]
  have hh := h.silent_cancel hm hn he hc
  have ht := h.tilt he d hh
  have hk := h.tilt_zero hm hn hh
  rw [h.M_t,sub_eq_zero] at hk
  have hp := smul_ne_zero ht hm.nz
  rw [hk] at hp
  have hv : h.bot (h.val (h.X m + d • h.X n) * h.T) = 0 := by
    rw [← h.tau_bot,h.silent_mix hm hn,hh,dy,vecMulVec_zero,zero_mulVec]
  exact ⟨fun h => hp (by rw [h,zero_smul]),h.point_fixed hv (fun h => hp (by rw [pin,h,smul_zero]))⟩

theorem silent_fixed (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n) :
    h.delta ⬝ᵥ z ≠ 0 ∧ h.fixed ∧ h.liftY z = h.y₀ • z := by
  have hv (i j : Axis) (hi : h.Silent z i) (hj : h.Silent z j) (he : i ≠ j) (hf : h.finite j) :
      h.delta ⬝ᵥ z ≠ 0 ∧ h.fixed ∧ h.liftY z = h.y₀ • z := by
    obtain ⟨hh,hg⟩ := h.silent_fixed_aux hi hj he hf
    have ht := h.fixed_eig hg (h.val (h.X j))
    rw [←h.tau_bot,← show h.shift (h.X j) = h.Zeta _ *ᵥ h.v from rfl,h.silent_shift hj,
      map_smul,smul_comm h.y₀] at ht
    exact ⟨hh,hg,smul_right_injective (V F₃) hf.2 ht⟩
  have hz := h.common_plane hm hn he
  rcases h.silent_visible hm hz with hm'|hm'
  · exact hv _ _ hn hm he.symm hm'
  rcases h.silent_visible hn hz with hn'|hn'
  · exact hv _ _ hm hn he hn'
  exact (he (h.one_flat hm' hn')).elim

def stepR (m : Axis) : V F₃ →ₗ[F₃] V F₃ where
  toFun x := h.readBot m x h.r - h.eff (h.X m) • x
  map_add' x y := by
    change h.ext m (vecMulVec (x+y) h.r) *ᵥ h.v - _ = _ + _
    rw [add_vecMulVec,map_add,add_mulVec,smul_add,add_sub_add_comm]
    rfl
  map_smul' a x := by
    change h.ext m (vecMulVec (a • x) h.r) *ᵥ h.v - _ = a • _
    rw [smul_vecMulVec,map_smul,smul_mulVec,smul_comm (h.eff _),←smul_sub]
    rfl

abbrev shadow (z : V F₃) (m : Axis) : Lines F₃ := (F₃ ∙ z).comap (h.stepR m)

theorem in_shadow (m : Axis) (z x : V F₃) :
    x ∈ h.shadow z m ↔ h.readBot m x h.r - h.eff (h.X m) • x ∈ F₃ ∙ z := Iff.rfl

theorem silent_pin (hm : h.Silent z m) (hd : h.delta ⬝ᵥ z ≠ 0) : h.pin (h.X m) ∈ F₃ ∙ z := by
  have he := h.silent_read hm h.t
  rw [h.read_bot,h.M_t,h.silent_shift hm,sub_eq_zero] at he
  apply (smul_mem_iff _ hd).mp
  rw [←sub_sub_cancel (h.level (h.X m) • z) ((h.delta ⬝ᵥ z) • h.pin (h.X m)),he]
  exact sub_mem (smul_mem _ _ (mem_span_singleton_self _))
    (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem silent_in (hm : h.Silent z m) : z ∈ h.shadow z m := by
  rw [h.in_shadow,h.silent_read hm,zero_sub]
  exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))

theorem silent_center (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n) :
    h.C₁ ∈ h.shadow z m := by
  obtain ⟨hd,_,hy⟩ := h.silent_fixed hm hn he
  obtain ⟨α,hα⟩ := mem_span_singleton.mp (h.silent_pin hm hd)
  rw [h.in_shadow,h.read_bot,h.M_center,← hα,map_smul,hy,h.silent_shift hm,
    sub_right_comm,sub_right_comm (h.eff _ • h.C₁),sub_self]
  have hz : z ∈ F₃ ∙ z := mem_span_singleton_self _
  exact sub_mem (sub_mem (zero_mem _) (sub_mem (smul_mem _ _ (smul_mem _ _ hz))
    (smul_mem _ _ (smul_mem _ _ hz)))) (smul_mem _ _ (smul_mem _ _ hz))

theorem t_mod (hm : h.Silent z m) (hd : h.delta ⬝ᵥ z ≠ 0) (x : V F₃) :
    h.readBot m x h.t - h.level (h.X m) • x ∈ F₃ ∙ z := by
  rw [h.read_bot,h.M_t,h.silent_shift hm,
    sub_right_comm,sub_right_comm (h.level _ • x),sub_self]
  exact sub_mem (sub_mem (zero_mem _) (smul_mem _ _ (h.silent_pin hm hd)))
    (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem k_mod (hm : h.Silent z m) (x : V F₃) :
    h.readBot m x h.κ - h.coeff (h.X m) • x ∈ F₃ ∙ z := by
  rw [h.read_k,h.silent_shift hm,sub_right_comm,sub_self]
  exact sub_mem (zero_mem _) (smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _)))

theorem shadow_range (hm : h.Silent z m) (hd : h.delta ⬝ᵥ z ≠ 0) (hx : x ∈ h.shadow z m) :
    (h.readBot m x).range ≤ F₃ ∙ z ⊔ F₃ ∙ x := by
  have hh (v : V F₃) (a : F₃) (hv : v - a • x ∈ F₃ ∙ z) : v ∈ F₃ ∙ z ⊔ F₃ ∙ x :=
    Submodule.mem_sup.mpr ⟨_,hv,_,smul_mem _ a (mem_span_singleton_self _),sub_add_cancel _ _⟩
  rintro _ ⟨w,rfl⟩
  rw [h.row_split w,map_add,map_add,map_smul,map_smul,map_smul]
  exact add_mem (add_mem (smul_mem _ _ (hh _ _ ((h.in_shadow m z x).mp hx)))
    (smul_mem _ _ (hh _ _ (h.t_mod hm hd x)))) (smul_mem _ _ (hh _ _ (h.k_mod hm x)))

theorem nonshadow (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n)
    (hx : h.watch m x) : x ∉ h.shadow z m := by
  intro hi
  have hd := (h.silent_fixed hm hn he).1
  have hv := h.silent_visible hm (h.common_plane hm hn he)
  have he' := Submodule.eq_of_le_of_finrank_le (h.shadow_range hm hd hi) (by
    rw [h.watch_dim hv hx]
    exact (dim_join _ _).trans (Nat.add_le_add (pair_dim _) (pair_dim _)))
  have hz : z ∈ (h.readBot m x).range := he'.ge (Submodule.mem_sup_left (mem_span_singleton_self _))
  obtain ⟨w,hw⟩ := hz
  rcases hv with hf|hf
  · have hh := h.ordinary_out (h.finite_ord hf) x w
    rw [hw,hm.one] at hh
    exact one_ne_zero hh
  exact hd (hw ▸ h.flat_read hf x w)

theorem shadow_probe (hm : h.visible m) (hn : h.visible n) (he : m ≠ n) (hx : h.watch n x)
    (hu : α ≠ 0) (hh : h.C' ⬝ᵥ h.readBot m x w = α * (h.C' ⬝ᵥ x))
    (hw : h.readBot m x w - α • x ∈ F₃ ∙ z) : x ∈ h.shadow z m := by
  let d := h.eff (h.X m)
  have hc : h.C' ⬝ᵥ h.readBot m x (α • h.r - d • w) = 0 := by
    rw [map_sub,map_smul,map_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,h.display_r,hh,
      smul_eq_mul,smul_eq_mul,mul_left_comm α,sub_self]
  have ha := h.oppose hn hx hm he.symm hc
  rw [map_sub,map_smul,map_smul,sub_eq_zero] at ha
  rw [h.in_shadow]
  apply (smul_mem_iff _ hu).mp
  rw [smul_sub,ha,smul_comm α,←smul_sub]
  exact smul_mem _ _ hw

theorem other_shadow (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n)
    (hx : h.watch n x) : x ∈ h.shadow z m := by
  have hh := h.common_plane hm hn he
  have hv := h.silent_visible hm hh
  have hp {w : V F₃} {α : F₃} := h.shadow_probe (w := w) (α := α) (z := z) hv (h.silent_visible hn hh) he hx
  rcases hv with hf|hf
  · exact hp hf.2 (h.display_k m x) (h.k_mod hm x)
  exact hp (h.flat_level hf) (h.display_t m x) (h.t_mod hm (h.silent_fixed hm hn he).1 x)

theorem shadow_agree (hm : h.Silent z m) (hn : h.Silent z n) (he : m ≠ n) :
    h.shadow z m ≤ h.shadow z n := by
  obtain ⟨x,hx⟩ := h.watching m
  have hh : h.shadow z m ≠ ⊤ := fun hh => h.nonshadow hm hn he hx (hh.ge Submodule.mem_top)
  have ht := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hh)
  rw [finrank_top,dimV] at ht
  let Q := h.shadow z m ⊓ h.shadow z n
  have hu : 2 ≤ finrank F₃ Q := by
    by_contra! hq
    have hz : z ∈ Q := ⟨h.silent_in hm,h.silent_in hn⟩
    have hc : h.C₁ ∈ Q := ⟨h.silent_center hm hn he,h.silent_center hn hm he.symm⟩
    rw [line_of_mem hz hm.nz (by omega)] at hc
    exact h.outside (((Submodule.span_singleton_le_iff_mem _ _).mpr) (h.common_plane hm hn he) hc)
  have ha : Q = h.shadow z m := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact (ha.ge.trans (inf_le_right : Q ≤ _))

theorem all_small (o : Axis) : h.small o := by
  rcases h.trio.bound o with hm|hb
  · exact hm
  obtain ⟨m,n,hs⟩ := Sep.exists o
  obtain ⟨z,hm,hn⟩ := h.pair_silent hb hs
  obtain ⟨x,hx⟩ := h.watching n
  exact (h.nonshadow hn hm hs.jk.symm hx
    (h.shadow_agree hm hn hs.jk (h.other_shadow hm hn hs.jk hx))).elim

theorem two_visible :
    ∃ m n o, Sep m n o ∧ h.visible m ∧ h.visible n ∧ h.infinite o := by
  have hu : ∃ o, h.infinite o := by
    by_contra! hh
    have hv (m : Axis) := (h.classify (h.all_small m)).resolve_right (hh m)
    obtain ⟨m,n,hs⟩ := Sep.exists 0
    exact h.no_three_visible hs (hv _) (hv _) (hv _)
  obtain ⟨o,ho⟩ := hu
  obtain ⟨m,n,hs⟩ := Sep.exists o
  exact ⟨m,n,o,⟨hs.jk,hs.ik.symm,hs.ij.symm⟩,
    (h.classify (h.all_small m)).resolve_right (fun hi => hs.ij (h.one_inf ho hi)),
    (h.classify (h.all_small n)).resolve_right (fun hi => hs.ik (h.one_inf ho hi)),ho⟩

theorem inf_follow (ho : h.infinite o) (hf : h.eval o z h.κ = 0) (hz : z ≠ 0) :
    z ∈ F₃ ∙ h.C₁ ∧ h.η ⬝ᵥ z ≠ 0 := by
  have he := h.base.external (h.X o) z
  change h.eval o z h.κ + (h.η ⬝ᵥ z) • h.Zeta (h.X o) = dy z (h.proj o) at he
  rw [hf,zero_add] at he
  have ht := congrArg (· *ᵥ h.u) he
  rw [smul_mulVec,dy_project] at ht
  have hu : h.leading (h.X o) • z ∈ F₃ ∙ h.C₁ := ht ▸ smul_mem _ _ (h.inf_axis ho)
  refine ⟨(smul_mem_iff _ (h.inf_lead ho)).mp hu,fun hv => ?_⟩
  rw [hv,zero_smul] at ht
  exact smul_ne_zero (h.inf_lead ho) hz ht.symm

theorem flat_follow (hs : Sep m n o) (hm : h.finite m) (hn : h.flat n)
    (ho : h.infinite o) (hz : h.watch m z) :
    z ∈ F₃ ∙ h.C₁ ∧ h.shift (h.X n) = 0 := by
  have he : h.C' ⬝ᵥ h.readBot n z h.κ = 0 := by rw [h.display_k,h.flat_coeff hn,zero_mul]
  have hk := (h.compare (.inl hm) hz (.inr hn) hs.ij _).mp he
  obtain ⟨hu,hh⟩ := h.inf_follow ho (h.blind_le hs.ik _ hk) hz.nonzero
  have hv := h.oppose (.inl hm) hz (.inr hn) hs.ij he
  rw [h.read_k,h.flat_coeff hn,zero_smul,zero_sub,neg_eq_zero] at hv
  exact ⟨hu,(smul_eq_zero.mp hv).resolve_left hh⟩

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

abbrev link (α : F₃) := h.beta + α • h.omega₁

theorem top_link (α : F₃) : h.top (h.link α) = h.C₁ := by
  rw [link,map_add,map_smul,h.top_beta,h.top_omega,smul_zero,add_zero]

theorem inf_link (ho : h.infinite o) :
    ∃ (d : h.W) (α : F₃), h.link α = d * h.T := by
  let e := h.val (h.X o)
  let f := e * h.T - e h.pivot • h.T
  have he : h.top f ≠ 0 := by
    unfold f
    rw [map_sub,map_smul,h.top_T,smul_zero,sub_zero]
    exact h.inf_top ho
  have hf : h.bot f = 0 := by
    unfold f e
    rw [map_sub,map_smul,h.bot_T,smul_zero,sub_zero,←h.tau_bot]
    exact h.inf_shift ho
  have hg : h.Z * f = h.z₀ • f := by
    unfold f
    rw [mul_sub,h.T_fixed,mul_smul_comm,h.ZT,smul_sub,smul_comm h.z₀]
  obtain ⟨a,ha⟩ := h.joint_expansion hf (by rw [hg,map_smul,hf,smul_zero])
    (by unfold f;rw [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sub_self])
  let s := h.C' ⬝ᵥ h.top f
  have hs : s ≠ 0 := by
    intro ht
    change h.C' ⬝ᵥ h.top f = 0 at ht
    rw [ht,zero_smul,zero_add] at ha
    exact he (by rw [ha,map_smul,h.top_omega,smul_zero])
  refine ⟨s⁻¹ • (e - e h.pivot • (1 : h.W)),s⁻¹ * a,?_⟩
  rw [smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul]
  change h.link _ = s⁻¹ • f
  conv_rhs => rw [ha,smul_add,←smul_assoc,←smul_assoc]
  change _ = (s⁻¹ * s) • h.beta + (s⁻¹ * a) • h.omega₁
  rw [inv_mul_cancel₀ hs,one_smul]

theorem linked (hh : h.fixed) (hl : h.link α = d * h.T) :
    h.Y * h.link α = h.y₀ • h.link α := by
  rw [hl,mul_left_comm,hh,mul_smul_comm]

theorem link_diff (hy : h.Y * h.link α = h.y₀ • h.link α) :
    h.y₁ - α ≠ h.y₀ := by
  intro he
  have hh : h.link α = h.Y * h.omega₁ - h.y₀ • h.omega₁ := by
    rw [h.Yω,←he,sub_smul,link]
    abel
  have hu : h.link α = 0 := by
    ext i
    have hg := congrFun hy i
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,←sub_eq_zero,←sub_mul] at hg
    rw [Pi.zero_apply]
    rcases mul_eq_zero.mp hg with ht|ht
    · rw [hh,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero.mp ht,sub_self]
    exact ht
  exact h.C₁_ne (by rw [← h.top_link α,hu,map_zero])

theorem linked_point (d : h.W) (α : F₃) :
    h.bot (d * h.link α) = h.liftY (h.point d) - (h.y₁ - α) • h.point d := by
  rw [link,mul_add,mul_smul_comm,map_add,map_smul,h.beta_point,sub_smul,point]
  abel

theorem flat_link (hn : h.flat n) (hz : h.shift (h.X n) = 0) (hl : h.link α = d * h.T) :
    h.bot (h.val (h.X n) * h.link α) = 0 := by
  rw [hl,mul_left_comm,(h.flat_fixed hn hz).2,mul_smul_comm,map_smul,←hl,link,map_add,map_smul,
    h.bot_beta,h.bot_omega,smul_zero,add_zero,smul_zero]

theorem flat_distinct (hn : h.flat n) (hz : h.shift (h.X n) = 0) (ho : h.infinite o) :
    h.liftY (h.pin (h.X n)) ≠ h.y₀ • h.pin (h.X n) := by
  obtain ⟨d,a,ha⟩ := h.inf_link ho
  have hh := h.flat_link hn hz ha
  rw [h.linked_point,sub_eq_zero] at hh
  intro he
  exact h.link_diff (h.linked (h.flat_fixed hn hz).1 ha)
    (smul_left_injective F₃ (h.flat_pin_ne hn) (hh.symm.trans he))

theorem shift_ne (hm : h.finite m) : h.shift (h.X m) ≠ 0 := by
  intro he
  exact hm.2 (by rw [← h.k_not_in hm,he,dotProduct_zero])

theorem linked_line (hm : h.finite m) (hn : h.flat n)
    (hz : h.shift (h.X n) = 0) (ho : h.infinite o) (hl : h.link α = d * h.T) :
    h.bot (h.val (h.X m) * h.link α) ∈ F₃ ∙ h.shift (h.X m) := by
  let L := h.plane ⊓ h.liftY.eigenspace h.y₀
  have ht : L < h.plane := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    have hu : h.pin (h.X n) ∈ L := he.ge (h.pin_in _)
    exact h.flat_distinct hn hz ho (Module.End.mem_eigenspace_iff.mp hu.2)
  have he := finrank_lt_finrank_of_lt ht
  rw [h.rank_pair.1] at he
  have hh (e : h.W) : h.bot (e * h.T) ∈ L :=
    ⟨LinearMap.mem_range_self _ _,Module.End.mem_eigenspace_iff.mpr (h.fixed_eig (h.flat_fixed hn hz).1 _)⟩
  have hu : h.shift (h.X m) ∈ L := by rw [shift,h.tau_bot];exact hh _
  rw [← line_of_mem hu (h.shift_ne hm) (by omega),hl,←mul_assoc]
  exact hh _

abbrev crossed (α β : F₃) := h.r + α • h.t + β • h.κ

theorem cross_ne (α β : F₃) : h.crossed α β ≠ 0 := by
  intro he
  have ht := congrArg (· ⬝ᵥ h.p) he
  change h.crossed α β ⬝ᵥ h.p = _ at ht
  rw [crossed,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    h.rp,h.tp,h.kp,smul_zero,smul_zero,add_zero,add_zero,zero_dotProduct] at ht
  exact one_ne_zero ht

abbrev mixedCost (X : M F₃) (α β : F₃) :=
  h.eff X + α * h.level X + β * h.coeff X

theorem cross_read (m : Axis) (α β : F₃) :
    h.readBot m h.C₁ (h.crossed α β) =
      h.mixedCost (h.X m) α β • h.C₁ - h.bot (h.val (h.X m) * h.link α) -
        h.pivotCost h.C₁ (h.crossed α β) • h.shift (h.X m) := by
  rw [h.read_bot]
  congr 1
  rw [crossed,map_add,map_add,map_smul,map_smul,h.M_center,h.M_t,h.M_k,h.delta_C,one_smul,
    link,mul_add,mul_smul_comm,map_add,map_smul,h.beta_point,mixedCost,add_smul,add_smul,
    mul_smul,mul_smul,smul_sub,pin]
  abel

theorem cross_scale (m : Axis) (w : V F₃) (γ : F₃) :
    h.readBot m (γ • h.C₁) w = γ • h.readBot m h.C₁ w := by
  change h.ext m (vecMulVec (γ • h.C₁) w) *ᵥ h.v = _
  rw [smul_vecMulVec,map_smul,smul_mulVec]
  rfl

theorem flat_cross (hn : h.flat n) (hz : h.shift (h.X n) = 0)
    (hl : h.link α = d * h.T) (β : F₃) : h.readBot n h.C₁ (h.crossed α β) = 0 := by
  have hh := h.flat_read hn h.C₁ (h.crossed α β)
  rw [h.cross_read,h.flat_link hn hz hl,hz,smul_zero,sub_zero,sub_zero,dotProduct_smul,
    h.delta_C,smul_eq_mul,mul_one] at hh
  rw [h.cross_read,h.flat_link hn hz hl,hz,smul_zero,sub_zero,sub_zero,hh,zero_smul]

theorem finite_cross (hm : h.finite m) (hn : h.flat n)
    (hz : h.shift (h.X n) = 0) (ho : h.infinite o) (hl : h.link α = d * h.T)
    (hv : h.mixedCost (h.X m) α β = 0) : h.readBot m h.C₁ (h.crossed α β) = 0 := by
  have he : h.readBot m h.C₁ (h.crossed α β) ∈ F₃ ∙ h.shift (h.X m) := by
    rw [h.cross_read,hv,zero_smul]
    exact sub_mem (sub_mem (zero_mem _) (h.linked_line hm hn hz ho hl))
      (smul_mem _ _ (mem_span_singleton_self _))
  obtain ⟨a,ha⟩ := mem_span_singleton.mp he
  have hh := h.ordinary_out (h.finite_ord hm) h.C₁ (h.crossed α β)
  rw [←ha,dotProduct_smul,h.k_not_in hm,smul_eq_mul] at hh
  rw [←ha,(mul_eq_zero.mp hh).resolve_right hm.2,zero_smul]

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

theorem no_flat (hs : Sep m n o) (hm : h.finite m) (hn : h.flat n)
    (ho : h.infinite o) : False := by
  obtain ⟨z,hz⟩ := h.watching m
  obtain ⟨hz',hv⟩ := h.flat_follow hs hm hn ho hz
  obtain ⟨γ,hγ⟩ := mem_span_singleton.mp hz'
  obtain ⟨d,a,ha⟩ := h.inf_link ho
  let b := -(h.eff (h.X m) + a * h.level (h.X m)) / h.coeff (h.X m)
  have he : h.mixedCost (h.X m) a b = 0 := by
    rw [mixedCost,show b = _ from rfl,div_mul_cancel₀ _ hm.2,add_neg_cancel]
  apply h.force (.inl hm) hz (.inr hn) hs.ij _ (h.cross_ne a b)
  · rw [← hγ,h.cross_scale,h.finite_cross hm hn hv ho ha he,smul_zero]
  · rw [← hγ,h.cross_scale,h.flat_cross hn hv ha,smul_zero,dotProduct_zero]

theorem two_finite :
    ∃ m n o, Sep m n o ∧ h.finite m ∧ h.finite n ∧ h.infinite o := by
  obtain ⟨m,n,o,hs,hm,hn,ho⟩ := h.two_visible
  rcases hm with hm|hm
  · rcases hn with hn|hn
    · exact ⟨m,n,o,hs,hm,hn,ho⟩
    exact (h.no_flat hs hm hn ho).elim
  rcases hn with hn|hn
  · exact (h.no_flat ⟨hs.ij.symm,hs.ik,hs.jk⟩ hn hm ho).elim
  exact (hs.ij (h.one_flat hm hn)).elim

abbrev ratio (m : Axis) := h.level (h.X m) / h.coeff (h.X m)
abbrev intercept (m : Axis) := h.eff (h.X m) / h.coeff (h.X m)
abbrev slash (m : Axis) := h.t - h.ratio m • h.κ

theorem ratio_eq (hm : h.finite m) :
    h.ratio m * h.coeff (h.X m) = h.level (h.X m) := div_mul_cancel₀ _ hm.2

theorem slash_ne (m : Axis) : h.slash m ≠ 0 := by
  intro he
  have ht := congrArg (· ⬝ᵥ h.q) he
  change h.slash m ⬝ᵥ h.q = _ at ht
  rw [slash,sub_dotProduct,smul_dotProduct,h.tq,h.kq,smul_zero,sub_zero,zero_dotProduct] at ht
  exact one_ne_zero ht

theorem slash_read (hm : h.finite m) (x : V F₃) :
    h.readBot m x (h.slash m) = -(h.delta ⬝ᵥ x) • h.pin (h.X m) -
      h.pivotCost x (h.slash m) • h.shift (h.X m) := by
  rw [h.read_bot]
  congr 1
  rw [slash,map_sub,map_smul,h.M_t,h.M_k,←mul_smul,h.ratio_eq hm,
    sub_right_comm,sub_self,zero_sub,neg_smul]

theorem slash_display (hm : h.finite m) (x : V F₃) :
    h.C' ⬝ᵥ h.readBot m x (h.slash m) = 0 := by
  rw [slash,map_sub,map_smul,dotProduct_sub,dotProduct_smul,h.display_t,h.display_k,
    smul_eq_mul,←mul_assoc,h.ratio_eq hm,sub_self]

theorem vanish_on_shift (hm : h.finite m) (hv : v ∈ F₃ ∙ h.shift (h.X m))
    (he : h.η ⬝ᵥ v = 0) : v = 0 := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hv
  rw [←ha,dotProduct_smul,h.k_not_in hm,smul_eq_mul] at he
  rw [←ha,(mul_eq_zero.mp he).resolve_right hm.2,zero_smul]

theorem slash_nonzero (hm : h.finite m) :
    h.readBot m x (h.slash m) ≠ 0 ↔
      h.delta ⬝ᵥ x ≠ 0 ∧ h.pin (h.X m) ∉ F₃ ∙ h.shift (h.X m) := by
  let L := F₃ ∙ h.shift (h.X m)
  have he : h.pivotCost x (h.slash m) • h.shift (h.X m) ∈ L :=
    smul_mem _ _ (mem_span_singleton_self _)
  have hh (hc : -(h.delta ⬝ᵥ x) • h.pin (h.X m) ∈ L) :
      h.readBot m x (h.slash m) = 0 :=
    h.vanish_on_shift hm (by rw [h.slash_read hm];exact sub_mem hc he)
      (h.ordinary_out (h.finite_ord hm) _ _)
  constructor
  · intro hn
    exact ⟨fun hz => hn (hh (by rw [hz,neg_zero,zero_smul];exact zero_mem _)),
      fun hp => hn (hh (smul_mem _ _ hp))⟩
  rintro ⟨hz,hp⟩ hn
  rw [h.slash_read hm,sub_eq_zero] at hn
  exact hp ((smul_mem_iff L (neg_ne_zero.mpr hz)).mp (hn.symm ▸ he))

theorem ratio_ne (hm : h.finite m) (hn : h.finite n) (he : m ≠ n) :
    h.ratio m ≠ h.ratio n := by
  intro hh
  have ha : h.slash m = h.slash n := by rw [slash,slash,hh]
  obtain ⟨x,hx⟩ := h.watching m
  obtain ⟨y,hy⟩ := h.watching n
  have hm' := h.force (.inl hm) hx (.inl hn) he
    (h.slash_display hn x) (h.slash_ne n)
  have hn' := h.force (.inl hn) hy (.inl hm) he.symm (h.slash_display hm y) (h.slash_ne m)
  rw [←ha,h.slash_nonzero hm] at hm'
  rw [ha,h.slash_nonzero hn] at hn'
  have hg := h.oppose (.inl hm) hx (.inl hn) he (h.slash_display hn x)
  exact (h.slash_nonzero hn).mpr ⟨hm'.1,hn'.2⟩ hg

theorem eta_test (hm : h.finite m) (hz : h.delta ⬝ᵥ z = 0) :
    h.ratio m * (h.η ⬝ᵥ z) = h.pivotCost z h.t := by
  have he := h.ordinary_read (h.finite_ord hm) z h.t
  rw [h.M_t,hz,zero_smul,sub_zero,dotProduct_smul,smul_eq_mul] at he
  apply mul_right_cancel₀ hm.2
  rw [mul_right_comm,h.ratio_eq hm,he]

theorem eta_zero (hm : h.finite m) (hn : h.finite n) (he : m ≠ n)
    (hz : h.delta ⬝ᵥ z = 0) : h.η ⬝ᵥ z = 0 := by
  by_contra ht
  exact h.ratio_ne hm hn he (mul_right_cancel₀ ht ((h.eta_test hm hz).trans (h.eta_test hn hz).symm))

theorem eta_delta (z : V F₃) : h.η ⬝ᵥ z = (h.delta ⬝ᵥ z) * (h.η ⬝ᵥ h.C₁) := by
  obtain ⟨_,_,_,hs,hm,hn,_⟩ := h.two_finite
  have he := h.eta_zero (z := z - (h.delta ⬝ᵥ z) • h.C₁) hm hn hs.ij
    (by rw [dotProduct_sub,dotProduct_smul,h.delta_C,smul_eq_mul,mul_one,sub_self])
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] at he
  exact he

theorem eta_center : h.η ⬝ᵥ h.C₁ ≠ 0 := by
  intro he
  obtain ⟨_,_,_,_,hm,_,_⟩ := h.two_finite
  exact hm.2 (by rw [← h.k_not_in hm,h.eta_delta,he,mul_zero])

theorem eta_off (he : h.η ⬝ᵥ z = 0) : h.delta ⬝ᵥ z = 0 := by
  rw [h.eta_delta] at he
  exact (mul_eq_zero.mp he).resolve_right h.eta_center

theorem ordinary_delta (hm : h.ordinary m) (z w x : V F₃) :
    h.delta ⬝ᵥ h.eval m z w *ᵥ x = 0 := by
  apply h.eta_off
  change h.η ⬝ᵥ extent _ _ _ _ _ (dy _ _) *ᵥ x = 0
  rw [dotProduct_mulVec,(hm.direction _).2,zero_dotProduct]

theorem intercept_eq (hm : h.finite m) :
    h.intercept m * h.coeff (h.X m) = h.eff (h.X m) := div_mul_cancel₀ _ hm.2

theorem display_slash (m n : Axis) :
    h.displayed (h.X m) (h.slash n) = h.level (h.X m) - h.ratio n * h.coeff (h.X m) := by
  rw [displayed,slash,sub_dotProduct,sub_dotProduct,sub_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_dotProduct,h.tp,h.tq,h.kp,h.kq,h.ts,h.ks]
  simp [smul_eq_mul,sub_eq_add_neg]

theorem display_self (hm : h.finite m) : h.displayed (h.X m) (h.slash m) = 0 := by
  rw [h.display_slash,h.ratio_eq hm,sub_self]

theorem display_other (hm : h.finite m) (hn : h.finite n) (he : m ≠ n) :
    h.displayed (h.X m) (h.slash n) ≠ 0 := by
  rw [h.display_slash,←h.ratio_eq hm,←sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (h.ratio_ne hm hn he)) hm.2

theorem display_cross (hm : h.finite m) (α β : F₃) :
    h.displayed (h.X m) (h.crossed α β) =
      (h.intercept m + α * h.ratio m + β) * h.coeff (h.X m) := by
  rw [displayed,crossed,add_dotProduct,add_dotProduct,add_dotProduct,add_dotProduct,
    add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,smul_dotProduct,h.rp,h.rq,h.rs,h.tp,h.tq,h.kp,h.kq,h.ts,h.ks]
  simp only [smul_eq_mul,mul_zero,mul_one,one_mul,zero_add,add_zero,add_mul,mul_assoc,
    h.intercept_eq hm,h.ratio_eq hm]

theorem joint_cross (hm : h.finite m) (hn : h.finite n) (he : m ≠ n) :
    ∃ w, w ≠ 0 ∧ h.displayed (h.X m) w = 0 ∧ h.displayed (h.X n) w = 0 := by
  let a := (h.intercept n - h.intercept m) / (h.ratio m - h.ratio n)
  let b := -(h.intercept m + a * h.ratio m)
  have hh : a * (h.ratio m - h.ratio n) = h.intercept n - h.intercept m :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (h.ratio_ne hm hn he))
  have hv : h.intercept n + a * h.ratio n + b = 0 := by
    unfold b
    rw [mul_sub] at hh
    linear_combination -hh
  exact ⟨_,h.cross_ne a b,by rw [h.display_cross hm,add_neg_cancel,zero_mul],
    by rw [h.display_cross hn,hv,zero_mul]⟩

theorem scale_rank (d : I → F₃) :
    finrank F₃ (scale d).range = (Function.support d).ncard := by
  let S := Function.support d
  let L : (scale d).range →ₗ[F₃] (S → F₃) :=
    { toFun := fun f i => f.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rintro ⟨_,f,rfl⟩ ⟨_,g,rfl⟩ hh
    apply Subtype.ext
    ext i
    by_cases hd : d i ≠ 0
    · exact congrFun hh ⟨i,hd⟩
    change d i * f i = d i * g i
    rw [not_ne_iff.mp hd,zero_mul,zero_mul]
  have hs : Function.Surjective L := by
    intro w
    let f : I → F₃ := fun i => if hi : i ∈ S then w ⟨i,hi⟩ / d i else 0
    refine ⟨⟨scale d f,LinearMap.mem_range_self _ _⟩,?_⟩
    ext i
    change d i * f i = w i
    unfold f
    rw [dite_eq_left i.property,mul_div_cancel₀ _ (show d i ≠ 0 from i.property)]
  rw [(LinearEquiv.ofBijective L ⟨hi,hs⟩).finrank_eq,finrank_pi,Set.fintypeCard_eq_ncard]

abbrev Zdiff := h.Z - h.z₁ • (1 : h.W)
abbrev middle := (scale h.Zdiff).ker
abbrev side := (scale h.Zdiff).range
abbrev splitZ := h.C - h.z₁ • h.A

theorem splitZ_eval (i : I) : h.f h.splitZ i = h.f h.C i - h.z₁ * h.f h.A i := by
  rw [splitZ,Corner.f,Corner.f,Corner.f,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul]

theorem mixed_eval (i : h.mixed) : h.Zdiff i = h.A₀ i * h.f h.splitZ i := by
  have he : h.A₀ i * h.A₀ i = 1 := congrFun h.val_A i
  rw [h.splitZ_eval,mul_sub,mul_left_comm _ h.z₁]
  change h.Zdiff i = h.A₀ i * h.f h.C i - h.z₁ * (h.A₀ i * h.A₀ i)
  rw [he]
  rfl

theorem splitZ_rank : h.splitZ.rank = 1 := by
  have he : h.splitZ = dy h.p (h.y - h.z₁ • h.x) := by
    rw [dy,vecMulVec_sub,vecMulVec_smul]
  rw [he]
  refine dy_rank h.face.px.1 ?_
  intro hh
  have ht := h.yv
  rw [sub_eq_zero.mp hh,smul_dotProduct,h.xv,smul_zero] at ht
  exact zero_ne_one ht

theorem splitZ_other (hi : i ∉ h.mixed) : i ∈ seen h.c h.splitZ ↔ i = h.k := by
  have hh : h.f h.A i = 0 := not_ne_iff.mp hi
  change h.f h.splitZ i ≠ 0 ↔ _
  rw [h.splitZ_eval,hh,mul_zero,sub_zero]
  exact ⟨fun hx => show i ∈ ({h.k} : Set I) from h.armC.le ⟨hx,hi⟩,
    fun he => he.symm ▸ h.F.1⟩

theorem splitZ_seen :
    seen h.c h.splitZ = insert h.k (Subtype.val '' Function.support h.Zdiff) := by
  ext i
  rw [Set.mem_insert_iff,Set.mem_image]
  constructor
  · intro hi
    by_cases hm : i ∈ h.mixed
    · exact Or.inr ⟨⟨i,hm⟩,by
        rw [Function.mem_support,h.mixed_eval]
        exact mul_ne_zero hm hi,rfl⟩
    exact Or.inl ((h.splitZ_other hm).mp hi)
  rintro (rfl|⟨j,hj,rfl⟩)
  · exact (h.splitZ_other h.kn).mpr rfl
  rw [Function.mem_support,h.mixed_eval] at hj
  exact right_ne_zero_of_mul hj

theorem splitZ_weight : wt h.c h.splitZ = finrank F₃ h.side + 1 := by
  have hh : h.k ∉ Subtype.val '' Function.support h.Zdiff := by
    rintro ⟨i,_,he⟩
    exact h.kn (he ▸ i.property)
  rw [wt,h.splitZ_seen,Set.ncard_insert_of_notMem hh,
    Set.ncard_image_of_injective _ Subtype.val_injective,side,scale_rank]

theorem side_possible : finrank F₃ h.side = 2 ∨ 4 ≤ finrank F₃ h.side := by
  have he := Residual.dyad h.base.formula.cycle.cycle h.base.count h.splitZ_rank
  rw [h.splitZ_weight] at he
  omega

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

theorem z_values : h.z₀ = h.z₁ := by
  obtain ⟨_,_,_,_,_,_,ho⟩ := h.two_finite
  exact h.inf_shared ho

theorem middle_iff : f ∈ h.middle ↔ h.Z * f = h.z₁ • f := by
  change h.Zdiff * f = 0 ↔ _
  rw [Zdiff,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero]

theorem middle_T : h.T ∈ h.middle :=
  h.middle_iff.mpr (h.ZT.trans (by rw [h.z_values]))

theorem middle_mul (hf : f ∈ h.middle) (g : h.W) : g * f ∈ h.middle := by
  rw [h.middle_iff,mul_left_comm,h.middle_iff.mp hf,mul_smul_comm]

theorem middle_rel : h.rel ≤ h.middle := by
  intro f hf
  obtain ⟨a,b,rfl⟩ := h.expand_rel h.omega_ne hf
  exact add_mem (smul_mem _ _ (h.middle_iff.mpr h.Zω)) (smul_mem _ _ h.middle_T)

theorem middle_lower : 4 ≤ finrank F₃ h.middle := by
  have he : h.rel < h.middle ⊓ h.bot.ker := by
    refine lt_of_le_of_ne (le_inf h.middle_rel inf_le_left) ?_
    intro hh
    have hu : h.beta ∈ h.rel := hh.ge ⟨h.middle_iff.mpr h.Zbeta,h.bot_beta⟩
    exact h.C₁_ne (h.top_beta.symm.trans hu.2)
  have ht : h.middle ⊓ h.bot.ker < h.middle := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro hh
    obtain ⟨m,_,_,_,hm,_,_⟩ := h.two_finite
    have hu : h.val (h.X m) * h.T ∈ h.middle ⊓ h.bot.ker :=
      hh.ge (h.middle_mul h.middle_T _)
    exact h.shift_ne hm ((h.tau_bot _).trans hu.2)
  have hh := finrank_lt_finrank_of_lt he
  rw [h.rank_pair.2] at hh
  have hu := finrank_lt_finrank_of_lt ht
  omega

theorem split_dimensions : finrank F₃ h.side = 2 ∧ finrank F₃ h.middle = 5 := by
  have hh : finrank F₃ h.side + finrank F₃ h.middle = 7 :=
    (scale h.Zdiff).finrank_range_add_finrank_ker.trans h.dim
  have hu := h.middle_lower
  have ht := h.side_possible
  omega

def high : h.W →ₗ[F₃] V F₃ := h.top + h.z₁ • h.bot

theorem high_apply (f : h.W) : h.high f = h.top f + h.z₁ • h.bot f := rfl

theorem high_left (z : V F₃) : h.high (h.leftIn z) = z := by
  rw [h.high_apply,h.left_top,h.left_bot,smul_zero,add_zero]

theorem high_T : h.high h.T = 0 := by
  rw [h.high_apply,h.top_T,h.bot_T,smul_zero,add_zero]

theorem side_read (hz : z ∈ h.plane) :
    h.bot (h.Zdiff * h.leftIn z) = z ∧ h.high (h.Zdiff * h.leftIn z) = 0 := by
  have he := h.C_left_top z
  rw [h.kills_plane hz,zero_smul,add_zero] at he
  have hh : h.bot (h.Z * h.leftIn z) = z := h.plane_section hz
  rw [Zdiff,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,h.left_bot,smul_zero,sub_zero,hh,
    map_sub,map_smul,h.high_left,h.high_apply,he,hh,zero_add,sub_self]
  exact ⟨rfl,rfl⟩

theorem side_map : h.side.map h.bot = h.plane := by
  refine le_antisymm (by rintro _ ⟨f,_,rfl⟩;exact LinearMap.mem_range_self _ _) (fun z hz => ?_)
  exact ⟨_,LinearMap.mem_range_self _ _,(h.side_read hz).1⟩

theorem side_ker : h.side ⊓ h.bot.ker = ⊥ := by
  have he := dim_map h.bot h.side
  rw [h.side_map,h.rank_pair.1,h.split_dimensions.1] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem side_high (hf : f ∈ h.side) : h.high f = 0 := by
  have hz : h.bot f ∈ h.plane := LinearMap.mem_range_self _ _
  obtain ⟨he,hh⟩ := h.side_read hz
  have hu : f - h.Zdiff * h.leftIn (h.bot f) ∈ h.side ⊓ h.bot.ker :=
    ⟨sub_mem hf (LinearMap.mem_range_self _ _),LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  rw [h.side_ker,Submodule.mem_bot,sub_eq_zero] at hu
  exact (congrArg h.high hu).trans hh

def clip : h.W := fun i => if h.Zdiff i = 0 then 1 else 0

theorem clip_in : h.clip ∈ h.middle := by
  change h.Zdiff * h.clip = 0
  ext i
  rw [Pi.mul_apply,Pi.zero_apply,clip]
  split <;> simp_all

theorem clipped (f : h.W) : h.clip * f ∈ h.middle := by
  rw [mul_comm]
  exact h.middle_mul h.clip_in _

theorem clip_diff (f : h.W) : f - h.clip * f ∈ h.side := by
  refine ⟨fun i => f i / h.Zdiff i,?_⟩
  ext i
  change h.Zdiff i * (f i / h.Zdiff i) = _
  rw [Pi.sub_apply,Pi.mul_apply,clip]
  split
  next he => rw [he,zero_mul,one_mul,sub_self]
  next he => rw [mul_div_cancel₀ _ he,zero_mul,sub_zero]

theorem clip_high (f : h.W) : h.high (h.clip * f) = h.high f := by
  have he := h.side_high (h.clip_diff f)
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

theorem middle_high : h.middle.map h.high = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  exact ⟨_,h.clipped (h.leftIn z),by rw [h.clip_high,h.high_left]⟩

theorem middle_joint (hf : f ∈ h.middle) (hb : h.bot f = 0) :
    h.high f = (h.C' ⬝ᵥ h.high f) • h.C₁ := by
  rw [h.high_apply,hb,smul_zero,add_zero]
  exact h.joint_top hb (by rw [h.middle_iff.mp hf,map_smul,hb,smul_zero])

theorem high_rel : h.rel = h.middle ⊓ h.high.ker := by
  refine Submodule.eq_of_le_of_finrank_le (le_inf h.middle_rel ?_) ?_
  · intro f hf
    have hu : h.bot f = 0 := hf.1
    have hv : h.top f = 0 := hf.2
    exact LinearMap.mem_ker.mpr (by rw [h.high_apply,hu,hv,smul_zero,add_zero])
  have he := dim_map h.high h.middle
  rw [h.middle_high,finrank_top,dimV,h.split_dimensions.2] at he
  rw [h.rank_pair.2]
  exact Nat.le_of_eq (Nat.add_left_cancel (show 3 + _ = 3 + 2 from he))

abbrev incline (m : Axis) :=
  (h.leading (h.X m) + h.z₁ * h.coeff (h.X m)) / h.coeff (h.X m)

theorem incline_eq (hm : h.finite m) :
    h.incline m * h.coeff (h.X m) = h.leading (h.X m) + h.z₁ * h.coeff (h.X m) :=
  div_mul_cancel₀ _ hm.2

theorem finite_adjusted (hm : h.finite m) :
    h.high (h.val (h.X m) * h.T) = h.incline m • h.shift (h.X m) := by
  obtain ⟨k,_,he⟩ := h.tail (h.finite_ord hm)
  rw [h.high_apply,←h.Zeta_top,←h.tau_bot,shift,he,dy_project,dy_project]
  change h.leading _ • k + h.z₁ • h.coeff _ • k = _ • h.coeff _ • k
  rw [←mul_smul,←add_smul,←mul_smul,h.incline_eq hm]

theorem incline_ne (hm : h.finite m) : h.incline m ≠ 0 := by
  intro he
  have hh : h.val (h.X m) * h.T ∈ h.rel := by
    rw [h.high_rel]
    exact ⟨h.middle_mul h.middle_T _,LinearMap.mem_ker.mpr
      (by rw [h.finite_adjusted hm,he,zero_smul])⟩
  exact h.shift_ne hm ((h.tau_bot _).trans hh.1)

theorem adj_dy (hm : h.finite m) {Y : M F₃} (hy : Y = dy z (h.proj m)) :
    Y *ᵥ h.u + h.z₁ • Y *ᵥ h.v = h.incline m • Y *ᵥ h.v := by
  rw [hy,dy_project,dy_project]
  change h.leading _ • z + h.z₁ • h.coeff _ • z = _ • h.coeff _ • z
  rw [←mul_smul,←add_smul,←mul_smul,h.incline_eq hm]

theorem middle_expansion (hf : f ∈ h.middle) (hb : h.bot f = 0) :
    ∃ a b c : F₃, f = a • h.T + (b • h.beta + c • h.omega₁) := by
  let a := f h.pivot / h.T h.pivot
  let g := f - a • h.T
  have he : g ∈ h.middle := sub_mem hf (smul_mem _ _ h.middle_T)
  have hg : h.bot g = 0 := by unfold g;rw [map_sub,map_smul,h.bot_T,hb,smul_zero,sub_zero]
  have hp : g h.pivot = 0 := by
    unfold g a
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h.T_live,sub_self]
  obtain ⟨c,hc⟩ := h.joint_expansion hg
    (by rw [h.middle_iff.mp he,map_smul,hg,smul_zero]) hp
  exact ⟨a,_,c,sub_eq_iff_eq_add'.mp hc⟩

theorem inf_middle (ho : h.infinite o) (hf : f ∈ h.middle) (hb : h.bot f = 0) :
    h.bot (h.val (h.X o) * f) = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h.middle_expansion hf hb
  have hh : h.point (h.val (h.X o)) = 0 := h.inf_pin ho
  have he : h.bot (h.val (h.X o) * h.T) = 0 :=
    (h.tau_bot _).symm.trans (h.inf_shift ho)
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,map_add,map_add,
    map_smul,map_smul,map_smul,h.beta_point,hh,map_zero,he,smul_zero,smul_zero,
    sub_zero,smul_zero,zero_add,zero_add]
  rw [point] at hh
  rw [hh,smul_zero]

abbrev mix (o : Axis) (a b c : F₃) :=
  a • (1 : h.W) + b • h.Y + c • h.val (h.X o)

theorem mix_middle (ho : h.infinite o) (hf : f ∈ h.middle) (hb : h.bot f = 0)
    (a b c : F₃) : h.bot (h.mix o a b c * f) = 0 := by
  rw [mix,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,map_add,map_add,
    map_smul,map_smul,map_smul,hb,h.Y_closed hb,h.inf_middle ho hf hb,smul_zero,
    smul_zero,smul_zero,add_zero,add_zero]

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev ask (X : M F₃) (w : V F₃) :=
  (w ᵥ* X) ⬝ᵥ h.u + h.z₁ * ((w ᵥ* X) ⬝ᵥ h.v)
abbrev tax (X : M F₃) (z w : V F₃) :=
  (h.pure₁ X * h.read w z h.g) • h.U + (h.pure₂ X * h.read w z h.l) • h.V₁
abbrev peak (X : M F₃) := X *ᵥ h.u + h.z₁ • X *ᵥ h.v
abbrev fullIn (z w : V F₃) := h.enter w z + h.pivotCost z w • h.T

theorem peak_drive (X : M F₃) (w : I → F₃) :
    h.peak (h.drive X w) = h.high (fun i => h.f X i * w i) +
      ((h.pure₁ X * w h.g) • h.U + (h.pure₂ X * w h.l) • h.V₁) := by
  rw [peak,h.drive_top,h.drive_bot,h.high_apply,h.D_eq,smul_add,neg_smul,smul_neg,
    smul_comm h.z₁ (h.pureF _ * _)]
  abel

theorem peak_core (X : M F₃) (z w : V F₃) :
    h.peak (h.M₀ X (dy z w)) = h.ask X w • z -
      (h.high (h.val X * h.enter w z) + h.tax X z w) := by
  rw [h.drive_main,show h.peak (dy z (w ᵥ* X) - h.drive X (h.read w z)) =
    h.peak (dy z (w ᵥ* X)) - h.peak (h.drive X (h.read w z)) by
      rw [peak,peak,peak,sub_mulVec,sub_mulVec,smul_sub];abel]
  rw [h.peak_drive,h.enter_val,peak,dy_project,dy_project,ask,add_smul,mul_smul h.z₁]

theorem peak_Zeta (X : M F₃) : h.peak (h.Zeta X) = h.high (h.val X * h.T) := by
  rw [peak,h.Zeta_top,h.tau_bot,h.high_apply]

theorem peak_M (m : Axis) (z w : V F₃) :
    h.peak (h.M₀ (h.X m) (dy z w)) =
      h.peak (h.eval m z w) + h.pivotCost z w • h.high (h.val (h.X m) * h.T) := by
  rw [Corner.M₀,h.base.residual,dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  change h.peak (h.eval m z w + h.pivotCost z w • h.Zeta (h.X m)) = _
  rw [← h.peak_Zeta,peak,peak,peak,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,smul_add,smul_add,
    smul_comm h.z₁ (h.pivotCost _ _)]
  abel

theorem high_X (m : Axis) (z w : V F₃) :
    h.high (h.val (h.X m) * h.fullIn z w) =
      h.ask (h.X m) w • z - h.peak (h.eval m z w) - h.tax (h.X m) z w := by
  have he := h.peak_M m z w
  rw [h.peak_core] at he
  rw [fullIn,mul_add,mul_smul_comm,map_add,map_smul]
  rw [show h.peak (h.eval m z w) = _ from (eq_sub_of_add_eq he.symm)]
  abel

theorem finite_peak (hm : h.finite m) (z w : V F₃) :
    h.peak (h.eval m z w) = h.incline m • h.readBot m z w := by
  obtain ⟨_,he⟩ := h.ord_eval (h.finite_ord hm) z w
  exact h.adj_dy hm he

theorem finite_peak_core (hm : h.finite m) (z w : V F₃) :
    h.peak (h.M₀ (h.X m) (dy z w)) = h.incline m • h.compBottom (h.X m) z w := by
  obtain ⟨_,he⟩ := h.ord_comp (h.finite_ord hm) z w
  exact h.adj_dy hm he

theorem high_full (z w : V F₃) : h.high (h.fullIn z w) = (w ⬝ᵥ h.p) • z := by
  rw [fullIn,map_add,map_smul,h.high_T,smul_zero,add_zero,h.high_apply,(h.projected_A w z).1,
    (h.projected_A w z).2,smul_zero,add_zero]

theorem high_Y (z w : V F₃) : h.high (h.Y * h.fullIn z w) =
    (w ⬝ᵥ h.q) • z - (h.read w z h.g • h.U + h.read w z h.l • h.V₁) := by
  rw [fullIn,mul_add,mul_smul_comm,map_add,map_smul,h.high_apply,h.high_apply,
    h.B_bot_T,h.T_first.1,(h.projected_B w z).2,smul_zero,zero_add,smul_zero,
    add_zero,add_zero]
  exact eq_sub_of_add_eq (h.projected_B w z).1

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

def rho : h.W →ₗ[F₃] F₃ := (form h.delta).comp h.high

theorem rho_eq (f : h.W) : h.rho f = h.delta ⬝ᵥ h.high f := rfl

theorem rho_full (z w : V F₃) : h.rho (h.fullIn z w) = (w ⬝ᵥ h.p) * (h.delta ⬝ᵥ z) := by
  rw [h.rho_eq,h.high_full,dotProduct_smul,smul_eq_mul]

theorem rho_Y (z w : V F₃) : h.rho (h.Y * h.fullIn z w) = (w ⬝ᵥ h.q) * (h.delta ⬝ᵥ z) := by
  rw [h.rho_eq,h.high_Y,dotProduct_sub,dotProduct_smul,dotProduct_add,dotProduct_smul,
    h.delta_U,dotProduct_smul,h.delta_V,smul_zero,smul_zero,add_zero,sub_zero,smul_eq_mul]

theorem rho_X (hm : h.ordinary m) (z w : V F₃) :
    h.rho (h.val (h.X m) * h.fullIn z w) = h.ask (h.X m) w * (h.delta ⬝ᵥ z) := by
  rw [h.rho_eq,h.high_X,dotProduct_sub,dotProduct_sub,dotProduct_smul,peak,dotProduct_add,
    dotProduct_smul,h.ordinary_delta hm,h.ordinary_delta hm,smul_zero,add_zero,tax,dotProduct_add,
    dotProduct_smul,h.delta_U,dotProduct_smul,h.delta_V,smul_zero,smul_zero,add_zero,
    sub_zero,sub_zero,smul_eq_mul]

theorem rho_clip (f g : h.W) : h.rho (g * (h.clip * f)) = h.rho (g * f) := by
  rw [mul_left_comm,h.rho_eq,h.clip_high,h.rho_eq]

theorem ask_k (X : M F₃) : h.ask X h.κ = h.leading X + h.z₁ * h.coeff X := rfl

theorem finite_ask (hm : h.finite m) :
    h.ask (h.X m) h.κ = h.incline m * h.coeff (h.X m) :=
  h.incline_eq hm |>.symm

theorem inf_ask (ho : h.infinite o) : h.ask (h.X o) h.κ = h.leading (h.X o) := by
  rw [h.ask_k,ho.2,mul_zero,add_zero]

def five : V F₃ × F₃ × F₃ →ₗ[F₃] h.W where
  toFun x := h.clip * (h.fullIn x.1 h.r + x.2.1 • h.fullIn h.C₁ h.t + x.2.2 • h.fullIn h.C₁ h.κ)
  map_add' x y := by
    have hh : h.fullIn (x.1 + y.1) h.r = h.fullIn x.1 h.r + h.fullIn y.1 h.r := by
      rw [fullIn,fullIn,fullIn,pivotCost,dotProduct_add,add_smul,map_add,add_add_add_comm]
    simp only [Prod.fst_add,Prod.snd_add,hh,add_smul,mul_add]
    abel
  map_smul' a x := by
    have hh : h.fullIn (a • x.1) h.r = a • h.fullIn x.1 h.r := by
      rw [fullIn,fullIn,pivotCost,dotProduct_smul,smul_assoc,map_smul,smul_add]
    simp only [Prod.smul_fst,Prod.smul_snd,hh,smul_assoc,←smul_add,mul_smul_comm,RingHom.id_apply]

theorem five_eq (z : V F₃) (a b : F₃) :
    h.five (z,a,b) =
      h.clip * (h.fullIn z h.r + a • h.fullIn h.C₁ h.t + b • h.fullIn h.C₁ h.κ) := rfl

theorem five_high (z : V F₃) (a b : F₃) : h.high (h.five (z,a,b)) = z := by
  rw [h.five_eq,h.clip_high,map_add,map_add,map_smul,map_smul,h.high_full,h.high_full,
    h.high_full,h.rp,h.tp,h.kp,one_smul,zero_smul,smul_zero,smul_zero,add_zero,add_zero]

theorem five_Y (z : V F₃) (a b : F₃) : h.rho (h.Y * h.five (z,a,b)) = a := by
  rw [h.five_eq,h.rho_clip,mul_add,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_add,map_smul,
    map_smul,h.rho_Y,h.rho_Y,h.rho_Y,h.rq,h.tq,h.kq,h.delta_C,zero_mul,zero_mul,
    one_mul,smul_zero,zero_add,add_zero,smul_eq_mul,mul_one]

theorem five_injective : Function.Injective h.five := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨z,a,b⟩ hh
  have hz : z = 0 := by rw [← h.five_high z a b,hh,map_zero]
  have ha : a = 0 := by rw [← h.five_Y z a b,hh,mul_zero,map_zero]
  have hb : b = 0 := by
    obtain ⟨_,_,o,_,_,_,ho⟩ := h.two_finite
    have hu : h.rho (h.val (h.X o) * h.five (z,a,b)) = 0 := by rw [hh,mul_zero,map_zero]
    rw [h.five_eq,h.rho_clip,mul_add,mul_add,mul_smul_comm,mul_smul_comm,map_add,map_add,
      map_smul,map_smul,h.rho_X ho.1,h.rho_X ho.1,h.rho_X ho.1,h.inf_ask ho,hz,ha,dotProduct_zero,
      h.delta_C,mul_zero,zero_smul,add_zero,zero_add,mul_one,smul_eq_mul] at hu
    exact (mul_eq_zero.mp hu).resolve_right (h.inf_lead ho)
  rw [hz,ha,hb]
  rfl

theorem five_span : h.five.range = h.middle := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨⟨z,a,b⟩,rfl⟩
    rw [h.five_eq]
    exact h.clipped _
  rw [LinearMap.finrank_range_of_inj h.five_injective,h.split_dimensions.2,finrank_prod,
    finrank_prod,dimV,finrank_self]

theorem five_test (f : h.W →ₗ[F₃] F₃)
    (hc : ∀ g, f (h.clip * g) = f g) (ht : ∀ z w, f (h.fullIn z w) = 0)
    (g : h.W) : f g = 0 := by
  obtain ⟨⟨z,a,b⟩,he⟩ := h.five_span.ge (h.clipped g)
  rw [←hc,←he,h.five_eq,hc,map_add,map_add,map_smul,map_smul,ht,ht,ht,
    smul_zero,smul_zero,add_zero,add_zero]

end

section

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}

abbrev refund (m : Axis) :=
  h.ask (h.X m) h.t - h.incline m * h.level (h.X m)
abbrev reclaim (m : Axis) :=
  h.ask (h.X m) h.r - h.incline m * h.eff (h.X m)

theorem refund_tax (hm : h.finite m) (hz : h.delta ⬝ᵥ z = 0) :
    h.tax (h.X m) z h.t = h.refund m • z := by
  have he := h.finite_peak_core hm z h.t
  rw [h.peak_core,h.M_t,hz,zero_smul,sub_zero] at he
  have hh : h.enter h.t z = 0 := by rw [←show h.rightIn z = h.enter _ _ from rfl,
    h.right_eq,hz,zero_smul]
  rw [hh,mul_zero,map_zero,zero_add] at he
  rw [refund,sub_smul,mul_smul,←he,sub_sub_cancel]

theorem refund_one (hm : h.finite m) : h.pure₁ (h.X m) = h.refund m := by
  have he := h.refund_tax hm h.delta_U
  change (h.pure₁ _ * (h.T₁ ⬝ᵥ h.U)) • h.U + (h.pure₂ _ * (h.T₂ ⬝ᵥ h.U)) • h.V₁ = _ at he
  rw [h.T₁_U,h.T₂_U,mul_zero,zero_smul,add_zero,mul_one] at he
  refine smul_left_injective F₃ (show h.U ≠ 0 from ?_) he
  intro ht
  have hh := h.T₁_U
  rw [ht,dotProduct_zero] at hh
  exact zero_ne_one hh

theorem refund_two (hm : h.finite m) : h.pure₂ (h.X m) = h.refund m := by
  have he := h.refund_tax hm h.delta_V
  change (h.pure₁ _ * (h.T₁ ⬝ᵥ h.V₁)) • h.U + (h.pure₂ _ * (h.T₂ ⬝ᵥ h.V₁)) • h.V₁ = _ at he
  rw [h.T₁_V,h.T₂_V,mul_zero,zero_smul,zero_add,mul_one] at he
  refine smul_left_injective F₃ (show h.V₁ ≠ 0 from ?_) he
  intro ht
  have hh := h.T₂_V
  rw [ht,dotProduct_zero] at hh
  exact zero_ne_one hh

theorem paid (hm : h.finite m) (z w : V F₃) :
    h.tax (h.X m) z w =
      h.refund m • (h.read w z h.g • h.U + h.read w z h.l • h.V₁) := by
  rw [tax,h.refund_one hm,h.refund_two hm,mul_smul,mul_smul,smul_add]

theorem ask_row (X : M F₃) (w : V F₃) :
    h.ask X w = (w ⬝ᵥ h.p) * h.ask X h.r + (w ⬝ᵥ h.q) * h.ask X h.t +
      (w ⬝ᵥ h.stem) * h.ask X h.κ := by
  conv_lhs => rw [h.row_split w]
  simp only [ask,add_vecMul,smul_vecMul,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem finite_row (hm : h.finite m) (w : V F₃) :
    h.ask (h.X m) w - h.refund m * (w ⬝ᵥ h.q) - h.reclaim m * (w ⬝ᵥ h.p) =
      h.incline m * h.displayed (h.X m) w := by
  rw [h.ask_row,h.finite_ask hm,refund,reclaim,displayed]
  ring

def reduced (m : Axis) : h.W :=
  (h.incline m)⁻¹ • (h.val (h.X m) - h.refund m • h.Y - h.reclaim m • (1 : h.W))

theorem reduced_eq (hm : h.finite m) :
    h.incline m • h.reduced m =
      h.val (h.X m) - h.refund m • h.Y - h.reclaim m • (1 : h.W) := by
  rw [reduced,smul_inv_smul₀ (h.incline_ne hm)]

theorem reduced_high (hm : h.finite m) (z w : V F₃) :
    h.high (h.reduced m * h.fullIn z w) =
      h.displayed (h.X m) w • z - h.readBot m z w := by
  apply smul_right_injective (V F₃) (h.incline_ne hm)
  dsimp only
  rw [← map_smul,← smul_mul_assoc,h.reduced_eq hm,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
    one_mul,map_sub,map_sub,map_smul,map_smul,h.high_X,h.high_Y,h.high_full,h.finite_peak hm,
    h.paid hm,smul_sub,smul_sub,←mul_smul (h.incline m),←h.finite_row hm,
    sub_smul (h.ask _ _ - _) (h.reclaim _ * _),sub_smul (h.ask _ _) (h.refund _ * _),
    mul_smul (h.refund m) (w ⬝ᵥ h.q),mul_smul (h.reclaim m) (w ⬝ᵥ h.p)]
  abel

end

variable {I : Type} [Fintype I] (h : Tri I) {i j : I} {m n o : Axis}
    {D₀ X J₀ : M F₃} {x y z u v w : V F₃} {α β γ δ : F₃}
    {f g b d e l : h.W}

theorem reduced_plane (hm : h.finite m) (f : h.W) :
    h.C' ⬝ᵥ h.high (h.reduced m * f) = 0 := by
  let L := (form h.C').comp (h.high.comp (scale (h.reduced m)))
  change L f = 0
  refine h.five_test L ?_ ?_ f
  · intro g
    change h.C' ⬝ᵥ h.high (h.reduced m * (h.clip * g)) = _
    rw [mul_left_comm,h.clip_high]
    rfl
  intro z w
  change h.C' ⬝ᵥ h.high (h.reduced m * h.fullIn z w) = _
  rw [h.reduced_high hm,dotProduct_sub,dotProduct_smul,h.display,smul_eq_mul,sub_self]

theorem reduced_rho (hm : h.finite m) (z w : V F₃) :
    h.rho (h.reduced m * h.fullIn z w) =
      h.displayed (h.X m) w * (h.delta ⬝ᵥ z) := by
  have he : h.delta ⬝ᵥ h.readBot m z w = 0 :=
    h.ordinary_delta (h.finite_ord hm) z w _
  rw [h.rho_eq,h.reduced_high hm,dotProduct_sub,dotProduct_smul,he,sub_zero,smul_eq_mul]

theorem mix_rho (ho : h.infinite o) (a b c : F₃) (z w : V F₃) :
    h.rho (h.mix o a b c * h.fullIn z w) =
      (a * (w ⬝ᵥ h.p) + b * (w ⬝ᵥ h.q) + c * h.ask (h.X o) w) * (h.delta ⬝ᵥ z) := by
  rw [mix,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,map_add,map_add,
    map_smul,map_smul,map_smul,h.rho_full,h.rho_Y,h.rho_X ho.1,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem display_mix (ho : h.infinite o) (m : Axis) :
    ∃ a b c : F₃, ∀ w : V F₃, h.displayed (h.X m) w =
      a * (w ⬝ᵥ h.p) + b * (w ⬝ᵥ h.q) + c * h.ask (h.X o) w := by
  let c := h.coeff (h.X m) / h.leading (h.X o)
  have hc : c * h.leading (h.X o) = h.coeff (h.X m) := div_mul_cancel₀ _ (h.inf_lead ho)
  refine ⟨h.eff (h.X m) - c * h.ask (h.X o) h.r,
    h.level (h.X m) - c * h.ask (h.X o) h.t,c,fun w => ?_⟩
  rw [h.ask_row _ w,h.inf_ask ho,displayed,←hc]
  ring

theorem rho_match (hm : h.finite m) (ho : h.infinite o) :
    ∃ a b c : F₃, ∀ f : h.W, h.rho (h.reduced m * f) = h.rho (h.mix o a b c * f) := by
  obtain ⟨a,b,c,hc⟩ := h.display_mix ho m
  refine ⟨a,b,c,fun f => ?_⟩
  let L := (h.rho.comp (scale (h.reduced m))) - (h.rho.comp (scale (h.mix o a b c)))
  apply sub_eq_zero.mp
  change L f = 0
  refine h.five_test L ?_ ?_ f
  · intro g
    change h.rho (h.reduced m * (h.clip * g)) - h.rho (h.mix o a b c * (h.clip * g)) = _
    rw [h.rho_clip,h.rho_clip]
    rfl
  intro z w
  change h.rho (h.reduced m * h.fullIn z w) - h.rho (h.mix o a b c * h.fullIn z w) = _
  rw [h.reduced_rho hm,h.mix_rho ho,hc,sub_self]

abbrev unitAt (i : h.mixed) : h.W := Pi.single i 1

def screen : h.W := fun i =>
  if h.C' ⬝ᵥ h.high (h.unitAt i) = 0 then h.clip i else 0

theorem unit_mul (i : h.mixed) (g : h.W) : g * h.unitAt i = g i • h.unitAt i := by
  ext j
  rw [Pi.mul_apply,Pi.smul_apply,unitAt,Pi.single_apply,smul_eq_mul]
  split
  next he => rw [he]
  next => rw [mul_zero,mul_zero]

theorem screen_stable : h.clip * h.screen = h.screen := by
  ext i
  rw [Pi.mul_apply,screen]
  split
  · rw [clip]
    split <;> simp
  rw [mul_zero]

theorem screen_in : h.screen ∈ h.middle := h.screen_stable ▸ h.clipped _

theorem screen_unit (i : h.mixed) :
    h.C' ⬝ᵥ h.high (h.screen * h.unitAt i) = 0 := by
  rw [h.unit_mul,map_smul,dotProduct_smul,screen]
  split
  next he => rw [he,smul_zero]
  next => rw [zero_smul]

theorem screen_plane (f : h.W) : h.C' ⬝ᵥ h.high (h.screen * f) = 0 := by
  have hh : ∑ i, f i • h.unitAt i = f := by
    ext j
    rw [Finset.sum_apply]
    simp [unitAt,Pi.single_apply]
  conv_lhs => rw [← hh]
  rw [Finset.mul_sum,map_sum,dotProduct_sum]
  exact sum_eq_zero fun i _ => by rw [mul_smul_comm,map_smul,dotProduct_smul,h.screen_unit,smul_zero]

theorem screen_reduced (hm : h.finite m) :
    h.screen * h.reduced m = h.clip * h.reduced m := by
  ext i
  rw [Pi.mul_apply,Pi.mul_apply,screen]
  split
  · rfl
  next he =>
    have hh := h.reduced_plane hm (h.unitAt i)
    rw [h.unit_mul,map_smul,dotProduct_smul,smul_eq_mul] at hh
    rw [(mul_eq_zero.mp hh).resolve_right he,mul_zero,mul_zero]

def screenBot : h.W →ₗ[F₃] V F₃ := h.bot.comp (scale h.screen)

theorem screen_eq (f : h.W) : h.screenBot f = h.bot (h.screen * f) := rfl

theorem screen_middle (f : h.W) : h.screen * f ∈ h.middle := by
  rw [mul_comm]
  exact h.middle_mul h.screen_in _

theorem screen_zero (hf : h.screenBot f = 0) : h.high (h.screen * f) = 0 := by
  have he := h.middle_joint (h.screen_middle f) hf
  rw [h.screen_plane,zero_smul] at he
  exact he

theorem screen_high (hm : h.finite m) (f : h.W) :
    h.high (h.reduced m * (h.screen * f)) = h.high (h.reduced m * f) := by
  rw [mul_left_comm,←mul_assoc,h.screen_reduced hm,mul_assoc,h.clip_high]

theorem screen_mix (ho : h.infinite o) (hf : h.screenBot f = 0)
    (a b c : F₃) : h.screenBot (h.mix o a b c * f) = 0 := by
  rw [h.screen_eq,mul_left_comm]
  exact h.mix_middle ho (h.screen_middle f) hf _ _ _

theorem screen_rho (hm : h.finite m) (hf : h.screenBot f = 0) :
    h.rho (h.reduced m * f) = 0 := by
  obtain ⟨_,_,o,_,_,_,ho⟩ := h.two_finite
  obtain ⟨a,b,c,he⟩ := h.rho_match hm ho
  have hh : h.rho (h.reduced m * (h.screen * f)) = 0 := by
    rw [he,mul_left_comm,h.rho_eq,h.screen_zero (h.screen_mix ho hf a b c),dotProduct_zero]
  rwa [h.rho_eq,h.screen_high hm,← h.rho_eq] at hh

def pairRho (m n : Axis) : h.W →ₗ[F₃] F₃ × F₃ :=
  (h.rho.comp (scale (h.reduced m))).prod (h.rho.comp (scale (h.reduced n)))

theorem pairRho_apply (m n : Axis) (f : h.W) :
    h.pairRho m n f = (h.rho (h.reduced m * f),h.rho (h.reduced n * f)) := rfl

theorem pair_surj (hm : h.finite m) (hn : h.finite n) (he : m ≠ n) :
    Function.Surjective (h.pairRho m n) := by
  rintro ⟨a,b⟩
  let u := h.displayed (h.X m) (h.slash n)
  let v := h.displayed (h.X n) (h.slash m)
  refine ⟨(a / u) • h.fullIn h.C₁ (h.slash n) + (b / v) • h.fullIn h.C₁ (h.slash m),?_⟩
  rw [map_add,map_smul,map_smul,h.pairRho_apply,h.pairRho_apply,h.reduced_rho hm,h.reduced_rho hm,
    h.reduced_rho hn,h.reduced_rho hn,h.delta_C,h.display_self hm,h.display_self hn]
  ext
  · simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one,mul_zero,add_zero]
    exact div_mul_cancel₀ _ (h.display_other hm hn he)
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,zero_add]
  exact div_mul_cancel₀ _ (h.display_other hn hm he.symm)

theorem screen_bound : finrank F₃ h.screenBot.range ≤ 2 := by
  rw [← h.rank_pair.1]
  apply finrank_mono
  rintro _ ⟨f,rfl⟩
  exact LinearMap.mem_range_self h.bot (h.screen * f)

theorem screen_ker (hm : h.finite m) (hn : h.finite n) (he : m ≠ n) :
    h.screenBot.ker = (h.pairRho m n).ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro f hf
    apply LinearMap.mem_ker.mpr
    rw [h.pairRho_apply,h.screen_rho hm hf,h.screen_rho hn hf]
    rfl
  have hh := (h.pairRho m n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (h.pair_surj hm hn he),finrank_top,finrank_prod,
    finrank_self,h.dim] at hh
  have ht := h.screenBot.finrank_range_add_finrank_ker
  rw [h.dim] at ht
  have hu := h.screen_bound
  omega

theorem screen_zero_of (hm : h.finite m) (hn : h.finite n) (he : m ≠ n)
    (hf : h.rho (h.reduced m * f) = 0) (hg : h.rho (h.reduced n * f) = 0) :
    h.screenBot f = 0 := by
  rw [← LinearMap.mem_ker,h.screen_ker hm hn he,LinearMap.mem_ker,h.pairRho_apply,hf,hg]
  rfl

theorem screen_stable_reduced (hm : h.finite m) (hf : h.screenBot f = 0) :
    h.screenBot (h.reduced m * f) = 0 := by
  obtain ⟨i,j,o,hs,hi,hj,ho⟩ := h.two_finite
  obtain ⟨a,b,c,hc⟩ := h.rho_match hm ho
  have hh (r : Axis) (hr : h.finite r) : h.rho (h.reduced r * (h.reduced m * f)) = 0 := by
    rw [mul_left_comm,hc,mul_left_comm]
    exact h.screen_rho hr (h.screen_mix ho hf a b c)
  exact h.screen_zero_of hi hj hs.ij (hh i hi) (hh j hj)

theorem read_zero (hm : h.finite m) (hn : h.finite n) (he : m ≠ n)
    (hw : h.displayed (h.X m) w = 0) (hw' : h.displayed (h.X n) w = 0)
    (z : V F₃) : h.readBot m z w = 0 := by
  have hv : h.screenBot (h.fullIn z w) = 0 :=
    h.screen_zero_of hm hn he (by rw [h.reduced_rho hm,hw,zero_mul])
      (by rw [h.reduced_rho hn,hw',zero_mul])
  have ht := h.screen_zero (h.screen_stable_reduced hm hv)
  rw [mul_left_comm,h.screen_high hm,h.reduced_high hm,hw,zero_smul,zero_sub,neg_eq_zero] at ht
  exact ht

include h in
theorem impossible : False := by
  obtain ⟨m,n,_,hs,hm,hn,_⟩ := h.two_finite
  obtain ⟨w,hw,hw₁,hw₂⟩ := h.joint_cross hm hn hs.ij
  obtain ⟨z,hz⟩ := h.watching m
  have he : h.C' ⬝ᵥ h.readBot n z w = 0 := by rw [h.display,hw₂,zero_mul]
  exact h.force (.inl hm) hz (.inl hn) hs.ij he hw (h.read_zero hm hn hs.ij hw₁ hw₂ z)

end Tri

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem no_wall : NoWall I := by
  intro _ _ _ _ _ h
  obtain ⟨H⟩ := h.triangle
  exact H.impossible

theorem physical9 (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) :
    s.ncard ≤ 9 := physical_reduction no_wall hn h hp ha

end

end Lemmata.MatmulRank23.Ternary.Cp
