module

public import Lemmata.MatmulRank23.Ternary.Fourteen1
public import Lemmata.MatmulRank23.Ternary.NineLabels2

/-!
# The second cut through a ruling (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Cq

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

namespace Ray

theorem perp_group (h : Ray c a b t Q) (hq : q ∈ Q) (hqp : c i *ᵥ q ∈ P)
    (hq0 : q ≠ 0) : perp (hull a (t \ group c Q i)) ≤ byCols P := by
  have he : byRows (normal P) ≤ hull a (t \ group c Q i) := by
    refine rows_le_iff.mpr fun r hr v => ?_
    have ht : dy q r ∈ cut c (byCols Q) i := by
      refine ⟨dy_cols hq _,?_⟩
      change trace (c i * dy q r) = 0
      rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
      exact normal_mem.mp hr _ hqp
    have hv := (h.formula.computes (h.rest i).le ht).right_space
    rw [rPart_dy hq0] at hv
    exact rows_ray.mp hv v
  have hv := perp_hull_le_cols he
  rwa [normal_normal] at hv

theorem direct (h : Ray a b c s P) (hi : i ∈ s) :
    hull b (group a P i) ⊓ hull b (s \ group a P i) = ⊥ := by
  have he : hull b (group a P i) ⊔ hull b (s \ group a P i) = hull b s := by
    rw [hull,hull,hull,← span_union,← Set.image_union,Set.union_sdiff_self,
      Set.union_eq_self_of_subset_left (h.sub i)]
  have hh := finrank_sup_add_finrank_inf_eq (hull b (group a P i)) (hull b (s \ group a P i))
  rw [he] at hh
  have ht := (h.split hi).2.2.1
  unfold width at ht
  apply Submodule.finrank_eq_zero.mp
  omega

theorem visible (h : Ray a b c s P) (hp : p ∈ P) (hp0 : p ≠ 0) (hi : i ∈ s) :
    a i *ᵥ p ≠ 0 := by
  intro hn
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp)
    ((finrank_span_singleton hp0).trans h.line.symm)
  exact hidden_line hn (by rw [he];exact h.scope.ge hi)

theorem cut_full (h : Ray a b c s P) (hi : i ∈ s) (hw : 3 ≤ width b (group a P i))
    (hp : p ∈ P) (hp0 : p ≠ 0) :
    perp (hull b (s \ group a P i)) = byCols (F₃ ∙ (a i *ᵥ p)) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (h.perp_group hp (mem_span_singleton_self _) hp0) ?_
  rw [cols_dim,finrank_span_singleton (h.visible hp hp0 hi)]
  have hh := (h.split hi).2.2.1
  rw [h.full,(h.full_cut hi hw).2.1] at hh
  have := dim_perp_hull b (s \ group a P i)
  omega

theorem across (h : Ray a b c s P) (hi : i ∈ s) (hw : 3 ≤ width b (group a P i))
    (hp : p ∈ P) (hp0 : p ≠ 0) :
    active b (byCols (F₃ ∙ (a i *ᵥ p))) ⊆ (s \ group a P i)ᶜ := by
  rw [← h.cut_full hi hw hp hp0];exact perp_scope _ _

theorem sparse (h : Ray a b c s P) (hi : i ∈ s) (hw : 3 ≤ width b (group a P i))
    (hp : p ∈ P) (hp0 : p ≠ 0) {j : I} :
    (group a P i ∩ group b (F₃ ∙ (a i *ᵥ p)) j).ncard ≤ 1 := by
  refine (Set.ncard_le_one (s := _)).mpr ?_
  rintro k ⟨hk,hk'⟩ l ⟨hl,hl'⟩
  by_contra hkl
  obtain ⟨d,hd⟩ := cell_ratio hk'.1 ((cell_eq hk').le hl')
  have he : b k - d • b l ∈ hull b (s \ group a P i) := by
    rw [← perp_perp (hull b _),h.cut_full hi hw hp hp0]
    exact mem_perp.mpr hd
  have hu : b k - d • b l ∈ hull b (group a P i) :=
    sub_mem (mem_hull _ hk) (smul_mem _ _ (mem_hull _ hl))
  have hz : b k - d • b l = 0 := (h.direct hi).le ⟨hu,he⟩
  exact (h.least.apart h.formula hk.1 ((cell_eq hk).le hl) hkl).2
    (mem_span_singleton.mpr ⟨d,(sub_eq_zero.mp hz).symm⟩)

theorem carries (h : Ray a b c s P) (hi : i ∈ s) (hw : 3 ≤ width b (group a P i))
    (hp : p ∈ P) (hp0 : p ≠ 0) : byCols P ≤ hull c (group a P i) := by
  obtain ⟨v,hv⟩ := dual_vector (h.visible hp hp0 hi)
  refine cols_le_iff.mpr fun u hu w => ?_
  have he := h.formula.inter_product
    (s := s) ((seen_active a (dy_cols hu v)).trans h.scope.le)
    ((seen_active b (dy_cols (mem_span_singleton_self _) w)).trans (h.across hi hw hp hp0))
  rw [dy,dy,vecMulVec_mul_vecMulVec,dotProduct_comm,hv,one_smul] at he
  exact hull_mono c (show s ∩ (s \ group a P i)ᶜ ⊆ group a P i from fun j hj =>
    by_contra fun hn => hj.2 ⟨hj.1,hn⟩) he

abbrev domain (a b : I → M F₃) (s : Set I) (P : Lines F₃) (i : I) :=
  perp (hull b (s \ group a P i))

theorem domain_dim (h : Ray a b c s P) (hi : i ∈ s) :
    finrank F₃ (domain a b s P i) = width b (group a P i) := by
  have hh := (h.split hi).2.2.1
  rw [h.full] at hh
  have := dim_perp_hull b (s \ group a P i)
  unfold domain;omega

theorem domain_product (h : Ray a b c s P) (hy : seen a Y ⊆ s)
    (hz : Z ∈ domain a b s P i) : Y * Z ∈ hull c (group a P i) :=
  hull_mono c (show s ∩ seen b Z ⊆ group a P i from fun _ hj =>
    by_contra fun hn => hj.2 (mem_perp_hull.mp hz _ ⟨hj.1,hn⟩))
    (h.formula.inter_product hy (.refl _))

theorem domain_cols (h : Ray a b c s P) (hp : p ∈ P) (hp0 : p ≠ 0) :
    domain a b s P i ≤ byCols (F₃ ∙ (a i *ᵥ p)) :=
  h.perp_group hp (mem_span_singleton_self _) hp0

theorem extra (h : Ray a b c s P) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hi : i ∈ s) (hy : seen a Y ⊆ s) (he : Y *ᵥ (a i *ᵥ p) ∉ P) :
    width b (group a P i) ≤ readWidth c (perp (byCols P)) (group a P i) := by
  let T := domain a b s P i
  let f := LinearMap.mulLeft F₃ Y
  have hh (X) (hX : X ∈ T) (hY : f X ∈ byCols P) : X = 0 :=
    no_mul_into (h.domain_cols hp hp0 hX) he hY
  have ht : T ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun X hX => hh _ hX.1 ?_
    rw [show f X = 0 from hX.2];exact zero_mem _
  have hf := dim_map f T
  rw [ht,finrank_bot,Nat.add_zero] at hf
  rw [← h.domain_dim hi,← hf]
  refine read_disjoint ?_ ?_
  · rintro _ ⟨X,hX,rfl⟩
    exact h.domain_product hy hX
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨X,hX,rfl⟩,hY⟩
  rw [hh _ hX hY,map_zero];exact zero_mem _

theorem square_group (h : Ray a b c s P) (hp : p ∈ P) (hp0 : p ≠ 0)
    (hi : i ∈ s) (hy : seen a Y ⊆ s) (he : Y *ᵥ (a i *ᵥ p) ∉ P) :
    (group a P i).ncard = 4 ∧ width b (group a P i) = 2 ∧
      readWidth c (perp (byCols P)) (group a P i) = 2 := by
  have ht := h.extra hp hp0 hi hy he
  have hh := (h.split hi).1
  have hm := h.cap hi
  have hs : 0 < (group a P i).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,in_cell (h.scope.ge hi)⟩
  have hw : width b (group a P i) ≤ 2 := by omega
  have hu : 2 * (group a P i).ncard < 3 ^ width b (group a P i) := h.least.ternary_cell h.formula i
  interval_cases heq : width b (group a P i) <;> omega

omit [Fintype I] in
theorem outside_group (h : j ∉ group a P i) : ∀ k ∈ group a P j, k ∉ group a P i :=
  fun _ hk hi => h ((cell_eq hi).ge ((cell_eq hk).le (in_cell (by
    obtain ⟨_,hv⟩ := hk
    by_contra hn
    obtain ⟨X,hx,hX⟩ := ‹_ ∈ active a (byCols P)›
    exact hv ⟨X,⟨hx,by_contra fun hh => hn ⟨_,hx,hh⟩⟩,hX⟩))))

theorem passive (h : Ray a b c s P) (_ht : t ⊆ s)
    (ha : readWidth c (perp (byCols P)) t = 0) : t.ncard ≤ 3 := by
  have he := (read_zero _ _ _).mp ha
  have hl : hull c t ≤ byCols P := by
    rw [← perp_perp (byCols P)]
    exact hull_le.mpr fun _ hi => inactive.mp (he hi)
  exact Residual.col_cap h.formula.cycle.cycle h.count h.line hl

theorem one_square (h : Ray a b c s P) (hi : i ∈ s) (_hj : j ∈ s)
    (hi' : readWidth c (perp (byCols P)) (group a P i) ≥ 2)
    (hj' : readWidth c (perp (byCols P)) (group a P j) ≥ 2)
    (hi4 : (group a P i).ncard ≤ 4) (hj4 : (group a P j).ncard ≤ 4) :
    j ∈ group a P i := by
  by_contra hn
  let t := s \ group a P i
  have hh : group a P j ⊆ t :=
    fun k hk => ⟨h.sub _ hk,outside_group hn k hk⟩
  have hz : readWidth c (perp (byCols P)) (t \ group a P j) = 0 := by
    apply (read_zero _ _ _).mpr
    rintro k hk ⟨Z,hZ,hz⟩
    obtain ⟨W,hW,he,hw⟩ := h.isolate hk.1.1 (by rwa [perp_cols] at hZ)
    have hW' : k ∈ seen c W := ne_of_eq_of_ne (he k (in_cell (h.scope.ge hk.1.1))) hz
    have := read_strict hh (S := perp (byCols P)) (by rwa [perp_cols]) hk.1 hW'
      (fun l hl => by_contra fun hh => outside_group hk.2 l
        (hw ⟨h.sub _ hl,hh⟩) hl)
    have hu := (h.split hi).2.2.2
    rw [h.excess] at hu
    unfold t at *;omega
  have := h.passive (show t \ group a P j ⊆ s from fun _ hk => hk.1.1) hz
  have := Set.ncard_sdiff_add_ncard_of_subset hh
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size
  unfold t at *;omega

/-- All six physical dimensions are used off a tight ruling.
A fourth test adds a dyad
selecting only groups of long rank two, hence just one group. -/
theorem no_extension (h : Ray a b c s P) (hy : seen a Y ⊆ s) : Y ∈ byCols P := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [h.line];decide)
  by_contra hn
  obtain ⟨r,hr,hr0⟩ : ∃ r ∈ normal P, r ᵥ* Y ≠ 0 := by
    by_contra! hsmall
    refine hn (mem_cols.mpr fun k => (normal_normal P).le
      (normal_mem.mpr fun r hr => ?_))
    rw [dotProduct_comm]
    exact congrFun (hsmall r hr) k
  let X := dy p (r ᵥ* Y)
  have he : seen a X ⊆ s := (seen_active a (dy_cols hp _)).trans h.scope.le
  have hh (i : I) (hi : i ∈ seen a X) : Y *ᵥ (a i *ᵥ p) ∉ P := by
    intro hh
    apply hi
    rw [show X = dy p (r ᵥ* Y) from rfl,dy,mul_vecMulVec,trace_vecMulVec,
      dotProduct_comm,← dotProduct_mulVec]
    exact normal_mem.mp hr _ hh
  have hm := finrank_mono (h.formula.gives (X := X) (Set.Subset.refl _)).right_space
  rw [rows_dim,rPart_dim,dy_rank hp0 hr0,← width] at hm
  have := width_le b (seen a X)
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite (seen a X))).mp (by omega)
  obtain ⟨hi4,_,hi'⟩ := h.square_group hp hp0 (he hi) hy (hh _ hi)
  have hu : seen a X ⊆ group a P i := by
    intro j hj
    obtain ⟨hj4,_,hj'⟩ := h.square_group hp hp0 (he hj) hy (hh _ hj)
    exact h.one_square (he hi) (he hj) hi'.ge hj'.ge hi4.le hj4.le
  have := width_mono b hu
  have := (h.square_group hp hp0 (he hi) hy (hh _ hi)).2.1
  omega

theorem physical_eq (h : Ray a b c s P) : hull a sᶜ = byRows (normal P) := by
  apply le_antisymm h.physical
  rw [← perp_cols,← perp_perp (hull a _)]
  refine perp_anti fun Y hy => h.no_extension ?_
  exact fun i hi => not_not.mp (fun hn => hi (mem_perp_hull.mp hy _ hn))

theorem inside (h : Ray a b c s P) : width a sᶜ = 6 := by
  rw [width,h.physical_eq,rows_dim,h.plane]

end Ray

def Vacancy (a b : I → M F₃) (s : Set I) (P : Lines F₃) (r y : V F₃) :=
  ∀ A ∈ byCols (P ⊔ F₃ ∙ y), ∀ B ∈ byRows (F₃ ∙ r), ∀ i ∈ sᶜ,
    trace (a i * A) * trace (b i * B) = 0

def puncture (r y : V F₃) : Family F₃ := (pairing (dy y r)).ker

theorem puncture_mem : X ∈ puncture r y ↔ (X *ᵥ y) ⬝ᵥ r = 0 := by
  change trace (dy y r * X) = 0 ↔ _
  rw [trace_mul_comm,dy,mul_vecMulVec,trace_vecMulVec]

theorem puncture_mul {A : M F₃} (hx : X ∈ byRows (normal P))
    (ha : A ∈ byCols (P ⊔ F₃ ∙ y)) (hm : X ∈ puncture r y) :
    X * A ∈ perp (byRows (F₃ ∙ r)) := by
  rw [perp_rows]
  rw [cols_sup] at ha
  obtain ⟨U,hu,V,hv,rfl⟩ := mem_sup.mp ha
  rw [Matrix.mul_add,perp_cols_mul (by rwa [perp_cols]) hu,zero_add]
  clear ha
  revert V
  change byCols (F₃ ∙ y) ≤ (byCols (normal (F₃ ∙ r))).comap (LinearMap.mulLeft F₃ X)
  refine cols_ray.mpr fun w => ?_
  rw [mem_comap,LinearMap.mulLeft_apply,dy,mul_vecMulVec]
  refine dy_cols (normal_mem.mpr ?_) _
  rintro _ he
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp he
  rw [dotProduct_smul,puncture_mem.mp hm,smul_zero]

theorem puncture_kernel {A : M F₃} (hx : X ∈ byRows (normal P))
    (ha : A ∈ byCols (P ⊔ F₃ ∙ y)) (hm : X ∉ puncture r y)
    (hu : X * A ∈ perp (byRows (F₃ ∙ r))) : A ∈ byCols P := by
  rw [perp_rows] at hu
  refine mem_cols.mpr fun j => ?_
  obtain ⟨p,hp,U,hU,he⟩ := mem_sup.mp (mem_cols.mp ha j)
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hU
  have hh : X *ᵥ p = 0 := by
    funext l
    exact normal_mem.mp (mem_rows.mp hx _) _ hp
  have he' : (X * A)ᵀ j = d • (X *ᵥ y) := by
    change X *ᵥ Aᵀ j = _
    rw [← he,mulVec_add,hh,zero_add,mulVec_smul]
  have hv := mem_cols.mp hu j
  rw [he'] at hv
  have hd : d = 0 := by_contra fun hn => hm (puncture_mem.mpr
    (normal_mem.mp ((smul_mem_iff _ hn).mp hv) _ (mem_span_singleton_self _)))
  rwa [← he,hd,zero_smul,add_zero]

theorem Vacancy.of_test (h : Ray a b c s P) (_hr : r ≠ 0) (_hy : y ∉ P)
    (hkill : ∀ i ∈ sᶜ, ∀ v : V F₃, trace (b i * dy v r) • (a i *ᵥ y) = 0) :
    Vacancy a b s P r y := by
  intro A hA B hB i hi
  by_cases hh : trace (b i * B) = 0
  · rw [hh,mul_zero]
  have he : a i *ᵥ y = 0 := by
    by_contra hn
    have hu : byRows (F₃ ∙ r) ≤ (pairing (b i)).ker := rows_ray.mpr fun v =>
      (smul_eq_zero.mp (hkill i hi v)).resolve_right hn
    exact hh (hu hB)
  have hc : a i ∈ perp (byCols (P ⊔ F₃ ∙ y)) := by
    rw [perp_cols]
    refine mem_rows.mpr fun k => normal_mem.mpr ?_
    rintro _ hv
    obtain ⟨p,hp,v,hu,rfl⟩ := mem_sup.mp hv
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hu
    rw [dotProduct_add,dotProduct_smul,
      normal_mem.mp (mem_rows.mp (h.physical (mem_hull _ hi)) k) _ hp,
      show a i k ⬝ᵥ y = 0 from congrFun he k,smul_zero,zero_add]
  rw [mem_perp.mp hc _ hA,zero_mul]

theorem Vacancy.orth (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (ht : s ∩ seen c X ⊆ t) {A B : M F₃}
    (hA : A ∈ byCols (P ⊔ F₃ ∙ y)) (hB : B ∈ byRows (F₃ ∙ r))
    (hz : A ∈ perp (hull a t) ∨ B ∈ perp (hull b t)) :
    trace (X * A * B) = 0 := by
  rw [h.formula.cycle.cycle]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ s
  · by_cases hi' : i ∈ seen c X
    · rcases hz with h₁|h₂
      · rw [mem_perp_hull.mp h₁ i (ht ⟨hi,hi'⟩),mul_zero,zero_mul]
      rw [mem_perp_hull.mp h₂ i (ht ⟨hi,hi'⟩),mul_zero]
    rw [show trace (c i * X) = 0 from not_not.mp hi',zero_mul,zero_mul]
  rw [mul_assoc,hh A hA B hB _ hi,mul_zero]

section

open Ray

theorem Vacancy.left (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (ht : s ∩ seen c X ⊆ group a P i) (hi : i ∈ s)
    (hx : X ∈ byRows (normal P)) (hm : X ∉ puncture r y) :
    4 ≤ readWidth a (byCols (P ⊔ F₃ ∙ y)) (group a P i) := by
  have hy : y ∉ P := by
    intro hy
    refine hm (puncture_mem.mpr ?_)
    rw [show X *ᵥ y = 0 from funext fun _ => normal_mem.mp (mem_rows.mp hx _) _ hy,
      zero_dotProduct]
  let g := group a P i
  have hl : byCols (P ⊔ F₃ ∙ y) ⊓ perp (hull a g) ≤ byCols P ⊓ perp (hull a g) := by
    refine le_inf (fun A hA => puncture_kernel hx hA.1 hm ?_) inf_le_right
    exact mem_perp.mpr fun B hB => hh.orth h ht hA.1 hB (Or.inl hA.2)
  have he : readWidth a (byCols P) g ≠ 0 :=
    fun he => (read_zero _ _ _).mp he (in_cell (h.scope.ge hi)) (h.scope.ge hi)
  have hv := finrank_mono hl
  have h₁ := read_sum a (byCols P) g
  have h₂ := read_sum a (byCols (P ⊔ F₃ ∙ y)) g
  rw [cols_dim,h.line] at h₁
  rw [cols_dim,dim_extend hy,h.line] at h₂
  unfold g at *
  omega

theorem Vacancy.right (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (ht : s ∩ seen c X ⊆ group a P i) (_hi : i ∈ s)
    (hm : X ∉ puncture r y) :
    3 ≤ readWidth b (byRows (F₃ ∙ r)) (group a P i) := by
  have hr : r ≠ 0 := by intro hr;exact hm (puncture_mem.mpr (by rw [hr,dotProduct_zero]))
  have hl : byRows (F₃ ∙ r) ⊓ perp (hull b (group a P i)) = ⊥ := by
    refine eq_bot_iff.mpr fun B hB => ?_
    have he : B * X ∈ perp (byCols (P ⊔ F₃ ∙ y)) := by
      refine mem_perp.mpr fun A hA => ?_
      rw [← trace_mul_cycle]
      exact hh.orth h ht hA hB.1 (Or.inr hB.2)
    have hB' : B *ᵥ (X *ᵥ y) = 0 := by
      rw [mulVec_mulVec,perp_cols] at *
      exact funext fun _ => normal_mem.mp (mem_rows.mp he _) _ (show y ∈ P ⊔ F₃ ∙ y from
        (le_sup_right (a := P) (b := F₃ ∙ y) : F₃ ∙ y ≤ P ⊔ F₃ ∙ y) (mem_span_singleton_self _))
    change B = 0
    ext j k
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (mem_rows.mp hB.1 j)
    have hv : B j ⬝ᵥ (X *ᵥ y) = 0 := congrFun hB' j
    rw [← hd,smul_dotProduct,dotProduct_comm] at hv
    have hu := (smul_eq_zero.mp hv).resolve_right (mt puncture_mem.mpr hm)
    rw [hu,zero_smul] at hd
    exact (congrFun hd k).symm
  have hw := read_sum b (byRows (F₃ ∙ r)) (group a P i)
  rw [hl,finrank_bot,rows_dim,finrank_span_singleton hr] at hw
  omega

theorem Vacancy.none (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (ht : s ∩ seen c X ⊆ group a P i) (hi : i ∈ s)
    (hx : X ∈ byRows (normal P)) (hm : X ∉ puncture r y)
    (hu : s ∩ seen c Z ⊆ group a P i)
    (hz : Z ∈ byRows (normal P)) (hf : Z ∈ puncture r y) :
    Z ∈ perp (hull c s) := by
  let G := group a P i
  let J := s ∩ seen c Z
  let A := byCols (P ⊔ F₃ ∙ y)
  let B := byRows (F₃ ∙ r)
  apply mem_perp_hull.mpr
  intro j hj
  by_contra hn
  have hj' : j ∈ J := ⟨hj,hn⟩
  have hl := hh.left h ht hi hx hm
  have hr := hh.right h ht hi hm
  have h₁ := (read_subspace b G (le_top (a := B)))
  rw [read_top] at h₁
  obtain ⟨_,hb,_⟩ := h.full_cut hi (hr.trans h₁)
  have he : width b J ≤ readWidth b B J := read_restrict hu (hb.le.trans hr)
  have ha : readWidth a A J + readWidth b B J ≤ J.ncard := by
    refine h.formula.cycle.cycle.read_orth_cross (.refl _) (.refl _) ?_ hh
    exact fun Y hY W hW => mem_perp.mp (puncture_mul hz hY hf) _ hW
  have hd := read_drop a A G (G \ J)
  rw [Set.sdiff_sdiff_cancel_left (show J ⊆ G from hu)] at hd
  have := read_subspace a J (inf_le_left (a := A) (b := perp (hull a (G \ J))))
  have := read_le a A (G \ J)
  have := Set.ncard_sdiff_add_ncard_of_subset (show J ⊆ G from hu)
  have hm' : G.ncard ≤ 5 := h.cap hi
  change 4 ≤ readWidth a A G at hl
  have hw : width b J ≤ 1 := by omega
  have hjb : b j ≠ 0 := h.least.nonzero h.formula (h.scope.ge hj)
  have hbl : F₃ ∙ b j ≤ hull b J :=
    (span_singleton_le_iff_mem _ _).mpr (mem_hull b hj')
  have heq := Submodule.eq_of_le_of_finrank_le hbl (by rw [finrank_span_singleton hjb];exact hw)
  have hu' : J.ncard ≤ 1 := (Set.ncard_le_one (s := J)).mpr fun k hk l hl => by
    have hu'' (k) (hk : k ∈ J) : j = k := by
      by_contra hjk
      exact (h.least.apart h.formula (h.scope.ge hj) ((cell_eq (hu hj')).le (hu hk)) hjk).symm.2
        (heq.ge (mem_hull b hk))
    exact (hu'' k hk).symm.trans (hu'' l hl)
  have := finrank_mono hbl
  rw [finrank_span_singleton hjb] at this
  change 1 ≤ width b J at this
  have hA : readWidth a A J ≠ 0 :=
    fun h₀ => (read_zero _ _ _).mp h₀ hj' (active_mono a
      (cols_sub (le_sup_left (a := P) (b := F₃ ∙ y))) (h.scope.ge hj))
  omega

theorem Vacancy.four (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (ht : s ∩ seen c X ⊆ group a P i) (hi : i ∈ s)
    (hx : X ∈ byRows (normal P)) (hm : X ∉ puncture r y) :
    width b (group a P i) = 3 ∧ (group a P i).ncard = 4 := by
  let G := group a P i
  let S := perp (byCols P)
  let U := S ⊓ perp (hull c (s \ G))
  have hr := hh.right h ht hi hm
  have h₁ := read_subspace b G (le_top (a := byRows (F₃ ∙ r)))
  rw [read_top] at h₁
  obtain ⟨hl,hb,_⟩ := h.full_cut hi (hr.trans h₁)
  have he : U ⊓ puncture r y ≤ perp (hull c s) := by
    refine fun Z hZ => hh.none h ht hi hx hm ?_ (by rw [← perp_cols];exact hZ.1.1) hZ.2
    exact fun j hj => by_contra fun hn => hj.2 (mem_perp_hull.mp hZ.1.2 _ ⟨hj.1,hn⟩)
  have hu := dim_map (pairing (dy y r)) U
  have := finrank_mono he
  unfold puncture at this
  rw [h.pencil] at this
  have hh' := (U.map (pairing (dy y r))).finrank_le
  rw [finrank_self] at hh'
  have h₁ := read_sum c S (s \ G)
  have h₂ : finrank F₃ S = 6 := by rw [show S = perp (byCols P) from rfl,perp_cols,rows_dim,h.plane]
  obtain ⟨h₃,_,_,h₄⟩ := h.split hi
  rw [h.excess] at h₄
  unfold U G S at *
  exact ⟨hb,by omega⟩

theorem Vacancy.some (h : Ray a b c s P) (hh : Vacancy a b s P r y)
    (hr : r ≠ 0) (hy : y ∉ P) :
    ∃ i ∈ s, ∃ X ∈ byRows (normal P), X ∉ puncture r y ∧
      s ∩ seen c X ⊆ group a P i ∧ width b (group a P i) = 3 ∧ (group a P i).ncard = 4 := by
  have he : perp (hull c s) ≤ puncture r y := by
    refine fun X hx => puncture_mem.mpr ?_
    have hl : X ∈ perp (hull c s) := hx
    obtain ⟨v,hv⟩ := dual_vector hr
    have hu := hh.orth h (X := X) (t := ∅)
      (fun i hi => (hi.2 (mem_perp_hull.mp hl i hi.1)).elim)
      (dy_cols (show y ∈ P ⊔ F₃ ∙ y from
        (le_sup_right (a := P) (b := F₃ ∙ y) : F₃ ∙ y ≤ P ⊔ F₃ ∙ y) (mem_span_singleton_self _)) r)
      (dy_rows (mem_span_singleton_self _) v) (Or.inl (mem_perp_hull.mpr (by simp)))
    rw [dy,dy,mul_vecMulVec X,vecMulVec_mul_vecMulVec,hv,one_smul,trace_vecMulVec] at hu
    exact hu
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ normal P, y ⬝ᵥ v ≠ 0 := by
    by_contra! hsmall
    exact hy ((normal_normal P).le (normal_mem.mpr hsmall))
  obtain ⟨u,hu⟩ := dual_vector hr
  have hz : dy u v ∉ puncture r y := by
    rw [puncture_mem,dy,vecMulVec_mulVec]
    simp [smul_dotProduct,dotProduct_comm v y,hv',dotProduct_comm u r,hu]
  obtain ⟨i,hi,X,hX,hx,ht⟩ := h.section_ne he (dy_rows hv u) hz
  exact ⟨i,hi,X,hX,hx,ht,hh.four h ht hi hX hx⟩

theorem Ray.defect_four (h : Ray a b c s P) (hr : r ≠ 0) (hy : y ∉ P)
    (hkill : ∀ i ∈ sᶜ, ∀ v : V F₃, trace (b i * dy v r) • (a i *ᵥ y) = 0) :
    ∃ i ∈ s, width b (group a P i) = 3 ∧ (group a P i).ncard = 4 := by
  obtain ⟨i,hi,_,_,_,_,ht⟩ := (Vacancy.of_test h hr hy hkill).some h hr hy
  exact ⟨i,hi,ht⟩

end

namespace Ray

/-- No group has size four and long rank three. -/
def Regular (a b : I → M F₃) (s : Set I) (P : Lines F₃) :=
  ∀ i ∈ s, width b (group a P i) = 3 → (group a P i).ncard ≠ 4

def Thin (b : I → M F₃) (s : Set I) (r : V F₃) (j : I) :=
  ∀ k ∈ sᶜ, ∀ v : V F₃, k ∈ seen b (dy v r) → k = j

theorem carries_width (h : Ray a b c s P) (hi : i ∈ s)
    (hw : 3 ≤ width b (group a P i)) : (group a P i).ncard = width c (group a P i) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [h.line];decide)
  have hh := exteriorTests_dim (h.carries hi hw hp hp0)
  rw [h.line] at hh
  have ht := (h.split hi).1
  rw [(h.full_cut hi hw).2.1,add_comm] at ht
  exact ht.symm.trans hh

theorem thin_carries (h : Ray a b c s P) (hn : Regular a b s P) (hi : i ∈ s)
    (hw : 3 ≤ width b (group a P i)) (hr : r ≠ 0) (ht : Thin b s r j) :
    byRows (F₃ ∙ r) ≤ hull c (group a P i) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) (by rw [h.line];decide)
  let G := group a P i
  let x := a i *ᵥ p
  have hx : x ≠ 0 := h.visible hp hp0 hi
  have he : seen b (dy x r) ⊆ insert j G := by
    intro k hk
    by_cases hks : k ∈ s
    · exact Or.inr (by_contra fun hn =>
        h.across hi hw hp hp0 (seen_active b (dy_cols (mem_span_singleton_self _) r) hk) ⟨hks,hn⟩)
    exact Or.inl (ht _ hks x hk)
  by_cases hj : j ∈ seen b (dy x r)
  · have hh := h.formula.cycle.gives (X := dy x r) (Set.Subset.refl _)
    have hna : 4 ≤ width a (seen b (dy x r)) := by
      by_contra! hsmall
      have ha := (Submodule.eq_of_le_of_finrank_le hh.left_space (by
        rw [cols_dim,cPart_dim,dy_rank hx hr]
        exact Nat.le_of_lt_succ hsmall)).ge (mem_hull _ hj)
      have hd : finrank F₃ (a j).mulVecLin.range ≤ 1 := by
        change (a j).rank ≤ 1
        exact (rank_le_cols ha).trans ((cPart_dim _).trans (dy_rank hx hr)).le
      obtain ⟨y,hy,hyP⟩ := outside (A := (a j).mulVecLin.ker) (B := P) (by
        have := (a j).mulVecLin.finrank_range_add_finrank_ker
        rw [dimV] at this
        rw [h.line];omega)
      have hy' : a j *ᵥ y = 0 := hy
      obtain ⟨k,hk,hb,hm⟩ := h.defect_four hr hyP (by
        intro l hl w
        by_cases hit : trace (b l * dy w r) = 0
        · rw [hit,zero_smul]
        rw [ht l hl w hit,hy',smul_zero])
      exact hn k hk hb hm
    have hu : width c (insert j G) ≤ G.ncard := by
      have ht := h.formula.cycle.factor_rank (dy x r)
      rw [dy_rank hx hr] at ht
      have hm := width_union c (seen b (dy x r)) (insert j G \ seen b (dy x r))
      rw [Set.union_sdiff_cancel he] at hm
      have := width_le c (insert j G \ seen b (dy x r))
      have := Set.ncard_sdiff_add_ncard_of_subset he
      have := Set.ncard_insert_le j G
      unfold wt at *
      omega
    have hs : hull c G = hull c (insert j G) := Submodule.eq_of_le_of_finrank_le
      (hull_mono c (Set.subset_insert _ _)) (hu.trans (h.carries_width hi hw).le)
    rw [hs,← rPart_dy hx];exact (h.formula.cycle.gives he).right_space
  rw [← rPart_dy hx]
  exact (h.formula.cycle.gives (X := dy x r)
    (show seen b (dy x r) ⊆ G from fun k hk =>
      (he hk).resolve_left fun h => hj ((show k = j from h) ▸ hk))).right_space

omit [Fintype I] in
theorem thin_row (hZ : Z ∈ perp (byRows (F₃ ∙ r))) (v : V F₃) :
    dy v r * Z = 0 := by
  rw [perp_rows] at hZ
  rw [dy,vecMulVec_mul]
  have he : r ᵥ* Z = 0 := by
    funext k
    rw [show (r ᵥ* Z) k = Zᵀ k ⬝ᵥ r from dotProduct_comm _ _]
    exact normal_mem.mp (mem_cols.mp hZ k) _ (mem_span_singleton_self _)
  rw [he,vecMulVec_zero]

theorem thin_not_full (h : Ray a b c s P) (hreg : Regular a b s P) (hi : i ∈ s)
    (hr : r ≠ 0) (ht : Thin b s r j) : width b (group a P i) < 3 := by
  by_contra! hw
  obtain ⟨u,hu⟩ := dual_vector hr
  let G := group a P i
  have he : byRows (normal P) ≤ hull a (insert j G) := by
    refine rows_le_iff.mpr fun w hw' v => ?_
    obtain ⟨W,_,he',hf⟩ := h.isolate hi (dy_rows hw' u)
    have hZ : dy u w - W ∈ perp (byRows (F₃ ∙ r)) := by
      refine perp_anti (h.thin_carries hreg hi hw hr ht) (mem_perp_hull.mpr ?_)
      intro k hk
      rw [Matrix.mul_sub,trace_sub,he' k hk,sub_self]
    have hY : dy v r * dy u w = dy v r * W := by
      have hh := thin_row hZ v
      rwa [Matrix.mul_sub,sub_eq_zero] at hh
    rw [dy,dy,vecMulVec_mul_vecMulVec,hu,one_smul] at hY
    have hz : seen b (dy v r) ∩ seen c W ⊆ insert j G := by
      intro k hk
      by_cases hks : k ∈ s
      · exact Or.inr (hf ⟨hks,hk.2⟩)
      exact Or.inl (ht _ hks _ hk.1)
    rw [show dy v w = dy v r * W from hY]
    exact hull_mono a hz (h.formula.cycle.inter_product (.refl _) (.refl _))
  have hl := Submodule.eq_of_le_of_finrank_le he (by
    rw [rows_dim,h.plane]
    have hm : G.ncard ≤ 5 := h.cap hi
    have := Set.ncard_insert_le j G
    exact (width_le a _).trans (by omega))
  have hia : a i ∈ perp (byCols P) := by
    rw [perp_cols,hl];exact mem_hull _ (Or.inr (in_cell (h.scope.ge hi)))
  exact inactive.mpr hia (h.scope.ge hi)

theorem thin_kernel (h : Ray a b c s P) (hreg : Regular a b s P) (hr : r ≠ 0) (ht : Thin b s r j)
    (hi : i ∈ s) (hZ : s ∩ seen c Z ⊆ group a P i) : Z ∈ perp (byRows (F₃ ∙ r)) := by
  let G := group a P i
  obtain ⟨v,hv,hv0⟩ : ∃ v : V F₃, (∀ k ∈ G, trace (b k * dy v r) = 0) ∧ v ≠ 0 := by
    by_contra! hsmall
    have hinj : Function.Injective ((words b G).comp (rowFan r)) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      rw [LinearMap.comp_apply,rowFan_apply] at hv
      exact hsmall _ (fun k hk => congrFun hv ⟨k,hk⟩)
    have hh := finrank_mono (LinearMap.range_comp_le_range (rowFan r) (words b G))
    rw [LinearMap.finrank_range_of_inj hinj,dimV,words,read_rank] at hh
    exact (h.thin_not_full hreg hi hr ht).not_ge hh
  have he : seen b (dy v r) ∩ seen c Z ⊆ {j} := by
    intro k hk
    by_cases hks : k ∈ s
    · exact (hk.1 (hv k (hZ ⟨hks,hk.2⟩))).elim
    exact ht _ hks _ hk.1
  have hh := hull_mono a he (h.formula.cycle.inter_product (.refl _) (.refl _))
  rw [hull,Set.image_singleton,dy,vecMulVec_mul] at hh
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hh
  by_cases hd0 : d = 0
  · have hu : r ᵥ* Z = 0 := by
      by_contra hn
      exact dy_ne hv0 hn (hd.symm.trans (by rw [hd0,zero_smul]))
    rw [perp_rows]
    refine mem_cols.mpr fun k => normal_mem.mpr ?_
    intro u hu'
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hu'
    rw [dotProduct_smul,dotProduct_comm,show r ⬝ᵥ Zᵀ k = 0 from congrFun hu k,smul_zero]
  exfalso
  obtain ⟨y,hy,hyP⟩ := outside (A := normal (F₃ ∙ (r ᵥ* Z))) (B := P) (by
    have hlim := dim_line_le (K := F₃) (r ᵥ* Z)
    have hnorm := normal_dim (K := F₃) (F₃ ∙ (r ᵥ* Z))
    rw [h.line]
    by_contra! hsmall
    exact absurd (hnorm.ge.trans (Nat.add_le_add hlim hsmall)) (by decide))
  have hy' : a j *ᵥ y = 0 := by
    refine (smul_eq_zero.mp ?_).resolve_left hd0
    rw [← smul_mulVec,hd,vecMulVec_mulVec,dotProduct_comm,
      normal_mem.mp hy _ (mem_span_singleton_self _)]
    simp
  obtain ⟨k,hk,hb,_⟩ := h.defect_four hr hyP (by
    intro l hl w
    by_cases hh : trace (b l * dy w r) = 0
    · rw [hh,zero_smul]
    rw [ht l hl w hh,hy',smul_zero])
  exact (h.thin_not_full hreg hk hr ht).ne hb

/-- No row can be supported at only one interior position. -/
theorem no_thin (h : Ray a b c s P) (hreg : Regular a b s P) (hr : r ≠ 0) (ht : Thin b s r j) : False := by
  obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite s)).mp (by rw [h.size];decide)
  have he : perp (hull c s) ≤ perp (byRows (F₃ ∙ r)) :=
    fun Z hZ => h.thin_kernel hreg hr ht hi
      (fun _ hk => (hk.2 (mem_perp_hull.mp hZ _ hk.1)).elim)
  obtain ⟨Z,hZ,hz⟩ := outside (A := byRows (normal P))
    (B := rectangle (normal (F₃ ∙ r)) (normal P)) (by
      rw [rect_dim (plane_normal (finrank_span_singleton hr)),rows_dim,h.plane];decide)
  have hz' : Z ∉ perp (byRows (F₃ ∙ r)) := by
    rw [perp_rows]; exact fun hz' => hz ⟨hz',hZ⟩
  obtain ⟨k,hk,W,_,hw,hu⟩ := h.section_ne he hZ hz'
  exact hw (h.thin_kernel hreg hr ht hk hu)

theorem eight_not_physical (h : Ray a b c s P) (hreg : Regular a b s P) (ht : t ⊆ sᶜ)
    (ht' : 8 ≤ t.ncard) (hq : finrank F₃ Q = 2) (hb : hull b t ≤ byCols Q) : False := by
  obtain ⟨r,hr,hr0⟩ := nonzero_of_dim (A := normal Q) (by rw [normal_line hq];decide)
  by_cases hh : sᶜ ⊆ t
  · exact h.unpaired hq ((hull_mono b hh).trans hb)
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hh
  have he : (sᶜ \ t).ncard ≤ 1 := by
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := h.sizes
    omega
  apply h.no_thin hreg (j := j) hr0
  intro k hk v hv
  refine (Set.ncard_le_one (s := _)).mp he k ⟨hk,fun ht' => hv ?_⟩ j ⟨hj,hj'⟩
  have hu : dy v r ∈ perp (byCols Q) := by rw [perp_cols];exact dy_rows hr _
  exact mem_perp'.mp hu _ (hb (mem_hull b ht'))

theorem inner_width (h : Ray a b c s P) (ht : t ⊆ sᶜ) : t.ncard ≤ width a t + 3 := by
  have he := width_union a t (sᶜ \ t)
  rw [Set.union_sdiff_cancel ht,h.inside] at he
  have := width_le a (sᶜ \ t)
  have := h.sizes
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem thick (h : Ray a b c s P) (hreg : Regular a b s P) (ht : t ⊆ sᶜ)
    (ht' : 8 ≤ t.ncard) (hq : finrank F₃ Q = 2) (hb : byCols Q ≤ hull b t) :
    7 ≤ width b t := by
  by_contra! hsmall
  exact h.eight_not_physical hreg ht ht' hq
    (Submodule.eq_of_le_of_finrank_le hb (by rw [cols_dim,hq];exact Nat.le_of_lt_succ hsmall)).ge

theorem no_row (h : Ray a b c s P) (hreg : Regular a b s P) (hq : finrank F₃ Q = 1)
    (hh : perp (hull c s) ≤ byRows Q) : False := by
  let S := perp (hull c s)
  let t := active c S
  have ht : t ⊆ sᶜ := perp_scope c s
  have ht' : 8 ≤ t.ncard := h.formula.cycle.cycle.panel_pencil h.count hq hh h.pencil.ge (.refl _)
  have hm := column_ruling_dim hq (flip_subset hh)
  rw [turn_dim,h.pencil] at hm
  have hc := (h.formula.cycle.cycle.computes (.refl t)).flip
  have hu := hc.right_dim
  rw [flip_width] at hu
  have hf := h.formula.cycle.cycle.flip.active_read (cols_sends (flip_subset hh))
  rw [flip_active,flip_width] at hf
  let U := byCols Q
  have hv := read_sum (flipList a) (perp U) t
  have he := finrank_mono (inf_le_right (a := perp U) (b := perp (hull (flipList a) t)))
  have ht'' := dim_perp_hull (flipList a) t
  rw [flip_width] at ht''
  have hp := perp_dim U
  rw [show finrank F₃ U = 3 by rw [show U = byCols Q from rfl,cols_dim,hq]] at hp
  have := h.inner_width ht
  change width b t + readWidth (flipList a) (perp U) t ≤ t.ncard at hf
  have hbw : width b t ≤ 6 := by omega
  have hs : finrank F₃ (rightDirs (turn S)) = 2 := by
    have := width_le b t
    have := h.sizes
    have := Set.ncard_mono ht
    unfold S t at *
    omega
  have hb : byCols (rightDirs (turn S)) ≤ hull b t := by
    have hv := flip_subset hc.right_dirs
    rw [turn_rows,turn_hull,turn_twice] at hv
    exact hv
  have hr := h.thick hreg ht ht' hs hb
  omega

end Ray

/-- No six labels fit in a four-space extending a ruling. -/
def Bound (I : Type) [Fintype I] : Prop :=
  ∀ ⦃a b c : I → M F₃⦄ ⦃P : Lines F₃⦄ ⦃S : Family F₃⦄ ⦃s : Set I⦄,
    Formula a b c → finrank F₃ P = 2 → S ≤ byCols P → 5 ≤ finrank F₃ S →
    active a S ⊆ s → 17 ≤ s.ncard

namespace Bound

theorem row (hf : Bound I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 1) (hs : readWidth a (perp (byRows P)) s ≤ 1) :
    s.ncard ≤ 5 := by
  let L := perp (byRows P) ⊓ perp (hull a s)
  have hl : L ≤ byCols (normal P) := by unfold L;rw [perp_rows]; exact inf_le_left
  have hh := hf h (plane_normal hp) hl (by
    have := read_sum a (perp (byRows P)) s
    rw [show finrank F₃ (perp (byRows P)) = 6 by
      rw [perp_rows,cols_dim,plane_normal hp]] at this
    unfold L;omega) ((active_mono _ inf_le_right).trans (perp_scope _ _))
  have := ncard_parts s
  omega

theorem col (hf : Bound I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 1) (hs : readWidth a (perp (byCols P)) s ≤ 1) :
    s.ncard ≤ 5 := by
  let L := perp (byCols P) ⊓ perp (hull a s)
  have hl : L ≤ byRows (normal P) := by unfold L;rw [perp_cols]; exact inf_le_left
  have hh : 17 ≤ sᶜ.ncard := by
    apply hf h.flip (plane_normal hp) (flip_subset hl)
    · have := read_sum a (perp (byCols P)) s
      rw [show finrank F₃ (perp (byCols P)) = 6 by
        rw [perp_cols,rows_dim,plane_normal hp]] at this
      rw [turn_dim]
      unfold L;omega
    rw [flip_active]
    exact (active_mono _ inf_le_right).trans (perp_scope _ _)
  have := ncard_parts s
  omega

theorem dyad (hf : Bound I) (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hx : X.rank = 1) (hw : wt a X ≤ 7) :
    (wt a X = 3 ∧ width b (seen a X) = 3 ∧ width c (seen a X) = 3) ∨
    (wt a X = 5 ∧ width b (seen a X) = 4 ∧ width c (seen a X) = 4) ∨
    (wt a X = 7 ∧ width b (seen a X) = 5 ∧ width c (seen a X) = 5) := by
  let t := seen a X
  have hh := h.gives (Set.Subset.refl t)
  have hc := hf.col hn h.cycle.cycle ((cPart_dim _).trans hx) (s := t)
  have hb := hf.row hn h.cycle ((rPart_dim _).trans hx) (s := t)
  have he := Panel.read_extra c (byCols (cPart X)) t
  rw [inf_eq_right.mpr hh.left_space,cols_dim,cPart_dim,hx] at he
  have hl := Panel.read_extra b (byRows (rPart X)) t
  rw [inf_eq_right.mpr hh.right_space,rows_dim,rPart_dim,hx] at hl
  have ha := h.factor_rank X
  rw [hx] at ha
  have := Residual.dyad h hn hx
  unfold t wt at *
  omega

end Bound

end

namespace Ray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    (h : Ray a b c s P) {i j k l o : I} {X Y Z D E : M F₃} {x y z p q : V F₃}
    {t v w d e f : Set I} {L R Q : Lines F₃} {S T : Family F₃}

abbrev extras (c : I → M F₃) (P : Lines F₃) (t : Set I) :=
  readWidth c (perp (byCols P)) t

def Whole (a : I → M F₃) (P : Lines F₃) (t : Set I) :=
  ∀ i ∈ t, group a P i ⊆ t

omit [Fintype I] in
theorem Whole.erase (ht : Whole a P t) (i : I) : Whole a P (t \ group a P i) :=
  fun _ hj _ hk => ⟨ht _ hj.1 hk,outside_group hj.2 _ hk⟩

include h

theorem whole : Whole a P s := fun i _ => h.sub i

theorem erase (ht : t ⊆ s) (hi : i ∈ t) (hc : Whole a P t) :
    width b t = width b (group a P i) + width b (t \ group a P i) ∧
    extras c P t = extras c P (group a P i) + extras c P (t \ group a P i) := by
  let G := group a P i
  have he : t ∪ s \ G = s := by
    exact Set.Subset.antisymm (Set.union_subset ht Set.sdiff_subset) fun _ hx =>
      by_cases (fun hx' => Or.inl (hc i hi hx')) (fun hx' => Or.inr ⟨hx,hx'⟩)
  have he' : t ∩ (s \ G) = t \ G :=
    Set.Subset.antisymm (fun _ hx => ⟨hx.1,hx.2.2⟩)
      fun _ hx => ⟨hx.1,ht hx.1,hx.2⟩
  have hh : G ∪ (t \ G) = t := Set.union_sdiff_cancel (hc _ hi)
  have h₁ := width_union b G (t \ G)
  have h₂ := SixFace.Center.width_cut b t (s \ G)
  have h₃ := read_union c (perp (byCols P)) G (t \ G)
  have h₄ := read_submod c (perp (byCols P)) t (s \ G)
  rw [hh] at h₁ h₃
  rw [he,he'] at h₂ h₄
  have := h.split (ht hi)
  unfold G extras at *
  omega

theorem types (hi : i ∈ s) :
    let m := (group a P i).ncard
    let r := extras c P (group a P i)
    (r = 0 ∧ 1 ≤ m ∧ m ≤ 2) ∨ (r = 1 ∧ (m = 3 ∨ m = 4)) ∨
      (r = 2 ∧ (m = 4 ∨ m = 5)) := by
  have ht := (h.split hi).1
  have hm := h.cap hi
  have hs : 0 < (group a P i).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,in_cell (h.scope.ge hi)⟩
  have hu : 2 * (group a P i).ncard < 3 ^ width b (group a P i) :=
    h.least.ternary_cell h.formula i
  by_cases hw : 3 ≤ width b (group a P i)
  · have := h.full_cut hi hw
    unfold extras;omega
  interval_cases heq : width b (group a P i) <;> unfold extras <;> omega

theorem budget (ht : t ⊆ s) (hc : Whole a P t) :
    width b t + extras c P t = t.ncard ∧ 2 * extras c P t ≤ t.ncard := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · have h₁ := width_le b t
      have h₂ := read_le c (perp (byCols P)) t
      rw [h0,Set.ncard_empty] at h₁ h₂
      rw [h0,Set.ncard_empty]
      unfold extras;omega
    have := h.types (ht hi)
    have hh := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi)
    have := ih (t \ group a P i) (by change (t \ group a P i).ncard < t.ncard;omega)
      (Set.sdiff_subset.trans ht) (hc.erase i)
    have := h.erase ht hi hc
    have := h.split (ht hi)
    unfold extras at *
    omega

theorem live (ht : t ⊆ s) (_hc : Whole a P t) (ha : 1 ≤ extras c P t) :
    ∃ i ∈ t, 1 ≤ extras c P (group a P i) := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp (show ¬ t ⊆ (active c (perp (byCols P)))ᶜ from
    fun he => Nat.not_lt_of_ge ((read_zero _ _ _).mpr he).le ha)
  refine ⟨i,hi,?_⟩
  by_contra! hsmall
  exact hi' ((read_zero _ _ _).mp (Nat.lt_one_iff.mp hsmall) (in_cell (h.scope.ge (ht hi))))

theorem joining (hi : i ∈ s) (hj : j ∈ s) (hne : j ∉ group a P i) :
    ∃ X ∈ byCols P, X.rank = 1 ∧ i ∉ seen a X ∧ j ∉ seen a X := by
  let T := cut a (byCols P) i
  have hh : j ∈ active a T := by rw [show T = _ from rfl,h.rest];exact ⟨hj,hne⟩
  have hv := dim_cut a T hh
  have hd : finrank F₃ T = 2 := h.cut_dim hi
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := cut a T j) (by unfold cut;omega)
  exact ⟨X,hX.1.1,pure_cols h.line le_rfl _ hX.1.1 hx,fun he => he hX.1.2,fun he => he hX.2⟩

theorem closed (hx : X ∈ byCols P) :
    seen a X ⊆ s ∧ Whole a P (seen a X) ∧ Whole a P (s \ seen a X) := by
  refine ⟨(seen_active a hx).trans h.scope.le,fun _ hi => cell_seen hx hi,?_⟩
  exact fun _ hi _ hj => ⟨h.scope.le hj.1,fun he => hj.2 ⟨X,⟨hx,not_ne_iff.mp hi.2⟩,he⟩⟩

theorem selection (hf : Bound I) (hx : X ∈ byCols P) (hr : X.rank = 1)
    (hw : wt a X ≤ 7) : 2 * extras c P (seen a X) + 3 = wt a X := by
  have he : cPart X = P := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hx)
    ((cPart_dim _).trans (hr.trans h.line.symm))
  have hl := (h.formula.gives (X := X) (Set.Subset.refl _)).left_space
  rw [he] at hl
  have hh : extras c P (seen a X) + 3 * finrank F₃ P = width c (seen a X) :=
    exteriorTests_dim hl
  rw [h.line] at hh
  have := hf.dyad h.count h.formula hr hw
  omega

theorem quota (hf : Bound I) (hx : X ∈ byCols P) (hr : X.rank = 1)
    (hw : wt a X ≤ 7) : 2 * extras c P (s \ seen a X) + 2 = (s \ seen a X).ncard := by
  obtain ⟨ht,hh,he⟩ := h.closed hx
  have := h.budget ht hh
  have := h.budget Set.sdiff_subset he
  have hw' := width_union b (seen a X) (s \ seen a X)
  have he' := read_union c (perp (byCols P)) (seen a X) (s \ seen a X)
  rw [Set.union_sdiff_cancel ht,h.excess] at he'
  rw [Set.union_sdiff_cancel ht,h.full] at hw'
  have := h.selection hf hx hr hw
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  unfold extras wt at *
  omega

theorem charges (hf : Bound I) (hi : i ∈ s) (hj : j ∈ s)
    (hne : j ∉ group a P i) (hx : X ∈ byCols P) (hr : X.rank = 1)
    (hxi : i ∉ seen a X) (hxj : j ∉ seen a X)
    (hn : 6 ≤ (group a P i).ncard + (group a P j).ncard) :
    let T := ((s \ seen a X) \ group a P i) \ group a P j
    Whole a P T ∧ T ⊆ s ∧
    2 * extras c P T + 2 * extras c P (group a P i) + 2 * extras c P (group a P j) + 2 =
      T.ncard + (group a P i).ncard + (group a P j).ncard := by
  let T := s \ seen a X
  have hc : Whole a P T := (h.closed hx).2.2
  have hi' : i ∈ T := ⟨hi,hxi⟩
  have hj' : j ∈ T \ group a P i := ⟨⟨hj,hxj⟩,hne⟩
  have he := hc.erase i
  have h₁ := h.erase Set.sdiff_subset hi' hc
  have h₂ := h.erase (Set.sdiff_subset.trans Set.sdiff_subset) hj' he
  have h₃ := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi')
  have h₄ := Set.ncard_sdiff_add_ncard_of_subset (he _ hj')
  have := Set.ncard_sdiff_add_ncard_of_subset (h.closed hx).1
  have := h.size
  have h₅ := h.quota hf hx hr (by unfold wt;unfold T at *;omega)
  exact ⟨he.erase j,fun _ hm => hm.1.1.1,by unfold T at *;omega⟩

theorem charge (hf : Bound I) (hi : i ∈ s) (hj : j ∈ s)
    (hne : j ∉ group a P i)
    (hn : 6 ≤ (group a P i).ncard + (group a P j).ncard) :
    (group a P i).ncard + (group a P j).ncard ≤
      2 * extras c P (group a P i) + 2 * extras c P (group a P j) + 2 := by
  obtain ⟨X,hx,hr,hxi,hxj⟩ := h.joining hi hj hne
  obtain ⟨hc,ht,he⟩ := h.charges hf hi hj hne hx hr hxi hxj hn
  have := h.budget ht hc
  omega

theorem regular (hf : Bound I) : Regular a b s P := by
  intro i hi hw hn
  have hm := (h.split hi).1
  let T := s \ group a P i
  have ht : T ⊆ s := Set.sdiff_subset
  have hc : Whole a P T := h.whole.erase i
  have he : extras c P T = 3 := by
    have := (h.split hi).2.2.2
    have := h.excess
    unfold extras T;omega
  have hs : ∀ j ∈ T, 1 ≤ extras c P (group a P j) → extras c P (group a P j) = 2 := by
    intro j hj hj'
    have := h.types hj.1
    have hq := h.charge hf hi hj.1 hj.2 (by omega)
    unfold extras at *
    omega
  obtain ⟨j,hj,hj'⟩ := h.live ht hc (by omega)
  have hu := h.erase ht hj hc
  have hv := hs j hj hj'
  obtain ⟨k,hk,hk'⟩ := h.live (Set.sdiff_subset.trans ht) (hc.erase j) (by omega)
  have := hs k hk.1 hk'
  have := read_mono c (perp (byCols P)) ((hc.erase j) k hk)
  unfold extras at *
  omega

theorem large_second (hf : Bound I) (hi : i ∈ s)
    (hi' : (group a P i).ncard = 4) (hi'' : extras c P (group a P i) = 2)
    (hj : j ∈ s \ group a P i) (hj' : 1 ≤ extras c P (group a P j)) :
    extras c P (group a P j) = 2 := by
  let T := (s \ group a P i) \ group a P j
  have hc : Whole a P T := (h.whole.erase i).erase j
  have ht : T ⊆ s := Set.sdiff_subset.trans Set.sdiff_subset
  have h₁ := h.erase (.refl _) hi h.whole
  have h₂ := h.erase Set.sdiff_subset hj (h.whole.erase i)
  have := h.excess
  have he : T.ncard + (group a P j).ncard = 9 := by
    have := Set.ncard_sdiff_add_ncard_of_subset ((h.whole.erase i) _ hj)
    have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
    have := h.size
    unfold T;omega
  by_contra hn
  have hs : extras c P T = 1 := by unfold extras T at *;omega
  have := h.types hj.1
  have := h.regular hf j hj.1
  have := (h.split hj.1).1
  have := hf.col h.count h.formula.cycle.cycle h.line hs.le
  unfold extras at *
  omega

theorem full_size (hf : Bound I) (hi : i ∈ s) :
    (group a P i).ncard ≠ 4 := by
  intro hi'
  let T := s \ group a P i
  have hc : Whole a P T := h.whole.erase i
  have ht : T ⊆ s := Set.sdiff_subset
  have ha := h.regular hf i hi
  have hb := (h.split hi).1
  have := h.types hi
  have h₁ : extras c P (group a P i) = 2 := by unfold extras at *;omega
  have h₂ : extras c P T = 2 := by
    have := h.excess
    have := h.erase (Set.Subset.refl _) hi h.whole
    unfold extras T at *;omega
  obtain ⟨j,hj,hj'⟩ := h.live ht hc (by omega)
  have hv := h.large_second hf hi hi' h₁ hj hj'
  have hu := h.erase ht hj hc
  have := h.passive (Set.sdiff_subset.trans ht : T \ group a P j ⊆ s)
    (by unfold extras at *;omega)
  have := Set.ncard_sdiff_add_ncard_of_subset (hc _ hj)
  have := h.cap (ht hj)
  have hh : T.ncard = 9 := by
    have := h.size
    have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
    unfold T;omega
  omega

theorem sizes_active (hf : Bound I) (hi : i ∈ s)
    (hh : 1 ≤ extras c P (group a P i)) :
    (group a P i).ncard = 2 * extras c P (group a P i) + 1 := by
  have := h.types hi
  have := h.full_size hf hi
  omega

theorem strict_budget (hf : Bound I) (ht : t ⊆ s) (hc : Whole a P t)
    (hi : i ∈ t) : 2 * extras c P t < t.ncard := by
  have := h.types (ht hi)
  have := h.full_size hf (ht hi)
  have := h.erase ht hi hc
  have := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi)
  have := h.budget (Set.sdiff_subset.trans ht) (hc.erase i)
  omega

theorem secant (hf : Bound I) (hi : i ∈ s) (hj : j ∈ s)
    (hi' : 1 ≤ extras c P (group a P i)) (hj' : 1 ≤ extras c P (group a P j))
    (hne : j ∉ group a P i) (hx : X ∈ byCols P) (hr : X.rank = 1)
    (hxi : i ∉ seen a X) (hxj : j ∉ seen a X) :
    (s \ group a P i) \ group a P j ⊆ seen a X := by
  have := h.sizes_active hf hi hi'
  have := h.sizes_active hf hj hj'
  obtain ⟨hc,ht,he⟩ := h.charges hf hi hj hne hx hr hxi hxj (by omega)
  rintro k ⟨⟨hk,hik⟩,hjk⟩ hkn
  have := h.strict_budget hf ht hc (i := k) ⟨⟨⟨hk,not_ne_iff.mpr hkn⟩,hik⟩,hjk⟩
  omega

theorem normalized_pair (hf : Bound I) (hi : i ∈ s) (hj : j ∈ s)
    (hi' : 1 ≤ extras c P (group a P i)) (hj' : 1 ≤ extras c P (group a P j))
    (hne : j ∉ group a P i) (hl : l ∈ (s \ group a P i) \ group a P j) :
    ∃ X ∈ byCols P, trace (a i * X) = 0 ∧ trace (a j * X) = 0 ∧ trace (a l * X) = 1 ∧
      (s \ group a P i) \ group a P j ⊆ seen a X := by
  obtain ⟨X,hx,hr,hxi,hxj⟩ := h.joining hi hj hne
  have hv := h.secant hf hi hj hi' hj' hne hx hr hxi hxj
  have hz : trace (a l * X) ≠ 0 := hv hl
  refine ⟨_, Submodule.smul_mem _ (trace (a l * X))⁻¹ hx,?_,?_,?_,?_⟩
  · rw [Matrix.mul_smul,trace_smul,show trace (a i * X) = 0 from not_ne_iff.mp hxi,smul_zero]
  · rw [Matrix.mul_smul,trace_smul,show trace (a j * X) = 0 from not_ne_iff.mp hxj,smul_zero]
  · rw [Matrix.mul_smul,trace_smul,smul_eq_mul,inv_mul_cancel₀ hz]
  · intro k hk
    change trace _ ≠ 0
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hz) (hv hk)

theorem crossing (hf : Bound I) (hi : i ∈ s) (hl : l ∈ s)
    (hi' : 1 ≤ extras c P (group a P i)) (hl' : 1 ≤ extras c P (group a P l))
    (hne : l ∉ group a P i) (ho : o ∈ (s \ group a P i) \ group a P l)
    (hx : X ∈ byCols P) (hy : Y ∈ byCols P)
    (hxi : trace (a i * X) = 0) (hyi : trace (a i * Y) = 0)
    (hxl : trace (a l * X) = 1) (hyl : trace (a l * Y) = 1)
    (hxj : trace (a j * X) = 0) (hyj : j ∈ seen a Y) :
    trace (a o * X) ≠ trace (a o * Y) := by
  have hn : X - Y ≠ 0 := fun he => hyj (by rw [← sub_eq_zero.mp he,hxj])
  have hr := pure_cols h.line le_rfl _ (sub_mem hx hy) hn
  have hv := h.secant hf hi hl hi' hl' hne (sub_mem hx hy) hr
    (not_ne_iff.mpr (by rw [Matrix.mul_sub,trace_sub,hxi,hyi,sub_self]))
    (not_ne_iff.mpr (by rw [Matrix.mul_sub,trace_sub,hxl,hyl,sub_self])) ho
  exact fun he => hv (by rw [Matrix.mul_sub,trace_sub,he,sub_self])

theorem four (hf : Bound I)
    (hi : i ∈ s) (hj : j ∈ s \ group a P i)
    (hk : k ∈ (s \ group a P i) \ group a P j)
    (hl : l ∈ ((s \ group a P i) \ group a P j) \ group a P k)
    (ho : o ∈ (((s \ group a P i) \ group a P j) \ group a P k) \ group a P l)
    (hi' : 1 ≤ extras c P (group a P i)) (hj' : 1 ≤ extras c P (group a P j))
    (hk' : 1 ≤ extras c P (group a P k)) (hl' : 1 ≤ extras c P (group a P l)) :
    False := by
  have hk₀ := hk.1.1
  have hl₀ := hl.1.1.1
  have ho₀ := ho.1.1.1.1
  obtain ⟨X,hx,hxi,hxj,hxl,hxt⟩ := h.normalized_pair hf hi hj.1 hi' hj' hj.2 hl.1
  obtain ⟨Y,hy,hyi,hyk,hyl,hyt⟩ := h.normalized_pair hf hi hk₀ hi' hk' hk.1.2
    (l := l) ⟨hl.1.1,hl.2⟩
  obtain ⟨Z,hz,hzj,hzk,hzl,hzt⟩ := h.normalized_pair hf hj.1 hk₀ hj' hk' hk.2
    (l := l) ⟨⟨hl₀,hl.1.2⟩,hl.2⟩
  have hxz := h.crossing hf hj.1 hl₀ hj' hl' hl.1.2
    (o := o) ⟨⟨ho₀,ho.1.1.2⟩,ho.2⟩ hz hx hzj hxj hzl hxl hzk (hxt hk)
  have hyx := h.crossing hf hi hl₀ hi' hl' hl.1.1.2
    (o := o) ⟨⟨ho₀,ho.1.1.1.2⟩,ho.2⟩ hy hx hyi hxi hyl hxl hyk (hxt hk)
  have hzy := h.crossing hf hk₀ hl₀ hk' hl' hl.2
    (o := o) ⟨⟨ho₀,ho.1.2⟩,ho.2⟩ hz hy hzk hyk hzl hyl hzj
    (hyt ⟨hj,fun he => hk.2 ((cell_eq he).le (in_cell (h.scope.ge hk₀)))⟩)
  rcases Cp.Board.scalar_overlap (trace (a o * Z)) (trace (a o * Y)) (trace (a o * X)) with
    hh|hh|hh|hh|hh|hh
  · exact hzt ⟨⟨ho₀,ho.1.1.2⟩,ho.1.2⟩ hh
  · exact hyt ⟨ho.1.1.1,ho.1.2⟩ hh
  · exact hxt ho.1.1 hh
  · exact hzy hh
  · exact hxz hh
  · exact hyx hh

theorem take_three (hf : Bound I) (hn : ∀ i ∈ s, (group a P i).ncard ≠ 5)
    (ht : t ⊆ s) (hc : Whole a P t) (ha : 1 ≤ extras c P t) :
    ∃ i ∈ t, 1 ≤ extras c P (group a P i) ∧
      extras c P t = extras c P (t \ group a P i) + 1 ∧
      t.ncard = (t \ group a P i).ncard + 3 := by
  obtain ⟨i,hi,hi'⟩ := h.live ht hc ha
  have := h.types (ht hi)
  have := h.sizes_active hf (ht hi) hi'
  have := hn _ (ht hi)
  have := (h.erase ht hi hc).2
  have := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi)
  exact ⟨i,hi,hi',by omega,by omega⟩

theorem peak (hf : Bound I) : ∃ i ∈ s, (group a P i).ncard = 5 := by
  by_contra! hn
  have he : extras c P s = 4 := h.excess
  have hs := h.size
  obtain ⟨i,hi,hi',hei,hsi⟩ := h.take_three hf hn (.refl _) h.whole (by omega)
  obtain ⟨j,hj,hj',hej,hsj⟩ := h.take_three hf hn Set.sdiff_subset (h.whole.erase i) (by omega)
  obtain ⟨k,hk,hk',hek,hsk⟩ := h.take_three hf hn (Set.sdiff_subset.trans Set.sdiff_subset)
    ((h.whole.erase i).erase j) (by omega)
  obtain ⟨l,hl,hl',hel,hsl⟩ := h.take_three hf hn
    (Set.sdiff_subset.trans (Set.sdiff_subset.trans Set.sdiff_subset))
    (((h.whole.erase i).erase j).erase k) (by omega)
  obtain ⟨o,ho⟩ := (Set.ncard_pos (s := (((s \ group a P i) \ group a P j) \
    group a P k) \ group a P l)).mp (by omega)
  exact h.four hf hi hj hk hl ho hi' hj' hk' hl'

theorem peak_pencil (hf : Bound I) :
    ∃ S : Family F₃, S ≤ byCols P ∧ finrank F₃ S = 2 ∧ (active a S).ncard = 8 := by
  obtain ⟨i,hi,hi'⟩ := h.peak hf
  refine ⟨cut a (byCols P) i,inf_le_left,h.cut_dim hi,?_⟩
  rw [h.rest]
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  have := h.size
  omega

end Ray

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

/-- Nine labels in a five-space meeting a ruling lie in a physical space. -/
def Wide (I : Type) [Fintype I] : Prop :=
  ∀ ⦃a b c : I → M F₃⦄ ⦃P : Lines F₃⦄ ⦃s : Set I⦄,
    Formula a b c → finrank F₃ P = 1 → s.ncard = 9 →
    readWidth a (perp (byCols P)) s ≤ 2 →
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ hull a s ≤ byCols Q

theorem Ray.of_physical (hu : CpCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) (hs : s.ncard = 9) :
    Ray a b c sᶜ (normal P) := by
  have hl := normal_line hp
  have he : active a (byCols (normal P)) ⊆ sᶜ := by
    rw [← perp_rows];exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)
  have := Cp.ruling13 hn h hl he
  have := ncard_parts s
  exact ⟨⟨h,hl,Set.eq_of_subset_of_ncard_le he (by
    have := Cp.ruling13 hn h hl (.refl _)
    omega)⟩,hu,hn,by omega⟩

theorem peak (hu : CpCaps I) (hn : Fintype.card I ≤ 22) (hf : Bound I)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P)
    (hs : s.ncard = 9) :
    ∃ (L : Lines F₃) (S : Family F₃), finrank F₃ L = 1 ∧ S ≤ byCols L ∧
      finrank F₃ S = 2 ∧ (active a S).ncard = 8 := by
  have hr := Ray.of_physical hu hn h hp ha hs
  obtain ⟨S,hS⟩ := hr.peak_pencil hf
  exact ⟨_,_,hr.line,hS⟩

/-- Two confined tests sharing a column direction. -/
structure Core (a b c : I → M F₃) (s t : Set I) (P Q : Lines F₃) (S : Family F₃)
    : Prop extends Ray a b c s P where
  bound : Bound I
  wide : Wide I
  commonLine : finrank F₃ Q = 1
  fixed : S ≤ byCols Q
  dual : S = perp (hull c s)
  live : active c S = t

end

namespace Core

open Ray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s t : Set I} {P Q : Lines F₃}
    {S : Family F₃} (h : Core a b c s t P Q S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {u v w d e f g : Set I} {L R : Lines F₃}
    {T U : Family F₃}

section

include h

theorem sub : t ⊆ sᶜ := by rw [← h.live,h.dual]; exact perp_scope c s

theorem small : t.ncard ≤ 9 := (Set.ncard_mono h.sub).trans h.sizes

theorem two : finrank F₃ S = 2 := by rw [h.dual,h.pencil]

theorem eight : 8 ≤ t.ncard :=
  h.formula.cycle.cycle.panel_pencil_cols h.count h.commonLine h.fixed h.two.ge h.live.le

theorem left : width a t = 6 := by
  have hh := finrank_mono (hull_mono a h.sub)
  have := column_ruling_dim h.commonLine h.fixed
  have := h.two
  have := (h.formula.cycle.cycle.computes h.live.le).right_dim
  have := h.inside
  unfold width at *
  omega

theorem cut_read : extras b Q t + 6 = t.ncard := by
  have he := h.formula.cycle.cycle.active_read (cols_sends h.fixed)
  rw [h.live,h.left] at he
  have := h.eight
  have := h.small
  by_contra hn
  by_cases hu : t.ncard = 9
  · obtain ⟨R,hr,hb⟩ := h.wide h.formula.cycle h.commonLine hu (by unfold extras at *;omega)
    exact h.eight_not_physical (h.toRay.regular h.bound) h.sub h.eight hr hb
  have := h.bound.col h.count h.formula.cycle h.commonLine (s := t) (by unfold extras at *;omega)
  omega

theorem tight : width a t + readWidth b (perp (byCols Q)) t = t.ncard :=
  by rw [h.left,add_comm]; exact h.cut_read

theorem on (hi : i ∈ t) : finrank F₃ (cut c S i) = 1 := by
  have := dim_cut c S (h.live.ge hi)
  have := h.two
  unfold cut;omega

theorem cut_test (hi : i ∈ t) :
    ∃ X ∈ S, X.rank = 1 ∧ seen c X = t \ cell c S i := by
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := cut c S i) (h.on hi).ge
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hx').trans (h.on hi).symm)
  refine ⟨X,hx.1,pure_cols h.commonLine h.fixed _ hx.1 hx',?_⟩
  have ht := active_mono c (cut_le (a := c) (S := S) (i := i))
  rw [← h.live,cell,Set.sdiff_sdiff_cancel_left ht,← he,active_line]

theorem within (i : I) : cell c S i ⊆ t := cell_sub_active.trans h.live.le

theorem split (hi : i ∈ t) :
    width a (cell c S i) + extras b Q (cell c S i) = (cell c S i).ncard ∧
    width a (t \ cell c S i) + extras b Q (t \ cell c S i) = (t \ cell c S i).ncard ∧
    width a t = width a (cell c S i) + width a (t \ cell c S i) ∧
    extras b Q t = extras b Q (cell c S i) + extras b Q (t \ cell c S i) := by
  obtain ⟨X,hx,hxi⟩ := h.live.ge hi
  have ht : t \ (t \ cell c S i) = cell c S i := Set.sdiff_sdiff_cancel_left (h.within _)
  have hh : active c (cut c S i) = t \ cell c S i := by
    have hu := active_mono c (cut_le (a := c) (S := S) (i := i))
    rw [← h.live,cell,Set.sdiff_sdiff_cancel_left hu]
  have hv := h.formula.cycle.cycle.split_count (cols_sends h.fixed) h.live hh cut_le
    h.tight hx (by rw [ht];exact cell_seen hx hxi)
  rwa [ht] at hv

end

structure Solo (c b : I → M F₃) (t : Set I) (S : Family F₃) (Q : Lines F₃) (i : I)
    : Prop where
  mem : i ∈ t
  single : cell c S i = {i}
  vanishes : extras b Q (cell c S i) = 0

def factor (t : Set I) : ℕ := if t.ncard = 8 then 3 else 2

include h

theorem dues (hi : i ∈ t) (hn : ¬ Solo c b t S Q i) :
    (cell c S i).ncard ≤ factor t * extras b Q (cell c S i) := by
  let G := cell c S i
  have hm : 1 ≤ G.ncard := (Set.ncard_pos (s := G)).mpr ⟨i,in_cell (h.live.ge hi)⟩
  have hv : G.ncard = 1 → 1 ≤ extras b Q G := by
    intro he
    by_contra! hz
    refine hn ⟨hi,?_,Nat.lt_one_iff.mp hz⟩
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (in_cell (h.live.ge hi)))
      (by rw [Set.ncard_singleton]; exact he.le)).symm
  have := h.small
  have := h.eight
  change G.ncard ≤ factor t * extras b Q G
  by_cases he : G.ncard = 1
  · have := hv he
    unfold factor;split <;> omega
  obtain ⟨X,hx,hr,hX⟩ := h.cut_test hi
  have hh : wt c X + G.ncard = t.ncard := by
    rw [wt,hX];exact Set.ncard_sdiff_add_ncard_of_subset (h.within i)
  have hc : cPart X = Q := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.fixed hx))
    ((cPart_dim _).trans (hr.trans h.commonLine.symm))
  have hl := (h.formula.cycle.cycle.gives (X := X) (Set.Subset.refl _)).left_space
  rw [hc] at hl
  have hr' : extras b Q (seen c X) + 3 * finrank F₃ Q = width b (seen c X) :=
    exteriorTests_dim hl
  rw [h.commonLine] at hr'
  have hu := h.bound.dyad h.count h.formula.cycle.cycle hr (by omega)
  conv at hr' => lhs;rw [hX]
  have := (h.split hi).2.2.2
  have := h.cut_read
  unfold G factor at *
  split <;> omega

theorem erase (hu : u ⊆ t) (hi : cell c S i ⊆ u) (hit : i ∈ t) :
    extras b Q (cell c S i) + extras b Q (u \ cell c S i) ≤ extras b Q u := by
  let G := cell c S i
  have he : u ∪ t \ G = t := by
    exact Set.Subset.antisymm (Set.union_subset hu Set.sdiff_subset) fun _ hx =>
      by_cases (fun hx' => Or.inl (hi hx')) (fun hx' => Or.inr ⟨hx,hx'⟩)
  have he' : u ∩ (t \ G) = u \ G :=
    Set.Subset.antisymm (fun _ hx => ⟨hx.1,hx.2.2⟩)
      fun _ hx => ⟨hx.1,hu hx.1,hx.2⟩
  have hh := read_submod b (perp (byCols Q)) u (t \ G)
  rw [he,he'] at hh
  have := (h.split hit).2.2.2
  unfold extras G at *;omega

theorem due_total (hu : u ⊆ t) (hc : ∀ i ∈ u, cell c S i ⊆ u)
    (hn : ∀ i ∈ u, ¬ Solo c b t S Q i) : u.ncard ≤ factor t * extras b Q u := by
  induction u using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h u ih =>
    rcases u.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · rw [h0,Set.ncard_empty]; exact Nat.zero_le _
    have hv := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi)
    have hm : 1 ≤ (cell c S i).ncard :=
      (Set.ncard_pos (s := _)).mpr ⟨i,in_cell (h.live.ge (hu hi))⟩
    have hu' := ih (u \ cell c S i) (by change (u \ cell c S i).ncard < u.ncard;omega)
      (Set.sdiff_subset.trans hu) (by
        intro j hj k hk
        exact ⟨hc j hj.1 hk,fun he => hj.2 (by
          rw [cell_eq he,← cell_eq hk];exact in_cell (h.live.ge (hu hj.1)))⟩)
      (fun j hj => hn j hj.1)
    have := h.dues (hu hi) (hn _ hi)
    have hh := Nat.mul_le_mul_left (factor t) (h.erase hu (hc _ hi) (hu hi))
    rw [Nat.mul_add] at hh
    omega

theorem two_solos : ∃ i j, Solo c b t S Q i ∧ Solo c b t S Q j ∧ i ≠ j := by
  have hh : factor t * extras b Q t + 2 ≤ t.ncard := by
    have := h.cut_read
    have := h.eight
    have := h.small
    unfold factor;split <;> omega
  obtain ⟨i,hi⟩ : ∃ i, Solo c b t S Q i := by
    by_contra! hnone
    have := h.due_total (.refl _) (fun i _ => h.within i) (fun i _ => hnone i)
    omega
  by_contra! bad
  have hu : ∀ j ∈ (t \ {i}), cell c S j ⊆ t \ {i} := by
    intro j hj k hk
    refine ⟨h.within j hk,?_⟩
    rintro rfl
    apply hj.2
    rw [← hi.single,← cell_eq hk]; exact in_cell (h.live.ge hj.1)
  have he := h.due_total Set.sdiff_subset hu (fun j hj hj' => hj.2 (bad i j hi hj').symm)
  have := Nat.mul_le_mul_left (factor t) (read_mono b (perp (byCols Q))
    (Set.sdiff_subset : t \ {i} ⊆ t))
  have hs := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hi.mem)
  rw [Set.ncard_singleton] at hs
  unfold extras at *;omega

omit h [Fintype I] in
theorem Solo.blank (hi : Solo c b t S Q i) : b i ∈ byCols Q := by
  have hv := (read_zero b (perp (byCols Q)) _).mp hi.vanishes
  rw [← perp_perp (byCols Q)]
  exact inactive.mp (hv (by rw [hi.single];exact Set.mem_singleton _))

theorem Solo.width (hi : Solo c b t S Q i) : width a (cell c S i) = 1 := by
  have he := (h.split hi.mem).1
  rw [hi.vanishes,add_zero,hi.single,Set.ncard_singleton] at he
  rwa [hi.single]

theorem short : S = byCols Q ⊓ byRows (normal P) := by
  refine Submodule.eq_of_le_of_finrank_le
    (le_inf h.fixed (by rw [h.dual]; exact h.block)) ?_
  rw [h.two,← h.plane]
  exact (column_ruling_dim h.commonLine inf_le_left).trans
    (finrank_mono (right_min.mpr inf_le_right))

theorem test (hx : X ∈ byRows (normal P)) (hx' : X ∉ S) :
    ∃ D ∈ perp (byCols Q), D * X ∈ S ∧ D * X ≠ 0 := by
  have hn : ¬ ∀ i, X.col i ∈ Q := fun he => hx' (by rw [h.short];exact ⟨he,hx⟩)
  obtain ⟨k,hk⟩ := not_forall.mp hn
  obtain ⟨r,hr,hr'⟩ : ∃ r ∈ normal Q, r ⬝ᵥ X.col k ≠ 0 := by
    by_contra! h0
    exact hk (by rw [← normal_normal Q]; exact normal_mem.mpr fun w hw => by rw [dotProduct_comm,h0 w hw])
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := Q) h.commonLine.ge
  have he : r ᵥ* X ∈ normal P := by
    rw [← mulVec_transpose]
    exact ((cPart_le (X := Xᵀ) (P := normal P)).mpr (show Xᵀ ∈ byCols (normal P) by
      change Xᵀᵀ ∈ byRows (normal P);rwa [transpose_transpose])) ⟨r,rfl⟩
  have hh : r ᵥ* X ≠ 0 := fun h0 => hr' (by rw [← vecMul_apply,h0];rfl)
  refine ⟨dy q r,by rw [perp_cols];exact dy_rows hr _,?_⟩
  rw [h.short,dy,vecMulVec_mul]
  exact ⟨⟨dy_cols hq _,dy_rows he _⟩,dy_ne hq0 hh⟩

theorem input (hi : Solo c b t S Q i) :
    ∃ Z ∈ perp (hull a (t \ {i})), i ∈ seen a Z := by
  have hw := (h.split hi.mem).2.2.1
  rw [Solo.width h hi,hi.single] at hw
  obtain ⟨Z,hz,hn⟩ := outside (A := perp (hull a (t \ {i}))) (B := perp (hull a t))
    (by have := dim_perp_hull a (t \ {i});have := dim_perp_hull a t;omega)
  refine ⟨Z,hz,fun h0 => hn (mem_perp_hull.mpr ?_)⟩
  intro j hj
  by_cases he : j = i
  · rwa [he]
  exact mem_perp_hull.mp hz j ⟨hj,he⟩

theorem scalar (hz : Z ∈ perp (hull a (t \ {i})))
    (hx : seen c X ∩ active b (byCols (F₃ ∙ x)) ⊆ t) :
    (X * Z) *ᵥ x = (trace (c i * X) * trace (a i * Z)) • (b i *ᵥ x) := by
  rw [h.formula.cycle.cycle.output,Matrix.sum_mulVec]
  rw [Finset.sum_eq_single i,Matrix.smul_mulVec]
  · intro j _ hj
    by_cases hj' : j ∈ seen c X
    · by_cases hh : j ∈ active b (byCols (F₃ ∙ x))
      · rw [mem_perp_hull.mp hz j ⟨hx ⟨hj',hh⟩,hj⟩,mul_zero,zero_smul,Matrix.zero_mulVec]
      have he := inactive.mp hh
      rw [perp_cols] at he
      rw [Matrix.smul_mulVec,mulVec_normal he,smul_zero]
    · rw [show trace (c j * X) = 0 from not_ne_iff.mp hj',zero_mul,zero_smul,Matrix.zero_mulVec]
  · exact fun hn => False.elim (hn (mem_univ i))

theorem absent (hi : Solo c b t S Q i) (hx : seen c X ∩ active b (byCols (F₃ ∙ x)) ⊆ t)
    (hd : D ∈ perp (byCols Q)) (hy : D * X ∈ S)
    (hv : i ∈ active b (byCols (F₃ ∙ x))) : i ∉ seen c (D * X) := by
  obtain ⟨Z,hz,hiZ⟩ := h.input hi
  have hh : (D * X * Z) *ᵥ x = 0 := by
    rw [Matrix.mul_assoc,← mulVec_mulVec,h.scalar hz hx,Matrix.mulVec_smul,mulVec_mulVec,
      perp_cols_mul hd hi.blank,Matrix.zero_mulVec,smul_zero]
  have hs : seen c (D * X) ∩ active b (byCols (F₃ ∙ x)) ⊆ t :=
    Set.inter_subset_left.trans ((seen_active c hy).trans h.live.le)
  rw [h.scalar hz hs] at hh
  intro hiY
  exact smul_ne_zero (mul_ne_zero hiY hiZ) (fun he => hidden_line he hv) hh

theorem sees_one (hi : Solo c b t S Q i) (hj : Solo c b t S Q j)
    (hne : i ≠ j) (hy : Y ∈ S) (hy' : Y ≠ 0) : i ∈ seen c Y ∨ j ∈ seen c Y := by
  by_contra! hnone
  have hh : Y ∈ cut c S i := ⟨hy,not_ne_iff.mp hnone.1⟩
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hh)
    ((finrank_span_singleton hy').trans (h.on hi.mem).symm)
  exact hne (show j ∈ ({i} : Set I) by
    rw [← hi.single,cell,← he,active_line]; exact ⟨h.live.ge hj.mem,hnone.2⟩).symm

theorem cover (hv : v = active b (byCols (F₃ ∙ x))) (hg : v ⊆ t ∪ g)
    (hu : extras c P g ≤ 3) (hi : Solo c b t S Q i) (hj : Solo c b t S Q j)
    (hne : i ≠ j) (hi' : i ∈ v) (hj' : j ∈ v) : False := by
  let U := byRows (normal P) ⊓ perp (hull c g)
  have he := read_sum c (perp (byCols P)) g
  rw [perp_cols,rows_dim,h.plane] at he
  unfold extras at hu
  rw [perp_cols] at hu
  obtain ⟨X,hx,hx'⟩ := outside (A := U) (B := S) (by rw [h.two];unfold U;omega)
  have hh : seen c X ∩ active b (byCols (F₃ ∙ x)) ⊆ t := by
    rintro k ⟨hk,hk'⟩
    exact (hg (hv.ge hk')).resolve_right (fun he => hk (mem_perp_hull.mp hx.2 k he))
  obtain ⟨D,hd,hy,hy'⟩ := h.test hx.1 hx'
  exact (h.sees_one hi hj hne hy hy').elim
    (h.absent hi hh hd hy (hv.le hi')) (h.absent hj hh hd hy (hv.le hj'))

theorem outside_extras : extras c P (sᶜ \ t) ≤ 1 := by
  have := h.sizes
  have := h.eight
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  exact (read_le _ _ _).trans (by omega)

theorem avoid (hk : k ∈ s) (hk' : (group a P k).ncard = 5)
    (hv : v = active b (byCols (F₃ ∙ x))) (hv' : v ⊆ (s \ group a P k)ᶜ)
    (hi : Solo c b t S Q i) (hj : Solo c b t S Q j)
    (hne : i ≠ j) (hi' : i ∈ v) (hj' : j ∈ v) : False := by
  apply h.cover (g := group a P k ∪ (sᶜ \ t)) hv _ _ hi hj hne hi' hj'
  · intro l hl
    by_cases hlt : l ∈ t
    · exact Or.inl hlt
    by_cases hls : l ∈ s
    · exact Or.inr (Or.inl (by_contra (fun he => hv' hl ⟨hls,he⟩)))
    exact Or.inr (Or.inr ⟨hls,hlt⟩)
  · have := h.toRay.types hk
    have := h.outside_extras
    have := read_union c (perp (byCols P)) (group a P k) (sᶜ \ t)
    unfold extras at *;omega

theorem rotate :
    ∃ (k i : I) (x : V F₃) (v : Set I),
      k ∈ s ∧ (group a P k).ncard = 5 ∧
      Ray b c a v (F₃ ∙ x) ∧ x ≠ 0 ∧ group a P k ⊆ v ∧
      (∀ j, (group a P k ∩ group b (F₃ ∙ x) j).ncard ≤ 1) ∧
      Solo c b t S Q i ∧ i ∈ v ∧ 7 ≤ (v ∩ t).ncard := by
  obtain ⟨k,hk,hk'⟩ := h.toRay.peak h.bound
  have hw : 3 ≤ width b (group a P k) := by
    have := (h.toRay.split hk).1
    have := h.toRay.types hk
    unfold extras at *;omega
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (A := P) h.line.ge
  let x := a k *ᵥ p
  let v := active b (byCols (F₃ ∙ x))
  let G := group a P k
  have hx : x ≠ 0 := h.toRay.visible hp hp0 hk
  have hv : v ⊆ (s \ G)ᶜ := h.toRay.across hk hw hp hp0
  have hl := finrank_span_singleton (K := F₃) hx
  have hh : 13 ≤ v.ncard := Cp.ruling13 h.count h.formula.cycle hl (.refl _)
  have he : v.ncard + (vᶜ \ (s \ G)).ncard ≤ 14 := by
    have := ncard_parts v
    have := Set.ncard_sdiff_add_ncard_of_subset (show s \ G ⊆ vᶜ from
      fun _ hh hn => hv hn hh)
    have := Set.ncard_sdiff_add_ncard_of_subset (h.toRay.sub k)
    have := h.size
    have := h.count
    unfold G at *;omega
  obtain ⟨i,j,hi,hj,hij⟩ := h.two_solos
  have hn : ∃ o ∈ t, o ∉ v := by
    by_contra! hnone
    exact h.avoid (x := x) hk hk' rfl hv hi hj hij (hnone _ hi.mem) (hnone _ hj.mem)
  obtain ⟨o,ho,ho'⟩ := hn
  have h₀ : o ∈ vᶜ \ (s \ G) := ⟨ho',fun hz => h.sub ho hz.1⟩
  have hm := (Set.ncard_pos (s := vᶜ \ (s \ G))).mpr ⟨o,h₀⟩
  have hu : ∀ l ∉ v, l ∉ s \ G → l = o := fun l hl hls =>
    (Set.ncard_le_one (s := vᶜ \ (s \ G))).mp (show (vᶜ \ (s \ G)).ncard ≤ 1 by omega) l ⟨hl,hls⟩ _ h₀
  have hg : G ⊆ v := by
    intro l hl
    by_contra hz
    exact h.sub ho ((hu l hz (fun hls => hls.2 hl)) ▸ h.toRay.sub k hl)
  obtain ⟨i',hi'',hi'⟩ : ∃ l, Solo c b t S Q l ∧ l ∈ v := by
    by_contra! hn
    exact hij ((hu i (hn _ hi) (fun he => h.sub hi.mem he.1)).trans
      (hu j (hn _ hj) (fun he => h.sub hj.mem he.1)).symm)
  refine ⟨k,i',x,v,hk,hk',⟨⟨h.formula.cycle,hl,rfl⟩,h.caps,h.count,by omega⟩,hx,hg,
    fun _ => h.toRay.sparse hk hw hp hp0,hi'',hi',?_⟩
  have hv' : (t \ v).ncard ≤ 1 := (Set.ncard_le_one (s := t \ v)).mpr (fun l hl m hm =>
    (hu l hl.2 (fun he => h.sub hl.1 he.1)).trans (hu m hm.2 (fun he => h.sub hm.1 he.1)).symm)
  have := h.eight
  have hw := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_right : v ∩ t ⊆ t)
  rw [show t \ (v ∩ t) = t \ v by ext; simp] at hw
  omega

end Core

namespace Ray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    (h : Ray a b c s P) {i j k l o : I} {X Y Z D E : M F₃} {x y z p q : V F₃}
    {t v w d e f : Set I} {L R Q : Lines F₃} {S T : Family F₃}
include h

theorem cover_cost (hf : Bound I) (ht : t ⊆ s) (hc : Whole a P t)
    (hs : ∀ i, (v ∩ group a P i).ncard ≤ 1) :
    2 * extras c P t + (v ∩ t).ncard ≤ t.ncard := by
  induction t using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h t ih =>
    rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · have h₁ := read_le c (perp (byCols P)) t
      rw [h0,Set.ncard_empty] at h₁
      rw [h0,Set.ncard_empty,Set.inter_empty,Set.ncard_empty]
      unfold extras;omega
    have := h.types (ht hi)
    have := h.full_size hf (ht hi)
    have hh := Set.ncard_sdiff_add_ncard_of_subset (hc _ hi)
    have := ih (t \ group a P i) (by change (t \ group a P i).ncard < t.ncard;omega)
      (Set.sdiff_subset.trans ht) (hc.erase i)
    have := h.erase ht hi hc
    have := hs i
    have h₁ := Set.ncard_le_ncard (show v ∩ t ⊆ (v ∩ group a P i) ∪ (v ∩ (t \ group a P i)) from
      fun _ hx => by_cases (fun hj => Or.inl ⟨hx.1,hj⟩) (fun hj => Or.inr ⟨hx.1,hx.2,hj⟩))
    have := Set.ncard_union_le (v ∩ group a P i) (v ∩ (t \ group a P i))
    omega

theorem covered (hf : Bound I) (hv : v ⊆ s) (hv' : v.ncard = 5)
    (hs : ∀ i, (v ∩ group a P i).ncard ≤ 1) (hi : i ∈ s) :
    (v ∩ group a P i).ncard = 1 ∧
    (group a P i).ncard = 2 * extras c P (group a P i) + 1 := by
  have he := h.cover_cost hf Set.sdiff_subset (h.whole.erase i) hs
  have := h.types hi
  have := h.full_size hf hi
  have := h.erase (Set.Subset.refl _) hi h.whole
  have h₁ := Set.ncard_le_ncard (show v ⊆ (v ∩ group a P i) ∪ (v ∩ (s \ group a P i)) from
      fun _ hx => by_cases (fun hj => Or.inl ⟨hx,hj⟩) (fun hj => Or.inr ⟨hx,hv hx,hj⟩))
  have := Set.ncard_union_le (v ∩ group a P i) (v ∩ (s \ group a P i))
  have := hs i
  have := h.size
  have := h.excess
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub i)
  unfold extras at *;omega

theorem third (hf : Bound I) (hi : i ∈ s)
    (hj : j ∈ group a P i) (hne : j ≠ i)
    (hv : (group a P i).ncard = 2 * extras c P (group a P i) + 1)
    (hw : width b (group a P i) < 3) :
    ∃ k ∈ group a P i, k ≠ i ∧ k ≠ j ∧
      ∀ X, i ∈ seen b X → j ∉ seen b X → k ∈ seen b X := by
  let G := group a P i
  have hi' : i ∈ G := in_cell (h.scope.ge hi)
  have hc : G.ncard = 3 ∧ width b G = 2 := by
    have := Set.ncard_le_ncard (show {j,i} ⊆ G from Set.insert_subset hj
      (Set.singleton_subset_iff.mpr hi'))
    rw [Set.ncard_pair hne] at this
    have := h.types hi
    have := h.full_size hf hi
    have := (h.split hi).1
    unfold G extras at *;omega
  obtain ⟨k,hk,hk'⟩ := Set.not_subset.mp (show ¬ G ⊆ {j,i} from by
    intro he
    have := Set.ncard_le_ncard he
    rw [Set.ncard_pair hne,hc.1] at this
    omega)
  have hk'' : k ≠ j := fun hz => hk' (Or.inl hz)
  refine ⟨k,hk,fun hz => hk' (Or.inr hz),hk'',?_⟩
  have he := h.least.apart h.formula hj.1 ((cell_eq hj).le hk) hk''.symm
  obtain ⟨u,v,hh⟩ := he.expand hc.2 (mem_hull b hk) (mem_hull b hj) (mem_hull b hi')
  intro X hx hj' hn
  apply hx
  rw [hh,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,trace_add,trace_smul,trace_smul,
    hn,show trace (b j * X) = 0 from not_ne_iff.mp hj',smul_zero,smul_zero,add_zero]

end Ray

namespace Core

open Ray

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s t : Set I} {P Q : Lines F₃}
    {S : Family F₃} (h : Core a b c s t P Q S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q : V F₃} {u v w d e f g : Set I} {L R : Lines F₃}
    {T U : Family F₃}
include h

theorem crossing (hv : Ray b c a v (F₃ ∙ x)) (hx : x ≠ 0)
    (hi : Solo c b t S Q i) (hi' : i ∈ v) (he : 7 ≤ (v ∩ t).ncard) :
    width c (group b (F₃ ∙ x) i) < 3 := by
  by_contra! hlarge
  have hn := hv.visible (mem_span_singleton_self _) hx hi'
  have hu : F₃ ∙ (b i *ᵥ x) = Q := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ((cPart_le.mpr hi.blank) ⟨x,rfl⟩))
    ((finrank_span_singleton hn).trans h.commonLine.symm)
  have hc := hv.across hi' hlarge (mem_span_singleton_self _) hx
  rw [hu] at hc
  have hl := h.live.ge.trans ((active_mono _ h.fixed).trans hc)
  have hh : v ∩ t ⊆ group b (F₃ ∙ x) i := fun _ hz =>
    by_contra fun ht => hl hz.2 ⟨hz.1,ht⟩
  have := Set.ncard_mono hh
  have := hv.cap hi'
  omega

theorem impossible : False := by
  obtain ⟨k,i,x,v,hk,hk',hv,hx,hg,hs,hi,hi',he⟩ := h.rotate
  obtain ⟨hu,hw⟩ := hv.covered h.bound hg hk' hs hi'
  obtain ⟨j,hjg,hj⟩ := (Set.ncard_pos (s := _)).mp (hu.ge.trans' (show 0 < 1 by decide))
  have hjs := h.toRay.sub k hjg
  have hne : j ≠ i := fun hh => h.sub hi.mem (hh ▸ hjs)
  obtain ⟨l,_,hli,_,hc⟩ := hv.third h.bound hi' hj hne hw (h.crossing hv hx hi hi' he)
  have ht : i ∈ cell c S l := by
    refine ⟨h.live.ge hi.mem,?_⟩
    rintro ⟨Y,hY,hYi⟩
    exact hc Y hYi (fun hx => hx (mem_perp_hull.mp (h.dual.le hY.1) j hjs)) hY.2
  obtain ⟨X,hX,hXi⟩ := h.live.ge hi.mem
  have hl : l ∈ active c S :=
    ⟨X,hX,hc X hXi (fun hx => hx (mem_perp_hull.mp (h.dual.le hX) j hjs))⟩
  exact hli (hi.single.le ((cell_eq ht).le (in_cell hl)))

end Core

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z D E F : M F₃}
    {S T H G : Family F₃} {P Q L R : Lines F₃} {p q r x y z u v w : V F₃}
    {s t d e f : Set I} {i j k l : I}

theorem neighbor (hu : CpCaps I) (hn : Fintype.card I ≤ 22) (hf : Bound I)
    (hw : Wide I) (h : Formula a b c) (hp : finrank F₃ P = 2)
    (ha : hull a s ≤ byRows P) (hs : s.ncard = 9)
    (hl : finrank F₃ L = 1) (hr : S ≤ byCols L ∨ S ≤ byRows L)
    (hd : 2 ≤ finrank F₃ S) (ht : active c S ⊆ s) : False := by
  have H := Ray.of_physical hu hn h hp ha hs
  have he : S ≤ perp (hull c sᶜ) := fun X hX => mem_perp_hull.mpr
    (fun i hi => not_ne_iff.mp (fun hn => hi (ht ⟨X,hX,hn⟩)))
  have hh := Submodule.eq_of_le_of_finrank_le he (by rw [H.pencil];exact hd)
  rcases hr with h₁|h₂
  · have hc : Core a b c sᶜ (active c S) (normal P) L S :=
      ⟨H,hf,hw,hl,h₁,hh,rfl⟩
    exact hc.impossible
  exact H.no_row (H.regular hf) hl (hh.ge.trans h₂)

theorem Wide.nine (hw : Wide I) (hu : CpCaps I) (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 1) (hs : s.ncard = 9)
    (ha : readWidth a (perp (byCols P)) s ≤ 2) : False := by
  obtain ⟨Q,hq,hb⟩ := hw h hp hs ha
  have he := flip_subset hb
  rw [← turn_hull,turn_cols] at he
  have hh := (Ray.of_physical hu hn h.flip hq he hs).inside
  rw [compl_compl,flip_width] at hh
  have ht := Panel.read_extra a (byCols P) s
  have hv := finrank_mono (inf_le_right (a := hull a s) (b := byCols P))
  rw [cols_dim,hp] at hv
  omega

theorem Wide.four (hw : Wide I) (hu : CpCaps I) (hn : Fintype.card I ≤ 22)
    (h : Formula a b c) (hp : finrank F₃ P = 2) (hl : S ≤ byCols P)
    (hd : 4 ≤ finrank F₃ S) (ha : active a S ⊆ s) : 14 ≤ s.ncard := by
  by_contra! hsmall
  have := Near.twenty_two h
  have := ncard_parts s
  have := hu.four13 h hp hl hd ha
  apply hw.nine hu hn h.flip (normal_line hp) (s := sᶜ) (by omega)
  rw [perp_cols,normal_normal,← turn_cols,turn_read]
  have he : S ≤ perp (hull a sᶜ) := fun X hX => mem_perp_hull.mpr
    (fun i hi => not_ne_iff.mp (fun hn => hi (ha ⟨X,hX,hn⟩)))
  have := finrank_mono (le_inf hl he)
  have hh := read_sum a (byCols P) sᶜ
  rw [cols_dim,hp] at hh
  omega

theorem of_wide (hu : CpCaps I) (hn : Fintype.card I ≤ 22) (hf : Bound I)
    (hw : Wide I) : CqMiddle I where
  toCpCaps := hu
  four14 := hw.four hu hn
  five17 := fun h hp hl hd ha => hf h hp hl hd ha
  neighbor := neighbor hu hn hf hw
  peak := peak hu hn hf

namespace Triple

open High

omit [Fintype I] in
theorem face_meet (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 3)
    (hT : T ≤ rectangle P Q) (hd' : finrank F₃ T = 2) :
    ∃ X ∈ S, X ∈ T ∧ X ≠ 0 := by
  have he := finrank_mono (sup_le hl hT)
  rw [rect_dim hp,hq] at he
  have := finrank_sup_add_finrank_inf_eq S T
  obtain ⟨X,⟨hs,ht⟩,hx⟩ := nonzero_of_dim (A := S ⊓ T) (by omega)
  exact ⟨X,hs,ht,hx⟩

omit [Fintype I] in
theorem face_direction (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 3)
    (hx : x ∈ P) (hx0 : x ≠ 0) : ∃ p ∈ Q, p ≠ 0 ∧ dy x p ∈ S := by
  have he : Q.map (fan x) ≤ rectangle P Q := by
    rintro _ ⟨q,hq',rfl⟩
    exact dy_rect hx hq'
  obtain ⟨_,hX,⟨p,hp',rfl⟩,h₀⟩ := face_meet hp hq hl hd he
    (by rw [dim_inj _ _ (dy_inj hx0),hq])
  exact ⟨p,hp',fun he => h₀ (by rw [he,map_zero]),hX⟩

omit [Fintype I] in
theorem combined (hxy : Apart F₃ x y) (hr : r ≠ 0)
    {u v : F₃} (he : dy (x+y) r = u • dy x p + v • dy y q) : p ∈ F₃ ∙ r := by
  obtain ⟨a,ha,hb⟩ := hxy.dual_first
  have hh := congrArg (fun M => a ᵥ* M) he
  simp only [dy,Matrix.vecMul_add,Matrix.vecMul_smul,vecMul_vecMulVec,dotProduct_add,
    dotProduct_comm a x,dotProduct_comm a y,ha,hb,add_zero,one_smul,zero_smul,smul_zero] at hh
  have hu : u ≠ 0 := fun h0 => hr (by rw [hh,h0,zero_smul])
  exact (Submodule.smul_mem_iff _ hu).mp (hh ▸ mem_span_singleton_self r)

omit [Fintype I] in
theorem face_basis (hp : finrank F₃ P = 2) (hq : finrank F₃ Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank F₃ S = 3) : HasBasis S := by
  by_contra hn
  obtain ⟨x,hx,y,hy,hxy⟩ := some_pair hp.ge
  obtain ⟨p,hp',hp0,hxp⟩ := face_direction hp hq hl hd hx hxy.1
  obtain ⟨q,hq',hq0,hyq⟩ := face_direction hp hq hl hd hy hxy.ne
  obtain ⟨r,hr',hr0,hzr⟩ := face_direction hp hq hl hd (add_mem hx hy)
    (show x+y ≠ 0 from fun hh => hxy.2 (by rw [eq_neg_of_add_eq_zero_right hh];exact neg_mem (mem_span_singleton_self _)))
  let T := F₃ ∙ dy x p ⊔ F₃ ∙ dy y q
  have ha : Apart F₃ (dy x p) (dy y q) :=
    ⟨dy_ne hxy.1 hp0,fun he => hxy.2 ((dy_cols_iff hq0).mp
      ((span_singleton_le_iff_mem _ _).mpr (dy_cols (mem_span_singleton_self x) p) he))⟩
  have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hxp)
    ((span_singleton_le_iff_mem _ _).mpr hyq)
  have ht' : HasPair T := ⟨_,mem_sup_left (mem_span_singleton_self _),_,
    mem_sup_right (mem_span_singleton_self _),ha,dy_rank hxy.1 hp0,dy_rank hxy.ne hq0⟩
  have hz : dy (x+y) r ∈ T := outer_dyad hd ht ha.dim ht' hn hzr
    (dy_rank (fun he => hxy.2 (by rw [eq_neg_of_add_eq_zero_right he];exact neg_mem (mem_span_singleton_self _))) hr0)
  obtain ⟨u,v,he⟩ := ha.expand (show finrank F₃ T = 2 from ha.dim)
    (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) hz
  have hpr := combined hxy hr0 he
  rw [add_comm x y,add_comm (u • dy x p)] at he
  have hqr := combined hxy.symm hr0 he
  have he' : T ≤ byRows (F₃ ∙ r) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows hpr _))
    ((span_singleton_le_iff_mem _ _).mpr (dy_rows hqr _))
  obtain ⟨w,hw,hw'⟩ := outside (A := Q) (B := F₃ ∙ r)
    (by rw [finrank_span_singleton hr0,hq];decide)
  have hw0 : w ≠ 0 := fun h0 => hw' (h0 ▸ zero_mem _)
  have hew : rectangle P (F₃ ∙ w) ≤ rectangle P Q :=
    inf_le_inf_left _ (rows_sub ((span_singleton_le_iff_mem _ _).mpr hw))
  obtain ⟨X,hX,hX',hX0⟩ := face_meet hp hq hl hd hew
    (by rw [rect_dim hp,finrank_span_singleton hw0])
  have hrX := pure_rows (finrank_span_singleton hw0) inf_le_right _ hX' hX0
  have hh := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hX'.2)
    ((rPart_dim _).trans (hrX.trans (finrank_span_singleton hw0).symm))
  exact hw' ((rPart_le.mpr (he' (outer_dyad hd ht ha.dim ht' hn hX hrX)))
    (hh.ge (mem_span_singleton_self w)))

end Triple

structure Four (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop where
  formula : Formula a b c
  count : Fintype.card I ≤ 22
  caps : CpCaps I
  plane : finrank F₃ P = 2
  block : S ≤ byCols P
  dim : finrank F₃ S = 4
  scope : active a S = s
  stages : s.ncard = 13 ∨ (s.ncard = 14 ∧ CqCaps I)

namespace Four

theorem thirteen (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hu : CpCaps I) (hp : finrank F₃ P = 2)
    (hl : S ≤ byCols P) (hd : finrank F₃ S = 4) (hs : active a S ⊆ s)
    (ht : s.ncard ≤ 13) : Four a b c s P S := by
  have hh := hu.four13 h hp hl hd.ge hs
  have hv := hu.four13 h hp hl hd.ge (.refl _)
  exact ⟨h,hn,hu,hp,hl,hd,Set.eq_of_subset_of_ncard_le hs (ht.trans hv),
    Or.inl (le_antisymm ht hh)⟩

theorem fourteen (hu : CqCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 4)
    (hs : active a S = s) (ht : s.ncard = 14) : Four a b c s P S :=
  ⟨h,hn,hu.toCpCaps,hp,hl,hd,hs,Or.inr ⟨ht,hu⟩⟩

theorem seven (hu : CqCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hp : finrank F₃ P = 2) (hc : byCols P ≤ hull a t) (ht : 13 ≤ t.ncard) :
    8 ≤ width a t := by
  by_contra! hsmall
  have hh := dim_perp_hull a t
  have hh' := (hu.pencil10 h.flip (normal_line hp) (flip_subset (perp_hull_le_rows hc))
    (by rw [turn_dim];omega) rfl).1
  rw [flip_active] at hh'
  have := Set.ncard_mono (perp_scope a t)
  have := ncard_parts t
  omega

end Four

end

namespace Four

variable {I : Type} [Fintype I] {a b c : I → M F₃} {s : Set I} {P : Lines F₃}
    {S : Family F₃} (h : Four a b c s P S) {i j k l o : I}
    {X Y Z D E : M F₃} {x y z p q r u v w : V F₃} {t d e f g : Set I} {L R Q : Lines F₃}
    {T U : Family F₃}
include h

theorem computes : Computes a b c s S := h.formula.computes h.scope.le

theorem true_left : byCols P ≤ hull c s := h.computes.has_plane h.plane h.block h.dim.ge

theorem lower (ht : 10 ≤ t.ncard) (hl : byCols P ≤ hull c t) : 7 ≤ width c t := by
  by_contra! hsmall
  have he := Submodule.eq_of_le_of_finrank_le hl (by
    rw [cols_dim,h.plane];exact Nat.le_of_lt_succ hsmall)
  have := Cp.physical9' h.count h.formula.cycle.cycle h.plane he.ge
  omega

theorem length : 13 ≤ s.ncard ∧ s.ncard ≤ 14 := by
  rcases h.stages with hn|⟨hn,_⟩ <;> omega

theorem least : LeastSupport a S := by
  intro a' b' c' h'
  rw [h.scope]
  rcases h.stages with hn|⟨hn,hu⟩
  · rw [hn]; exact h.caps.four13 h' h.plane h.block h.dim.ge (.refl _)
  rw [hn]; exact hu.four14 h' h.plane h.block h.dim.ge (.refl _)

theorem no_square (hq : finrank F₃ Q = 2) (hs : S = rectangle P Q) : False := by
  have ht := h.computes
  have hc := h.true_left
  have hb : byRows Q ≤ hull b s := by
    have hu := ht.flip.has_plane hq
      (flip_subset (show S ≤ byRows Q from hs.le.trans inf_le_right))
      (by rw [turn_dim,h.dim])
    have hv := flip_subset hu
    rwa [turn_hull,turn_twice,turn_cols] at hv
  rcases h.stages with hn|⟨hn,hu⟩
  · have : 14 ≤ s.ncard := h.caps.square14 h.formula h.plane hq (by rw [← hs];exact h.scope.le)
    omega
  have := seven hu h.count h.formula.cycle.cycle h.plane hc (by omega)
  have hv := flip_subset hb
  rw [turn_rows,← turn_hull] at hv
  have hb' := seven hu h.count h.formula.cycle.flip hq hv (by omega)
  rw [flip_width] at hb'
  have he : Cost I S 11 := by rw [hs]; exact square_lb _ h.plane hq
  have hh := he.joint ht h.scope.ge h.block (hs.le.trans inf_le_right)
  rw [h.plane,hq] at hh
  omega

theorem long : finrank F₃ (rightDirs S) = 3 := by
  have := rect_bound h.plane h.block
  have := h.dim
  have ht := (rightDirs S).finrank_le
  rw [dimV] at ht
  by_contra he
  have hh : finrank F₃ (rightDirs S) = 2 := by omega
  exact h.no_square hh (rect_full h.plane h.block h.dim hh).symm

end Four

end

end Lemmata.MatmulRank23.Ternary.Cq
