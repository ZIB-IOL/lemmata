module

public import Lemmata.MatmulRank23.Ternary.BlockInterior2
public import Lemmata.MatmulRank23.Ternary.BlockProjection2

/-!
# Projections and supported tests (3 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Splice

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {A Z B C D : Space K I}
    {x y z w u v : I → K} {i j : I}

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

abbrev labelled := spots H.C
abbrev marked := spots H.D ∩ H.labelled
abbrev N₀ := H.τ * H.n
abbrev beta := H.Z₀ * H.N₀
abbrev principal := H.Z₀ * H.R
abbrev sec₁ := H.Z₁ * H.L₀
abbrev sec₂ := H.Z₁ * H.N₀

theorem hit_F : Hit H.F i ↔ Hit H.C i := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    exact ⟨_,H.F_scaled hx,mul_ne_zero (H.live _) hx'⟩
  rintro ⟨_,⟨y,hy,rfl⟩,hh⟩
  exact ⟨_,hy,right_ne_zero_of_mul (show H.τ i * y i ≠ 0 from hh)⟩

theorem at_label (hi : i ∈ H.labelled) : Hit H.AC i :=
  hit_mult (hit_all (A := H.A) ⟨_,H.unit⟩ i) hi le_rfl

theorem at_mark (hi : i ∈ H.marked) : H.r i = 0 ∧ H.l i = 0 := by
  obtain ⟨u,hu,hu'⟩ := H.reach hi.2
  have he : H.r i = 0 := (mul_eq_zero.mp (H.confined hu hi.1)).resolve_right hu'
  refine ⟨he,(mul_eq_zero.mp (show H.z i * H.l i = 0 from ?_)).resolve_left (H.z_live hi.2)⟩
  exact (congrFun H.common i).trans (show H.t i * H.r i = 0 by rw [he,mul_zero])

theorem n_nonzero (hi : i ∈ H.labelled) (hl : H.l i = 0) : H.n i ≠ 0 := by
  obtain ⟨u,hu,hu'⟩ := H.reach hi
  obtain ⟨r,t,rfl⟩ := H.hln.expand H.dim_axis H.hl H.hn hu
  intro h
  exact hu' (by simp only [Pi.add_apply,Pi.smul_apply,hl,h,smul_zero,zero_add])

theorem beta_nonzero (hi : i ∈ H.labelled) (hl : H.l i = 0) : H.beta i ≠ 0 := by
  refine right_ne_zero_of_mul (show H.τ i * H.beta i ≠ 0 from ?_)
  rw [← Pi.mul_apply,beta,N₀,Z₀,H.unwrap]
  exact mul_ne_zero (H.z_live hi) (H.n_nonzero hi hl)

theorem one_mark (hi : i ∈ H.mark g) (hl : H.l i = 0) : H.special g :=
  by_contra fun hn => H.ordinary hi hn hl

theorem marked_group (hi : i ∈ H.mark g) (hs : H.special g) : H.marked ⊆ H.mark g := by
  intro j hj
  have hh : j ∈ H.mark (H.ray j) := ⟨hj.2,rfl⟩
  refine ⟨hj.2,by_contra fun hn => ?_⟩
  have ht := H.fresh_H hh hi hn
  exact H.hln.1 (ht.sparse H.dim_axis H.hl (H.at_mark hj).2 (hs _ hi))

theorem over : H.UF ≤ ann H.N := by
  refine cross_le.mpr ?_
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Z,hz,rfl⟩
  apply mem_ann.mpr
  rintro _ ⟨Y,rfl⟩
  rw [dotProduct_comm,(H.computes hx).words_dot]
  exact mem_perp'.mp hz _ (cols_sends le_rfl hx Y)

theorem max_N : finrank K (ann H.N) = 9 := by
  have he := ann_dim H.N
  rw [H.dim_N,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,H.size] at he
  omega

theorem cross_spots : spots (crossed A H.F) ⊆ H.labelled := by
  intro i hi
  rw [cross_comm] at hi
  exact H.hit_F.mp (hit_cross hi)

theorem ignores (A : Space K s) (T : Set s) :
    cost (crossed A H.F) T = cost (crossed A H.F) (T ∩ H.labelled) := by
  apply le_antisymm _ (subcost _ Set.inter_subset_left)
  rw [cost_ignore _ T]
  exact subcost _ (Set.inter_subset_inter_right _ H.cross_spots)

theorem zero_off (g : Fin 4) :
    ∃ x ∈ H.F, (∀ i ∈ H.mark g, x i = 0) ∧ (∀ i ∈ H.labelled \ H.mark g, x i ≠ 0) := by
  obtain ⟨_,⟨x,hx,rfl⟩,_,he⟩ := H.zero g
  refine ⟨x,hx,fun i hi => (mul_eq_zero.mp ((he _).mpr (Or.inr hi.2))).resolve_left (H.live i),?_⟩
  intro j hj h
  have hz : scale H.τ x j = 0 := by change H.τ j * x j = 0;rw [h,mul_zero]
  exact hj.2 ⟨hj.1,((he _).mp hz).resolve_left (H.live_weight _ ⟨j.property,(H.hit_C j).mp hj.1⟩)⟩

theorem same_group (A : Space K s) (g : Fin 4) :
    cost (crossed A H.F) (H.mark g) = cost A (H.mark g) := by
  rcases (H.mark g).eq_empty_or_nonempty with h0|⟨i,hi⟩
  · rw [h0,cost_zero (by simp),cost_zero (by simp)]
  obtain ⟨x,hx,hx'⟩ := H.hit_F.mpr hi.1
  refine le_antisymm (cost_product _ _ _ _ hx (fun _ hy => H.raw_ratios hi hx hx' hy))
    (cost_cross A hx ?_)
  intro j hj hn
  obtain ⟨y,hy,hy'⟩ := H.hit_F.mpr hj.1
  obtain ⟨t,ht⟩ := H.raw_ratios hi hx hx' hy
  exact hy' (by rw [ht _ hj,hn,mul_zero])

theorem two_groups (A : Space K s) {k : Fin 4} (h : g ≠ k) :
    cost (crossed A H.F) (H.mark g ∪ H.mark k) =
      cost A (H.mark g) + cost A (H.mark k) := by
  have hh := cost_split (crossed A H.F) (H.mark g) (H.mark k)
  rw [H.same_group,H.same_group] at hh
  refine le_antisymm hh ?_
  obtain ⟨x,hx,hx0,hx'⟩ := H.zero_off k
  rw [← H.same_group A k]
  exact disjoint_cost (Set.Subset.refl _) hx
    (fun i hi => hx' _ ⟨hi.1,fun ht => h (hi.2.symm.trans ht.2)⟩) hx0

end Chart

end

namespace Velocity

variable (δ : Velocity K)

abbrev tangent (x : I → K) := K ∙ x ⊔ K ∙ δ.word x

omit [Fintype I] in
theorem change_add (x y : I → K) : δ.word (x+y) = δ.word x + δ.word y :=
  funext fun _ => map_add _ _ _

omit [Fintype I] in
theorem change_smul (t : K) (x : I → K) :
    δ.word (t • x) = δ.d t • x + t • δ.word x := funext fun _ => δ.rule _ _

omit [Fintype I] in
theorem tangent_le : δ.tangent x ≤ A ↔ x ∈ A ∧ δ.word x ∈ A := by
  rw [tangent,sup_le_iff,span_singleton_le_iff_mem,span_singleton_le_iff_mem]

omit [Fintype I] in
theorem tangent_sum (hx : δ.tangent x ≤ A) (hy : δ.tangent y ≤ A) :
    δ.tangent (x + y) ≤ A := by
  obtain ⟨hl,hr⟩ := δ.tangent_le.mp hx
  obtain ⟨hu,hv⟩ := δ.tangent_le.mp hy
  exact δ.tangent_le.mpr ⟨add_mem hl hu,by rw [δ.change_add];exact add_mem hr hv⟩

omit [Fintype I] in
theorem tangent_smul (t : K) (hx : δ.tangent x ≤ A) :
    δ.tangent (t • x) ≤ A := by
  obtain ⟨hl,hr⟩ := δ.tangent_le.mp hx
  exact δ.tangent_le.mpr ⟨smul_mem _ _ hl,by
    rw [δ.change_smul];exact add_mem (smul_mem _ _ hl) (smul_mem _ _ hr)⟩

theorem tangent_bound (x : I → K) : finrank K (δ.tangent x) ≤ 2 :=
  (dim_join _ _).trans (Nat.add_le_add (Twin.one _ _) (Twin.one _ _))

omit [Fintype I] in
theorem tangent_zero {T : Set I} (hx : ∀ i ∈ T, x i = 0) :
    δ.tangent x ≤ (retain K T).ker := by
  refine δ.tangent_le.mpr ⟨discard.mpr hx,discard.mpr ?_⟩
  intro i hi
  change δ.d (x i) = 0
  rw [hx _ hi,map_zero]

end Velocity

omit [Fintype I] in
theorem column_rep {X : M K} {v : V K} (hv : v ≠ 0) (hx : X ∈ byCols (K ∙ v)) :
    ∃ w, X = dy v w := by
  have hh : X ∈ rectangle (K ∙ v) ⊤ := ⟨hx,fun _ => Submodule.mem_top⟩
  rw [ray_rectangle _ hv] at hh
  obtain ⟨w,_,he⟩ := hh
  exact ⟨_,he.symm⟩

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

abbrev Q₀ := H.δ.tangent H.L₀ ⊔ H.δ.tangent H.N₀
abbrev QF := crossed H.Q₀ H.F

theorem angular (hl : H.δ.tangent H.L₀ ≤ A) (hn : H.δ.tangent H.N₀ ≤ A)
    (hu : u ∈ H.axis) : H.δ.tangent (H.τ * u) ≤ A := by
  obtain ⟨x,y,rfl⟩ := H.hln.expand H.dim_axis H.hl H.hn hu
  rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact H.δ.tangent_sum (H.δ.tangent_smul x hl) (H.δ.tangent_smul y hn)

theorem angular_mem (hu : u ∈ H.axis) : H.τ * u ∈ H.Q₀ ∧ H.δ.word (H.τ * u) ∈ H.Q₀ :=
  H.δ.tangent_le.mp (H.angular le_sup_left le_sup_right hu)

theorem Q_le : H.Q₀ ≤ H.U :=
  sup_le (H.δ.tangent_le.mpr ⟨H.U_raw H.l_in,H.U_rate H.l_in⟩)
    (H.δ.tangent_le.mpr ⟨H.U_raw H.n_in,H.U_rate H.n_in⟩)

theorem QF_le : H.QF ≤ H.UF := cross_mono H.Q_le le_rfl

theorem full (hl : H.δ.tangent H.L₀ ≤ A) (hn : H.δ.tangent H.N₀ ≤ A)
    (hr : H.δ.tangent H.R ≤ A) : H.U ≤ A := by
  have hh (v : V K) : H.δ.tangent (exteriorFan a s p v) ≤ A := by
    have hu : H.m v ∈ H.A := LinearMap.mem_range_self _ _
    obtain ⟨r,x,y,he⟩ := H.repr hu
    rw [← ratio_mul H.live]
    change H.δ.tangent (H.m v * H.τ) ≤ A
    rw [mul_comm,he,mul_add,mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm]
    exact H.δ.tangent_sum (H.δ.tangent_sum (H.δ.tangent_smul r hr) (H.δ.tangent_smul x hl))
      (H.δ.tangent_smul y hn)
  rintro _ ⟨X,hx,rfl⟩
  rw [← H.moving.independent.basis H.plane H.hp H.moving.movement,cols_sup] at hx
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_sup.mp hx
  obtain ⟨v,rfl⟩ := column_rep H.hp0 hy
  obtain ⟨w,rfl⟩ := column_rep H.moving.independent.symm.1 hz
  rw [map_add,← exteriorFan_apply,← exteriorFan_apply]
  have hw := (H.δ.tangent_le.mp (hh w)).2
  rw [H.δ.word_fan H.moving.fixed_a] at hw
  exact add_mem (H.δ.tangent_le.mp (hh v)).1
    ((Submodule.add_mem_iff_left A (H.δ.tangent_le.mp (hh _)).1).mp hw)

theorem marked_Q : cost H.U H.marked ≤ cost (H.δ.tangent H.N₀) H.marked := by
  let T := H.δ.tangent H.N₀
  let B := (T.map (retain K H.marked)).comap (retain K H.marked)
  have he : (retain K H.marked).ker ≤ B := fun x hx => by
    change retain K H.marked x ∈ T.map _
    rw [LinearMap.mem_ker.mp hx];exact zero_mem _
  have hn : H.δ.tangent H.N₀ ≤ B := fun _ hx => ⟨_,hx,rfl⟩
  have hl : H.δ.tangent H.L₀ ≤ B := (H.δ.tangent_zero fun i hi => by
    change H.τ i * H.l i = 0
    rw [(H.at_mark hi).2,mul_zero]).trans he
  have hr : H.δ.tangent H.R ≤ B := (H.δ.tangent_zero fun i hi => by
    change H.τ i * H.r i = 0
    rw [(H.at_mark hi).1,mul_zero]).trans he
  exact finrank_mono (Submodule.map_le_iff_le_comap.mpr (H.full hl hn hr))

theorem one_broken : cost H.UF (spots H.D) ≤ cost H.U H.marked := by
  rw [H.ignores]
  change cost H.UF H.marked ≤ _
  rcases H.marked.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · rw [h0,cost_zero (by simp)]
    exact Nat.zero_le _
  have h : i ∈ H.mark (H.ray i) := ⟨hi.2,rfl⟩
  have hh := H.marked_group h (H.one_mark h (H.at_mark hi).2)
  have hf : H.beta ∈ H.F := H.F_member H.hn
  refine cost_product H.U _ _ _ hf ?_
  intro x hx
  obtain ⟨r,hr⟩ := H.raw_ratios h hf (H.beta_nonzero hi.2 (H.at_mark hi).2) hx
  exact ⟨r,fun j hj => hr _ (hh hj)⟩

theorem cover_mark :
    finrank K H.UF + cost H.AC (spots H.D) ≤ 5 + cost H.U H.marked := by
  let E := H.UF ⊓ H.AB
  let T := spots H.D
  have hl : E ⊓ (retain K T).ker ≤ H.AC ⊓ (retain K T).ker := fun _ hx =>
    ⟨H.inside hx.1.2 (discard.mp hx.2),hx.2⟩
  have := finrank_mono hl
  have := cost_pay H.AC T
  have := cost_pay E T
  have hm := (cost_mono (A := E) inf_le_left T).trans H.one_broken
  have he := finrank_sup_add_finrank_inf_eq H.UF H.AB
  have hN := finrank_mono (sup_le H.over H.over_N)
  rw [H.max_N] at hN
  have hr : finrank K H.AB = finrank K H.AC + 4 := H.exact_steps.2
  change _ + cost H.AC T ≤ _
  unfold E at *
  omega

theorem full_cost : finrank K H.UF ≤ 6 := by
  have ht := H.cover_mark
  rcases H.marked.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,cost_zero (A := H.U) (by simp)] at ht
    omega
  have := cost_pos hi.1 (H.at_label hi.2)
  have := H.marked_Q.trans ((cost_bound _ _).trans (H.δ.tangent_bound _))
  omega

theorem high_mark (ht : 6 ≤ finrank K H.UF) :
    H.marked.Nonempty ∧ 2 ≤ cost H.U H.marked ∧ 2 ≤ cost H.Q₀ H.marked := by
  have hh := H.cover_mark
  rcases H.marked.eq_empty_or_nonempty with he|⟨i,hi⟩
  · rw [he,cost_zero (A := H.U) (by simp)] at hh
    omega
  have := cost_pos hi.1 (H.at_label hi.2)
  exact ⟨⟨_,hi⟩,by omega,le_trans (show 2 ≤ cost H.U H.marked by omega)
    (H.marked_Q.trans (cost_mono le_sup_right _))⟩

theorem five [CharP K 3] : finrank K H.AC = 5 := by
  have hh : finrank K H.AB = finrank K H.AC + 4 := H.exact_steps.2
  have hm : finrank K H.AB ≤ 9 := H.max_B
  by_contra ht
  obtain ⟨g,k,hgk,hg,hk,hl⟩ := H.two (by omega)
  obtain ⟨hs,hg',hk'⟩ := H.both hl
  have hb : finrank K H.UF ≤ 5 := by
    by_contra! h
    obtain ⟨⟨i,hi⟩,_⟩ := H.high_mark h
    rcases hl hi.2 with hi'|hi'
    · exact hg' (H.one_mark hi' (H.at_mark hi).2)
    exact hk' (H.one_mark hi' (H.at_mark hi).2)
  have hu := cost_bound H.UF (H.mark g ∪ H.mark k)
  rw [UF,H.two_groups _ hgk] at hu
  have := H.cap g
  have := H.cap k
  rcases show cost H.U (H.mark g) ≤ 2 ∨ cost H.U (H.mark k) ≤ 2 by
    change finrank K (crossed H.U H.F) ≤ 5 at hb;omega with h|h
  · have := H.cap_two h;omega
  have := H.cap_two h;omega

theorem full_AB [CharP K 3] : finrank K H.AB = 9 := H.exact_steps.2.trans (by
  change finrank K H.AC + 4 = _
  rw [H.five])

theorem scaled [CharP K 3] : H.UF ≤ H.AB :=
  H.over.trans (Submodule.eq_of_le_of_finrank_le H.over_N (by rw [H.max_N,H.full_AB])).ge

theorem narrow_ordinary [CharP K 3] (hs : ¬ H.special g) : cost H.U (H.mark g) ≤ 2 := by
  have hh : action H.U H.lambda ≤ H.AC := by
    rintro _ ⟨x,hx,rfl⟩
    have hf : H.lambda ∈ H.F := H.F_member H.hl
    refine H.inside (H.scaled (action_sub hf ⟨_,hx,rfl⟩)) fun i hi => ?_
    have hl : H.l i = 0 ∨ H.z i = 0 := by
      by_cases h : H.l i = 0
      · exact Or.inl h
      exact Or.inr (by_contra fun hn => h (H.at_mark ⟨hi,_,H.l_C,mul_ne_zero hn h⟩).2)
    change H.Z₀ i * (H.τ i * H.l i) * x i = 0
    rcases hl with h|h
    · rw [h,mul_zero,mul_zero,zero_mul]
    rw [show H.Z₀ i = 0 from H.moving.scalar_zero h,zero_mul,zero_mul]
  rw [← cost_faithful _ (fun _ hi => H.lambda_nonzero (g := g) hi hs)]
  exact (cost_mono hh _).trans (H.AC_cost _)

theorem low_cap [CharP K 3] (g : Fin 4) : H.rankG g ≤ 3 := by
  by_cases hs : H.special g
  · exact H.cap_special hs
  exact H.cap_two (H.narrow_ordinary hs)

theorem low_special (hs : H.special g)
    (ht : 6 ≤ finrank K H.UF) (hu : cost H.U (H.mark g) ≤ 2) : H.rankG g ≤ 1 := by
  rcases (H.mark g).eq_empty_or_nonempty with h0|⟨i,hi⟩
  · rw [H.no_values h0];decide
  have hh := H.high_mark ht
  have hz : ∀ j ∈ H.mark g, H.R j = 0 := cost_no_loss (H.marked_group hi hs)
    (hu.trans hh.2.1) (H.U_raw H.hr) (fun j hj => by
      change H.τ j * H.r j = 0
      rw [(H.at_mark hj).1,mul_zero])
  let e := H.beta * H.N₀
  refine (H.normalized (A := K ∙ e) hi H.hn (H.n_nonzero hi.1 (hs i hi))
    ⟨_,mem_span_singleton_self _,fun _ _ => rfl⟩
    ⟨0,zero_mem _,fun j hj => ?_⟩ ⟨0,zero_mem _,fun j hj => ?_⟩
    ⟨0,zero_mem _,fun j hj => ?_⟩).trans (Twin.one _ _)
  · rw [hz j hj,mul_zero];rfl
  · rw [hz j hj,mul_zero,zero_mul];rfl
  rw [hz j hj,mul_zero,zero_mul];rfl

theorem raw_coordinate {r : V K} (hr : H.m r = u) : H.τ * u = exteriorFan a s p r := by
  rw [← hr,mul_comm,ratio_mul H.live]

theorem physical : ∃ X : M K, X *ᵥ p = 0 ∧ words c s X = H.principal ∧ X *ᵥ H.step ≠ 0 := by
  obtain ⟨_,⟨X,hx,rfl⟩,he⟩ := H.M₀_in
  exact ⟨X,(perp_line _ _).mp hx,scale_inj H.live (he.trans (H.unwrap H.r H.z).symm),H.test_free he⟩

theorem vanishing_axis (hu : u ∈ H.axis) (hz : H.z i ≠ 0) (hi : i ∉ H.labelled) :
    (H.τ * u) i = 0 := by
  have he : H.z i * u i = 0 := by_contra fun hn => hi ⟨_,hu.2,hn⟩
  rw [Pi.mul_apply,(mul_eq_zero.mp he).resolve_left hz,mul_zero]

theorem project_zero (hu : u ∈ H.axis) (hv : v ∈ H.axis)
    (ht : ∀ i ∈ H.labelled, H.δ.word (H.τ * u) i + (H.τ * v) i = 0) :
    u = 0 := by
  obtain ⟨r,hr⟩ := hu.1
  obtain ⟨w,hw⟩ := hv.1
  obtain ⟨X,hx,hx',hn⟩ := H.physical
  have he : (H.δ.word (H.τ * u) + (H.τ * v)) * words c s X = 0 := by
    funext i
    rw [Pi.mul_apply,Pi.add_apply,Pi.zero_apply]
    by_cases h : i ∈ H.labelled
    · rw [ht i h,zero_mul]
    by_cases hz : H.z i = 0
    · rw [hx',principal,Pi.mul_apply H.Z₀,show H.Z₀ i = 0 from H.moving.scalar_zero hz,zero_mul,mul_zero]
    change (H.δ.d ((H.τ * u) i) + _) * _ = 0
    rw [H.vanishing_axis hu hz h,H.vanishing_axis hv hz h,map_zero,zero_add,zero_mul]
  rw [H.raw_coordinate hr,H.raw_coordinate hw,H.δ.word_fan H.moving.fixed_a,add_mul,add_mul] at he
  obtain ⟨y,hy⟩ := dual_vector hn
  have h0 : r = 0 := dotProduct_eq_zero_iff.mp fun x => by
    have hh := congrArg (dotProduct (words b s (dy x y))) he
    rw [dotProduct_add,dotProduct_add,left_read H.computes H.moving.movement,
      left_read H.computes H.hp,left_read H.computes H.hp,hx,mulVec_zero,dotProduct_zero,
      dotProduct_zero,add_zero,add_zero,dy,vecMulVec_mulVec,dotProduct_comm y,hy,
      MulOpposite.op_one,one_smul,dotProduct_zero] at hh
    exact hh
  rw [← hr,h0,map_zero]

theorem coordinate_only (hu : u ∈ H.axis) (ht : ∀ i ∈ H.labelled, (H.τ * u) i = 0) : u = 0 := by
  exact H.project_zero hu (zero_mem _) (fun i hi => by
    change H.δ.d ((H.τ * u) i) + _ = 0
    rw [ht i hi,mul_zero,map_zero,Pi.zero_apply,zero_add])

theorem projection_injective {d e r t : K}
    (ht : ∀ i ∈ H.labelled,
      ((d • H.L₀ + r • H.δ.word H.L₀) + (e • H.N₀ + t • H.δ.word H.N₀)) i = 0) :
    r = 0 ∧ t = 0 ∧ d = 0 ∧ e = 0 := by
  have indep {r t : K} (h : r • H.l + t • H.n = 0) : r = 0 ∧ t = 0 := by
    have ht' : t = 0 := by
      by_contra ht'
      apply H.hln.2
      apply ((K ∙ H.l).smul_mem_iff ht').mp
      rw [eq_neg_of_add_eq_zero_right h]
      exact neg_mem (smul_mem _ _ (mem_span_singleton_self _))
    rw [ht',zero_smul,add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right H.hln.1,ht'⟩
  have he := H.project_zero (add_mem (smul_mem _ r H.hl) (smul_mem _ t H.hn))
    (add_mem (smul_mem _ (d-H.δ.d r) H.hl) (smul_mem _ (e-H.δ.d t) H.hn)) (by
      intro i hi
      rw [← Pi.add_apply]
      refine Eq.trans (congrFun ?_ i) (ht i hi)
      rw [mul_add,mul_smul_comm,mul_smul_comm,H.δ.change_add,H.δ.change_smul,H.δ.change_smul,
        mul_add,mul_smul_comm,mul_smul_comm]
      unfold L₀ N₀
      module)
  obtain ⟨rfl,rfl⟩ := indep he
  refine ⟨rfl,rfl,indep (H.coordinate_only (add_mem (smul_mem _ d H.hl) (smul_mem _ e H.hn)) ?_)⟩
  intro i hi
  simpa only [zero_smul,add_zero,L₀,N₀,mul_add,mul_smul_comm] using ht i hi

theorem projected_rank : cost H.Q₀ H.labelled = 4 := by
  have hc : cost H.Q₀ H.labelled = finrank K H.Q₀ := by
    apply cost_clear
    intro x hx hh
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hu
    obtain ⟨m,hm,n,hn,rfl⟩ := mem_sup.mp hv
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hm
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hn
    obtain ⟨rfl,rfl,rfl,rfl⟩ := H.projection_injective hh
    simp
  have hl : Apart K H.L₀ (H.δ.word H.L₀) := by
    refine ⟨fun h => H.hln.1 (H.coordinate_only H.hl (fun _ _ => congrFun h _)),?_⟩
    intro ht
    obtain ⟨x,hx⟩ := mem_span_singleton.mp ht
    exact one_ne_zero (H.projection_injective (d := -x) (r := 1) (t := 0) (e := 0) (by
      intro i _
      simp [← hx])).1
  have hn : Apart K H.N₀ (H.δ.word H.N₀) := by
    refine ⟨fun h => H.hln.symm.1 (H.coordinate_only H.hn (fun _ _ => congrFun h _)),?_⟩
    intro ht
    obtain ⟨x,hx⟩ := mem_span_singleton.mp ht
    exact one_ne_zero (H.projection_injective (d := 0) (r := 0) (t := 1) (e := -x) (by
      intro i _
      simp [← hx])).2.1
  have he : H.δ.tangent H.L₀ ⊓ H.δ.tangent H.N₀ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨w,hw,z,hz,he⟩ := mem_sup.mp hx.1
    obtain ⟨m,hm,n,hn,hh⟩ := mem_sup.mp (neg_mem hx.2)
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hm
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hn
    obtain ⟨rfl,rfl,rfl,rfl⟩ := H.projection_injective (r := r) (d := d) (t := t) (e := e) (by
      intro i _
      rw [he,hh,add_neg_cancel];rfl)
    rw [← he,zero_smul,zero_smul,zero_add];exact zero_mem _
  have hh := finrank_sup_add_finrank_inf_eq (H.δ.tangent H.L₀) (H.δ.tangent H.N₀)
  rw [he,finrank_bot,add_zero,Velocity.tangent,Velocity.tangent,hl.dim,hn.dim] at hh
  exact hc.trans hh

abbrev twist (u v : s → K) := H.δ.word (H.τ * u) * (H.Z₁ * (H.τ * v))
abbrev bent := H.twist H.l H.n - H.twist H.n H.l

theorem twist_read {f : V K} (hf : q ⬝ᵥ f = 1) (w : V K)
    (hu : u ∈ H.A) (hv : v ∈ H.A) (i : s) :
    words b s (dy (a i *ᵥ p) w) ⬝ᵥ H.twist u v =
      H.τ i * H.moving.probe f w (u i • (H.t * v)) := by
  obtain ⟨r,hr⟩ := hu
  obtain ⟨y,hy⟩ := hv
  obtain ⟨Z,hz,hz'⟩ := H.moving.scalar_word H.ht y
  have he : H.t * v = scale H.τ (words c s Z) := hy ▸ H.moving.scalar_scale hz
  have hh : H.Z₁ * (H.τ * v) = words c s Z := by rw [H.raw_coordinate hy];exact hz
  rw [twist,hh,H.raw_coordinate hr,H.δ.word_fan H.moving.fixed_a,add_mul,dotProduct_add,
    left_read H.computes H.moving.movement,left_read H.computes H.hp,hz',mulVec_zero,
    dotProduct_zero,add_zero,he,map_smul,H.moving.probe_value hf,smul_eq_mul,← mul_assoc,
    ← Pi.mul_apply,H.raw_coordinate hr,exteriorFan_at,dy,dotProduct_mulVec,vecMul_vecMulVec]
  rw [smul_dotProduct,smul_eq_mul,dotProduct_comm (a i *ᵥ p) r]

theorem bent_read {f : V K} (hf : q ⬝ᵥ f = 1) (w : V K) (i : s) :
    words b s (dy (a i *ᵥ p) w) ⬝ᵥ H.bent =
      H.τ i * H.moving.probe f w (H.t * (H.l i • H.n - H.n i • H.l)) := by
  rw [bent,dotProduct_sub,H.twist_read hf _ H.l_in H.n_in,H.twist_read hf _ H.n_in H.l_in,
    mul_sub,mul_smul_comm,mul_smul_comm,map_sub,mul_sub]

theorem score_read {f : V K} (hf : q ⬝ᵥ f = 1) (w : V K)
    (hu : u ∈ H.axis) (hv : v ∈ H.axis) (i : s) :
    words b s (dy (a i *ᵥ p) w) ⬝ᵥ H.weights (u,v) =
      -(H.τ i * H.moving.probe f w (u i • H.M₀ + H.t * (H.r i • v))) := by
  change _ ⬝ᵥ (H.moving.diff H.z * H.r * u + H.moving.diff H.t * H.r * v) = _
  rw [dotProduct_add,mul_assoc,mul_assoc,
      H.moving.formula_derivative hf _ H.hz H.hr hu.1,
      H.moving.formula_derivative hf _ H.ht H.hr hv.1]
  have ha := (H.moving.detect hf (H.sub hu.2)).mp hu.2 w
  have hb := (H.moving.detect hf (H.sub H.l_C)).mp H.l_C w
  change H.moving.probe f w (H.z * u) = 0 at ha
  change H.moving.probe f w (H.z * H.l) = 0 at hb
  rw [H.common] at hb
  simp only [map_add,map_smul,ha,hb,smul_zero,zero_add,add_zero,← neg_add,
    mul_smul_comm,M₀,τ,mul_add]

theorem bent_extra [CharP K 3] (hu : u ∈ H.axis) (hv : v ∈ H.axis)
    (hw : H.bent - H.weights (u,v) ∈ ann H.N) : False := by
  obtain ⟨f,hf⟩ := dual_vector H.hq
  have he (i : s) : H.l i • H.n - H.n i • H.l + H.r i • v = 0 := by
    have hh : H.l i • H.n - H.n i • H.l + H.r i • v ∈ H.axis := add_mem (sub_mem (smul_mem _ (H.l i) H.hn) (smul_mem _ (H.n i) H.hl))
      (smul_mem _ (H.r i) hv)
    refine (H.alone hh (show u i • H.M₀ + H.t * (H.l i • H.n - H.n i • H.l + H.r i • v) ∈ H.C from ?_)).2
    apply (H.moving.detect hf (add_mem (smul_mem _ (u i) H.M₀_in) (zw H.toView H.ht (show H.l i • H.n - H.n i • H.l + H.r i • v ∈ H.A from hh.1)))).mpr
    intro w
    have h := mem_ann.mp hw _ (LinearMap.mem_range_self (words b s) (dy (a i *ᵥ p) w))
    rw [dotProduct_comm,dotProduct_sub,H.bent_read hf,H.score_read hf _ hu hv,sub_neg_eq_add,← mul_add] at h
    rw [mul_add H.t,map_add,map_add,add_left_comm,← map_add]
    exact (mul_eq_zero.mp h).resolve_left (H.live _)
  obtain ⟨r,t,hv⟩ := H.hln.expand H.dim_axis H.hl H.hn hv
  have hl (j : s) : H.l j = -t * H.r j := by
    have hh := he j
    rw [hv,smul_add,smul_smul,smul_smul] at hh
    have hk : (H.l j + H.r j * t) • H.n = (H.n j - H.r j * r) • H.l := by
      rw [add_smul,sub_smul]
      linear_combination (norm := abel) hh
    have h0 : H.l j + H.r j * t = 0 := by
      by_contra ht
      apply H.hln.2
      apply ((K ∙ H.l).smul_mem_iff ht).mp
      exact mem_span_singleton.mpr ⟨_,hk.symm⟩
    linear_combination h0
  have hh : H.l = -t • H.r := funext hl
  have ht : -t ≠ 0 := fun h => H.hln.1 (by rw [hh,h,zero_smul])
  exact H.beyond ((H.axis.smul_mem_iff ht).mp (hh ▸ H.hl))

theorem bent_out [CharP K 3] (hx : x ∈ H.AB) : H.bent + x ∉ H.scores := by
  intro hh
  obtain ⟨y,hy,_,⟨⟨u,v⟩,huv,rfl⟩,he⟩ := mem_sup.mp hh
  have ha := sub_mem (H.over_N (cross_mono le_rfl H.sub hy)) (H.over_N hx)
  apply H.bent_extra huv.1 huv.2
  rw [show H.bent - H.weights (u,v) = y - x by linear_combination (norm := abel) -he]
  exact ha

abbrev angularRank (g : Fin 4) := cost H.Q₀ (H.mark g)
abbrev rawRank (g : Fin 4) := cost H.U (H.mark g)
abbrev dimQF := finrank K H.QF
abbrev dimUF := finrank K H.UF

theorem angular_local (hi : i ∈ H.mark g) (hu : u ∈ H.axis) (hu' : u i ≠ 0) :
    H.Q₀.map (retain K (H.mark g)) ≤ (H.δ.tangent (H.τ * u)).map (retain K (H.mark g)) := by
  let T := H.δ.tangent (H.τ * u)
  let L := retain K (H.mark g)
  let B := (T.map L).comap L
  have hh (v : s → K) (hv : v ∈ H.axis) : H.δ.tangent (H.τ * v) ≤ B := by
    obtain ⟨r,hr⟩ := H.mark_ratios hi hu hu' hv
    have he (j : s) (hj : j ∈ H.mark g) : (H.τ * v) j = (r • (H.τ*u)) j := by
      change H.τ j * v j = r * (H.τ j * u j)
      rw [hr j hj,mul_left_comm]
    have ht : H.δ.tangent (r • (H.τ * u)) ≤ T := H.δ.tangent_smul r le_rfl
    refine H.δ.tangent_le.mpr ⟨⟨_,(H.δ.tangent_le.mp ht).1,(retained he).symm⟩,
      ⟨_,(H.δ.tangent_le.mp ht).2,?_⟩⟩
    exact retained fun j hj => congrArg H.δ.d (he _ hj).symm
  exact Submodule.map_le_iff_le_comap.mpr (sup_le (hh _ H.hl) (hh _ H.hn))

theorem angular_limit (g : Fin 4) : H.angularRank g ≤ 2 := by
  rcases (H.mark g).eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [angularRank,h,cost_zero (by simp)];decide
  obtain ⟨u,hu,hu'⟩ := H.reach hi.1
  exact (finrank_mono (H.angular_local hi hu hu')).trans ((cost_bound _ _).trans (H.δ.tangent_bound _))

theorem angular_pair {k : Fin 4} (hi : i ∈ H.mark g) (hj : j ∈ H.mark k) (h : g ≠ k)
    {t : Set s} (ht : H.mark g ∪ H.mark k ⊆ t) :
    H.angularRank g + H.angularRank k ≤ cost H.Q₀ t := by
  obtain ⟨_,u,hu,hu'⟩ := H.fresh_H hj hi h.symm
  refine cost_combine ht ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := H.angular_local hi hu.1 hu' (show retain K (H.mark g) x ∈ _ from ⟨_,hx,rfl⟩)
  refine ⟨_,H.δ.tangent_le.mpr (H.angular_mem hu.1) hy,agree_iff.mp he,?_⟩
  apply discard.mp (H.δ.tangent_zero ?_ hy)
  intro w hw
  obtain ⟨v,hv,hv'⟩ := H.reach hj.1
  obtain ⟨d,hd⟩ := H.mark_ratios hj hv hv' hu.1
  have he : d = 0 := (mul_eq_zero.mp ((hd j hj).symm.trans hu.2)).resolve_right hv'
  rw [Pi.mul_apply,hd w hw,he,zero_mul,mul_zero]

theorem outside_at (g : Fin 4) :
    cost H.Q₀ (H.labelled \ H.mark g) + H.angularRank g ≤ H.dimQF := by
  obtain ⟨x,hx,hx0,hx'⟩ := H.zero_off g
  rw [angularRank,← H.same_group H.Q₀ g]
  exact (disjoint_cost (Set.Subset.refl _) hx hx' hx0).trans (cost_bound _ _)

theorem projection_min : 4 ≤ H.dimQF := by
  have hh := combined (A := H.Q₀.map (retain K H.labelled))
    (S := H.labelled \ H.mark 0) (T := H.mark 0) (by
      rintro i ⟨_,⟨x,hx,rfl⟩,hne⟩
      have hi : i ∈ H.labelled := by_contra fun hn => hne (by rw [hold,ite_eq_right hn])
      by_cases h : i ∈ H.mark 0
      · exact Or.inr h
      exact Or.inl ⟨hi,h⟩)
  rw [cost_cut _ Set.sdiff_subset,cost_cut _ (show H.mark 0 ⊆ H.labelled from fun _ hi => hi.1)] at hh
  exact H.projected_rank.ge.trans (hh.trans (H.outside_at _))

theorem gap_at (g : Fin 4) :
    H.rawRank g + H.dimQF ≤ H.dimUF + H.angularRank g := by
  have hh := cost_gap H.QF_le (H.mark g)
  rw [UF,QF,H.same_group,H.same_group] at hh
  exact hh

theorem gap_pair {k : Fin 4} (h : g ≠ k) :
    H.rawRank g + H.rawRank k + H.dimQF ≤
      H.dimUF + (H.angularRank g + H.angularRank k) := by
  have hh := cost_gap H.QF_le (H.mark g ∪ H.mark k)
  rw [UF,QF,H.two_groups _ h,H.two_groups _ h] at hh
  exact hh

end Chart

end

section

variable {T : Set I} {k : I}

theorem three_cost (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
    (hi' : Hit A i) (hj' : Split A i j) (hk' : Hit (A ⊓ silent i ⊓ silent j) k) :
    3 ≤ cost A T := by
  let B := A.map (retain K T)
  obtain ⟨x,hx,hx'⟩ := hi'
  obtain ⟨y,hy,hy'⟩ := hj'
  obtain ⟨z,hz,hz'⟩ := hk'
  have he : Pair B i j := by
    refine ⟨⟨_,⟨x,hx,rfl⟩,?_⟩,_,⟨⟨y,hy.1,rfl⟩,?_⟩,?_⟩
    · rwa [hold,ite_eq_left hi]
    · change retain K T y i = 0
      rw [hold,ite_eq_left hi];exact hy.2
    rwa [hold,ite_eq_left hj]
  have hh : Hit (B ⊓ silent i ⊓ silent j) k := by
    refine ⟨_,⟨⟨⟨z,hz.1.1,rfl⟩,?_⟩,?_⟩,?_⟩
    · change retain K T z i = 0
      rw [hold,ite_eq_left hi];exact hz.1.2
    · change retain K T z j = 0
      rw [hold,ite_eq_left hj];exact hz.2
    rwa [hold,ite_eq_left hk]
  have := he.loss
  have := hh.loss
  change _ ≤ finrank K B
  omega

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}
variable {k m : Fin 4} {r : s} {T : Set s}

theorem away (h : g ≠ k) : H.mark g ⊆ H.labelled \ H.mark k :=
  fun _ hi => ⟨hi.1,fun ht => h (hi.2.symm.trans ht.2)⟩

theorem triple (hg : (H.mark g).Nonempty) (hk : (H.mark k).Nonempty)
    (h : g ≠ k) (hm : g ≠ m) (hm' : k ≠ m) :
    H.angularRank g + H.angularRank k + H.angularRank m ≤ H.dimQF :=
  (Nat.add_le_add_right (H.angular_pair hg.choose_spec hk.choose_spec h
    (Set.union_subset (H.away hm) (H.away hm'))) _).trans (H.outside_at m)

theorem triple_QF (hi : i ∈ H.mark g) (hj : j ∈ H.mark k) (hr : r ∈ H.mark m)
    (h : g ≠ k) (hm : g ≠ m) (hm' : k ≠ m) (hi' : i ∈ T) (hj' : j ∈ T) (hr' : r ∈ T) :
    3 ≤ cost H.QF T := by
  have hp (i : s) (hi : Hit H.C i) : Hit H.Q₀ i := by
    obtain ⟨x,hx,hx'⟩ := H.reach hi
    exact ⟨_,(H.angular_mem hx).1,mul_ne_zero (H.live i) hx'⟩
  obtain ⟨_,u,hu,hu'⟩ := H.fresh_H hi hr hm
  obtain ⟨x,hx,hx0,hx'⟩ := H.zero_off k
  obtain ⟨y,hy,hy0,hy'⟩ := H.zero_off g
  obtain ⟨v,hv,hv'⟩ := hp j hj.1
  refine three_cost hi' hj' hr' (hit_mult (hp i hi.1) (H.hit_F.mpr hi.1) le_rfl)
    ⟨_,⟨crossing hv hy,?_⟩,mul_ne_zero hv' (hy' _ (H.away h.symm hj))⟩
    ⟨_,⟨⟨crossing (H.angular_mem hu.1).1 hx,?_⟩,?_⟩,
      mul_ne_zero (mul_ne_zero (H.live _) hu') (hx' _ (H.away hm'.symm hr))⟩
  · change v i * y i = 0
    rw [hy0 _ hi,mul_zero]
  · change H.τ i * u i * x i = 0
    rw [show u i = 0 from hu.2,mul_zero,zero_mul]
  change H.τ j * u j * x j = 0
  rw [hx0 _ hj,mul_zero]

theorem cut_generic (hi : i ∈ H.mark g) :
    cost H.QF (H.labelled \ H.mark g) + 4 ≤
      H.dimQF + cost H.Q₀ (H.labelled \ H.mark g) := by
  let T := H.labelled \ H.mark g
  let B := H.Q₀ ⊓ (retain K T).ker
  let D := H.QF ⊓ (retain K T).ker
  obtain ⟨x,hx,hx'⟩ := H.hit_F.mpr hi.1
  have he : action B x ≤ D := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨action_sub hx ⟨_,hv.1,rfl⟩,discard.mpr fun j hj => ?_⟩
    change x j * v j = 0
    rw [discard.mp hv.2 _ hj,mul_zero]
  have hh : B ⊓ (scale x).ker = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    have ht (j : s) (hj : j ∈ H.labelled) : v j = 0 := by
      by_cases h : j ∈ H.mark g
      · obtain ⟨y,hy,hy'⟩ := H.hit_F.mpr hj
        obtain ⟨d,hd⟩ := H.raw_ratios hi hx hx' hy
        have hn : x j ≠ 0 := right_ne_zero_of_mul (show d * x j ≠ 0 by rw [← hd _ h];exact hy')
        exact (mul_eq_zero.mp (show x j * v j = 0 from congrFun (LinearMap.mem_ker.mp hv.2) _)).resolve_left hn
      exact discard.mp hv.1.2 j ⟨hj,h⟩
    have hu : finrank K H.Q₀ ≤ 4 :=
      (dim_join _ _).trans (Nat.add_le_add (H.δ.tangent_bound _) (H.δ.tangent_bound _))
    exact (Submodule.mem_bot _).mpr (funext fun j => cost_no_loss (Set.subset_univ H.labelled)
      ((cost_bound _ _).trans (hu.trans H.projected_rank.ge)) hv.1.1 ht j trivial)
  have hl := finrank_mono he
  have hm := dim_map (scale x) B
  rw [hh,finrank_bot,add_zero] at hm
  have hb : finrank K B ≤ finrank K D := hm.ge.trans hl
  have := cost_pay H.Q₀ T
  have := cost_pay H.QF T
  have := H.projected_rank.ge.trans (cost_bound _ _)
  unfold B D T dimQF at *
  omega

end Chart

end

theorem three_scores (f : Fin 4 → ℕ) (hu : ∀ i, f i ≤ 3) (hl : 9 ≤ ∑ j, f j) :
    ∃ i j k, 2 ≤ f i ∧ 2 ≤ f j ∧ 2 ≤ f k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  let T := univ.filter (fun i => 2 ≤ f i)
  have he : 2 < #T := by
    have hh : ∑ i, f i ≤ ∑ i, (1 + 2 * (if 2 ≤ f i then 1 else 0)) := by
      exact sum_le_sum fun i _ => by have := hu i;split <;> omega
    rw [sum_add_distrib,← Finset.mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin] at hh
    change _ ≤ 4 + 2 * #T at hh
    omega
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := Finset.two_lt_card.mp he
  exact ⟨i,j,k,(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hk).2,h⟩

theorem three_without (g : Fin 4) :
    ∃ i j k, i ≠ g ∧ j ≠ g ∧ k ≠ g ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := Finset.two_lt_card.mp (show 2 < #(univ.erase g) by decide +revert)
  exact ⟨i,j,k,(mem_erase.mp hi).1,(mem_erase.mp hj).1,(mem_erase.mp hk).1,h⟩

theorem all_scores (f : Fin 4 → ℕ) (hu : ∀ i, f i ≤ 3) (hl : 10 ≤ ∑ j, f j)
    (g : Fin 4) : 1 ≤ f g := by
  have hh := sum_le_card_nsmul (univ.erase g) f 3 (fun i _ => hu i)
  rw [card_erase_of_mem (mem_univ g),card_univ,Fintype.card_fin] at hh
  rw [← sum_erase_add _ _ (mem_univ g)] at hl
  change ∑ i ∈ univ.erase g, f i ≤ 9 at hh
  omega

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

theorem six_lower [CharP K 3] : 6 ≤ H.dimUF := by
  obtain ⟨g,k,m,hg,hk,hm,h,h',h''⟩ := three_scores H.rankG H.low_cap (by
    have := H.total_score
    rw [H.five] at this
    exact this)
  have hh (g : Fin 4) (h : 2 ≤ H.rankG g) :
      (H.mark g).Nonempty ∧ 2 ≤ H.rawRank g := by
    exact ⟨Set.nonempty_iff_ne_empty.mpr (fun he => by rw [H.no_values he] at h;omega),
      by_contra (fun he => by
        have := H.narrow (g := g) (show H.rawRank g ≤ 1 by omega)
        omega)⟩
  have := H.triple (hh g hg).1 (hh k hk).1 h h' h''
  have := H.gap_pair h
  have := H.gap_pair h'
  have := H.gap_pair h''
  have := H.projection_min
  have := (hh g hg).2
  have := (hh k hk).2
  have := (hh m hm).2
  omega

theorem marked_exists [CharP K 3] :
    ∃ e : Fin 4, H.special e ∧ 2 ≤ H.angularRank e := by
  obtain ⟨⟨i,hi⟩,_,hh⟩ := H.high_mark H.six_lower
  have h : i ∈ H.mark (H.ray i) := ⟨hi.2,rfl⟩
  have hs := H.one_mark h (H.at_mark hi).2
  exact ⟨_,hs,hh.trans (subcost _ (H.marked_group h hs))⟩

theorem abundant (h : ∀ g, (H.mark g).Nonempty) (hg : 2 ≤ H.angularRank g) :
    5 ≤ H.dimQF := by
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := three_without g
  obtain ⟨i,hi⟩ := h u
  obtain ⟨j,hj⟩ := h v
  obtain ⟨r,hr⟩ := h w
  have := H.triple_QF hi hj hr huv huw hvw (H.away hu hi) (H.away hv hj) (H.away hw hr)
  have := H.cut_generic (h g).choose_spec
  have := H.outside_at g
  omega

theorem expensive [CharP K 3] (f : Fin 4 → ℕ) (hu : ∀ i, f i ≤ 3) (hl : 10 ≤ ∑ j, f j)
    (h0 : ∀ i, (H.mark i).Nonempty ∨ f i = 0)
    (h1 : ∀ i, 2 ≤ f i → 2 ≤ H.rawRank i)
    (h2 : ∀ i, H.special i → 2 ≤ f i → 3 ≤ H.rawRank i) :
    ∀ i, 2 ≤ H.angularRank i := by
  obtain ⟨e,he,he'⟩ := H.marked_exists
  have ha (g : Fin 4) : (H.mark g).Nonempty :=
    (h0 g).resolve_right (Nat.ne_of_gt (all_scores f hu hl g))
  have hq := H.abundant ha he'
  have ht : H.dimUF ≤ 6 := H.full_cost
  have hbound (g : Fin 4) : H.angularRank g ≤ 2 := H.angular_limit g
  have hx (g k : Fin 4) (h : g ≠ k) (hg : 2 ≤ f g) (hk : 2 ≤ f k) :
      (g ≠ e ∧ 2 ≤ H.angularRank g) ∨ (k ≠ e ∧ 2 ≤ H.angularRank k) := by
    have hh (g : Fin 4) (hg : 2 ≤ f g) :
        (g ≠ e ∧ 2 ≤ H.angularRank g) ∨ H.angularRank g < H.rawRank g := by
      by_cases h : g = e
      · subst g
        have := h2 e he hg
        have := hbound e
        omega
      exact or_iff_not_imp_right.mpr fun hn => ⟨h,by have := h1 _ hg;omega⟩
    have := H.gap_pair h
    have := hh g hg
    have := hh k hk
    omega
  obtain ⟨g,k,m,hg,hk,hm,h,h',h''⟩ := three_scores f hu (by omega)
  have heq : 6 ≤ H.dimQF := by
    have step {u v : Fin 4} (huv : u ≠ v)
        (hu : u ≠ e ∧ 2 ≤ H.angularRank u) (hv : v ≠ e ∧ 2 ≤ H.angularRank v) : 6 ≤ H.dimQF := by
      have := H.triple (ha u) (ha v) huv hu.1 hv.1
      omega
    rcases hx g k h hg hk with h1|h1
    · rcases hx k m h'' hk hm with h2|h2
      · exact step h h1 h2
      exact step h' h1 h2
    rcases hx g m h' hg hm with h2|h2
    · exact step h h2 h1
    exact step h'' h1 h2
  have low : f e ≤ 1 := by
    by_contra! h
    have := h2 e he h
    have := H.gap_at e
    have := hbound e
    omega
  intro i
  by_cases hi : i = e
  · exact hi ▸ he'
  have hh := sum_le_card_nsmul ((univ.erase i).erase e) f 3 (fun i _ => hu i)
  have hmem : e ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩
  rw [card_erase_of_mem hmem,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hh
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hmem] at hl
  change ∑ j ∈ (univ.erase i).erase e, f j ≤ 6 at hh
  have := h1 i (by omega)
  have := H.gap_at i
  omega

theorem supported_axis :
    ∃ i : s, Hit H.D i ∧ H.r i ≠ 0 ∧ H.M₀ i ≠ 0 ∧ i ∉ H.labelled := by
  by_contra ht
  have he (i : s) (hi : Hit H.D i) : H.M₀ i = 0 := by
    by_contra hn
    have hr : H.r i ≠ 0 := right_ne_zero_of_mul (show H.z i * H.r i ≠ 0 from hn)
    exact ht ⟨i,hi,hr,hn,fun h => hr (H.at_mark ⟨hi,h⟩).1⟩
  have hh : crossed H.A (action H.A H.z) ≤ H.AC := by
    have hl := cross_extend (A := H.A) (H := H.axis) H.r H.z
    rw [show H.axis ⊔ K ∙ H.r = H.A from H.plus,← H.pair.member] at hl
    refine hl.trans (sup_le le_rfl ?_)
    rintro _ ⟨x,hx,rfl⟩
    change H.M₀ * x ∈ _
    rw [mul_comm]
    refine H.inside (crossing hx H.M₀_in) fun i hi => ?_
    rw [Pi.mul_apply,he _ hi,mul_zero]
  have := finrank_mono hh
  have := H.exact_steps.1
  unfold AC at *
  omega

theorem on_D (hi : Hit H.D i) :
    ∃ d : K, d • (a i *ᵥ p) = a i *ᵥ H.step := by
  obtain ⟨w,hw,hw'⟩ := hi
  obtain ⟨Y,hy,rfl⟩ := H.reads_linear hw
  obtain ⟨L,hL,h⟩ := ((leaf_mem.mp hy) (show i.val ∈ s ∩ seen b Y from ⟨i.property,hw'⟩)).2
  exact direction_multiple hL (h _ H.hp) (H.nonzero i) (h _ H.moving.movement)

abbrev external := H.labelledᶜ
abbrev outCode := H.AB.map (retain K H.external)

theorem outside_rank [CharP K 3] : finrank K H.outCode ≤ 3 := by
  have he : H.UF ≤ H.AB ⊓ (retain K H.external).ker := by
    refine le_inf H.scaled ?_
    intro x hx
    exact discard.mpr fun i hi => by_contra fun hn => hi (H.cross_spots ⟨x,hx,hn⟩)
  have := (show 6 ≤ finrank K H.UF from H.six_lower).trans (finrank_mono he)
  have hh := cost_pay H.AB H.external
  rw [H.full_AB] at hh
  change cost H.AB H.external ≤ _
  omega

theorem raw_over (hu : H.τ * x ∈ H.B) (hv : v ∈ H.A) : (H.τ * v) * x ∈ H.AB := by
  rw [mul_comm H.τ,mul_assoc]
  exact crossing hv hu

theorem J₁ : H.τ * H.sec₁ ∈ H.B := by rw [sec₁,L₀,Z₁,H.unwrap];exact H.M₁_in
theorem J₂ : H.τ * H.sec₂ ∈ H.B := by rw [sec₂,N₀,Z₁,H.unwrap];exact H.M₂_in

theorem polar (hu : u ∈ K ∙ H.L₀ ⊔ K ∙ H.N₀) (hv : v ∈ K ∙ H.L₀ ⊔ K ∙ H.N₀) :
    u * (H.Z₁ * v) ∈ H.AB := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hu
  obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hv
  obtain ⟨m,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨n,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hw
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  have hh : H.τ * (H.Z₁ * (r • H.L₀ + t • H.N₀)) ∈ H.B := by
    rw [mul_add,mul_smul_comm,mul_smul_comm,mul_add,mul_smul_comm,mul_smul_comm]
    exact add_mem (smul_mem _ _ H.J₁) (smul_mem _ _ H.J₂)
  rw [L₀,N₀,← mul_smul_comm,← mul_smul_comm,← mul_add]
  exact H.raw_over hh (add_mem (smul_mem _ _ H.l_in) (smul_mem _ _ H.n_in))

abbrev A₀ := K ∙ H.L₀ ⊔ K ∙ H.N₀
abbrev quad := crossed H.A₀ (action H.A₀ H.Z₁)
abbrev arguing := {i ∈ H.external | H.L₀ i ≠ 0 ∧ H.Z₁ i ≠ 0}

theorem in_quad (hu : u ∈ H.A₀) (hv : v ∈ H.A₀) : u * (H.Z₁ * v) ∈ H.quad :=
  crossing hu (show H.Z₁ * v ∈ action H.A₀ H.Z₁ from ⟨_,hv,rfl⟩)

theorem quad_le : H.quad ≤ H.AB := by
  refine cross_le.mpr ?_
  rintro u hu _ ⟨v,hv,rfl⟩
  exact H.polar hu hv

theorem quad_rank [CharP K 3] : cost H.quad H.arguing ≤ 2 := by
  obtain ⟨i,hi,hr,hm,ho⟩ := H.supported_axis
  have he : Hit H.outCode i := by
    refine ⟨_,⟨_,crossing H.hr H.M₀_in,rfl⟩,?_⟩
    rw [hold,ite_eq_left (show i ∈ H.external from ho)]
    exact mul_ne_zero hr hm
  have h0 (x : s → K) (hx : x ∈ H.A₀) : x i = 0 := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
    obtain ⟨m,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨n,rfl⟩ := mem_span_singleton.mp hv
    have hl := (mul_eq_zero.mp (H.confined H.hl hi)).resolve_left hr
    have hn := (mul_eq_zero.mp (H.confined H.hn hi)).resolve_left hr
    simp [L₀,N₀,show H.l i = 0 from hl,show H.n i = 0 from hn]
  have hz : H.quad ≤ silent i := by
    refine cross_le.mpr ?_
    intro x hx y _
    change x i * y i = 0
    rw [h0 _ hx,zero_mul]
  have ht : H.quad.map (retain K H.external) ≤ H.outCode ⊓ silent i := by
    refine le_inf (Submodule.map_mono H.quad_le) ?_
    rintro _ ⟨x,hx,rfl⟩
    change retain K H.external x i = 0
    rw [hold,ite_eq_left (show i ∈ H.external from ho)]
    exact hz hx
  refine (subcost _ (show H.arguing ⊆ H.external from fun _ h => h.1)).trans ?_
  have := he.loss
  have := H.outside_rank
  exact (finrank_mono ht).trans (by omega)

end Chart

end

section

variable {T : Set I}

omit [Fintype I] in
theorem binary_slope {r : I → K} {a b : K} (δ : Velocity K)
    (ht : ∀ i ∈ T, (r i)^2 = a + b * r i) : ∃ c d : K, ∀ i ∈ T, δ.d (r i) = c + d * r i := by
  rcases T.eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact ⟨0,0,by simp [h]⟩
  let x := r j
  let y := b-x
  have hh (i : I) (hi : i ∈ T) : r i = x ∨ r i = y := by
    have he : (r i - x) * (r i - y) = 0 := by
      unfold y x
      linear_combination ht _ hi - ht _ hj
    simpa only [mul_eq_zero,sub_eq_zero] using he
  let d := (δ.d x - δ.d y) / (x-y)
  refine ⟨δ.d x - d*x,d,fun i hi => ?_⟩
  rcases hh i hi with h|h
  · rw [h,sub_add_cancel]
  rw [h]
  by_cases hn : x = y
  · rw [← hn,sub_add_cancel]
  have he : d * (x-y) = δ.d x - δ.d y := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  linear_combination he

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

abbrev slope : s → K := fun i => H.N₀ i / H.L₀ i
abbrev quadA := H.L₀ * H.sec₁
abbrev quadB := H.L₀ * H.sec₂
abbrev quadC := H.N₀ * H.sec₂
abbrev adjustQuad (a b : K) := H.bent + (a • H.quadA + b • H.quadB)

theorem first_angular : H.L₀ ∈ H.A₀ := mem_sup_left (mem_span_singleton_self _)
theorem last_angular : H.N₀ ∈ H.A₀ := mem_sup_right (mem_span_singleton_self _)
theorem quadA_mem : H.quadA ∈ H.quad := H.in_quad H.first_angular H.first_angular
theorem quadB_mem : H.quadB ∈ H.quad := H.in_quad H.first_angular H.last_angular
theorem quadC_mem : H.quadC ∈ H.quad := H.in_quad H.last_angular H.last_angular

theorem quadA_live (hi : i ∈ H.arguing) : H.quadA i ≠ 0 :=
  mul_ne_zero hi.2.1 (mul_ne_zero hi.2.2 hi.2.1)

theorem N_as (hi : H.L₀ i ≠ 0) : H.N₀ i = H.slope i * H.L₀ i := (div_mul_cancel₀ _ hi).symm

theorem quadB_at (hi : H.L₀ i ≠ 0) : H.quadB i = H.slope i * H.quadA i := by
  change H.L₀ i * (H.Z₁ i * H.N₀ i) = H.slope i * (H.L₀ i * (H.Z₁ i * H.L₀ i))
  rw [H.N_as hi]
  ring

theorem quadC_at (hi : H.L₀ i ≠ 0) : H.quadC i = H.slope i ^ 2 * H.quadA i := by
  change H.N₀ i * (H.Z₁ i * H.N₀ i) = H.slope i ^ 2 * (H.L₀ i * (H.Z₁ i * H.L₀ i))
  rw [H.N_as hi]
  ring

theorem bent_at (hi : H.L₀ i ≠ 0) : H.bent i = -(H.δ.d (H.slope i)) * H.quadA i := by
  change H.δ.d (H.L₀ i) * (H.Z₁ i * H.N₀ i) - H.δ.d (H.N₀ i) * (H.Z₁ i * H.L₀ i) =
    -(H.δ.d (H.slope i)) * (H.L₀ i * (H.Z₁ i * H.L₀ i))
  rw [H.N_as hi,H.δ.rule]
  ring

theorem adjusted_at {c d : K} (hi : H.L₀ i ≠ 0) :
    H.adjustQuad c d i = (c + d*H.slope i - H.δ.d (H.slope i)) * H.quadA i := by
  change H.bent i + (c * H.quadA i + d * H.quadB i) = _
  rw [H.bent_at hi,H.quadB_at hi]
  ring

theorem adjusted_zero {c d : K} (hi : H.L₀ i = 0 ∨ H.Z₁ i = 0) :
    H.adjustQuad c d i = 0 := by
  change H.δ.d (H.L₀ i) * (H.Z₁ i * H.N₀ i) - H.δ.d (H.N₀ i) * (H.Z₁ i * H.L₀ i) +
    (c * (H.L₀ i * (H.Z₁ i * H.L₀ i)) + d * (H.L₀ i * (H.Z₁ i * H.N₀ i))) = 0
  rcases hi with h|h <;> simp [h]

theorem repaired [CharP K 3] : ∃ c d, ∀ i ∈ H.external, H.adjustQuad c d i = 0 := by
  have ht : ∃ c d : K, ∀ i ∈ H.arguing, H.δ.d (H.slope i) = c + d * H.slope i := by
    rcases H.arguing.eq_empty_or_nonempty with h|⟨j,hj⟩
    · exact ⟨0,0,by simp [h]⟩
    by_cases h : ∃ r : K, ∀ i ∈ H.arguing, H.quadB i = r * H.quadA i
    · obtain ⟨r,hr⟩ := h
      refine ⟨H.δ.d r,0,fun i hi => ?_⟩
      have hh := hr i hi
      rw [H.quadB_at hi.2.1] at hh
      rw [mul_right_cancel₀ (H.quadA_live hi) hh,zero_mul,add_zero]
    obtain ⟨a,b,he⟩ := cost_two H.quad_rank H.quadA_mem H.quadB_mem hj
      (H.quadA_live hj) h H.quadC_mem
    refine binary_slope (a := a) (b := b) H.δ ?_
    intro i hi
    have hh := he i hi
    rw [H.quadC_at hi.2.1,H.quadB_at hi.2.1,← mul_assoc,← add_mul] at hh
    exact mul_right_cancel₀ (H.quadA_live hi) hh
  obtain ⟨c,d,hc⟩ := ht
  refine ⟨c,d,fun i hi => ?_⟩
  by_cases hl : H.L₀ i = 0
  · exact H.adjusted_zero (Or.inl hl)
  by_cases hz : H.Z₁ i = 0
  · exact H.adjusted_zero (Or.inr hz)
  rw [H.adjusted_at hl,hc i ⟨hi,hl,hz⟩,sub_self,zero_mul]

end Chart

end

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}
variable {f h : V K}

theorem on_D_coef (hi : Hit H.D i) : ∃ t : K, ∀ v : V K,
    exteriorFan a s H.step v i = t * exteriorFan a s p v i := by
  obtain ⟨t,ht⟩ := H.on_D hi
  refine ⟨t,fun v => ?_⟩
  rw [exteriorFan_at,exteriorFan_at,← ht,smul_dotProduct,smul_eq_mul]

theorem on_D_rate (hi : Hit H.D i) (hl : H.m f i = 0) : H.m (H.δ.vec f) i = 0 := by
  obtain ⟨t,ht⟩ := H.on_D_coef hi
  have he : exteriorFan a s p f i = 0 := by
    rw [← H.raw_coordinate (rfl : H.m f = H.m f),Pi.mul_apply,hl,mul_zero]
  have hh : H.δ.word (exteriorFan a s p f) i = 0 := (congrArg H.δ.d he).trans (map_zero _)
  rw [H.δ.word_fan H.moving.fixed_a,Pi.add_apply,ht,he,mul_zero,zero_add] at hh
  rw [← H.raw_coordinate (rfl : H.m (H.δ.vec f) = _),Pi.mul_apply] at hh
  exact (mul_eq_zero.mp hh).resolve_left (H.live _)

theorem angular_change (hf : H.m f ∈ H.axis) : H.m (H.δ.vec f) ∈ H.axis := by
  obtain ⟨i,hi,hr,_,_⟩ := H.supported_axis
  have hh := H.on_D_rate hi ((mul_eq_zero.mp (H.confined hf hi)).resolve_left hr)
  obtain ⟨d,hd⟩ := H.scalar (LinearMap.mem_range_self H.m (H.δ.vec f))
  have he := (mul_eq_zero.mp (H.confined hd hi)).resolve_left hr
  rw [Pi.sub_apply,hh,zero_sub,neg_eq_zero,Pi.smul_apply,smul_eq_mul] at he
  rwa [(mul_eq_zero.mp he).resolve_right hr,zero_smul,sub_zero] at hd

theorem coordinates [CharP K 3] :
    ∃ (f h : V K) (u v w : K), H.m f = H.l ∧ H.m h = H.n ∧
      H.δ.vec f = u • f ∧ H.δ.vec h = v • f + w • h := by
  obtain ⟨f,hf⟩ := H.l_in
  obtain ⟨h,hh⟩ := H.n_in
  obtain ⟨u,r,hu⟩ := H.hln.expand H.dim_axis H.hl H.hn (H.angular_change (by rw [hf];exact H.hl))
  obtain ⟨v,w,hv⟩ := H.hln.expand H.dim_axis H.hl H.hn (H.angular_change (by rw [hh];exact H.hn))
  obtain ⟨⟨i,hi⟩,_⟩ := H.high_mark H.six_lower
  have hl := (H.at_mark hi).2
  have ht := H.on_D_rate hi.1 (show H.m f i = 0 by rw [hf,hl])
  rw [hu,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hl,smul_zero,zero_add,smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (H.n_nonzero hi.2 hl),zero_smul,add_zero] at hu
  exact ⟨f,h,u,v,w,hf,hh,H.injective (by rw [hu,map_smul,hf]),
    H.injective (by rw [hv,map_add,map_smul,map_smul,hf,hh])⟩

structure Angles (H : Chart a b c P s p q) where
  x : s → K
  y : s → K
  u : K
  v : K
  w : K
  hl : H.δ.word H.L₀ = x + u • H.L₀
  hn : H.δ.word H.N₀ = y + (v • H.L₀ + w • H.N₀)
  hx : H.δ.word x = u • x
  hy : H.δ.word y = v • x + w • y
  linear : ∀ i, Hit H.D i → ∃ d : K, x i = d * H.L₀ i ∧ y i = d * H.N₀ i

theorem angles [CharP K 3] : Nonempty H.Angles := by
  obtain ⟨f,h,u,v,w,hf,hh,hu,hv⟩ := H.coordinates
  have hl := H.raw_coordinate hf
  have hn := H.raw_coordinate hh
  change H.L₀ = _ at hl
  change H.N₀ = _ at hn
  refine ⟨exteriorFan a s H.step f,exteriorFan a s H.step h,u,v,w,?_,?_,?_,?_,?_⟩
  · rw [hl,H.δ.word_fan H.moving.fixed_a,hu,map_smul]
  · rw [hl,hn,H.δ.word_fan H.moving.fixed_a,hv,map_add,map_smul,map_smul]
  · rw [H.δ.word_fan H.moving.fixed_a,H.moving.zero_accel,hu,map_smul]
    simp only [exteriorFan_apply,dy,zero_vecMulVec,map_zero,zero_add]
  · rw [H.δ.word_fan H.moving.fixed_a,H.moving.zero_accel,hv,map_add,map_smul,map_smul]
    simp only [exteriorFan_apply,dy,zero_vecMulVec,map_zero,zero_add]
  intro i hi
  obtain ⟨d,hd⟩ := H.on_D_coef hi
  rw [hl,hn]
  exact ⟨d,hd _,hd _⟩

end Chart

end

section

variable {T : Set I}

theorem one_more_cost (h : A.map (retain K T) ≤ B.map (retain K T))
    (hw : ∃ w ∈ B, ∀ i ∈ T, x i = w i) :
    cost (A ⊔ K ∙ x) T ≤ cost B T := by
  apply finrank_mono
  rw [Submodule.map_sup]
  apply sup_le h
  rw [Submodule.map_le_iff_le_comap,span_singleton_le_iff_mem]
  obtain ⟨w,hw,hh⟩ := hw
  exact ⟨w,hw,(retained hh).symm⟩

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}
variable {r t : K}

abbrev upgrade (r t : K) := H.scores ⊔ K ∙ H.adjustQuad r t
abbrev extraRank (r t : K) (g : Fin 4) := cost (H.upgrade r t) (H.mark g)

theorem slope_fixed (hi : i ∈ H.mark g) (hs : ¬ H.special g) :
    ∀ j ∈ H.mark g, H.slope j = H.slope i := by
  obtain ⟨d,hd⟩ := H.mark_ratios hi H.hl (H.ordinary hi hs) H.hn
  have he (j : s) (hj : j ∈ H.mark g) : H.slope j = d := by
    refine (div_eq_iff (H.ratio_nonzero hj hs)).mpr ?_
    change H.τ j * H.n j = d * (H.τ j * H.l j)
    rw [hd j hj,mul_left_comm]
  exact fun j hj => (he _ hj).trans (he _ hi).symm

theorem included : H.lambda * H.L₀ ∈ H.scores := by
  refine mem_sup_left ?_
  rw [lambda,L₀,mul_comm,mul_comm H.τ,mul_assoc]
  have h : H.z * H.l = H.τ * (H.Z₀ * (H.l * H.τ)) := by
    rw [mul_comm H.l H.τ]
    exact (H.unwrap H.l H.z).symm
  rw [← h]
  exact crossing H.l_in H.l_C

theorem invertible (hi : i ∈ H.mark g) (hs : ¬ H.special g) : H.ratios i ≠ 0 :=
  left_ne_zero_of_mul (show H.ratios i * H.L₀ i ≠ 0 by
    rw [← H.ratio_true hi hs]
    exact mul_ne_zero (H.live i) (H.ordinary_values hi hs).2)

theorem quadA_ratio (hi : i ∈ H.mark g) (hs : ¬ H.special g) :
    H.quadA i = (H.ratios⁻¹ * (H.lambda * H.L₀)) i := by
  apply mul_left_cancel₀ (H.invertible hi hs)
  rw [Pi.mul_apply (H.ratios⁻¹),Pi.inv_apply,mul_inv_cancel_left₀ (H.invertible hi hs)]
  change H.ratios i * (H.L₀ i * (H.Z₁ i * H.L₀ i)) = (H.Z₀ * H.L₀) i * H.L₀ i
  rw [← H.shifted,Pi.mul_apply,H.ratio_true hi hs]
  ring

theorem rank_special (r t : K) (hs : H.special g) : H.extraRank r t g ≤ H.rankG g :=
  one_more_cost le_rfl ⟨0,zero_mem _,fun i hi =>
    H.adjusted_zero (Or.inl (show H.L₀ i = 0 by rw [L₀,Pi.mul_apply,hs i hi,mul_zero]))⟩

theorem rank_const (r t : K) (hi : i ∈ H.mark g) (hs : ¬ H.special g)
    (ht : ∃ d : K, ∀ j ∈ H.mark g, H.R j = d * H.L₀ j) :
    H.extraRank r t g ≤ H.rankG g := by
  obtain ⟨d,hd⟩ := ht
  let e := r + t * H.slope i - H.δ.d (H.slope i)
  refine one_more_cost le_rfl ⟨_,smul_mem _ (e*d⁻¹) H.included,fun j hj => ?_⟩
  have hh : H.ratios j = d :=
    mul_right_cancel₀ (H.ratio_nonzero hj hs) ((H.ratio_true hj hs).symm.trans (hd j hj))
  rw [H.adjusted_at (H.ratio_nonzero hj hs),H.slope_fixed hi hs j hj,H.quadA_ratio hj hs,
    Pi.mul_apply (H.ratios⁻¹),Pi.inv_apply,hh,Pi.smul_apply,smul_eq_mul,mul_assoc e]

theorem rank_low (r t : K) (h : H.rawRank g ≤ 1) : H.extraRank r t g ≤ 1 := by
  by_cases hs : H.special g
  · exact (H.rank_special r t hs).trans (H.narrow h)
  obtain ⟨i,hi⟩ : (H.mark g).Nonempty := by
    by_contra ht
    exact hs (fun j hj => False.elim (ht ⟨j,hj⟩))
  have hl := cost_one h (H.U_raw H.l_in) hi (H.ratio_nonzero hi hs) (H.U_raw H.hr)
  exact (H.rank_const r t hi hs hl).trans (H.narrow h)

theorem rank_ordinary [CharP K 3] (r t : K) (g : Fin 4) : H.extraRank r t g ≤ 3 := by
  by_cases hs : H.special g
  · exact (H.rank_special r t hs).trans (H.low_cap g)
  obtain ⟨i,hi⟩ : (H.mark g).Nonempty := by
    by_contra ht
    exact hs (fun j hj => False.elim (ht ⟨j,hj⟩))
  by_cases ht : ∃ t : K, ∀ j ∈ H.mark g, H.R j = t * H.L₀ j
  · exact (H.rank_const r t hi hs ht).trans (H.low_cap g)
  obtain ⟨B,hB,hz,h⟩ := H.long_rays (H.narrow_ordinary hs) hi hs ht
  let e := r + t * H.slope i - H.δ.d (H.slope i)
  refine (one_more_cost h ⟨_,smul_mem _ e hz,fun j hj => ?_⟩).trans ((cost_bound _ _).trans hB)
  rw [H.adjusted_at (H.ratio_nonzero hj hs),H.slope_fixed hi hs j hj,H.quadA_ratio hj hs]
  rfl

theorem extended [CharP K 3] (r t : K) : 10 ≤ finrank K (H.upgrade r t) := by
  have he : H.scores < H.upgrade r t := by
    refine lt_of_le_not_ge le_sup_left fun h => ?_
    have ht : r • H.quadA + t • H.quadB ∈ H.AB :=
      H.quad_le (add_mem (smul_mem _ _ H.quadA_mem) (smul_mem _ _ H.quadB_mem))
    exact H.bent_out ht (h (mem_sup_right (mem_span_singleton_self _)))
  have hh := finrank_lt_finrank_of_lt he
  rw [H.score_size,H.five] at hh
  exact hh

theorem all_two [CharP K 3] (g : Fin 4) : 2 ≤ H.angularRank g := by
  obtain ⟨r,t,h₀⟩ := H.repaired
  have hs : spots (H.upgrade r t) ⊆ H.labelled := by
    rintro i ⟨x,hx,hx'⟩
    by_contra ht
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp hz
    have hh : y i = 0 := by_contra fun hn => ht (H.only_labels ⟨_,hy,hn⟩)
    exact hx' (by rw [Pi.add_apply,Pi.smul_apply,h₀ i ht,hh,smul_zero,zero_add])
  refine H.expensive (H.extraRank r t) (H.rank_ordinary _ _)
    ((H.extended r t).trans (score_mass (H.upgrade r t) (fun i => H.ray i) H.labelled hs))
    (fun j => ?_) (fun j hj => ?_) (fun j hs hj => ?_) g
  · rcases (H.mark j).eq_empty_or_nonempty with h|h
    · exact Or.inr (by rw [extraRank,h,cost_zero (by simp)])
    exact Or.inl h
  · exact by_contra fun ht => by
      have := H.rank_low r t (g := j) (by omega)
      omega
  by_contra ht
  have := H.rank_special r t hs
  have := H.low_special hs H.six_lower (show H.rawRank j ≤ 2 by omega)
  omega

end Chart

end

namespace Velocity

variable (δ : Velocity K) {x y l n u v w t k : K}

omit [Fintype I] in
theorem angular_first (hl : δ.d l = x + u*l) (hn : δ.d n = y + (v*l+w*n)) (he : n = t*l) :
    y = t*x + (δ.d t + t*u - v - w*t)*l := by
  rw [he,δ.rule,hl] at hn
  linear_combination -hn

omit [Fintype I] in
theorem angular_second (hl : δ.d l = x + u*l) (hx : δ.d x = u*x)
    (hy : δ.d y = v*x + w*y) (hk : k = δ.d t + t*u - v - w*t) (he : y = t*x + k*l) :
    (2*k)*x = (w*k - δ.d k - k*u)*l := by
  rw [he,map_add,δ.rule,δ.rule,hl,hx] at hy
  linear_combination hy + x * hk

end Velocity

section

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q x y z : V K} {s t u : Set I}

open Side
open High

namespace Chart

variable (H : Chart a b c P s p q) {u v d x y z w : s → K} {i j : s}
variable {g : Fin 4} {A : Space K s}

theorem enough (hi : i ∈ H.mark g) (hs : ¬ H.special g) (ht : 2 ≤ H.angularRank g) :
    ¬ ∃ d : K, ∀ j ∈ H.mark g, H.δ.word H.L₀ j = d * H.L₀ j := by
  rintro ⟨d,hd⟩
  have he : cost (H.δ.tangent H.L₀) (H.mark g) ≤ 1 := by
    refine (cost_pull (B := K ∙ H.L₀) ?_).trans (Twin.one _ _)
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hx
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hu
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv
    refine ⟨_,smul_mem _ (r+t*d) (mem_span_singleton_self _),fun j hj => ?_⟩
    change r * H.L₀ j + t * H.δ.word H.L₀ j = (r+t*d) * H.L₀ j
    rw [hd j hj];ring
  have hu : H.angularRank g ≤ 1 :=
    (finrank_mono (H.angular_local hi H.hl (H.ordinary hi hs))).trans he
  omega

namespace Angles

variable {H} (D : Angles H)

abbrev shift (t : K) := H.δ.d t + t*D.u - D.v - D.w*t

theorem on_slope (hi : H.L₀ i ≠ 0) : D.y i = H.slope i * D.x i + D.shift (H.slope i) * H.L₀ i :=
  H.δ.angular_first (congrFun D.hl i) (congrFun D.hn i) (H.N_as hi)

theorem shift_off [CharP K 3] (hi : i ∈ H.mark g) (hs : ¬ H.special g)
    (ht : 2 ≤ H.angularRank g) : D.shift (H.slope i) = 0 := by
  let k := D.shift (H.slope i)
  by_contra hn
  have h2 : (2:K) ≠ 0 := by
    have hh : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    intro h
    exact one_ne_zero (show (1:K)=0 by linear_combination hh - h)
  let r := (D.w * k - H.δ.d k - k*D.u)/(2*k)
  refine H.enough hi hs ht ⟨r+D.u,fun j hj => ?_⟩
  have he := D.on_slope (H.ratio_nonzero hj hs)
  rw [H.slope_fixed hi hs j hj] at he
  have hh : (2*k) * D.x j = (D.w*k-H.δ.d k-k*D.u) * H.L₀ j :=
    H.δ.angular_second (congrFun D.hl j) (congrFun D.hx j) (congrFun D.hy j) rfl he
  have hr : r * H.L₀ j = D.x j := by
    unfold r
    rw [div_mul_eq_mul_div,← hh,mul_div_cancel_left₀ _ (mul_ne_zero h2 hn)]
  rw [D.hl,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,hr]

theorem calibrated (i : s) (hi : H.L₀ i ≠ 0) (hs : D.shift (H.slope i) = 0) :
    H.adjustQuad D.v (D.w-D.u) i = 0 := by
  rw [H.adjusted_at hi]
  unfold shift at hs
  rw [show D.v+(D.w-D.u)*H.slope i - H.δ.d (H.slope i) = 0 by linear_combination -hs,zero_mul]

theorem calibrated_D (i : s) (hi : Hit H.D i) : H.adjustQuad D.v (D.w-D.u) i = 0 := by
  by_cases hl : H.L₀ i = 0
  · exact H.adjusted_zero (Or.inl hl)
  obtain ⟨d,hx,hy⟩ := D.linear i hi
  refine D.calibrated i hl ((mul_eq_zero.mp (show D.shift (H.slope i) * H.L₀ i = 0 from ?_)).resolve_right hl)
  have he := D.on_slope hl
  rw [hx,hy,H.N_as hl] at he
  linear_combination -he

theorem calibrated_labels [CharP K 3] (i : s) (hi : i ∈ H.labelled) :
    H.adjustQuad D.v (D.w-D.u) i = 0 := by
  by_cases hl : H.L₀ i = 0
  · exact H.adjusted_zero (Or.inl hl)
  have hs : ¬ H.special (H.ray i) := fun h =>
    hl (by rw [L₀,Pi.mul_apply,h _ ⟨hi,rfl⟩,mul_zero])
  exact D.calibrated i hl (D.shift_off ⟨hi,rfl⟩ hs (H.all_two _))

end Angles

theorem adjusted_D {u v : K} (h : ∀ i ∈ H.external, H.adjustQuad u v i = 0)
    (i : s) (hi : Hit H.D i) : H.adjustQuad u v i = 0 := by
  by_cases ht : i ∈ H.labelled
  · exact H.adjusted_zero (Or.inl (by rw [L₀,Pi.mul_apply,(H.at_mark ⟨hi,ht⟩).2,mul_zero]))
  exact h i ht

theorem quad_terms (u v : K) : u • H.quadA + v • H.quadB ∈ H.AB :=
  H.quad_le (add_mem (smul_mem _ _ H.quadA_mem) (smul_mem _ _ H.quadB_mem))

include H in
theorem impossible [CharP K 3] : False := by
  obtain ⟨D⟩ := H.angles
  obtain ⟨r,t,he⟩ := H.repaired
  let u := D.v
  let v := D.w-D.u
  have hh : H.adjustQuad u v - H.adjustQuad r t ∈ H.AC := by
    refine H.inside ?_ (fun i hi => by
      rw [Pi.sub_apply,H.adjusted_D he i hi,D.calibrated_D i hi,sub_self])
    rw [adjustQuad,adjustQuad,add_sub_add_left_eq_sub]
    exact sub_mem (H.quad_terms _ _) (H.quad_terms _ _)
  have hz : H.adjustQuad u v = 0 := by
    funext i
    by_cases h : i ∈ H.labelled
    · exact D.calibrated_labels i h
    have h0 : (H.adjustQuad u v - H.adjustQuad r t) i = 0 :=
      by_contra fun hn => h (H.only_labels ⟨_,mem_sup_left hh,hn⟩)
    rwa [Pi.sub_apply,he _ h,sub_zero] at h0
  exact H.bent_out (H.quad_terms u v) (by change H.adjustQuad u v ∈ H.scores;rw [hz];exact zero_mem _)

end Chart

end

variable {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

open Side

theorem moving [Infinite K] [CharP K 3] (h : Frame a b c P s)
    (δ : Velocity K) (hδa : ∀ i, δ.arr (a i) = 0) (hδc : ∀ i, δ.arr (c i) = 0)
    (hδb : ∀ i, δ.arr (b i) = 0)
    {r : K} (hr : δ.d r = 1)
    (hfix : ∃ p ∈ P, ∃ x ∈ P, Apart K p x ∧ δ.vec p = 0 ∧ δ.vec x = 0) :
    ∃ p q, Nonempty (Moving a b c P s p q) := by
  obtain ⟨p,hp,x,hx,z,hz,hpx,hpz,hxz,he,hf,hd,hd',hzero⟩ :
      ∃ p ∈ P, ∃ x ∈ P, ∃ z ∈ P, Apart K p x ∧ Apart K p z ∧ Apart K x z ∧
        optics a c p = optics a c x ∧ optics a c p = optics a c z ∧
        δ.vec p ∈ P ∧ Apart K p (δ.vec p) ∧ δ.vec (δ.vec p) = 0 := by
    obtain ⟨p,hp,x,hx,h,hp',hx'⟩ := hfix
    let l := fun t : K => r + t^3
    have hl : Function.Injective l := fun _ _ he =>
      (frobenius K 3).injective (add_left_cancel he)
    obtain ⟨a₀,u,v,hru,hrv,huv,he,hf⟩ := three_colors fun t : K =>
      optics a c (p + l t • x)
    have hh := δ.derivative hp' hx' (δ.slope hr a₀)
    exact ⟨_,add_mem hp (smul_mem _ (l a₀) hx),_,add_mem hp (smul_mem _ (l u) hx),_,
      add_mem hp (smul_mem _ (l v) hx),slope_apart h (hl.ne hru),slope_apart h (hl.ne hrv),
      slope_apart h (hl.ne huv),he,hf,by rwa [← show r + a₀ ^ 3 = l a₀ from rfl,hh],
      by rw [← show r + a₀ ^ 3 = l a₀ from rfl,hh];exact Velocity.apart h _,by rwa [← show r + a₀ ^ 3 = l a₀ from rfl,hh]⟩
  obtain ⟨q,hq⟩ := single_view h hp hx hz hpx hpz hxz he hf
  exact ⟨p,q,⟨hq,δ,hδa,hδc,hδb,hzero,hd,hd'⟩⟩

section

open Velocity

theorem motion {a b c : I → M F₃} {P : Lines F₃} (h : Frame a b c P s) :
    ∃ p q, Nonempty (Moving (upList (liftC F₃) a) (upList (liftC F₃) b)
      (upList (liftC F₃) c) (grow (liftC F₃) P) s p q) := by
  let _ : Infinite (E F₃) := Infinite.of_injective (Velocity.c F₃) (IsFractionRing.injective _ _)
  exact moving (extend (liftC F₃) h) (onFractions F₃)
    (fun _ => Matrix.ext fun _ _ => fixed _ _) (fun _ => Matrix.ext fun _ _ => fixed _ _)
    (fun _ => Matrix.ext fun _ _ => fixed _ _)
    (variable_X F₃) (positions _ _ (fixed _) h.plane)

end

theorem moving_le_one [CharP K 3] {a b c : I → M F₃} {P : Lines F₃}
    (f : F₃ →+* K) (h : Frame a b c P s)
    (H : Moving (upList f a) (upList f b) (upList f c) (grow f P) s p q)
    (hu : Across a c P s) :
    finrank K H.Z ≤ 1 := by
  by_contra ht
  have hh := (clean_view f h H.toView hu).2.1
  obtain ⟨R⟩ := plot f h H.toView hu
  let D : Duo (upList f a) (upList f b) (upList f c) (grow f P) s p q :=
    ⟨R,show finrank K H.Z = 2 by omega⟩
  obtain ⟨T⟩ := D.strip H
  obtain ⟨C⟩ := T.chart
  exact C.impossible

/-- An unrestricted length-22 formula having four first-slot factors in
a common ruling necessarily has exactly five independent outer tests
supported on individual column lines in the remaining eighteen positions. -/
theorem always_five {a b c : I → M F₃} {P : Lines F₃} (h : Frame a b c P s) :
    FiveLeaves a b c P s := by
  obtain ⟨p,q,⟨H⟩⟩ := motion h
  exact five_leaves _ h H.toView h.unconfined (moving_le_one _ h H h.unconfined)

end

end Lemmata.MatmulRank23.Ternary.Splice
