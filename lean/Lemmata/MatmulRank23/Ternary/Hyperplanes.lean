module

public import Lemmata.MatmulRank23.Ternary.RulingCapacity

/-!
# Hyperplanes of a block
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Hyper

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

/-- A rank-two normal hyperplane is a block hyperplane containing no square. -/
structure Shape (P : Lines K) (S : Family K) : Prop where
  plane : finrank K P = 2
  block : S ≤ byCols P
  dim : finrank K S = 5
  no_square : ∀ Q : Lines K, finrank K Q = 2 → ¬ rectangle P Q ≤ S

theorem fiber_square (hP : finrank K P = 2) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x)
    (hpq : Q ≤ fiber S p) (hxq : Q ≤ fiber S x) : rectangle P Q ≤ S := by
  refine rect_le hP ?_
  intro u hu v hv
  obtain ⟨d,e,rfl⟩ := hpx.expand hP hp hx hu
  rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  exact add_mem (S.smul_mem d (hpq hv)) (S.smul_mem e (hxq hv))

theorem Shape.fiber_dim (H : Shape P S) (hp : p ∈ P) (hp0 : p ≠ 0) :
    finrank K (fiber S p) = 2 := by
  have hh := fiber_lower H.block hp hp0
  rw [H.dim,H.plane] at hh
  have ht := (fiber S p).finrank_le
  rw [dimV] at ht
  by_contra hn
  have he : fiber S p = ⊤ := eq_top_of_finrank_eq (by rw [dimV];omega)
  obtain ⟨x,hx,hpx⟩ := pair_inside H.plane.ge hp hp0
  have hh' := fiber_lower H.block hx hpx.ne
  rw [H.dim,H.plane] at hh'
  obtain ⟨q,hq,r,hr,hqr⟩ := some_pair (A := fiber S x) (by omega)
  exact H.no_square _ hqr.dim (fiber_square H.plane hp hx hpx (by rw [he];exact le_top)
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hq) ((span_singleton_le_iff_mem _ _).mpr hr)))

theorem Shape.no_le (H : Shape P S) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x) :
    ¬ fiber S p ≤ fiber S x :=
  fun h => H.no_square _ (H.fiber_dim hp hpx.1) (fiber_square H.plane hp hx hpx le_rfl h)

theorem Shape.fiber_top (H : Shape P S) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x) :
    fiber S p ⊔ fiber S x = ⊤ := by
  have hl : fiber S x < fiber S p ⊔ fiber S x :=
    lt_of_le_not_ge le_sup_right fun he => H.no_le hp hx hpx (le_sup_left.trans he)
  have hh := finrank_lt_finrank_of_lt hl
  rw [H.fiber_dim hx hpx.ne] at hh
  exact eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];omega))

theorem Shape.axis (H : Shape P S) : ∃ z ≠ 0, ∀ p ∈ P, z ∈ fiber S p := by
  obtain ⟨p,hp,x,hx,hpx⟩ := some_pair H.plane.ge
  have hh := dim_inter (fiber S p) (fiber S x)
  rw [H.fiber_dim hp hpx.1,H.fiber_dim hx hpx.ne,dimV] at hh
  obtain ⟨z,hz,hz0⟩ := nonzero_of_dim (A := fiber S p ⊓ fiber S x) (by omega)
  refine ⟨z,hz0,fun u hu => ?_⟩
  obtain ⟨d,e,rfl⟩ := hpx.expand H.plane hp hx hu
  change dy _ z ∈ S
  rw [dy,add_vecMulVec,smul_vecMulVec,smul_vecMulVec]
  exact add_mem (S.smul_mem d hz.1) (S.smul_mem e hz.2)

theorem Shape.extend {F : Type} [Field F] (H : Shape P S) (f : K →+* F) :
    Shape (grow f P) (spread f S) := by
  refine ⟨(grow_dim _ _).trans H.plane,(spread_mono _ H.block).trans (spread_cols _ _).le,
    (spread_dim _ _).trans H.dim,?_⟩
  intro Q hQ he
  have hh (p x : V K) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x) :
      Q = fiber (spread f S) (upVec f p) := by
    have hl : Q ≤ fiber (spread f S) (upVec f p) :=
      fun _ hq => he (dy_rect ((grow_le f).mp le_rfl _ hp) hq)
    have ht : fiber (spread f S) (upVec f p) ≠ ⊤ := by
      intro ht
      apply H.no_le hx hp hpx.symm
      intro v _
      change dy p v ∈ S
      rw [← up_mem f,up_dy]
      exact (show upVec f v ∈ fiber (spread f S) (upVec f p)
        by rw [ht];exact mem_top)
    have hv := finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
    rw [finrank_top,dimV] at hv
    exact Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (finrank_mono hl) (by omega))
  obtain ⟨p,hp,x,hx,hpx⟩ := some_pair H.plane.ge
  apply H.no_le hp hx hpx
  intro v hv
  have he : upVec f v ∈ Q := by
    rw [hh p x hp hx hpx]
    change dy (upVec f p) (upVec f v) ∈ spread f S
    rw [← up_dy,up_mem]
    exact hv
  rw [hh x p hx hp hpx.symm] at he
  change dy x v ∈ S
  rw [← up_mem f,up_dy]
  exact he

theorem Shape.wide (H : Shape P S) (hl : T ≤ S) (hd : 4 ≤ finrank K T) :
    finrank K (rightDirs T) = 3 := by
  have hs := hl.trans H.block
  have hb := rect_bound H.plane hs
  have hh := finrank_mono (le_inf hs (right_min.mp le_rfl))
  rw [rect_dim H.plane] at hh
  have := (rightDirs T).finrank_le
  rw [dimV] at this
  by_contra hn
  have h2 : finrank K (rightDirs T) = 2 := by omega
  exact H.no_square _ h2 ((rect_full H.plane hs (by omega) h2).le.trans hl)

/-- Any two additional columns permit lifting any row at x into S by
adding a correction along p. -/
theorem Shape.lift_in (H : Shape P S)
    (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (hxT : sectionAt S x ≤ T) (hzT : sectionAt S z ≤ T) (q : V K) :
    ∃ y, dy x q + dy p y ∈ T :=
  tangent_in H.plane hp hx hz hpx hpz hxT hzT
    (by rw [H.fiber_top hx hz hxz];exact mem_top)

theorem Shape.lift (H : Shape P S) (hp : p ∈ P) (hx : x ∈ P)
    (hpx : Apart K p x) (q : V K) : ∃ y, dy x q + dy p y ∈ S :=
  H.lift_in hp hx (add_mem hp hx) hpx
    (by rw [add_comm];exact hpx.symm.sum) hpx.sum inf_le_left inf_le_left q

theorem Shape.section_span (H : Shape P S)
    (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (hpT : sectionAt S p ≤ T) (hxT : sectionAt S x ≤ T) (hzT : sectionAt S z ≤ T) :
    S ≤ T := by
  intro X hX
  have he := H.block hX
  rw [← hpx.basis H.plane hp hx,cols_sup,← fan_image,← fan_image] at he
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := mem_sup.mp he
  obtain ⟨y,hy⟩ := H.lift_in hp hx hz hpx hpz hxz (T := S ⊓ T)
    (le_inf inf_le_left hxT) (le_inf inf_le_left hzT) v
  have hh : fan p u + fan x v - (dy x v + dy p y) ∈ sectionAt S p := by
    refine ⟨sub_mem hX hy.1,?_⟩
    rw [add_comm (dy x v),fan_apply,fan_apply,add_sub_add_right_eq_sub]
    exact sub_mem (dy_cols (mem_span_singleton_self _) _) (dy_cols (mem_span_singleton_self _) _)
  simpa using add_mem (hpT hh) hy.2

omit [Fintype I] in
theorem Shape.common_active (H : Shape P S)
    (hp : p ∈ P) (hx : x ∈ P) (hz : z ∈ P)
    (hpx : Apart K p x) (hpz : Apart K p z) (hxz : Apart K x z)
    (h₁ : active a (sectionAt S p) = active a (sectionAt S x))
    (h₂ : active a (sectionAt S p) = active a (sectionAt S z)) :
    active a S ⊆ active a (sectionAt S p) := by
  intro i hi
  by_contra hn
  have hh := inactive.mp hn
  have hx' := inactive.mp (h₁ ▸ hn : i ∉ active a (sectionAt S x))
  have hz' := inactive.mp (h₂ ▸ hn : i ∉ active a (sectionAt S z))
  have ht := H.section_span hp hx hz hpx hpz hxz (T := (pairing (a i)).ker)
    (fun Y hY => mem_perp.mp hh Y hY)
    (fun Y hY => mem_perp.mp hx' Y hY)
    (fun Y hY => mem_perp.mp hz' Y hY)
  exact inactive.mpr (mem_perp.mpr fun Y hY => ht hY) hi

omit [Fintype I] in
theorem Shape.common_axis (H : Shape P S) (hp : p ∈ P) (hx : x ∈ P) (hpx : Apart K p x)
    (hz : ∀ p ∈ P, z ∈ fiber S p) (hz0 : z ≠ 0) :
    normal (fiber S p) ⊔ normal (fiber S x) = normal (K ∙ z) := by
  have he : fiber S p ⊓ fiber S x = K ∙ z := by
    have hh := finrank_sup_add_finrank_inf_eq (fiber S p) (fiber S x)
    rw [H.fiber_top hp hx hpx,H.fiber_dim hp hpx.1,H.fiber_dim hx hpx.ne,finrank_top,dimV] at hh
    exact (Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr (show z ∈ fiber S p ⊓ fiber S x from ⟨hz p hp,hz x hx⟩))
      (by rw [finrank_span_singleton hz0];omega)).symm
  have hl : normal (normal (fiber S p) ⊔ normal (fiber S x)) = K ∙ z := by
    rw [← he]
    apply le_antisymm
    · intro v hv
      have hh : v ∈ normal (normal (fiber S p)) ⊓ normal (normal (fiber S x)) :=
        ⟨fun _ hw => hv _ (mem_sup_left hw),fun _ hw => hv _ (mem_sup_right hw)⟩
      simpa using hh
    rintro v hv w hw
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sup.mp hw
    rw [dotProduct_comm,add_dotProduct,hs _ hv.1,ht _ hv.2,add_zero]
  rw [← hl,normal_normal]

structure Column (a c : I → M K) (s : Set I) (P : Lines K) (S : Family K) (z p q : V K) : Prop where
  hp : p ∈ P
  hp0 : p ≠ 0
  hz : z ∈ fiber S p
  hq : q ∈ fiber S p
  apart : Apart K q z
  full : ∀ i, exteriorFan a s p q i ≠ 0
  reach : ∀ t ⊆ s, byCols (K ∙ p) ≤ hull c t → byCols P ≤ hull c t

abbrev multiplier (a : I → M K) (s : Set I) (z p q : V K) :=
  ratio (exteriorFan a s p) q z

variable (a c s) in
def colData (S : Family K) (z p : V K) :
    Set I × Set (Set I) × Set I × Set (s × s) :=
  (active a (sectionAt S p),{t | byCols (K ∙ p) ≤ hull c t},seen a (dy p z),
    {(i,j) | ∀ q ∈ fiber S p,
      exteriorFan a s p z i * exteriorFan a s p q j =
      exteriorFan a s p z j * exteriorFan a s p q i})

theorem Shape.full_row [Infinite K] (H : Shape P S)
    (hp : p ∈ P) (hp0 : p ≠ 0) (hz : z ∈ fiber S p) (hz0 : z ≠ 0)
    (hs : s ⊆ active a (sectionAt S p)) :
    ∃ q ∈ fiber S p, Apart K q z ∧ ∀ i, exteriorFan a s p q i ≠ 0 := by
  obtain ⟨X,hX,hact⟩ := generic a (sectionAt S p)
  obtain ⟨q,hq,rfl⟩ := at_iff.mp hX
  have hf : ∀ i, exteriorFan a s p q i ≠ 0 := by
    intro i
    exact (hact.symm ▸ hs : s ⊆ seen a (dy p q)) i.property
  by_cases hn : q ∈ K ∙ z
  · obtain ⟨r,hr,hzr⟩ := pair_inside (H.fiber_dim hp hp0).ge hz hz0
    obtain ⟨u,v,_,huv,_,_,he,_⟩ := three_colors fun t : K =>
      seen a (dy p (r + t • q))
    have ha : Apart K z (r + u • q) := by
      refine ⟨hz0,fun h => hzr.2 ?_⟩
      simpa using sub_mem h (smul_mem _ u hn)
    refine ⟨_,add_mem hr (smul_mem _ _ hq),ha.symm,fun i hi => ?_⟩
    have hi' : i.val ∉ seen a (dy p (r + u • q)) := fun h => h hi
    have hv : i.val ∉ seen a (dy p (r + v • q)) := he ▸ hi'
    have h₀ := line_recover (A := ((LinearMap.proj i).comp (exteriorFan a s p)).ker)
      huv (x := r) (y := q) hi (not_not.mp hv)
    exact hf i h₀.2
  exact ⟨_,hq,(show Apart K z q from ⟨hz0,hn⟩).symm,hf⟩

omit [Fintype I] in
theorem Column.partition (H : Shape P S) (hp : Column a c s P S z p q) (i j : s) :
    (i,j) ∈ (colData a c s S z p).2.2.2 ↔
      multiplier a s z p q i = multiplier a s z p q j := by
  have hh : multiplier a s z p q i = multiplier a s z p q j ↔
      exteriorFan a s p z i * exteriorFan a s p q j =
      exteriorFan a s p z j * exteriorFan a s p q i := by
    rw [multiplier,ratio_apply,Pi.mul_apply,Pi.inv_apply,Pi.mul_apply,Pi.inv_apply,
      mul_comm _ (exteriorFan a s p z i),mul_comm _ (exteriorFan a s p z j),
      ← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff (hp.full i) (hp.full j)]
  rw [hh]
  refine ⟨fun h => h q hp.hq,fun h v hv => ?_⟩
  obtain ⟨u,w,rfl⟩ := hp.apart.expand (H.fiber_dim hp.hp hp.hp0) hp.hq hp.hz hv
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination u * h

structure Parallel (a c : I → M K) (s : Set I) (P : Lines K) (S : Family K)
    (z p q x r : V K) : Prop where
  first : Column a c s P S z p q
  second : Column a c s P S z x r
  apart : Apart K p x
  axis : ∀ u ∈ P, z ∈ fiber S u
  supp : seen a (dy p z) = seen a (dy x z)
  groups : ∀ i j, multiplier a s z p q i = multiplier a s z p q j ↔
    multiplier a s z x r i = multiplier a s z x r j

omit [Fintype I] in
theorem Parallel.symm (h : Parallel a c s P S z p q x r) : Parallel a c s P S z x r p q :=
  ⟨h.second,h.first,h.apart.symm,h.axis,h.supp.symm,fun i j => (h.groups i j).symm⟩

theorem Shape.common_color [Infinite K] (H : Shape P S) (a c : I → M K) (s : Set I) (z : V K) :
    ∃ p ∈ P, ∃ x ∈ P, ∃ y ∈ P, Apart K p x ∧ Apart K p y ∧ Apart K x y ∧
      colData a c s S z p = colData a c s S z x ∧ colData a c s S z p = colData a c s S z y := by
  obtain ⟨p,hp,x,hx,h⟩ := some_pair H.plane.ge
  obtain ⟨r,u,v,hru,hrv,huv,he,hf⟩ := three_colors fun t : K =>
    colData a c s S z (p + t • x)
  exact ⟨_,add_mem hp (smul_mem _ r hx),_,add_mem hp (smul_mem _ u hx),_,
    add_mem hp (smul_mem _ v hx),slope_apart h hru,slope_apart h hrv,
    slope_apart h huv,he,hf⟩

theorem Shape.good_pair [Infinite K] (H : Shape P S) (c : I → M K)
    (ha : s ⊆ active a S) :
    ∃ z p q x r, Parallel a c s P S z p q x r := by
  obtain ⟨z,hz0,hz⟩ := H.axis
  obtain ⟨p,hp,x,hx,y,hy,hpx,hpy,hxy,he,hf⟩ := H.common_color a c s z
  have he' := he
  simp only [colData,Prod.mk.injEq] at he hf
  have hp' := ha.trans (H.common_active hp hx hy hpx hpy hxy he.1 hf.1)
  have hx' : s ⊆ active a (sectionAt S x) := he.1 ▸ hp'
  obtain ⟨q,hq,hqz,hqp⟩ := H.full_row hp hpx.1 (hz p hp) hz0 hp'
  obtain ⟨r,hr,hrz,hrx⟩ := H.full_row hx hpx.ne (hz x hx) hz0 hx'
  have hg (t : Set I) : byCols (K ∙ p) ≤ hull c t ↔ byCols (K ∙ x) ≤ hull c t :=
    Set.ext_iff.mp he.2.1 t
  have hh (t : Set I) (ht : byCols (K ∙ p) ≤ hull c t) : byCols P ≤ hull c t := by
    rw [← hpx.basis H.plane hp hx,cols_sup]
    exact sup_le ht ((hg t).mp ht)
  have h₁ : Column a c s P S z p q :=
    ⟨hp,hpx.1,hz p hp,hq,hqz,hqp,fun _ _ => hh _⟩
  have h₂ : Column a c s P S z x r :=
    ⟨hx,hpx.ne,hz x hx,hr,hrz,hrx,fun t _ ht => hh t ((hg t).mpr ht)⟩
  refine ⟨z,p,q,x,r,h₁,h₂,hpx,hz,he.2.2.1,fun i j => ?_⟩
  rw [← h₁.partition H,← h₂.partition H,he']

section

variable {f g w : I → K} {A B C : Space K I}

def dom (f : I → K) (A : Space K I) := A ⊓ A.comap (scale f)
def join (f : I → K) (A : Space K I) := A ⊔ A.map (scale f)
def Stable (f : I → K) (A : Space K I) := ∀ w ∈ A, f * w ∈ A

omit [Fintype I] in
theorem dom_mem : w ∈ dom f A ↔ w ∈ A ∧ f * w ∈ A := Iff.rfl

omit [Fintype I] in
theorem join_le : join f A ≤ B ↔ A ≤ B ∧ ∀ w ∈ A, f * w ∈ B := by
  rw [join,sup_le_iff]
  exact and_congr_right' (Iff.intro (fun h w hw => h ⟨_,hw,rfl⟩)
    (by rintro h _ ⟨w,hw,rfl⟩;exact h w hw))

omit [Fintype I] in
theorem Stable.dom_le (h : Stable f A) (ha : A ≤ B) : A ≤ dom f B :=
  fun _ hw => ⟨ha hw,ha (h _ hw)⟩

omit [Fintype I] in
theorem join_stable : join f A = A ↔ Stable f A :=
  ⟨fun h => (join_le.mp h.le).2,fun h => le_antisymm (join_le.mpr ⟨le_rfl,h⟩) le_sup_left⟩

theorem dom_join_dim (f : I → K) (A : Space K I) :
    finrank K (dom f A) + finrank K (join f A) = 2 * finrank K A := by
  have he : (dom f A).map (scale f) = A ⊓ A.map (scale f) := by
    ext x
    exact ⟨by rintro ⟨w,hw,rfl⟩;exact ⟨hw.2,_,hw.1,rfl⟩,
      by rintro ⟨hx,w,hw,rfl⟩;exact ⟨w,⟨hw,hx⟩,rfl⟩⟩
  have hh : dom f A ⊓ (scale f).ker = A ⊓ (scale f).ker := by
    refine le_antisymm (inf_le_inf_right _ inf_le_left) ?_
    rintro w ⟨hw,h0⟩
    exact ⟨⟨hw,show scale f w ∈ A by rw [show scale f w = 0 from h0];exact zero_mem _⟩,h0⟩
  have h₁ := dim_map (scale f) (dom f A)
  rw [he,hh] at h₁
  have h₂ := dim_map (scale f) A
  have h₃ := finrank_sup_add_finrank_inf_eq A (A.map (scale f))
  unfold join
  omega

theorem ann_join (f : I → K) (A : Space K I) :
    exteriorAnn (join f A) = dom f (exteriorAnn A) := by
  ext x
  rw [dom_mem,exteriorAnn_mem,exteriorAnn_mem,exteriorAnn_mem]
  constructor
  · intro h
    exact ⟨fun _ hw => h _ (mem_sup_left hw),fun w hw => (dot_move f x w).trans
      (h _ (mem_sup_right ⟨w,hw,rfl⟩))⟩
  rintro ⟨h,h'⟩ _ hu
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := mem_sup.mp hu
  rw [dotProduct_add,h y hy,scale,LinearMap.mulLeft_apply,← dot_move,h' z hz,zero_add]

theorem dom_dim (f : I → K) (A : Space K I) :
    finrank K (dom f A) + Fintype.card I =
    2 * finrank K A + finrank K (dom f (exteriorAnn A)) := by
  have h := exteriorAnn_dim (join f A)
  rw [ann_join] at h
  have := dom_join_dim f A
  omega

theorem dom_lower (f : I → K) (A B : Space K I)
    (hb : B ≤ dom f (exteriorAnn A)) :
    2 * finrank K A + finrank K B ≤ finrank K (dom f A) + Fintype.card I := by
  rw [dom_dim]
  exact Nat.add_le_add_left (finrank_mono hb) _

omit [Fintype I] in
theorem Stable.at_zero (hf : Stable f A) (i : I) : Stable f (A ⊓ silent i) := by
  rintro w ⟨hw,hi⟩
  refine ⟨hf w hw,?_⟩
  change f i * w i = 0
  rw [show w i = 0 from hi,mul_zero]

omit [Fintype I] in
theorem Stable.shift (hf : Stable f A) (hw : w ∈ A) (i : I) :
    f * w - f i • w ∈ A ⊓ silent i := by
  refine ⟨sub_mem (hf w hw) (A.smul_mem _ hw),?_⟩
  exact sub_self _

omit [Fintype I] in
theorem scaled_on {r : K} (h : ∀ i, w i ≠ 0 → f i = r) : f * w = r • w := by
  funext i
  by_cases hi : w i = 0
  · simp [hi]
  change f i * w i = r * w i
  rw [h i hi]

/-- Every diagonal invariant subspace is spanned by its eigenvectors. -/
theorem Stable.lift (hf : Stable f A)
    (hc : ∀ w ∈ A, ∀ t : K, f * w = t • w → w ∈ C) : A ≤ C := by
  induction A using WellFounded.induction (measure (fun A : Space K I => finrank K A)).wf with
  | h A ih =>
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0];exact zero_mem _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw0
    by_cases h : ∀ j, w j ≠ 0 → f j = f i
    · exact hc w hw _ (scaled_on h)
    push Not at h
    obtain ⟨j,hj,hji⟩ := h
    have he (k : I) (hk : w k ≠ 0) : f * w - f k • w ∈ C := by
      have hh : A ⊓ silent k < A := lt_of_le_not_ge inf_le_left fun h => hk (h hw).2
      exact ih _ (finrank_lt_finrank_of_lt hh) (hf.at_zero k)
        (fun u hu => hc u hu.1) (hf.shift hw k)
    apply (C.smul_mem_iff (sub_ne_zero.mpr hji)).mp
    rw [sub_smul,show f j • w - f i • w = (f*w-f i •w)-(f*w-f j •w) by abel]
    exact sub_mem (he i hi) (he j hj)

theorem Stable.change (hf : Stable f A) (hfg : ∀ i j, f i = f j → g i = g j) :
    Stable g A := by
  have hh : A ≤ A.comap (scale g) := by
    refine hf.lift ?_
    intro w hw t ht
    by_cases hw0 : w = 0
    · rw [hw0];exact zero_mem _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw0
    have he (j : I) (hj : w j ≠ 0) : f j = t :=
      mul_right_cancel₀ hj (congrFun ht j)
    change g * w ∈ A
    rw [scaled_on (show ∀ j, w j ≠ 0 → g j = g i from
      fun j hj => hfg j i ((he j hj).trans (he i hi).symm))]
    exact A.smul_mem _ hw
  exact fun _ hw => hh hw

theorem Stable.inverse (hf : Stable f A) : Stable f⁻¹ A :=
  hf.change fun _ _ he => congrArg Inv.inv he

theorem Stable.dom_change (hf : Stable f (dom f A)) (hfg : ∀ i j, f i = f j → g i = g j) :
    dom f A ≤ dom g A :=
  (hf.change hfg).dom_le inf_le_left

end

abbrev Probe {K : Type} [Field K] (p : V K) := perp (byCols (K ∙ p)) → K

def pairAt (p q z : V K) : ExteriorResponse K p →ₗ[K] Probe p × Probe p where
  toFun w := (w q,w z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev value (p x q z : V K) := (pairAt p q z).comp (exteriorValue p x)

abbrev evaluate (a c : I → M K) (s : Set I) (p q z : V K) :=
  (pairAt p q z).comp (exteriorEval a c s p)

omit [Fintype I] in
theorem value_zero (hpx : Apart K p x) :
    (∀ Z ∈ perp (byCols (K ∙ p)), trace (dy x q * Y * Z) = 0) ↔ q ᵥ* Y = 0 := by
  constructor
  · intro h
    have hc : dy x q * Y ∈ byCols (K ∙ p) := by
      rw [← perp_perp (byCols (K ∙ p)),mem_perp]
      exact h
    rw [dy,vecMulVec_mul] at hc
    exact by_contra fun hn => hpx.2 ((dy_cols_iff hn).mp hc)
  intro h Z _
  rw [dy,vecMulVec_mul,h,vecMulVec_zero,Matrix.zero_mul,trace_zero]

omit [Fintype I] in
theorem normal_test : Y ∈ byCols (normal Q) ↔ ∀ v ∈ Q, v ᵥ* Y = 0 := by
  rw [mem_cols]
  constructor
  · intro h v hv
    funext j
    rw [vecMul,dotProduct_comm]
    exact h j v hv
  intro h j v hv
  rw [dotProduct_comm]
  exact congrFun (h v hv) j

omit [Fintype I] in
theorem value_ker (hpx : Apart K p x) :
    (value p x q z).ker = byCols (normal (K ∙ q ⊔ K ∙ z)) := by
  ext Y
  rw [normal_test,LinearMap.mem_ker]
  constructor
  · intro h
    have hq : q ᵥ* Y = 0 :=
      (value_zero hpx).mp fun Z hz => congrFun (congrArg Prod.fst h) ⟨Z,hz⟩
    have hz : z ᵥ* Y = 0 :=
      (value_zero hpx).mp fun Z hz => congrFun (congrArg Prod.snd h) ⟨Z,hz⟩
    have he : K ∙ q ⊔ K ∙ z ≤ Y.vecMulLinear.ker :=
      sup_le ((span_singleton_le_iff_mem _ _).mpr hq) ((span_singleton_le_iff_mem _ _).mpr hz)
    exact fun _ hv => he hv
  intro h
  exact Prod.ext
    (funext fun Z => (value_zero hpx).mpr (h _ (mem_sup_left (mem_span_singleton_self q))) _ Z.property)
    (funext fun Z => (value_zero hpx).mpr (h _ (mem_sup_right (mem_span_singleton_self z))) _ Z.property)

omit [Fintype I] in
theorem tangent_value (u : V K) (hZ : Z ∈ perp (byCols (K ∙ p))) :
    trace ((dy x q + dy p u) * Y * Z) = trace (dy x q * Y * Z) := by
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,
    mem_perp'.mp hZ _ (cols_sends le_rfl (dy_cols (mem_span_singleton_self _) u) Y),add_zero]

abbrev raw (a c : I → M K) (s : Set I) (P : Lines K) (p q : V K) :=
  (exteriorTests c s P).map (scale (exteriorFan a s p q))

abbrev extraProducts (a c : I → M K) (s : Set I) (P : Lines K) (z p q : V K) :=
  join (multiplier a s z p q) (raw a c s P p q)

def represented (a c : I → M K) (s : Set I) (P : Lines K) (z p q x : V K) : Family K :=
  ((exteriorAnn (extraProducts a c s P z p q)).map (evaluate a c s p q z)).comap (value p x q z)

/-- The trace identity is needed only for X in the section and Y in
the allowed space of second inputs. This includes the full second input
and the restriction used for the last five-position argument. -/
def IdentityOn (a b c : I → M K) (s : Set I) (S B : Family K) :=
  ∀ ⦃X⦄, X ∈ S → ∀ ⦃Y⦄, Y ∈ B → ∀ Z : M K,
    words b s Y ⬝ᵥ (words a s X * words c s Z) = trace (X * Y * Z)

theorem identity_top (h : Computes a b c s S) : IdentityOn a b c s S ⊤ :=
  fun _ hX Y _ => (h hX).words_dot Y

abbrev domain (a b : I → M K) (s : Set I) (z p q : V K) :=
  dom (multiplier a s z p q) (words b s).range

abbrev reading (a b c : I → M K) (s : Set I) (P : Lines K) (z p q x : V K) :=
  (represented a c s P z p q x).map (words b s)

abbrev orthogonal (a c : I → M K) (s : Set I) (z p q : V K) :=
  exteriorAnn (extraProducts a c s (K ∙ p) z p q)

section

variable {B : Family K}

/-- The lift only needs to exist on the fiber through p. On a square
it has zero correction, and for a hyperplane use Shape.lift. -/
def Lifts (S : Family K) (p x : V K) :=
  ∀ r ∈ fiber S p, ∃ y, dy x r + dy p y ∈ S

theorem Column.transfer (C : Column a c s P S z p q) (h : IdentityOn a b c s S B)
    (hx : X ∈ S) (hy : Y ∈ B) (hz : Z ∈ B)
    (he : words b s Z = multiplier a s z p q * words b s Y) :
    ∃ v : s → K, ∀ U : M K,
      v ⬝ᵥ (exteriorFan a s p q * words c s U) = trace (X * Y * U) ∧
      v ⬝ᵥ (exteriorFan a s p z * words c s U) = trace (X * Z * U) := by
  let f := exteriorFan a s p
  let v := words a s X * ((f q)⁻¹ * words b s Y)
  have he' (r : V K) {D : M K} (hd : D ∈ B) (hv : words b s D = ratio f q r * words b s Y)
      (U : M K) : v ⬝ᵥ (f r * words c s U) = trace (X * D * U) := by
    rw [← h hx hd,← dot_move,← dot_move]
    congr 1
    rw [hv,ratio_apply]
    unfold v
    ac_rfl
  exact ⟨v,fun U => ⟨he' q hy (by rw [ratio_one C.full,one_mul]) U,he' z hz he U⟩⟩

theorem Column.transfer_ann (C : Column a c s P S z p q)
    (hl : S ≤ byCols P) (hX : X ∈ S) {w : s → K}
    (hw : ∀ U : M K,
      w ⬝ᵥ (exteriorFan a s p q * words c s U) = trace (X * Y * U) ∧
      w ⬝ᵥ (exteriorFan a s p z * words c s U) = trace (X * Z * U)) :
    w ∈ exteriorAnn (extraProducts a c s P z p q) := by
  refine exteriorAnn_mem.mpr ?_
  have he : extraProducts a c s P z p q ≤ (dotProductBilin K K w).ker := by
    refine join_le.mpr ⟨?_,?_⟩
    · rintro _ ⟨_,⟨U,hU,rfl⟩,rfl⟩
      exact (hw U).1.trans (mem_perp'.mp hU _ (cols_sends hl hX Y))
    rintro _ ⟨_,⟨U,hU,rfl⟩,rfl⟩
    rw [multiplier,ratio_product C.full]
    exact (hw U).2.trans (mem_perp'.mp hU _ (cols_sends hl hX Z))
  exact fun _ hy => he hy

theorem Column.exchange (C : Column a c s P S z p q) (h : IdentityOn a b c s S B)
    (hy : Y ∈ B) (hz : Z ∈ B) (he : words b s Z = multiplier a s z p q * words b s Y) :
    q ᵥ* Z = z ᵥ* Y := by
  have hh : words a s (dy p q) * words b s Z = words a s (dy p z) * words b s Y := by
    rw [he,mul_left_comm]
    exact ratio_product C.full z _
  have hv : dy p q * Z = dy p z * Y := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro U
    rw [← h (show dy p q ∈ S from C.hq) hz,← h (show dy p z ∈ S from C.hz) hy,
      ← dot_move,← dot_move,hh]
  rw [dy,dy,vecMulVec_mul,vecMulVec_mul] at hv
  exact dy_inj C.hp0 hv

theorem Column.represent (C : Column a c s P S z p q) (h : IdentityOn a b c s S B)
    (hl : S ≤ byCols P) (hx : Lifts S p x) (hr : r ∈ fiber S p)
    (hy : Y ∈ B) (hz : Z ∈ B) (he : words b s Z = multiplier a s z p q * words b s Y) {U : M K}
    (hq : r ᵥ* Y = q ᵥ* U) (hz' : r ᵥ* Z = z ᵥ* U) :
    U ∈ represented a c s P z p q x := by
  obtain ⟨y,h'⟩ := hx r hr
  obtain ⟨v,hv⟩ := C.transfer h h' hy hz he
  refine ⟨v,C.transfer_ann hl h' hv,Prod.ext ?_ ?_⟩
  · funext V
    exact ((hv V.val).1.trans (tangent_value y V.property)).trans (by
      change trace (dy x r * Y * V.val) = trace (dy x q * U * V.val)
      simp only [dy,vecMulVec_mul,hq])
  funext V
  exact ((hv V.val).2.trans (tangent_value y V.property)).trans (by
    change trace (dy x r * Z * V.val) = trace (dy x z * U * V.val)
    simp only [dy,vecMulVec_mul,hz'])

theorem Column.inside (C : Column a c s P S z p q) (h : IdentityOn a b c s S B)
    (hl : S ≤ byCols P) (hx : Lifts S p x) :
    let m := multiplier a s z p q
    Hyper.join m (dom m (B.map (words b s))) ≤ (B ⊓ represented a c s P z p q x).map (words b s) := by
  dsimp only
  have hh (v) (hv : v ∈ dom (multiplier a s z p q) (B.map (words b s))) :
      ∃ Y ∈ B ⊓ represented a c s P z p q x, ∃ Z ∈ B ⊓ represented a c s P z p q x,
        words b s Y = v ∧ words b s Z = multiplier a s z p q * v := by
    obtain ⟨⟨Y,hy,rfl⟩,Z,hz,he⟩ := dom_mem.mp hv
    have hu := C.exchange h hy hz he
    exact ⟨Y,⟨hy,C.represent h hl hx C.hq hy hz he rfl hu⟩,
      Z,⟨hz,C.represent h hl hx C.hz hy hz he hu.symm rfl⟩,rfl,he⟩
  refine join_le.mpr ⟨fun v hv => ?_,fun v hv => ?_⟩
  · obtain ⟨Y,hY,_,_,hy,_⟩ := hh v hv
    exact ⟨Y,hY,hy⟩
  obtain ⟨_,_,Z,hZ,_,hz⟩ := hh v hv
  exact ⟨Z,hZ,hz⟩

theorem Column.raw_on (C : Column a c s P S z p q) (h : IdentityOn a b c s S B) :
    raw a c s (K ∙ p) p q ≤ dom (multiplier a s z p q) (exteriorAnn (B.map (words b s))) := by
  rintro _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
  have hh (r : V K) (hr : r ∈ fiber S p) :
      exteriorFan a s p r * words c s Z ∈ exteriorAnn (B.map (words b s)) := by
    refine exteriorAnn_mem.mpr ?_
    rintro _ ⟨Y,hy,rfl⟩
    rw [dotProduct_comm,exteriorFan_apply,h (show dy p r ∈ S from hr) hy]
    exact mem_perp'.mp hZ _ (cols_sends le_rfl (dy_cols (mem_span_singleton_self _) r) Y)
  rw [dom_mem,multiplier,ratio_product C.full]
  exact ⟨hh q C.hq,hh z C.hz⟩

theorem Column.domain_contains (C : Column a c s P S z p q)
    (h : Computes a b c s S) (hl : S ≤ byCols P) (hx : Lifts S p x) :
    join (multiplier a s z p q) (domain a b s z p q) ≤ reading a b c s P z p q x := by
  simpa only [top_inf_eq,Submodule.map_top] using C.inside (identity_top h) hl hx

theorem Column.raw_in (C : Column a c s P S z p q) (h : Computes a b c s S) :
    raw a c s (K ∙ p) p q ≤ dom (multiplier a s z p q) (exteriorAnn (words b s).range) := by
  simpa only [Submodule.map_top] using C.raw_on (identity_top h)

omit [Fintype I] in
theorem Column.raw_bound (C : Column a c s P S z p q)
    (hp : finrank K P = 2) (he : byCols P ≤ hull c s) :
    finrank K (raw a c s P p q) + 6 = width c s ∧
    finrank K (raw a c s (K ∙ p) p q) + 3 = width c s := by
  have he' := (cols_sub ((span_singleton_le_iff_mem _ _).mpr C.hp)).trans he
  constructor
  · rw [raw,dim_inj _ _ (scale_inj C.full)]
    simpa [hp] using exteriorTests_dim he
  rw [raw,dim_inj _ _ (scale_inj C.full)]
  simpa [finrank_span_singleton C.hp0] using exteriorTests_dim he'

theorem Column.orthogonal_le (C : Column a c s P S z p q) :
    orthogonal a c s z p q ≤ exteriorAnn (extraProducts a c s P z p q) ⊓
      (evaluate a c s p q z).ker := by
  intro w hw
  have hh (Z : M K) (hZ : Z ∈ perp (byCols (K ∙ p))) :
      w ⬝ᵥ (exteriorFan a s p q * words c s Z) = 0 ∧
      w ⬝ᵥ (exteriorFan a s p z * words c s Z) = 0 := by
    have hu : scale (exteriorFan a s p q) (words c s Z) ∈ raw a c s (K ∙ p) p q :=
      ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
    refine ⟨exteriorAnn_mem.mp hw _ (mem_sup_left hu),exteriorAnn_mem.mp hw _ ?_⟩
    exact mem_sup_right ⟨_,hu,ratio_product C.full z _⟩
  refine ⟨?_,LinearMap.mem_ker.mpr (Prod.ext (funext fun Z => (hh _ Z.property).1)
    (funext fun Z => (hh _ Z.property).2))⟩
  have hsub := perp_anti (cols_sub ((span_singleton_le_iff_mem _ _).mpr C.hp))
  refine exteriorAnn_mem.mpr ?_
  have he : extraProducts a c s P z p q ≤ (dotProductBilin K K w).ker := by
    refine join_le.mpr ⟨?_,?_⟩
    · rintro _ ⟨_,⟨U,hU,rfl⟩,rfl⟩
      exact (hh U (hsub hU)).1
    rintro _ ⟨_,⟨U,hU,rfl⟩,rfl⟩
    rw [multiplier,ratio_product C.full]
    exact (hh U (hsub hU)).2
  exact fun _ hy => he hy

theorem Column.orthogonal_ge (C : Column a c s P S z p q) (h : IdentityOn a b c s S B) :
    B.map (words b s) ≤ orthogonal a c s z p q := by
  intro w hw
  refine exteriorAnn_mem.mpr ?_
  have he : extraProducts a c s (K ∙ p) z p q ≤ (dotProductBilin K K w).ker := by
    refine join_le.mpr ⟨?_,?_⟩
    · exact fun _ hy => (dotProduct_comm _ _).trans
        (exteriorAnn_mem.mp (C.raw_on h hy).1 _ hw)
    exact fun _ hy => (dotProduct_comm _ _).trans
      (exteriorAnn_mem.mp (C.raw_on h hy).2 _ hw)
  exact fun _ hy => he hy

/-- The same dimension estimate applies to a square, a hyperplane
and a hyperplane with a smaller second input. Restriction changes only
the dimension of the kernel of the value map. -/
theorem Column.represented_bound (C : Column a c s P S z p q) (B : Family K) (x : V K) :
    finrank K (B ⊓ represented a c s P z p q x : Family K) +
      finrank K (extraProducts a c s P z p q) +
      finrank K (orthogonal a c s z p q) ≤
      s.ncard + finrank K (B ⊓ (value p x q z).ker : Family K) := by
  let A := exteriorAnn (extraProducts a c s P z p q)
  let f := evaluate a c s p q z
  let d := value p x q z
  let R := B ⊓ represented a c s P z p q x
  have hn := finrank_mono C.orthogonal_le
  have h₁ := dim_map d R
  have h₂ : R.map d ≤ A.map f := by
    rintro _ ⟨Y,hY,rfl⟩
    exact hY.2
  have h₃ : R ⊓ d.ker ≤ B ⊓ d.ker := inf_le_inf_right _ inf_le_left
  have h₄ := dim_map f A
  have he := exteriorAnn_dim (extraProducts a c s P z p q)
  rw [Set.fintypeCard_eq_ncard] at he
  have := finrank_mono h₂
  have := finrank_mono h₃
  change _ ≤ finrank K (A ⊓ f.ker : Space K s) at hn
  change _ + finrank K A = _ at he
  change finrank K R + _ + _ ≤ s.ncard + finrank K (B ⊓ d.ker : Family K)
  omega

end

theorem value_free (a c : I → M K) (s : Set I) (P : Lines K)
    (hQ : K ∙ q ⊔ K ∙ z = Q) (hpx : Apart K p x) :
    byCols (normal Q) ≤ represented a c s P z p q x := by
  rw [← hQ,← value_ker hpx]
  intro Y hy
  change value p x q z Y ∈ (exteriorAnn _).map _
  rw [show value p x q z Y = 0 from hy]
  exact zero_mem _

theorem Column.reading_bound (C : Column a c s P S z p q)
    (hr : byRows Q ≤ hull b s) (hQ : K ∙ q ⊔ K ∙ z = Q) (hpx : Apart K p x) :
    finrank K (reading a b c s P z p q x) +
      finrank K (extraProducts a c s P z p q) +
      finrank K (orthogonal a c s z p q) + 6 ≤ s.ncard + width b s := by
  have he : (words b s).ker ≤ represented a c s P z p q x := by
    rw [words,read_ker]
    refine (perp_anti hr).trans ?_
    rw [perp_rows]
    exact value_free a c s P hQ hpx
  have hl := dim_map (words b s) (represented a c s P z p q x)
  rw [inf_eq_right.mpr he] at hl
  have hm := LinearMap.finrank_range_add_finrank_ker (words b s)
  rw [dimM,words,read_rank] at hm
  rw [words] at hl
  have hd := C.represented_bound ⊤ x
  rw [top_inf_eq,top_inf_eq,value_ker hpx,cols_dim,normal_line C.apart.dim] at hd
  unfold reading words
  omega

/-- Equality in the bound on the number of sites gives the same
alternative for squares and hyperplanes. -/
theorem Column.equality_case (C : Column a c s P S z p q)
    (h : Computes a b c s S) (hl : S ≤ byCols P)
    (hp : finrank K P = 2) (hc : byCols P ≤ hull c s)
    (hr : byRows Q ≤ hull b s) (hQ : K ∙ q ⊔ K ∙ z = Q)
    (hpx : Apart K p x) (hx : Lifts S p x) (hn : width b s + width c s = s.ncard + 1) :
    (Stable (multiplier a s z p q) (domain a b s z p q) ∧
     (byCols (normal Q)).map (words b s) ≤ domain a b s z p q ∧
     orthogonal a c s z p q = (words b s).range) ∨
    (Stable (multiplier a s z p q) (raw a c s P p q) ∧
     dom (multiplier a s z p q) (exteriorAnn (words b s).range) = raw a c s (K ∙ p) p q) := by
  let D := domain a b s z p q
  let m := multiplier a s z p q
  let E := reading a b c s P z p q x
  let R := raw a c s P p q
  let J := dom m (exteriorAnn (words b s).range)
  let A := orthogonal a c s z p q
  have he : join m D ≤ E := C.domain_contains h hl hx
  have hd : D ≤ E := le_sup_left.trans he
  have hd' := finrank_mono hd
  have hf : finrank K E + finrank K (join m R) + finrank K A + 6 ≤ s.ncard + width b s :=
    C.reading_bound hr hQ hpx
  have hw : width b s = finrank K (words b s).range := (read_rank b s).symm
  have ho : (words b s).range ≤ A := by
    simpa only [Submodule.map_top] using C.orthogonal_ge (identity_top h)
  have ho' := finrank_mono ho
  have hh : finrank K D + s.ncard = 2 * width b s + finrank K J := by
    have hh := dom_dim m (words b s).range
    rw [Set.fintypeCard_eq_ncard,← hw] at hh
    exact hh
  have hj : raw a c s (K ∙ p) p q ≤ J := C.raw_in h
  have hj' := finrank_mono hj
  obtain ⟨hq,hb⟩ := C.raw_bound hp hc
  change finrank K R + 6 = _ at hq
  have hq' := finrank_mono (show R ≤ join m R from le_sup_left)
  by_cases ht : finrank K E + finrank K A ≤ finrank K D + width b s
  · have hde : E ≤ D := (Submodule.eq_of_le_of_finrank_eq hd (by omega)).ge
    refine Or.inl ⟨(join_le.mp (he.trans hde)).2,(Submodule.map_mono ?_).trans hde,
      (Submodule.eq_of_le_of_finrank_eq ho (by omega)).symm⟩
    exact value_free a c s P hQ hpx
  right
  exact ⟨join_stable.mp (Submodule.eq_of_le_of_finrank_eq
    (show R ≤ join m R from le_sup_left) (by omega)).symm,
    (Submodule.eq_of_le_of_finrank_eq hj (by omega)).symm⟩

def LongStable (a b : I → M K) (s : Set I) (S : Family K) (z p q : V K) : Prop :=
  Stable (multiplier a s z p q) (domain a b s z p q) ∧
    (byCols (normal (fiber S p))).map (words b s) ≤ domain a b s z p q

theorem Column.alternative (C : Column a c s P S z p q)
    (H : Shape P S) (h : Computes a b c s S) (hn : s.ncard = 8 + width c s) :
    LongStable a b s S z p q ∨
    (Stable (multiplier a s z p q) (raw a c s P p q) ∧
     dom (multiplier a s z p q) (exteriorAnn (words b s).range) = raw a c s (K ∙ p) p q) := by
  obtain ⟨x,hx,hpx⟩ := pair_inside H.plane.ge C.hp C.hp0
  have hw := h.right_full (block_long H.plane H.block H.dim.ge)
  have hr : byRows (fiber S p) ≤ hull b s := by
    rw [show hull b s = ⊤ from eq_top_of_finrank_eq (by rw [dimM];exact hw)]
    exact le_top
  exact (C.equality_case h H.block H.plane
    (h.has_plane H.plane H.block (by rw [H.dim];decide)) hr
    (C.apart.basis (H.fiber_dim C.hp C.hp0) C.hq C.hz) hpx
    (fun r _ => H.lift C.hp hx hpx r) (by omega)).imp_left fun hu => ⟨hu.1,hu.2.1⟩

section

variable {f g : I → K} {A : Space K I}

omit [Fintype I] in
theorem Stable.scale (hf : Stable f A) (g : I → K) :
    Stable f (A.map (scale g)) := by
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,hf _ hw,mul_left_comm g f w⟩

omit [Fintype I] in
theorem stable_unscale (hg : ∀ i, g i ≠ 0) (hf : Stable f (A.map (scale g))) :
    Stable f A := by
  intro w hw
  obtain ⟨y,hy,he⟩ := hf _ ⟨w,hw,rfl⟩
  have hh : scale g y = scale g (f * w) := he.trans (mul_left_comm f g w)
  rwa [← scale_inj hg hh]

/-- Every eigenvector of the normalized multiplier in the larger short
space is an extra. The span property uses a nonzero row in the fiber. -/
theorem Column.eigen_extra (C : Column a c s P S z p q) (h : Computes a b c s S)
    (w : s → K) (hw : w ∈ raw a c s (K ∙ p) p q) (d : K)
    (he : multiplier a s z p q * w = d • w) : w ∈ raw a c s P p q := by
  obtain ⟨_,⟨Z,hZ,rfl⟩,rfl⟩ := hw
  have ht : z - d • q ∈ fiber S p := sub_mem C.hz (smul_mem _ _ C.hq)
  have ht0 : z - d • q ≠ 0 := sub_ne_zero.mpr fun hh =>
    C.apart.2 (mem_span_singleton.mpr ⟨d,hh.symm⟩)
  have hx : exteriorFan a s p (z - d • q) * words c s Z = 0 := by
    rw [multiplier,ratio_product C.full,scale,LinearMap.mulLeft_apply] at he
    rw [map_sub,map_smul,sub_mul,smul_mul_assoc,he,sub_self]
  let t := s ∩ seen a (dy p (z - d • q))
  have hl := ((h ht).shrink Set.inter_subset_left (.refl t)).left_space
  rw [fan_apply,cPart_dy ht0] at hl
  refine ⟨_,⟨Z,perp_anti (C.reach t Set.inter_subset_left hl) ?_,rfl⟩,rfl⟩
  refine mem_perp_hull.mpr ?_
  intro i hi
  exact (mul_eq_zero.mp (congrFun hx ⟨i,hi.1⟩)).resolve_left hi.2

def cellMult (a : I → M K) (s : Set I) (p q : V K) (X : M K) :=
  (exteriorFan a s p q)⁻¹ * words a s X

theorem Column.all_extras (C : Column a c s P S z p q) (H : Shape P S)
    (h : Computes a b c s S)
    (hs : Stable (multiplier a s z p q) (raw a c s P p q))
    (hj : dom (multiplier a s z p q) (exteriorAnn (words b s).range) = raw a c s (K ∙ p) p q)
    (X : M K) (hX : X ∈ S) :
    Stable (cellMult a s p q X) (exteriorTests c s P) := by
  let W := (exteriorTests c s P).map (scale (words a s X))
  have hw : Stable (multiplier a s z p q) W := (stable_unscale C.full hs).scale _
  have hn : W ≤ exteriorAnn (words b s).range := by
    rintro _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
    refine exteriorAnn_mem.mpr ?_
    rintro _ ⟨Y,rfl⟩
    rw [dotProduct_comm,scale,LinearMap.mulLeft_apply,(h hX).words_dot]
    exact mem_perp'.mp hZ _ (cols_sends H.block hX Y)
  have hb : W ≤ raw a c s (K ∙ p) p q := (hw.dom_le hn).trans hj.le
  have he : W ≤ raw a c s P p q :=
    hw.lift fun w hh => C.eigen_extra h w (hb hh)
  intro w hw
  obtain ⟨y,hy,he⟩ := he (show scale (words a s X) w ∈ W from ⟨w,hw,rfl⟩)
  have h₀ : (exteriorFan a s p q)⁻¹ * exteriorFan a s p q = 1 := ratio_one C.full
  change exteriorFan a s p q * y = words a s X * w at he
  rw [cellMult,mul_assoc,← he,← mul_assoc,h₀,one_mul]
  exact hy

end

theorem stable_card {J : Type} {m : J → I → K} {A : Space K I}
    {k : ℕ} (hm : ∀ j, Stable (m j) A)
    (ht : ∀ i ∈ t, ∃ w ∈ A, w i ≠ 0)
    (hcap : ∀ u ⊆ t, (∀ j, ∀ i ∈ u, ∀ i' ∈ u, m j i = m j i') → u.ncard ≤ k) :
    t.ncard ≤ k * finrank K A := by
  induction A using WellFounded.induction (measure (fun A : Space K I => finrank K A)).wf
      generalizing t with
  | h A ih =>
    rcases t.eq_empty_or_nonempty with h0 | ⟨i,hi⟩
    · simp [h0]
    obtain ⟨w,hw,hwi⟩ := ht i hi
    have he : A ⊓ silent i < A :=
      lt_of_le_not_ge inf_le_left (fun h => hwi (h hw).2)
    have hd := finrank_lt_finrank_of_lt he
    let u := {x ∈ t | ∀ j, m j x = m j i}
    have hu : u ⊆ t := fun _ h => h.1
    have hl := hcap u hu fun j _ hy _ hz => (hy.2 j).trans (hz.2 j).symm
    have hh := ih _ hd (fun j => (hm j).at_zero i) (t := t \ u) (by
      intro x hx
      obtain ⟨v,hv,hvx⟩ := ht x hx.1
      obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, m j x = m j i from fun h => hx.2 ⟨hx.1,h⟩)
      exact ⟨_,(hm j).shift hv i,sub_ne_zero.mpr (fun he => hj (mul_right_cancel₀ hvx he))⟩)
      (fun r hr => hcap r (hr.trans Set.sdiff_subset))
    have hmul := Nat.mul_le_mul_left k (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ] at hmul
    have := Set.ncard_sdiff_add_ncard_of_subset hu
    omega

theorem Shape.cell_bound (H : Shape P S) (h : Computes a b c u S)
    (ht : t ⊆ u) (hne : ∀ i ∈ t, trace (a i * dy p q) ≠ 0)
    (he : ∀ X ∈ S, ∀ i ∈ t, ∀ j ∈ t,
      (trace (a i * dy p q))⁻¹ * trace (a i * X) =
      (trace (a j * dy p q))⁻¹ * trace (a j * X)) :
    t.ncard + 12 ≤ u.ncard := by
  have hn := (five_lb I H.plane H.block H.dim.ge) h
  rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · rw [h0,Set.ncard_empty];omega
  let T := S ⊓ (pairing (a i)).ker
  have hd : 4 ≤ finrank K T := by
    have h₁ := dim_map (pairing (a i)) S
    have h₂ := (S.map (pairing (a i))).finrank_le
    rw [finrank_self] at h₂
    rw [H.dim] at h₁
    unfold T
    omega
  have hc : Computes a b c (u \ t) T := by
    apply (h.restrict (show T ≤ S from inf_le_left)).shrink Set.sdiff_subset
    rintro j ⟨hj,X,hX,hj'⟩
    refine ⟨hj,fun hjt => hj' ?_⟩
    have hh := he X hX.1 j hjt i hi
    rw [show trace (a i * X) = 0 from hX.2,mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (hne _ hjt))
  have := wide_four_lb I H.plane (inf_le_left.trans H.block) hd (H.wide inf_le_left hd) hc
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem Shape.retain (H : Shape P S) (h : Computes a b c s S)
    (hn : s.ncard = 8 + width c s) :
    ∃ (u : Set I) (d : I → M K), u ⊆ s ∧ Computes a b d u S ∧ u.ncard = 14 := by
  obtain ⟨u,d,_,hu,hc,_,hh⟩ := h.project_off (cols_sends H.block) (Set.empty_subset s) (by simp)
  have := (five_lb I H.plane H.block H.dim.ge) hc
  rw [cols_dim,H.plane] at hh
  exact ⟨u,d,hu,hc,by omega⟩

theorem Column.cell_support (C : Column a c s P S z p q) (H : Shape P S)
    (h : Computes a b c s S) (hn : s.ncard = 8 + width c s)
    (hs : ∀ X ∈ S, Stable (cellMult a s p q X) (exteriorTests c s P)) :
    (active c (perp (byCols P))).ncard + 26 ≤ Fintype.card I + 2 * width c s := by
  obtain ⟨u,d,hu,hc,hn'⟩ := H.retain h hn
  let J := active c (perp (byCols P))
  let t : Set s := Subtype.val ⁻¹' (u ∩ J)
  let m := fun X : S => cellMult a s p q X.val
  have ht : ∀ i ∈ t, ∃ w ∈ exteriorTests c s P, w i ≠ 0 := by
    rintro i ⟨_,X,hx,hi⟩
    exact ⟨_,⟨X,hx,rfl⟩,hi⟩
  have hcap (r : Set s) (hr : r ⊆ t) (ha : ∀ X : S, ∀ i ∈ r, ∀ j ∈ r, m X i = m X j) :
      r.ncard ≤ 2 := by
    let T := Subtype.val '' r
    have hl : T ⊆ u := by rintro _ ⟨i,hi,rfl⟩;exact (hr hi).1
    have he := H.cell_bound hc hl
      (p := p) (q := q) (by rintro _ ⟨i,_,rfl⟩;exact C.full i)
      (by rintro X hX _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩;exact ha ⟨X,hX⟩ _ hi _ hj)
    have hcard : T.ncard = r.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
    omega
  have hb := stable_card (m := m) (fun X => hs X.val X.property) ht hcap
  have ht' : Subtype.val '' t = u ∩ J := by
    rw [Set.image_preimage_eq_inter_range,Subtype.range_coe,Set.inter_eq_self_of_subset_left
      (Set.inter_subset_left.trans hu)]
  have he := Set.ncard_image_of_injective t Subtype.val_injective
  rw [ht'] at he
  have hcard := supported_count c (perp (byCols P)) u
  have hd := exteriorTests_dim (h.has_plane H.plane H.block (by rw [H.dim];decide))
  rw [H.plane] at hd
  unfold J at he
  omega

theorem Column.force (C : Column a c s P S z p q)
    (H : Shape P S) (h : Computes a b c s S) (hn : s.ncard = 8 + width c s)
    (ha : Fintype.card I + 2 * width c s < (active c (perp (byCols P))).ncard + 26) :
    LongStable a b s S z p q := by
  rcases C.alternative H h hn with he|⟨hs,hj⟩
  · exact he
  exact (ha.not_ge (C.cell_support H h hn (C.all_extras H h hs hj))).elim

/-- Two generic columns with the same partition have the same stable
conductor. Together they cover six true input dimensions. -/
theorem Parallel.top (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b c s S) (hn : s.ncard = 8 + width c s)
    (ha : Fintype.card I + 2 * width c s < (active c (perp (byCols P))).ncard + 26) :
    Stable (multiplier a s z p q) (domain a b s z p q) ∧
    (byCols (normal (K ∙ z))).map (words b s) ≤ domain a b s z p q := by
  obtain ⟨hs,hp⟩ := G.first.force H h hn ha
  obtain ⟨ht,hx⟩ := G.second.force H h hn ha
  refine ⟨hs,?_⟩
  rw [← H.common_axis G.first.hp G.second.hp G.apart G.axis G.first.apart.ne,cols_sup,Submodule.map_sup]
  exact sup_le hp (hx.trans (ht.dom_change fun i j => (G.groups i j).mpr))

abbrev topInput (z : V K) := byCols (normal (K ∙ z))

theorem topInput_dim (hz : z ≠ 0) : finrank K (topInput z) = 6 := by
  rw [topInput,cols_dim,plane_normal (finrank_span_singleton hz)]

omit [Fintype I] in
theorem topInput_mem : Y ∈ topInput z ↔ z ᵥ* Y = 0 := by
  rw [topInput,normal_test]
  refine ⟨fun h => h _ (mem_span_singleton_self _),?_⟩
  intro h v hv
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv
  rw [smul_vecMul,h,smul_zero]

omit [Fintype I] in
theorem Parallel.top_detect (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (hy : Y ∈ topInput z) (hq : q ᵥ* Y = 0) (hr : r ᵥ* Y = 0) : Y = 0 := by
  have hz : z ∈ Y.vecMulLinear.ker := topInput_mem.mp hy
  have he : fiber S p ⊔ fiber S x ≤ Y.vecMulLinear.ker := by
    rw [← G.first.apart.basis (H.fiber_dim G.first.hp G.first.hp0) G.first.hq G.first.hz,
      ← G.second.apart.basis (H.fiber_dim G.second.hp G.second.hp0) G.second.hq G.second.hz]
    exact sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hq)
      ((span_singleton_le_iff_mem _ _).mpr hz)) (sup_le ((span_singleton_le_iff_mem _ _).mpr hr)
      ((span_singleton_le_iff_mem _ _).mpr hz))
  rw [H.fiber_top G.first.hp G.second.hp G.apart] at he
  ext i j
  have hu : Pi.single i 1 ᵥ* Y = 0 := he mem_top
  rw [single_one_vecMul] at hu
  exact congrFun hu j

omit [Fintype I] in
theorem Parallel.top_detect' (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (hy : Y ∈ topInput z) (he : (dy p q + dy x r) * Y = 0) : Y = 0 := by
  rw [Matrix.add_mul,dy,dy,vecMulVec_mul,vecMulVec_mul,add_comm] at he
  have hh := dy_cancel G.apart (w := 0) (he.trans (vecMulVec_zero p).symm)
  exact G.top_detect H hy hh.2 hh.1

abbrev TopStable (a b : I → M K) (s : Set I) (z p q : V K) :=
  Stable (multiplier a s z p q) (domain a b s z p q) ∧
  (topInput z).map (words b s) ≤ domain a b s z p q

omit [Fintype I] in
theorem Column.nonzero (C : Column a c s P S z p q) (i : s) :
    multiplier a s z p q i ≠ 0 ↔ i.val ∈ seen a (dy p z) := by
  rw [multiplier,ratio_apply,Pi.mul_apply,Pi.inv_apply,mul_ne_zero_iff]
  exact and_iff_right (inv_ne_zero (C.full i))

theorem TopStable.divide (hs : TopStable a b s z p q) (hY : Y ∈ topInput z) :
    ∃ B, words b s B = (multiplier a s z p q)⁻¹ * words b s Y := by
  have hv := hs.1.inverse _ (hs.2 ⟨Y,hY,rfl⟩)
  exact (dom_mem.mp hv).1

/-- Split a top input off the zero class and preserve all other readings. -/
theorem Column.split_top (C : Column a c s P S z p q)
    (h : Computes a b c s S) (hs : TopStable a b s z p q) (hY : Y ∈ topInput z) :
    ∃ B ∈ topInput z, (∀ i ∈ s, i ∉ seen a (dy p z) → trace (b i * B) = 0) ∧
      (∀ i ∈ s, i ∈ seen a (dy p z) → trace (b i * B) = trace (b i * Y)) := by
  let f := multiplier a s z p q
  have hv := hs.1.inverse _ (hs.2 ⟨Y,hY,rfl⟩)
  obtain ⟨B,hB⟩ := (dom_mem.mp hv).2
  have hout (i) (hi : i ∈ s) (hi' : i ∈ seen a (dy p z)) :
      trace (b i * B) = trace (b i * Y) := by
    refine (congrFun hB ⟨i,hi⟩).trans ?_
    change f ⟨i,hi⟩ * ((f ⟨i,hi⟩)⁻¹ * trace (b i * Y)) = _
    rw [mul_inv_cancel_left₀ ((C.nonzero _).mpr hi')]
  refine ⟨B,?_,?_,hout⟩
  · have he : words a s (dy p z) * words b s B = words a s (dy p z) * words b s Y := by
      funext i
      by_cases hi : i.val ∈ seen a (dy p z)
      · exact congrArg (trace (a i * dy p z) * ·) (hout _ i.property hi)
      rw [Pi.mul_apply,Pi.mul_apply,show words a s (dy p z) i = 0 from not_not.mp hi,zero_mul,zero_mul]
    have hh := synth_eq (h (show dy p z ∈ S from C.hz)) (h (show dy p z ∈ S from C.hz)) he
    rw [dy,vecMulVec_mul,vecMulVec_mul] at hh
    exact topInput_mem.mpr ((dy_inj C.hp0 hh).trans (topInput_mem.mp hY))
  intro i hi hi'
  refine (congrFun hB ⟨i,hi⟩).trans ?_
  rw [Pi.mul_apply,show multiplier a s z p q ⟨i,hi⟩ = 0 from not_not.mp
    (mt (C.nonzero _).mp hi'),zero_mul]

section

variable {d : I → M K}

/-- Two equal weighted reads on independent columns vanish after the
same inverse multiplier is applied to both. -/
theorem Parallel.vanish (G : Parallel a c s P S z p q x r) (h : Computes a b c s S)
    (hs : TopStable a b s z p q) (ht : t ⊆ s)
    {u v : V K} (huv : Apart K u v)
    (hp : Gives a b d t (dy u z)) (hx : Gives a b d t (dy v z))
    (hY : Y ∈ topInput z) (hZ : Z ∈ topInput z)
    (hy : ∀ i ∈ s, i ∉ seen a (dy p z) → trace (b i * Y) = 0)
    (he : words a t (dy u z) * words b t Y = words a t (dy v z) * words b t Z) :
    q ᵥ* Y = 0 := by
  let f := multiplier a s z p q
  obtain ⟨B,hB⟩ := hs.divide hY
  obtain ⟨D,hD⟩ := hs.divide hZ
  have hh : words a t (dy u z) * words b t B = words a t (dy v z) * words b t D := by
    funext i
    let j : s := ⟨i.val,ht i.property⟩
    change words a t (dy u z) i * words b s B j = words a t (dy v z) i * words b s D j
    rw [hB,hD,Pi.mul_apply,Pi.mul_apply,mul_left_comm,mul_left_comm (words a t _ i)]
    exact congrArg (f⁻¹ j * ·) (congrFun he i)
  have heq := synth_eq hp hx hh
  rw [dy,dy,vecMulVec_mul,vecMulVec_mul] at heq
  have hz : z ᵥ* B = 0 := (dy_cancel huv.symm (v := 0) (w := z ᵥ* D)
    (u := z ᵥ* B) (by simp only [dy,vecMulVec_zero,add_zero];exact heq)).1
  have hv : words b s Y = f * words b s B := by
    rw [hB]
    funext i
    change words b s Y i = f i * ((f i)⁻¹ * words b s Y i)
    by_cases hi : f i = 0
    · rw [hi,zero_mul]
      exact hy _ i.property (mt (G.first.nonzero i).mpr (not_not.mpr hi))
    rw [mul_inv_cancel_left₀ hi]
  exact (G.first.exchange (identity_top h) mem_top mem_top hv).trans hz

/-- The two columns detect all six top dimensions through their product
words: equality implies both weighted reads are zero. -/
theorem Parallel.separate (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b c s S) (hs : TopStable a b s z p q) (hs' : TopStable a b s z x r)
    (ht : t ⊆ s) (ht' : t ⊆ seen a (dy p z))
    (hp : Gives a b d t (dy p z)) (hx : Gives a b d t (dy x z))
    (hY : Y ∈ topInput z) (hZ : Z ∈ topInput z)
    (he : words a t (dy p z) * words b t Y = words a t (dy x z) * words b t Z) :
    words b t Y = 0 := by
  obtain ⟨B,hB,hB',hB''⟩ := G.first.split_top h hs hY
  obtain ⟨D,hD,hD',hD''⟩ := G.second.split_top h hs' hZ
  have hb : words b t B = words b t Y := funext fun i => hB'' i (ht i.property) (ht' i.property)
  have hd : words b t D = words b t Z := by
    rw [G.supp] at ht'
    exact funext fun i => hD'' i (ht i.property) (ht' i.property)
  rw [← hb,← hd] at he
  have hq := G.vanish h hs ht G.apart hp hx hB hD hB' he
  rw [G.supp] at hB'
  have hr := G.symm.vanish h hs' ht G.apart hp hx hB hD hB' he
  rw [← hb,G.top_detect H hB hq hr,map_zero]

def hidden (b : I → M K) (z : V K) (t : Set I) :=
  topInput z ⊓ (words b t).ker

abbrev onTop (b : I → M K) (z : V K) (t : Set I) :=
  (topInput z).map (words b t)

theorem top_kernel (h : Gives a b d t (dy p z)) :
    (onTop b z t).map (scale (words a t (dy p z))) ≤ (synth d t).ker := by
  rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
  rw [LinearMap.mem_ker,scale,LinearMap.mulLeft_apply,h.factor,dy,vecMulVec_mul,
    topInput_mem.mp hY,vecMulVec_zero]

theorem two_columns (hz : z ≠ 0) (hpx : Apart K p x)
    (hp : Gives a b d t (dy p z)) (hx : Gives a b d t (dy x z)) :
    6 ≤ width d t := by
  have hh := finrank_mono (sup_le hp.left_space hx.left_space)
  rw [cPart_dy hz,cPart_dy hz,← cols_sup,cols_dim,hpx.dim] at hh
  exact hh

/-- On the nonzero class, two disjoint copies of the visible top rows
are contained in the synthesis kernel. -/
theorem Parallel.outer (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b c s S) (hs : TopStable a b s z p q) (hs' : TopStable a b s z x r)
    (ht : t ⊆ s) (ht' : t ⊆ seen a (dy p z))
    (hp : Gives a b d t (dy p z)) (hx : Gives a b d t (dy x z)) :
    18 ≤ t.ncard + 2 * finrank K (hidden b z t) := by
  let A := onTop b z t
  let B := A.map (scale (words a t (dy p z)))
  let C := A.map (scale (words a t (dy x z)))
  have hb : finrank K B = finrank K A := dim_inj _ _ (scale_inj fun i => ht' i.property)
  have hc : finrank K C = finrank K A := by
    rw [G.supp] at ht'
    exact dim_inj _ _ (scale_inj fun i => ht' i.property)
  have hdis : B ⊓ C = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨_,⟨Y,hY,rfl⟩,rfl⟩,_,⟨Z,hZ,rfl⟩,he⟩
    rw [G.separate H h hs hs' ht ht' hp hx hY hZ he.symm,map_zero]
    exact zero_mem _
  have hl := finrank_mono (sup_le (top_kernel hp) (top_kernel hx))
  have hd := finrank_sup_add_finrank_inf_eq B C
  rw [hdis,finrank_bot,hb,hc] at hd
  have hA := dim_map (words b t) (topInput z)
  rw [topInput_dim G.first.apart.ne] at hA
  have he := (synth d t).finrank_range_add_finrank_ker
  rw [show (synth d t).range = hull d t from sum_image d t,
    finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at he
  have hw := two_columns G.first.apart.ne G.apart hp hx
  change finrank K A + finrank K (hidden b z t) = 6 at hA
  change finrank K (B ⊔ C : Space K t) ≤ _ at hl
  unfold width at hw
  omega

end

section

variable {d : I → M K} {v : Set I}

theorem piece_dot (hv : v = u \ t) (h : Gives a b d u X) (hY : words b t Y = 0) (Z : M K) :
    words b v Y ⬝ᵥ (words a v X * words d v Z) = trace (X * Y * Z) := by
  rw [← h.words_dot,dotProduct,dotProduct]
  let f := fun i => trace (b i * Y) * (trace (a i * X) * trace (d i * Z))
  have hs (r : Set I) : ∑ i ∈ r.toFinset, f i = ∑ i : r, f i :=
    sum_subtype (p := (· ∈ r)) r.toFinset (fun i => Set.mem_toFinset) f
  change ∑ i : v, f i = ∑ i : u, f i
  rw [← hs v,← hs u]
  apply sum_subset (idx_sub (hv.le.trans Set.sdiff_subset))
  intro i hi hn
  have ht : i ∈ t := by_contra fun ht => hn (idx_in (hv.ge ⟨Set.mem_toFinset.mp hi,ht⟩))
  unfold f
  rw [show trace (b i * Y) = 0 from congrFun hY ⟨i,ht⟩,zero_mul]

theorem piece_in (hv : v = u \ t) (h : Gives a b d u X) (hY : words b t Y = 0) : X * Y ∈ hull d v := by
  rw [h.out]
  refine sum_mem ?_
  intro i hi
  by_cases ht : i ∈ t
  · rw [show trace (b i * Y) = 0 from congrFun hY ⟨i,ht⟩,mul_zero,zero_smul]
    exact zero_mem _
  exact smul_mem _ _ (mem_hull d (hv.ge ⟨Set.mem_toFinset.mp hi,ht⟩))

omit [Fintype I] in
theorem piece_map (A : Family K) {f : M K →ₗ[K] (I → K)}
    (hi : ∀ Y ∈ A, f Y = 0 → Y = 0) :
    finrank K (A.map f) = finrank K A := by
  have hd : A ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr fun Y hY => ?_
    exact hi Y hY.1 hY.2
  have := dim_map f A
  rwa [hd,finrank_bot,add_zero] at this

theorem Parallel.hidden_b (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b d u S) (hv : v = u \ t) :
    finrank K ((hidden b z t).map (words b v)) = finrank K (hidden b z t) := by
  apply piece_map
  intro Y hY hy
  have hh (X : M K) (hX : X ∈ S) : X * Y = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro Z
    rw [← piece_dot hv (h hX) (show words b t Y = 0 from hY.2),hy,zero_dotProduct,
      Matrix.zero_mul,trace_zero]
  exact G.top_detect' H hY.1 (hh _ (add_mem G.first.hq G.second.hq))

theorem Parallel.hidden_d (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b d u S) (hv : v = u \ t) :
    finrank K (hidden b z t) ≤ width d v := by
  let f := LinearMap.mulLeft K (dy p q + dy x r)
  have he : hidden b z t ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro Y ⟨hY,hy⟩
    exact G.top_detect' H hY.1 hy
  have hm : (hidden b z t).map f ≤ hull d v := by
    rintro _ ⟨Y,hY,rfl⟩
    exact piece_in hv (h (add_mem G.first.hq G.second.hq)) (show words b t Y = 0 from hY.2)
  have hd := dim_map f (hidden b z t)
  rw [he,finrank_bot,add_zero] at hd
  rw [← hd]
  exact finrank_mono hm

theorem perpendicular_pair (hpx : Apart K p x) :
    perp (byCols (K ∙ p)) ⊔ perp (byCols (K ∙ x)) = ⊤ := by
  let A := byCols (K ∙ p)
  let B := byCols (K ∙ x)
  have he : perp A ⊓ perp B = perp (A ⊔ B) := by
    refine le_antisymm ?_ (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right))
    rintro Z ⟨hz,hz'⟩
    refine mem_perp.mpr ?_
    intro Y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hy
    rw [Matrix.mul_add,trace_add,mem_perp.mp hz _ hu,mem_perp.mp hz' _ hv,zero_add]
  have h₁ := perp_dim A
  have h₂ := perp_dim B
  have h₃ := perp_dim (A ⊔ B)
  have h₄ := finrank_sup_add_finrank_inf_eq (perp A) (perp B)
  rw [he] at h₄
  have he' : finrank K (A ⊔ B : Family K) = 6 := by
    rw [← cols_sup,cols_dim,hpx.dim]
  have ha : finrank K A = 3 := by rw [cols_dim,finrank_span_singleton hpx.1]
  have hb : finrank K B = 3 := by rw [cols_dim,finrank_span_singleton hpx.ne]
  apply eq_top_of_finrank_eq
  change finrank K (perp A ⊔ perp B : Family K) = _
  rw [dimM]
  omega

theorem pair_width (hpx : Apart K p x) (d : I → M K) (v : Set I) :
    width d v ≤ finrank K (exteriorTests d v (K ∙ p)) +
      finrank K (exteriorTests d v (K ∙ x)) := by
  have he := dim_join (exteriorTests d v (K ∙ p)) (exteriorTests d v (K ∙ x))
  rw [exteriorTests,exteriorTests,← Submodule.map_sup,perpendicular_pair hpx,
    Submodule.map_top,words,read_rank] at he
  exact he

theorem Parallel.inner_bound (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b d u S) (hu : u ⊆ s) (hv : v = u \ t) :
    finrank K (hidden b z t) + finrank K (exteriorTests d v (K ∙ p)) ≤ v.ncard := by
  let A := (hidden b z t).map (words b v)
  let B := exteriorTests d v (K ∙ p)
  let f := words a v (dy p q)
  have hi : Function.Injective (scale f) :=
    scale_inj (fun i => G.first.full ⟨i.val,hu (hv.le i.property).1⟩)
  have ho : ∀ y ∈ A, ∀ w ∈ B.map (scale f), y ⬝ᵥ w = 0 := by
    rintro _ ⟨Y,hY,rfl⟩ _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
    have hh := piece_dot hv (h (show dy p q ∈ S from G.first.hq))
      (show words b t Y = 0 from hY.2) Z
    exact hh.trans (mem_perp'.mp hZ _ (cols_sends le_rfl (dy_cols (mem_span_singleton_self _) q) Y))
  have hh := code_orth ho
  have he : finrank K A = finrank K (hidden b z t) := G.hidden_b H h hv
  rwa [he,dim_inj _ _ hi,Set.fintypeCard_eq_ncard] at hh

/-- Two independent evaluations see the whole short space. On the zero
class their ranks must each fit alongside the confined long inputs. -/
theorem Parallel.inner (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b d u S) (hu : u ⊆ s) (hv : v = u \ t) :
    3 * finrank K (hidden b z t) ≤ 2 * v.ncard := by
  have := G.inner_bound H h hu hv
  have := G.symm.inner_bound H h hu hv
  have := (G.hidden_d H h hv).trans (pair_width G.apart d v)
  omega

end

/-- The nonzero and zero classes of the axis together cost at least
fifteen positions if the long conductor splits and contains the six
top inputs. -/
theorem Parallel.cost (G : Parallel a c s P S z p q x r) (H : Shape P S)
    (h : Computes a b c s S) (hs : TopStable a b s z p q) (hs' : TopStable a b s z x r)
    {d : I → M K} (hu : u ⊆ s) (h' : Computes a b d u S) : 15 ≤ u.ncard := by
  let t := u ∩ seen a (dy p z)
  have ht : t ⊆ u := Set.inter_subset_left
  have hp : Gives a b d t (dy p z) :=
    (h' G.first.hz).shrink ht (.refl _)
  have hx : Gives a b d t (dy x z) :=
    (h' G.second.hz).shrink ht (by rw [fan_apply,← G.supp])
  have ho := G.outer H h hs hs' (ht.trans hu) Set.inter_subset_right hp hx
  have hi := G.inner H h' hu (t := t) rfl
  have hd : finrank K (hidden b z t) ≤ 6 :=
    (finrank_mono inf_le_left).trans (topInput_dim G.first.apart.ne).le
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

theorem Shape.support [Infinite K] (H : Shape P S) (h : Computes a b c s S)
    (hs : s ⊆ active a S) (hn : s.ncard = 8 + width c s) :
    (active c (perp (byCols P))).ncard + 26 ≤ Fintype.card I + 2 * width c s := by
  by_contra! hsmall
  obtain ⟨z,p,q,x,r,G⟩ := H.good_pair c hs
  obtain ⟨u,d,hu,h',hsize⟩ := H.retain h hn
  have := G.cost H h (G.top H h hn hsmall) (G.symm.top H h hn hsmall) hu h'
  omega

/-- Equality in the hyperplane cost after charging the short excess
forces an upper bound on the support of the corresponding ruling. -/
theorem Shape.support_any (H : Shape P S) (h : Computes a b c s S)
    (hs : s ⊆ active a S) (hn : s.ncard = 8 + width c s) :
    (active c (perp (byCols P))).ncard + 26 ≤ Fintype.card I + 2 * width c s := by
  let f := extension K
  have hs' : s ⊆ active (upList f a) (spread f S) := by rwa [active_up]
  have hn' : s.ncard = 8 + width (upList f c) s := by rwa [up_width]
  have hb := (H.extend f).support (h.extend f) hs' hn'
  rwa [← spread_cols,← spread_ann,active_up,up_width] at hb

theorem Shape.cost (H : Shape P S) (h : Formula a b c) (hn : Fintype.card I ≤ 22) :
    17 ≤ (active a S).ncard ∨
    (Fintype.card I = 22 ∧ (active a S).ncard = 16 ∧ width c (active a S) = 8 ∧
      (active c (perp (byCols P))).ncard = 12) := by
  let s := active a S
  by_cases hh : 17 ≤ s.ncard
  · exact Or.inl hh
  have hc := h.computes (Set.Subset.refl s)
  have he := (five_lb I H.plane H.block H.dim.ge).output hc (cols_sends H.block)
  rw [cols_dim,H.plane] at he
  have hl := hc.has_plane H.plane H.block (by rw [H.dim];decide)
  have ht := ncard_parts s
  have hr : 12 ≤ (active c (perp (byCols P))).ncard := by
    rw [perp_cols]
    exact h.cycle.cycle.ruling_support' hn (normal_line H.plane) (.refl _)
  have hw := plane_width H.plane hl
  have h7 : 7 ≤ width c s := by
    by_contra! hsmall
    have hu := Submodule.eq_of_le_of_finrank_eq hl (le_antisymm (finrank_mono hl)
      (by change width c s ≤ _;rw [cols_dim,H.plane];omega))
    have := h.cycle.cycle.physical hn H.plane hu.ge
    omega
  have hm : width c s ≤ 7 → 7 ≤ sᶜ.ncard := by
    intro hsmall
    have := dim_perp_hull c s
    exact h.cycle.cycle.pencil_seven hn (normal_line H.plane) (perp_hull_le_rows hl)
      (by omega) (perp_scope _ _)
  have hs := H.support_any hc (Set.Subset.refl s) (by omega)
  change 17 ≤ s.ncard ∨ (Fintype.card I = 22 ∧ s.ncard = 16 ∧ width c s = 8 ∧ _)
  right
  omega

theorem rectangle_case (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S)
    (hs : (active a S).ncard ≤ 16) (he : (active a S).ncard = 16 → Fintype.card I = 22 →
      (active c (perp (byCols P))).ncard ≠ 12) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ rectangle P Q ≤ S := by
  by_cases hh : finrank K S = 5
  · by_contra! hno
    have H : Shape P S := ⟨hp,hl,hh,hno⟩
    rcases H.cost h hn with hu|⟨hn',hs',_,ha'⟩
    · omega
    exact he hs' hn' ha'
  have hu := finrank_mono hl
  rw [cols_dim,hp] at hu
  have heq : S = byCols P := Submodule.eq_of_le_of_finrank_eq hl (by rw [cols_dim,hp];omega)
  exact ⟨P,hp,inf_le_left.trans heq.ge⟩

end

end Lemmata.MatmulRank23.Ternary.Hyper

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {P : Lines K} {S : Family K}

/-- Every block hyperplane of support at most sixteen in a formula of
length at most twenty-one contains an entire square. -/
theorem Formula.five_rectangle (h : Formula a b c) (hn : Fintype.card I ≤ 21)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S)
    (hs : (active a S).ncard ≤ 16) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ rectangle P Q ≤ S :=
  Hyper.rectangle_case h (by omega) hp hl hd hs (by omega)

theorem Formula.fifteen_rectangle (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S)
    (hs : (active a S).ncard ≤ 15) :
    ∃ Q : Lines K, finrank K Q = 2 ∧ rectangle P Q ≤ S :=
  Hyper.rectangle_case h hn hp hl hd (by omega) (by omega)

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Five

open Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

/-- A square with the least number of terms allowed by both excess dimensions. -/
structure Square (a b c : I → M K) (s : Set I) (P Q : Lines K) : Prop where
  left : finrank K P = 2
  right : finrank K Q = 2
  computes : Computes a b c s (rectangle P Q)
  present : s ⊆ Lemmata.MatmulRank23.Ternary.active a (rectangle P Q)
  count : width b s + width c s = s.ncard + 1

theorem square_right (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (h : Computes a b c s S) (hl : S ≤ rectangle P Q) (hd : 3 ≤ finrank K S) :
    byRows Q ≤ hull b s := by
  have hh : rightDirs S ≤ Q := right_min.mpr (hl.trans inf_le_right)
  have he := rect_bound hp (hl.trans inf_le_left)
  rw [← Submodule.eq_of_le_of_finrank_le hh (hq.le.trans (by omega))]
  exact h.right_dirs

theorem Square.rows (H : Square a b c s P Q) : byRows Q ≤ hull b s :=
  square_right H.left H.right H.computes le_rfl (by rw [rect_dim H.left,H.right];decide)

theorem Square.cols (H : Square a b c s P Q) : byCols P ≤ hull c s :=
  H.computes.has_plane H.left inf_le_left (by rw [rect_dim H.left,H.right])

abbrev Chosen (a c : I → M K) (s : Set I) (P Q : Lines K) (z p q : V K) :=
  Column a c s P (rectangle P Q) z p q

omit [Fintype I] in
theorem in_rows (C : Chosen a c s P Q z p q) :
    q ∈ Q ∧ z ∈ Q := ⟨(dy_rows_iff C.hp0).mp C.hq.2,(dy_rows_iff C.hp0).mp C.hz.2⟩

theorem row_basis (H : Square a b c s P Q) (C : Chosen a c s P Q z p q) :
    K ∙ q ⊔ K ∙ z = Q :=
  C.apart.basis H.right (in_rows C).1 (in_rows C).2

omit [Fintype I] in
theorem square_lifts (C : Chosen a c s P Q z p q) (hx : x ∈ P) :
    Lifts (rectangle P Q) p x := by
  intro r hr
  refine ⟨0,?_⟩
  rw [show dy p (0 : V K) = 0 by simp [dy],add_zero]
  exact dy_rect hx ((dy_rows_iff C.hp0).mp hr.2)

theorem domain_in (H : Square a b c s P Q) (C : Chosen a c s P Q z p q)
    (hx : x ∈ P) :
    Hyper.join (multiplier a s z p q) (domain a b s z p q) ≤ reading a b c s P z p q x :=
  C.domain_contains H.computes inf_le_left (square_lifts C hx)

theorem reading_bound (H : Square a b c s P Q) (C : Chosen a c s P Q z p q)
    (hpx : Apart K p x) :
    finrank K (reading a b c s P z p q x) +
      finrank K (extraProducts a c s P z p q) +
      finrank K (orthogonal a c s z p q) + 6 ≤ s.ncard + width b s :=
  C.reading_bound H.rows (row_basis H C) hpx

/-- The extra words on the first input, invisible on a square. -/
abbrev inputs (b : I → M K) (s : Set I) (Q : Lines K) :=
  (byCols (normal Q)).map (words b s)

structure Tight (a b c : I → M K) (s : Set I) (Q : Lines K) (z p q : V K) : Prop where
  stable : Stable (multiplier a s z p q) (domain a b s z p q)
  contains : inputs b s Q ≤ domain a b s z p q
  exact_space : orthogonal a c s z p q = (words b s).range

theorem raw_dim (H : Square a b c s P Q) (C : Chosen a c s P Q z p q) :
    finrank K (raw a c s P p q) + 6 = width c s ∧
    finrank K (raw a c s (K ∙ p) p q) + 3 = width c s :=
  C.raw_bound H.left H.cols

theorem alternative (H : Square a b c s P Q) (C : Chosen a c s P Q z p q) :
    Tight a b c s Q z p q ∨
    (Stable (multiplier a s z p q) (raw a c s P p q) ∧
     dom (multiplier a s z p q) (exteriorAnn (words b s).range) = raw a c s (K ∙ p) p q) := by
  obtain ⟨x,hx,hpx⟩ := pair_inside H.left.ge C.hp C.hp0
  rcases C.equality_case H.computes inf_le_left H.left H.cols H.rows
      (row_basis H C) hpx (square_lifts C hx) H.count with ⟨hs,hi,he⟩|hr
  · exact Or.inl ⟨hs,hi,he⟩
  exact Or.inr hr

/-- If the first-side equality fails, any additional test with the same
second-side relations still splits the extra words on that side. -/
theorem extras (H : Square a b c s P Q) (C : Chosen a c s P Q z p q)
    (ht : ¬Tight a b c s Q z p q)
    (hx : (exteriorTests c s P).map (scale (words a s X)) ≤ exteriorAnn (words b s).range) :
    Stable (cellMult a s p q X) (exteriorTests c s P) := by
  obtain ⟨hs,hj⟩ := (alternative H C).resolve_left ht
  let W := (exteriorTests c s P).map (scale (words a s X))
  have hw : Stable (multiplier a s z p q) W := (stable_unscale C.full hs).scale _
  have hb : W ≤ raw a c s (K ∙ p) p q := (hw.dom_le hx).trans hj.le
  have he : W ≤ raw a c s P p q :=
    hw.lift fun w hh => C.eigen_extra H.computes w (hb hh)
  intro w hw
  obtain ⟨y,hy,he⟩ := he (show scale (words a s X) w ∈ W from ⟨w,hw,rfl⟩)
  have h₀ : (exteriorFan a s p q)⁻¹ * exteriorFan a s p q = 1 := ratio_one C.full
  change exteriorFan a s p q * y = words a s X * w at he
  rw [cellMult,mul_assoc,← he,← mul_assoc,h₀,one_mul]
  exact hy

section

variable {f g w : I → K} {A : Space K I} {U : Set K}

def pole (f : I → K) (t : K) := fun i => (f i + t)⁻¹

omit [Fintype I] in
theorem pole_pair {t v : K} (ht : ∀ i, f i + t ≠ 0) (hv : ∀ i, f i + v ≠ 0)
    (htv : t ≠ v) (hw : pole f t * w ∈ A) (hw' : pole f v * w ∈ A) :
    pole f t * (pole f v * w) ∈ A := by
  apply (A.smul_mem_iff (sub_ne_zero.mpr htv)).mp
  convert sub_mem hw' hw using 1
  funext i
  simp only [pole,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp [ht i,hv i]
  ring

/-- Distinct poles separate their coefficients. The identity for two
distinct parameters lets us prove this just by induction on support. -/
theorem pole_split (hU : U.Infinite) (hf : ∀ t ∈ U, ∀ i, f i + t ≠ 0)
    (hw : ∀ t ∈ U, pole f t * w ∈ A)
    (hg : ∀ i j, f i = f j → g i = g j) : g * w ∈ A := by
  induction w using WellFounded.induction
    (measure (fun w : I → K => {i | w i ≠ 0}.ncard)).wf generalizing U with
  | h w ih =>
    obtain ⟨v,hv⟩ := hU.nonempty
    by_cases hw0 : w = 0
    · rw [hw0,mul_zero];exact zero_mem _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw0
    by_cases h : ∀ j, w j ≠ 0 → f j = f i
    · have hp : pole f v * w = pole f v i • w :=
        scaled_on fun j hj => by simp only [pole,h j hj]
      rw [scaled_on (show ∀ j, w j ≠ 0 → g j = g i from fun j hj => hg _ _ (h _ hj))]
      exact A.smul_mem _ ((A.smul_mem_iff (show pole f v i ≠ 0 from inv_ne_zero (hf v hv i))).mp
        (hp ▸ hw v hv))
    push Not at h
    obtain ⟨j,hj,hji⟩ := h
    have he (k : I) (hk : w k ≠ 0) : g * (pole f v * w - pole f v k • w) ∈ A := by
      have hh : {l | (pole f v * w - pole f v k • w) l ≠ 0} ⊂ {l | w l ≠ 0} := by
        refine ⟨fun l hl hz => hl ?_,fun hs => hs hk ?_⟩
        · simp [show w l = 0 from hz]
        exact sub_self _
      refine ih _ (Set.ncard_lt_ncard hh) (hU.sdiff (Set.finite_singleton v))
        (fun t ht => hf t ht.1) ?_
      intro t ht
      rw [mul_sub,mul_smul_comm]
      exact sub_mem (pole_pair (hf t ht.1) (hf v hv) (fun h => ht.2 h)
        (hw t ht.1) (hw v hv)) (A.smul_mem _ (hw t ht.1))
    have hne : pole f v j ≠ pole f v i := fun h =>
      hji (add_right_cancel (inv_injective h))
    apply (A.smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [← mul_smul_comm,sub_smul,show pole f v j • w - pole f v i • w =
      (pole f v*w-pole f v i •w)-(pole f v*w-pole f v j •w) by abel,mul_sub]
    exact sub_mem (he i hi) (he j hj)

end

omit [Fintype I] in
theorem fan_columns (a : I → M K) (s : Set I) (x y q : V K) (d e : K) :
    exteriorFan a s (d • x + e • y) q =
      d • exteriorFan a s x q + e • exteriorFan a s y q := by
  simp only [exteriorFan_apply,dy,add_vecMulVec,smul_vecMulVec,map_add,map_smul]

omit [Fintype I] in
theorem fan_slope (a : I → M K) (s : Set I) (x y q : V K) (d : K) :
    exteriorFan a s (y + d • x) q =
      exteriorFan a s y q + d • exteriorFan a s x q := by
  simpa only [one_smul] using fan_columns a s y x q 1 d

theorem Square.anchor [Infinite K] (H : Square a b c s P Q) :
    ∃ x ∈ P, ∃ q ∈ Q, x ≠ 0 ∧ q ≠ 0 ∧ ∀ i, exteriorFan a s x q i ≠ 0 := by
  have hn : 0 < s.ncard := lt_of_lt_of_le (by decide : 0 < 11)
    ((square_lb I H.left H.right) H.computes)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero hn.ne'
  obtain ⟨p,hp,y,hy,hpy⟩ := some_pair H.left.ge
  obtain ⟨u,v,_,huv,_,_,he,_⟩ := three_colors fun t : K =>
    active a (Q.map (fan (p + t • y)))
  let x := p + u • y
  let z := p + v • y
  have hxz : Apart K x z := slope_apart hpy huv
  have hx : x ∈ P := add_mem hp (P.smul_mem _ hy)
  have hz : z ∈ P := add_mem hp (P.smul_mem _ hy)
  obtain ⟨X,⟨q,hq,rfl⟩,hX⟩ := generic a (Q.map (fan x))
  have hf (j : s) : exteriorFan a s x q j ≠ 0 := by
    have hh : j.val ∈ active a (Q.map (fan x)) := by
      by_contra hb
      have hb' : j.val ∉ active a (Q.map (fan z)) :=
        fun h => hb (he.ge h)
      have hl : rectangle P Q ≤ (pairing (a j.val)).ker := by
        apply fiber_square H.left hx hz hxz
        · intro r hr
          exact mem_perp.mp (inactive.mp hb) _ ⟨r,hr,rfl⟩
        intro r hr
        exact mem_perp.mp (inactive.mp hb') _ ⟨r,hr,rfl⟩
      obtain ⟨Y,hY,hh⟩ := H.present j.property
      exact hh (hl hY)
    exact hX.ge hh
  refine ⟨x,hx,q,hq,hxz.1,?_,hf⟩
  intro heq
  exact hf ⟨i,hi⟩ (by rw [heq,map_zero];rfl)

def data (a c : I → M K) (s : Set I) (z p q : V K) : Set I × Set (Set I) × Set (s × s) :=
  (seen a (dy p q),{t | byCols (K ∙ p) ≤ hull c t},
    {(i,j) | multiplier a s z p q i = multiplier a s z p q j})

theorem Square.slopes [Infinite K] (H : Square a b c s P Q)
    (hx : x ∈ P) (hy : y ∈ P) (hyx : Apart K y x)
    (hq : q ∈ Q) (hz : z ∈ Q) (hqz : Apart K q z)
    (hf : ∀ i, exteriorFan a s x q i ≠ 0) :
    ∃ U : Set K, U.Infinite ∧
      (∀ t ∈ U, Chosen a c s P Q z (y + t • x) q) ∧
      ∀ t ∈ U, ∀ v ∈ U, ∀ i j, multiplier a s z (y + t • x) q i =
        multiplier a s z (y + t • x) q j →
        multiplier a s z (y + v • x) q i = multiplier a s z (y + v • x) q j := by
  let color := fun t : K => data a c s z (y + t • x) q
  obtain ⟨d,hd⟩ := Finite.exists_infinite_fiber color
  let U := color ⁻¹' {d}
  have hu : U.Infinite := Set.infinite_coe_iff.mp hd
  have he (t : K) (ht : t ∈ U) (v : K) (hv : v ∈ U) :
      data a c s z (y + t • x) q = data a c s z (y + v • x) q :=
    (show color t = d from ht).trans (show color v = d from hv).symm
  have hp (t : K) : y + t • x ∈ P := add_mem hy (P.smul_mem _ hx)
  refine ⟨U,hu,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,hvt⟩ := hu.exists_notMem_finset {t}
    rw [Finset.mem_singleton] at hvt
    have hap := slope_apart hyx (Ne.symm hvt)
    have hh := he t ht v hv
    simp only [data,Prod.mk.injEq] at hh
    refine ⟨hp t,hap.1,dy_rect (hp t) hz,dy_rect (hp t) hq,hqz,?_,?_⟩
    · intro i hi
      have hi' : i.val ∉ seen a (dy (y + t • x) q) := fun h => h hi
      have hv' : exteriorFan a s (y + v • x) q i = 0 := not_not.mp (fun h => hi' (hh.1.ge h))
      rw [fan_slope] at hi hv'
      exact hf i (line_recover (A := silent i)
        (x := exteriorFan a s y q) (y := exteriorFan a s x q) (Ne.symm hvt) hi hv').2
    intro w _ hw
    rw [← hap.basis H.left (hp t) (hp v),cols_sup]
    exact sup_le hw ((Set.ext_iff.mp hh.2.1 w).mp hw)
  intro t ht v hv i j
  have hh := he t ht v hv
  simp only [data,Prod.mk.injEq] at hh
  exact (Set.ext_iff.mp hh.2.2 (i,j)).mp

def slope (a : I → M K) (s : Set I) (x y q : V K) : s → K :=
  (exteriorFan a s x q)⁻¹ * exteriorFan a s y q

omit [Fintype I] in
theorem slope_mul (C : Chosen a c s P Q z x q) (y : V K) (i : s) :
    slope a s x y q i * exteriorFan a s x q i = exteriorFan a s y q i := by
  simp only [slope,Pi.mul_apply,Pi.inv_apply]
  rw [mul_right_comm,inv_mul_cancel₀ (C.full i),one_mul]

omit [Fintype I] in
theorem ratio_mul (C : Chosen a c s P Q z x q) (i : s) :
    multiplier a s z x q i * exteriorFan a s x q i = exteriorFan a s x z i := by
  simp only [multiplier,ratio_apply,Pi.mul_apply,Pi.inv_apply]
  rw [mul_right_comm,inv_mul_cancel₀ (C.full i),one_mul]

omit [Fintype I] in
theorem slope_relation (C : Chosen a c s P Q z x q) (D : Chosen a c s P Q z y q)
    {d e : K} (E : Chosen a c s P Q z (d • x + e • y) q) (i : s) :
    d * (multiplier a s z (d • x + e • y) q i - multiplier a s z x q i) +
      e * (multiplier a s z (d • x + e • y) q i - multiplier a s z y q i) *
        slope a s x y q i = 0 := by
  apply mul_right_cancel₀ (C.full i)
  have he := ratio_mul E i
  rw [fan_columns,fan_columns] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  rw [add_mul,mul_assoc (e * _),slope_mul C]
  linear_combination he - d * ratio_mul C i - e * ratio_mul D i

structure Groups (a c : I → M K) (s : Set I) (P Q : Lines K) (z x y q : V K) : Prop where
  first : Chosen a c s P Q z x q
  second : Chosen a c s P Q z y q
  apart : Apart K x y
  agree : ∀ i j, multiplier a s z x q i = multiplier a s z x q j →
    multiplier a s z y q i = multiplier a s z y q j
  separate : ∀ i j, multiplier a s z x q i = multiplier a s z x q j →
    multiplier a s z x q i ≠ multiplier a s z y q i →
    slope a s x y q i = slope a s x y q j

omit [Fintype I] in
theorem three_groups (hp : finrank K P = 2)
    (C : Chosen a c s P Q z x q) (D : Chosen a c s P Q z y q)
    (E : Chosen a c s P Q z p q) (hxy : Apart K x y) (hxp : Apart K x p)
    (hyp : Apart K y p)
    (hd : ∀ i j, multiplier a s z x q i = multiplier a s z x q j →
      multiplier a s z y q i = multiplier a s z y q j)
    (he : ∀ i j, multiplier a s z x q i = multiplier a s z x q j →
      multiplier a s z p q i = multiplier a s z p q j) :
    Groups a c s P Q z x y q := by
  refine ⟨C,D,hxy,hd,?_⟩
  obtain ⟨d,e,rfl⟩ := hxy.expand hp C.hp D.hp E.hp
  have hd0 : d ≠ 0 := by
    intro hz; exact hyp.2 (mem_span_singleton.mpr ⟨e,by rw [hz,zero_smul,zero_add]⟩)
  have he0 : e ≠ 0 := by
    intro hz; exact hxp.2 (mem_span_singleton.mpr ⟨d,by rw [hz,zero_smul,add_zero]⟩)
  intro i j hij hne
  have hi := slope_relation C D E i
  have hj := slope_relation C D E j
  rw [← hij,← hd i j hij,← he i j hij] at hj
  have hk : multiplier a s z (d • x + e • y) q i ≠ multiplier a s z y q i := by
    intro hz
    rw [hz,sub_self,mul_zero,zero_mul,add_zero] at hi
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hd0)).symm
  exact mul_left_cancel₀ (mul_ne_zero he0 (sub_ne_zero.mpr hk))
    (add_left_cancel (hi.trans hj.symm))

theorem Square.groups [Infinite K] (H : Square a b c s P Q) :
    ∃ z x y q, Groups a c s P Q z x y q := by
  obtain ⟨x,hx,q,hq,hx0,hq0,hf⟩ := H.anchor
  obtain ⟨y,hy,hxy⟩ := pair_inside H.left.ge hx hx0
  obtain ⟨z,hz,hqz⟩ := pair_inside H.right.ge hq hq0
  obtain ⟨U,hu,hc,he⟩ := H.slopes hx hy hxy.symm hq hz hqz hf
  obtain ⟨r,hr⟩ := hu.nonempty
  obtain ⟨u,hu',hur⟩ := hu.exists_notMem_finset {r}
  obtain ⟨v,hv,hvr⟩ := hu.exists_notMem_finset {r,u}
  simp only [Finset.mem_singleton,Finset.mem_insert,not_or] at hur hvr
  exact ⟨_,_,_,_,three_groups H.left (hc r hr) (hc u hu') (hc v hv)
    (slope_apart hxy.symm (Ne.symm hur)) (slope_apart hxy.symm (Ne.symm hvr.1))
    (slope_apart hxy.symm (Ne.symm hvr.2)) (he r hr u hu') (he r hr v hv)⟩

/-- Two active positions in a single cell. -/
def same (a : I → M K) (S : Family K) (i j : I) := ∀ X ∈ S, trace (a i * X) = 0 ↔ trace (a j * X) = 0

def Split (a b : I → M K) (s : Set I) (P Q : Lines K) :=
  ∀ g : s → K, (∀ i j : s, same a (rectangle P Q) i j → g i = g j) → Stable g (inputs b s Q)

omit [Fintype I] in
theorem Groups.same_cell (G : Groups a c s P Q z x y q)
    (hp : finrank K P = 2) (hq : finrank K Q = 2) (i j : s)
    (he : multiplier a s z x q i = multiplier a s z x q j)
    (hf : slope a s x y q i = slope a s x y q j) :
    same a (rectangle P Q) i j := by
  let d := exteriorFan a s x q i
  let e := exteriorFan a s x q j
  let T := (e • pairing (a i) - d • pairing (a j)).ker
  have hxq : e * exteriorFan a s x q i = d * exteriorFan a s x q j := mul_comm _ _
  have hxz : e * exteriorFan a s x z i = d * exteriorFan a s x z j := by
    rw [← ratio_mul G.first,← ratio_mul G.first,he,mul_left_comm,mul_left_comm d,hxq]
  have hyq : e * exteriorFan a s y q i = d * exteriorFan a s y q j := by
    rw [← slope_mul G.first y i,← slope_mul G.first y j,hf,mul_left_comm,mul_left_comm d,hxq]
  have hyz : e * exteriorFan a s y z i = d * exteriorFan a s y z j := by
    rw [← ratio_mul G.second,← ratio_mul G.second,G.agree _ _ he,mul_left_comm,
      mul_left_comm d,hyq]
  have hh (u : V K) (huq : e * exteriorFan a s u q i = d * exteriorFan a s u q j)
      (huz : e * exteriorFan a s u z i = d * exteriorFan a s u z j) : Q ≤ fiber T u := by
    rw [← G.first.apart.basis hq (in_rows G.first).1 (in_rows G.first).2]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (sub_eq_zero.mpr huq))
      ((span_singleton_le_iff_mem _ _).mpr (sub_eq_zero.mpr huz))
  have hl := fiber_square hp G.first.hp G.second.hp G.apart (hh x hxq hxz) (hh y hyq hyz)
  intro X hX
  have heq : e * trace (a i * X) = d * trace (a j * X) := sub_eq_zero.mp (hl hX)
  exact ⟨fun h => (mul_eq_zero.mp (heq.symm.trans (by rw [h,mul_zero]))).resolve_left (G.first.full i),
    fun h => (mul_eq_zero.mp (heq.trans (by rw [h,mul_zero]))).resolve_left (G.first.full j)⟩

theorem confined_input (H : Square a b c s P Q)
    (C : Chosen a c s P Q z x q) (D : Chosen a c s P Q z y q)
    (hxy : Apart K x y) {w : s → K} (hw : w ∈ (words b s).range)
    {d : K} (hq : ∀ i, w i ≠ 0 → slope a s x y q i = d)
    (hz : (∀ i, w i ≠ 0 → exteriorFan a s y z i = d * exteriorFan a s x z i) ∨
      ∃ e : K, ∀ i, w i ≠ 0 → multiplier a s z x q i = e) :
    w ∈ inputs b s Q := by
  obtain ⟨Y,rfl⟩ := hw
  have hy (r : V K) (hr : r ∈ Q) (h : ∀ i, words b s Y i ≠ 0 →
      exteriorFan a s y r i = d * exteriorFan a s x r i) : r ᵥ* Y = 0 := by
    have hu : exteriorFan a s y r * words b s Y = d • (exteriorFan a s x r * words b s Y) := by
      funext i
      by_cases hi : words b s Y i = 0
      · simp [hi]
      simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h i hi,mul_assoc]
    have he := congrArg (synth c s) hu
    rw [exteriorFan_apply,exteriorFan_apply,map_smul,
      (H.computes (dy_rect D.hp hr)).factor,(H.computes (dy_rect C.hp hr)).factor] at he
    rw [dy,dy,vecMulVec_mul,vecMulVec_mul,← smul_vecMulVec] at he
    have hv : y - d • x ≠ 0 := sub_ne_zero.mpr fun h => hxy.2 (mem_span_singleton.mpr ⟨d,h.symm⟩)
    by_contra hn
    exact dy_ne hv hn (by rw [dy,sub_vecMulVec,he,sub_self])
  have hyq := hy q (in_rows C).1 (fun i hi => by rw [← slope_mul C,hq i hi])
  have hyz : z ᵥ* Y = 0 := by
    rcases hz with hh | ⟨e,he⟩
    · exact hy z (in_rows C).2 hh
    have heq : exteriorFan a s x z * words b s Y =
        e • (exteriorFan a s x q * words b s Y) := by
      funext i
      by_cases hi : words b s Y i = 0
      · simp [hi]
      rw [Pi.mul_apply,← ratio_mul C,he i hi,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_assoc]
    have hu := congrArg (synth c s) heq
    rw [exteriorFan_apply,exteriorFan_apply,map_smul,
      (H.computes (dy_rect C.hp (in_rows C).2)).factor,(H.computes (dy_rect C.hp (in_rows C).1)).factor] at hu
    rw [dy,dy,vecMulVec_mul,vecMulVec_mul,hyq,vecMulVec_zero,smul_zero] at hu
    exact dy_inj C.hp0 (hu.trans (vecMulVec_zero x).symm)
  refine ⟨Y,normal_test.mpr ?_,rfl⟩
  rw [← C.apart.basis H.right (in_rows C).1 (in_rows C).2]
  have he : K ∙ q ⊔ K ∙ z ≤ Y.vecMulLinear.ker :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr hyq) ((span_singleton_le_iff_mem _ _).mpr hyz)
  exact fun _ hv => he hv

section

variable {w g : s → K} {A : Space K s}

omit [Fintype I] in
theorem on_eigen {f : s → K} {d : K} (he : f * w = d • w)
    (i : s) (hi : w i ≠ 0) : f i = d :=
  mul_right_cancel₀ hi (congrFun he i)

def regular (a : I → M K) (s : Set I) (z x y q : V K) (g : s → K) :=
  fun i => if multiplier a s z x q i ≠ multiplier a s z y q i then g i else 0

def Dyadic (a : I → M K) (s : Set I) (z x y q : V K) (w : s → K) :=
  ∀ i, w i ≠ 0 → multiplier a s z x q i = multiplier a s z y q i

theorem regular_eigen (H : Square a b c s P Q) (G : Groups a c s P Q z x y q)
    (hg : ∀ i j : s, same a (rectangle P Q) i j → g i = g j)
    (hw : w ∈ (words b s).range) (d : K)
    (he : multiplier a s z x q * w = d • w) :
    regular a s z x y q g * w ∈ inputs b s Q := by
  by_cases hh : Dyadic a s z x y q w
  · have hh' : regular a s z x y q g * w = 0 := by
      funext i
      by_cases hi : w i = 0
      · simp [hi]
      simp [regular,hh i hi]
    rw [hh'];exact zero_mem _
  unfold Dyadic at hh
  push Not at hh
  obtain ⟨i,hi,hne⟩ := hh
  have ht (j : s) (hj : w j ≠ 0) : multiplier a s z x q i = multiplier a s z x q j :=
    (on_eigen he i hi).trans (on_eigen he j hj).symm
  have hs (j : s) (hj : w j ≠ 0) : slope a s x y q j = slope a s x y q i :=
    (G.separate _ _ (ht j hj) hne).symm
  have hw' : w ∈ inputs b s Q := by
    refine confined_input H G.first G.second G.apart hw hs ?_
    exact Or.inr ⟨d,on_eigen he⟩
  have hc : ∀ j, w j ≠ 0 → regular a s z x y q g j = g i := by
    intro j hj
    have hu := hg _ _ (G.same_cell H.left H.right i j (ht j hj) (hs j hj).symm)
    simp [regular,← ht j hj,← G.agree _ _ (ht j hj),hne,hu]
  rw [scaled_on hc]
  exact smul_mem _ _ hw'

theorem regular_mem (H : Square a b c s P Q) (G : Groups a c s P Q z x y q)
    (ht : Tight a b c s Q z x q)
    (hg : ∀ i j : s, same a (rectangle P Q) i j → g i = g j)
    (hw : w ∈ inputs b s Q) :
    regular a s z x y q g * w ∈ inputs b s Q := by
  have hh : domain a b s z x q ≤ (inputs b s Q).comap (scale (regular a s z x y q g)) :=
    ht.stable.lift fun v hv => regular_eigen H G hg hv.1
  exact hh (ht.contains hw)

end

variable {w g : s → K} {A : Space K s} {v : K}

omit [Fintype I] in
theorem Dyadic.second (hd : Dyadic a s z x y q w)
    (G : Groups a c s P Q z x y q)
    (i : s) (hi : w i ≠ 0) :
    exteriorFan a s y z i = slope a s x y q i * exteriorFan a s x z i := by
  rw [← ratio_mul G.second,← ratio_mul G.first,← slope_mul G.first y i,← hd i hi,mul_left_comm]

omit [Fintype I] in
theorem Dyadic.move (hd : Dyadic a s z x y q w)
    (G : Groups a c s P Q z x y q)
    {r : V K} (hr : r = q ∨ r = z)
    (hv : ∀ i, slope a s x y q i + v ≠ 0) :
    exteriorFan a s (y + v • x) r * (pole (slope a s x y q) v * w) =
      exteriorFan a s x r * w := by
  funext i
  by_cases hi : w i = 0
  · simp [hi]
  have he : exteriorFan a s y r i = slope a s x y q i * exteriorFan a s x r i := by
    rcases hr with rfl|rfl
    · exact (slope_mul G.first y i).symm
    exact hd.second G i hi
  rw [fan_slope]
  simp only [pole,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
  rw [← add_mul,mul_right_comm,mul_left_comm _ _ (w i)]
  field_simp [hv i]

theorem Dyadic.in_range (H : Square a b c s P Q)
    (G : Groups a c s P Q z x y q) (hw : w ∈ inputs b s Q)
    (hd : Dyadic a s z x y q w)
    (C : Chosen a c s P Q z (y + v • x) q)
    (ht : Tight a b c s Q z (y + v • x) q)
    (hv : ∀ i, slope a s x y q i + v ≠ 0) :
    pole (slope a s x y q) v * w ∈ (words b s).range := by
  let u := pole (slope a s x y q) v * w
  have hh (r : V K) (hr : r = q ∨ r = z) (hr' : r ∈ Q) (Z : M K) :
      u ⬝ᵥ (exteriorFan a s (y + v • x) r * words c s Z) = 0 := by
    rw [← dot_move,show exteriorFan a s _ r * u = _ from hd.move G hr hv,dot_move]
    obtain ⟨Y,hY,rfl⟩ := hw
    rw [exteriorFan_apply,(H.computes (dy_rect G.first.hp hr')).words_dot,
      dy,vecMulVec_mul,normal_test.mp hY _ hr',vecMulVec_zero,Matrix.zero_mul,trace_zero]
  rw [← ht.exact_space]
  refine exteriorAnn_mem.mpr ?_
  have hl : extraProducts a c s (K ∙ (y + v • x)) z (y + v • x) q ≤
      (dotProductBilin K K u).ker := by
    refine join_le.mpr ⟨?_,?_⟩
    · rintro _ ⟨_,⟨U,_,rfl⟩,rfl⟩
      exact hh q (Or.inl rfl) (in_rows G.first).1 U
    rintro _ ⟨_,⟨U,_,rfl⟩,rfl⟩
    rw [multiplier,ratio_product C.full]
    exact hh z (Or.inr rfl) (in_rows G.first).2 U
  exact fun _ hy => hl hy

/-- On the exterior tests the multipliers are normalized evaluations.
An invariant subspace splits by their joint values, so at most n sites
per class gives at most n sites per dimension. -/
theorem exterior_sparse {n : ℕ} (H : Square a b c s P Q) (C : Chosen a c s P Q z p q)
    (hst : ∀ X : S, Stable (cellMult a s p q X) (exteriorTests c s P))
    (hsize : ∀ t ⊆ s ∩ active c (perp (byCols P)),
      (∀ i ∈ t, ∀ j ∈ t, same a S i j) → t.ncard ≤ n) :
    (s ∩ active c (perp (byCols P))).ncard ≤ n * (width c s - 6) := by
  let t := active (onSet c s) (perp (byCols P))
  have hu : t.ncard ≤ n * finrank K (exteriorTests c s P) := by
    refine stable_card hst ?_ ?_
    · rintro i ⟨X,hX,hi⟩
      exact ⟨_,⟨X,hX,rfl⟩,hi⟩
    intro w hw he
    rw [← Set.ncard_image_of_injective w Subtype.val_injective]
    refine hsize _ ((Set.image_mono hw).trans (active_on _ _ _).le) ?_
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ X hX
    have he' : (exteriorFan a s p q i)⁻¹ * trace (a i * X) =
        (exteriorFan a s p q j)⁻¹ * trace (a j * X) := he ⟨X,hX⟩ i hi j hj
    exact ⟨fun h0 => (mul_eq_zero.mp (he'.symm.trans (by rw [h0,mul_zero]))).resolve_left
      (inv_ne_zero (C.full _)),fun h0 => (mul_eq_zero.mp (he'.trans (by rw [h0,mul_zero]))).resolve_left
      (inv_ne_zero (C.full _))⟩
  rw [← active_on,Set.ncard_image_of_injective _ Subtype.val_injective]
  have hm := exteriorTests_dim H.cols
  rw [H.left] at hm
  exact hu.trans (by rw [show finrank K (exteriorTests c s P) = width c s - 6 by omega])

def Rigid (a b c : I → M K) (s : Set I) (P Q : Lines K) :=
  ∀ z x q, Chosen a c s P Q z x q → Tight a b c s Q z x q

theorem Dyadic.separate [Infinite K] (H : Square a b c s P Q)
    (G : Groups a c s P Q z x y q) (ht : Rigid a b c s P Q)
    (hw : w ∈ inputs b s Q) (hd : Dyadic a s z x y q w)
    (hg : ∀ i j, slope a s x y q i = slope a s x y q j → g i = g j) :
    g * w ∈ (words b s).range := by
  obtain ⟨U,hu,hc,_⟩ := H.slopes G.first.hp G.second.hp G.apart.symm
    (in_rows G.first).1 (in_rows G.first).2 G.first.apart G.first.full
  have hn (t : K) (ht : t ∈ U) (i : s) : slope a s x y q i + t ≠ 0 := by
    intro hz
    refine (hc t ht).full i ?_
    rw [fan_slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← slope_mul G.first y i,
      ← add_mul,hz,zero_mul]
  exact pole_split hu hn (fun t h => hd.in_range H G hw (hc t h) (ht _ _ _ (hc t h)) (hn t h)) hg

omit [Fintype I] in
theorem Dyadic.zero_at (hd : Dyadic a s z x y q w)
    (i : s) (hi : multiplier a s z x q i ≠ multiplier a s z y q i) : w i = 0 :=
  by_contra fun hh => hi (hd i hh)

omit [Fintype I] in
theorem Dyadic.smul (hd : Dyadic a s z x y q w) (g : s → K) :
    Dyadic a s z x y q (g * w) :=
  fun i hi => hd i (right_ne_zero_of_mul hi)

def deck (a b : I → M K) (s : Set I) (z x y q : V K) : Space K s where
  carrier := {w | Dyadic a s z x y q w ∧ ∀ g : s → K,
    (∀ i j, slope a s x y q i = slope a s x y q j → g i = g j) → g * w ∈ (words b s).range}
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨fun i hi => by_contra (fun he => hi ?_),fun g hg => ?_⟩
    · simp [hu.zero_at i he,hv.zero_at i he]
    rw [mul_add];exact add_mem (hu' g hg) (hv' g hg)
  zero_mem' := by
    refine ⟨fun _ h => (h rfl).elim,fun g _ => ?_⟩
    rw [mul_zero];exact zero_mem _
  smul_mem' := by
    rintro d w ⟨hw,hw'⟩
    refine ⟨fun i hi => by_contra (fun he => hi ?_),fun g hg => ?_⟩
    · simp [hw.zero_at i he]
    rw [mul_smul_comm];exact smul_mem _ _ (hw' g hg)

omit [Fintype I] in
theorem deck_stable (a b : I → M K) (s : Set I) (z x y q : V K) :
    Stable (slope a s x y q) (deck a b s z x y q) := by
  rintro w ⟨hd,h⟩
  refine ⟨hd.smul _,fun g hg => ?_⟩
  rw [← mul_assoc]
  exact h _ (fun i j he => congrArg₂ (· * ·) (hg i j he) he)

theorem deck_le (H : Square a b c s P Q)
    (G : Groups a c s P Q z x y q) (ht : Rigid a b c s P Q)
    (hg : ∀ i j : s, same a (rectangle P Q) i j → g i = g j) :
    deck a b s z x y q ≤ (inputs b s Q).comap (scale g) := by
  refine (deck_stable _ _ _ _ _ _ _).lift ?_
  intro w hw d hd
  have hh (k : s → K) (hk : k * w ∈ (words b s).range) : k * w ∈ inputs b s Q := by
    have hu (i : s) (hi : (k * w) i ≠ 0) : slope a s x y q i = d :=
      on_eigen hd i (right_ne_zero_of_mul hi)
    refine confined_input H G.first G.second G.apart hk hu (Or.inl ?_)
    intro i hi
    rw [(hw.1.smul k).second G i hi,hu i hi]
  have hw' : w ∈ inputs b s Q := by
    simpa only [one_mul] using hh 1 (hw.2 _ (fun _ _ _ => rfl))
  let f := multiplier a s z x q
  let D := domain a b s z x q
  let E := D ⊓ (scale (slope a s x y q - fun _ => d)).ker
  have hD := ht _ _ _ G.first
  have he : Stable f E := by
    rintro u ⟨hu,hz⟩
    refine ⟨hD.stable u hu,?_⟩
    change (slope a s x y q - fun _ => d) * (f * u) = 0
    rw [mul_left_comm]
    rw [show (slope a s x y q - fun _ => d) * u = 0 from hz,mul_zero]
  have hwE : w ∈ E := by
    refine ⟨hD.contains hw',?_⟩
    change (slope a s x y q - fun _ => d) * w = 0
    rw [sub_mul,hd]
    exact sub_self _
  have he' : E ≤ (words b s).range.comap (scale g) := by
    refine he.lift ?_
    intro u hu e heu
    by_cases h0 : u = 0
    · rw [h0];exact zero_mem _
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    have hs (j : s) (hj : u j ≠ 0) : slope a s x y q j = d :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show (slope a s x y q j - d) * u j = 0 from
        congrFun (LinearMap.mem_ker.mp hu.2) j)).resolve_right hj)
    change g * u ∈ (words b s).range
    rw [scaled_on (show ∀ j, u j ≠ 0 → g j = g i from
      fun j hj => hg _ _ (G.same_cell H.left H.right _ _
        ((on_eigen heu j hj).trans (on_eigen heu i hi).symm)
        ((hs j hj).trans (hs i hi).symm)))]
    exact smul_mem _ _ hu.1.1
  exact hh g (he' hwE)

theorem Square.split [Infinite K] (H : Square a b c s P Q)
    (ht : Rigid a b c s P Q) : Split a b s P Q := by
  obtain ⟨z,x,y,q,G⟩ := H.groups
  intro g hg w hw
  let u := w - regular a s z x y q 1 * w
  have hu : u ∈ inputs b s Q :=
    sub_mem hw (regular_mem H G (ht _ _ _ G.first) (fun _ _ _ => rfl) hw)
  have hd : Dyadic a s z x y q u := by
    intro i hi
    by_contra hh
    exact hi (by simp [u,regular,hh])
  have he : u ∈ deck a b s z x y q := ⟨hd,fun _ => hd.separate H G ht hu⟩
  have hf : g * u ∈ inputs b s Q := deck_le H G ht hg he
  have hg' := regular_mem H G (ht _ _ _ G.first) hg hw
  convert add_mem hf hg' using 1
  funext i
  by_cases hh : multiplier a s z x q i = multiplier a s z y q i <;>
    simp [u,regular,hh]

end

end Lemmata.MatmulRank23.Ternary.Five
