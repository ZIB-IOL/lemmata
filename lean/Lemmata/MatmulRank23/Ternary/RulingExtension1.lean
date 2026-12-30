module

public import Lemmata.MatmulRank23.Ternary.Hyperplanes
public import Lemmata.MatmulRank23.Ternary.PhysicalSpaces2

/-!
# A ruling with one extra direction (1 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] {a b c : I → M K} {X Y Z : M K}
    {S T : Submodule K (M K)} {P Q L : Submodule K (V K)} {p x z q y u v r : V K}
    {s t w : Set I} {i j : I}

theorem column_value (hY : Y ∈ byCols Q) (v : V K) : Y *ᵥ v ∈ Q :=
  cPart_le.mpr hY ⟨v,rfl⟩

section

variable [Fintype I]

/-- A nonzero product of two reads giving a zero true matrix forces
a relation on the joint support. -/
theorem Formula.inter_relation (h : Formula a b c) (hX : seen a X ∩ seen b Y ⊆ t)
    (hi : i ∈ seen a X ∩ seen b Y) (hz : X * Y = 0) : width c t < t.ncard := by
  let w := words a t X * words b t Y
  have hw : w ∈ (synth c t).ker := by
    rw [LinearMap.mem_ker,← hz,h.output,Fintype.linearCombination_apply]
    have he := sum_subtype (F := inferInstanceAs (Fintype t)) (p := (· ∈ t)) t.toFinset (fun j => Set.mem_toFinset)
      (fun j => (trace (a j * X) * trace (b j * Y)) • c j)
    refine he.symm.trans (Fintype.sum_subset ?_)
    intro j hj
    apply Set.mem_toFinset.mpr
    apply hX
    exact ⟨fun h₀ => hj (by rw [show trace (a j * X) = 0 from h₀,zero_mul,zero_smul]),
      fun h₀ => hj (by rw [show trace (b j * Y) = 0 from h₀,mul_zero,zero_smul])⟩
  have hn : w ≠ 0 := fun h₀ => (mul_ne_zero hi.1 hi.2) (congrFun h₀ ⟨i,hX hi⟩)
  have he := synth_dim c t
  have hh : finrank K (synth c t).ker ≠ 0 :=
    fun h => hn (show w ∈ (⊥ : Space K t) from Submodule.finrank_eq_zero.mp h ▸ hw)
  omega

end

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

def Attains (a : I → M K) (m : ℕ) := ∃ X : M K, X.rank = 1 ∧ wt a X = m

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Five

open Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I}

/-- A square in a five-dimensional space of tests in a block.
The five-dimensional space sees exactly the positions outside u. -/
structure SquareFrame (a b c : I → M K) (u s : Set I) (P Q : Lines K) : Prop where
  formula : Formula a b c
  left : finrank K P = 2
  right : finrank K Q = 2
  dim : finrank K (perp (hull a u)) = 5
  block : perp (hull a u) ≤ byCols P
  full : active a (perp (hull a u)) = uᶜ
  incl : rectangle P Q ≤ perp (hull a u)
  scope : active a (rectangle P Q) = s

namespace SquareFrame

theorem subset (H : SquareFrame a b c u s P Q) : s ⊆ uᶜ := by
  rw [← H.scope,← H.full]
  exact active_mono _ H.incl

theorem short (H : SquareFrame a b c u s P Q) : Computes a b c s (rectangle P Q) :=
  H.formula.computes H.scope.le

theorem long (H : SquareFrame a b c u s P Q) : Computes a b c uᶜ (perp (hull a u)) :=
  H.formula.computes H.full.le

theorem b_full (H : SquareFrame a b c u s P Q) : width b uᶜ = 9 :=
  H.long.right_full (block_long H.left H.block H.dim.ge)

end SquareFrame

/-- Conditions for the square to split by cells. The first is equality in the
bound on the output span. The second keeps each evaluation class to at most
three positions. The last forces more than three positions per dimension
of the output quotient, even after deleting u. -/
structure SquareCut (a b c : I → M K) (u s : Set I) (P Q : Lines K) : Prop
    extends SquareFrame a b c u s P Q where
  tight : width c s + 8 = uᶜ.ncard
  four : ∀ {S : Family K} {v : Set I}, S ≤ byCols P → 4 ≤ finrank K S →
    active a S ⊆ v → uᶜ.ncard ≤ v.ncard + 3
  ruling : ∀ {v : Set I}, active c (byRows (normal P)) ⊆ v →
    3 * width c s + u.ncard < v.ncard + 18

namespace SquareCut

theorem square (H : SquareCut a b c u s P Q) : Square a b c s P Q := by
  refine ⟨H.left,H.right,H.short,H.scope.ge,?_⟩
  have he := (square_lb I H.left H.right).joint H.short H.scope.ge inf_le_left inf_le_right
  rw [H.left,H.right] at he
  have hd := width_drop b H.subset
  rw [H.b_full] at hd
  have := H.tight
  omega

theorem b_dim (H : SquareCut a b c u s P Q) : width b s + uᶜ.ncard = 9 + s.ncard := by
  have := H.square.count
  have := H.tight
  omega

end SquareCut

section

variable {i j : I}

omit [Fintype I] in
theorem unit_input (a : I → M K)
    (hw : width a (s \ {i}) < width a s) :
    ∃ X : M K, i ∈ seen a X ∧ seen a X ∩ s ⊆ {i} := by
  have hn : a i ∉ hull a (s \ {i}) := by
    intro hh
    have hl : hull a s ≤ hull a (s \ {i}) := by
      refine hull_le.mpr fun j hj => ?_
      by_cases h : j = i
      · rwa [h]
      exact mem_hull _ ⟨hj,h⟩
    exact hw.not_ge (finrank_mono hl)
  obtain ⟨X,hX,hx⟩ := separator hn
  refine ⟨X,hx,?_⟩
  rintro j ⟨hj,hj'⟩
  exact by_contra fun hn => hj (mem_perp_hull.mp hX _ ⟨hj',hn⟩)

namespace SquareCut

theorem singleton (H : SquareCut a b c u s P Q) (hi : i ∈ uᶜ) (hi' : i ∉ s) :
    c i ∈ byCols P := by
  have ht : s ⊆ uᶜ \ {i} :=
    fun j hj => ⟨H.subset hj,fun h => hi' ((show j = i from h) ▸ hj)⟩
  have hw : width b (uᶜ \ {i}) < width b uᶜ := by
    have hh := width_drop b ht
    have := H.b_dim
    have := delete_size hi
    have := H.b_full
    omega
  obtain ⟨Y,hy,hy'⟩ := unit_input b hw
  obtain ⟨X,hX,hx⟩ := H.full.ge hi
  have hh : seen a X ∩ seen b Y ⊆ {i} := fun _ h =>
    hy' ⟨h.2,H.full.le (seen_active a hX h.1)⟩
  have he := cols_sends H.block hX Y
  rw [Formula.single_test H.formula hh] at he
  exact ((byCols P).smul_mem_iff (mul_ne_zero hx hy)).mp he

theorem extras_active (H : SquareCut a b c u s P Q) :
    active c (perp (byCols P)) ⊆ s ∪ u := by
  intro i hi
  by_cases hu : i ∈ u
  · exact Or.inr hu
  refine Or.inl (by_contra fun hs => ?_)
  have he := H.singleton hu hs
  rw [← perp_perp (byCols P)] at he
  exact inactive.mpr he hi

theorem many (H : SquareCut a b c u s P Q) :
    3 * width c s < (s ∩ active c (perp (byCols P))).ncard + 18 := by
  have hu : active c (perp (byCols P)) ⊆ s ∩ active c (perp (byCols P)) ∪ u :=
    fun _ hi => (H.extras_active hi).imp_left fun h => ⟨h,hi⟩
  rw [perp_cols] at hu ⊢
  have := H.ruling hu
  have := Set.ncard_union_le (s ∩ active c (byRows (normal P))) u
  omega

theorem small (H : SquareCut a b c u s P Q) (ht : t ⊆ uᶜ)
    (ht' : ∀ i ∈ t, ∀ j ∈ t, same a (perp (hull a u)) i j) :
    t.ncard ≤ 3 := by
  rcases t.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · simp [h0]
  have hm : active a (cut a (perp (hull a u)) i) ⊆ uᶜ \ t := by
    rintro j ⟨X,hx,hxj⟩
    exact ⟨H.full.le ⟨X,hx.1,hxj⟩,fun hj => hxj ((ht' _ hi _ hj _ hx.1).mp hx.2)⟩
  have := dim_cut a (perp (hull a u)) (H.full.ge (ht hi))
  have := H.dim
  have := H.four (S := cut a (perp (hull a u)) i) (cut_le.trans H.block)
    (by unfold cut;omega) hm
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  omega

end SquareCut

end

theorem shorten_orth (h : Formula a b c) (hl : S ≤ byCols P)
    (hs : active a S ∩ active c (perp (byCols P)) ⊆ s) (hX : X ∈ S) :
    (exteriorTests c s P).map (scale (words a s X)) ≤ exteriorAnn (words b s).range := by
  rintro _ ⟨_,⟨Z,hZ,rfl⟩,rfl⟩
  refine exteriorAnn_mem.mpr ?_
  rintro _ ⟨Y,rfl⟩
  rw [dotProduct_comm]
  have he := h X Y Z
  rw [mem_perp'.mp hZ _ (cols_sends hl hX Y)] at he
  rw [he,dotProduct]
  let g := fun i => trace (b i * Y) * (trace (a i * X) * trace (c i * Z))
  have hg (i : I) (hi : i ∈ sᶜ) : g i = 0 := by
    by_cases hz : trace (a i * X) = 0
    · simp [g,hz]
    have hz' : trace (c i * Z) = 0 := by_contra fun hh => hi (hs ⟨⟨X,hX,hz⟩,Z,hZ,hh⟩)
    simp [g,hz']
  change (∑ i : s, g i.val) = _
  have heq := sum_subtype (F := inferInstanceAs (Fintype s)) (p := (· ∈ s)) s.toFinset
    (fun j => Set.mem_toFinset) g
  refine heq.symm.trans ?_
  have hu : ∑ i ∈ s.toFinset, g i = ∑ i, g i := Fintype.sum_subset (fun j hj =>
    Set.mem_toFinset.mpr (by_contra fun hn => hj (hg j hn)))
  refine hu.trans ?_
  apply sum_congr rfl
  intro j _
  dsimp only [g]
  ring

section

variable {E : Type} [Field E] {i j k : I}

omit [Fintype I] in
theorem same_down (f : K →+* E)
    (h : same (upList f a) (spread f S) i j) : same a S i j := by
  intro X hx
  have he := h _ (in_spread f hx)
  change trace (up f (a i) * up f X) = 0 ↔ trace (up f (a j) * up f X) = 0 at he
  rwa [← up_mul,← up_mul,up_trace,up_trace,map_eq_zero,map_eq_zero] at he

omit [Fintype I] in
theorem same_cell_mem (h : same a S j k) : j ∈ cell a S i → k ∈ cell a S i := by
  rintro ⟨⟨X,hX,hj⟩,hj'⟩
  refine ⟨⟨X,hX,fun hk => hj ((h _ hX).mpr hk)⟩,?_⟩
  rintro ⟨Y,hY,hk⟩
  exact hj' ⟨Y,hY,fun hy => hk ((h _ hY.1).mp hy)⟩

omit [Fintype I] in
theorem split_cut (hf : Split a b s P Q) (us : u ⊆ s)
    (hu : ∀ i j : s, same a (rectangle P Q) i j → (i.val ∈ u ↔ j.val ∈ u)) :
    byCols (normal Q) ≤
      (byCols (normal Q) ⊓ perp (hull b (s \ u))) ⊔
      (byCols (normal Q) ⊓ perp (hull b u)) := by
  intro Y hY
  let g := fun i : s => if i.val ∈ u then (1:K) else 0
  have hg (i j : s) (h : same a (rectangle P Q) i j) : g i = g j := by
    simp only [g,hu i j h]
  obtain ⟨V,hV,hv⟩ := hf g hg _ (show words b s Y ∈ inputs b s Q from ⟨Y,hY,rfl⟩)
  have he (i : I) (hi : i ∈ s) :
      trace (b i * V) = (if i ∈ u then 1 else 0) * trace (b i * Y) :=
    congrFun hv ⟨i,hi⟩
  refine mem_sup.mpr ⟨V,⟨hV,mem_perp_hull.mpr ?_⟩,Y-V,
    ⟨sub_mem hY hV,mem_perp_hull.mpr ?_⟩,add_sub_cancel _ _⟩
  · intro j hj
    rw [he _ hj.1,ite_eq_right hj.2,zero_mul]
  intro j hj
  rw [Matrix.mul_sub,trace_sub,he _ (us hj),ite_eq_left hj,one_mul,sub_self]

omit [Fintype I] in
theorem split_down (f : K →+* E)
    (hf : Split (upList f a) (upList f b) s (grow f P) (grow f Q))
    (hs : active a (rectangle P Q) = s) (i : I) :
    byCols (normal Q) ≤
      (byCols (normal Q) ⊓ perp (hull b (s \ cell a (rectangle P Q) i))) ⊔
      (byCols (normal Q) ⊓ perp (hull b (cell a (rectangle P Q) i))) := by
  let u := cell a (rectangle P Q) i
  have hu : u ⊆ s := cell_sub_active.trans hs.le
  have hh (j k : s)
      (h : same (upList f a) (rectangle (grow f P) (grow f Q)) j k) :
      j.val ∈ u ↔ k.val ∈ u := by
    rw [← spread_rectangle] at h
    have he := same_down f h
    exact ⟨same_cell_mem he,same_cell_mem (fun X hX => (he X hX).symm)⟩
  have he := split_cut hf hu hh
  intro Y hy
  rw [← up_mem f,spread_sup,spread_inf,spread_inf,spread_ann,spread_ann,
    ← up_hull,← up_hull,← perp_rows,spread_ann,spread_rows,perp_rows]
  apply he
  have hy' := in_spread f hy
  rwa [← perp_rows,spread_ann,spread_rows,perp_rows] at hy'

theorem Square.extend (H : Square a b c s P Q) (f : K →+* E) :
    Square (upList f a) (upList f b) (upList f c) s (grow f P) (grow f Q) :=
  ⟨(grow_dim f _).trans H.left,(grow_dim f _).trans H.right,
    by rw [← spread_rectangle];exact H.computes.extend f,
    by rw [← spread_rectangle,active_up];exact H.present,
    by rw [up_width,up_width];exact H.count⟩

/-- Descent of the class size bound uses only zero sets, so the same
estimate works after extension of scalars. -/
theorem no_exterior_stability (f : K →+* E) (H : Square a b c s P Q)
    (hm : ∀ t ⊆ s ∩ active c (perp (byCols P)),
      (∀ i ∈ t, ∀ j ∈ t, same a S i j) → t.ncard ≤ 3)
    (hc : 3 * width c s < (s ∩ active c (perp (byCols P))).ncard + 18)
    {z p q : V E}
    (C : Chosen (upList f a) (upList f c) s (grow f P) (grow f Q) z p q)
    (hst : ∀ X : spread f S,
      Stable (cellMult (upList f a) s p q X) (exteriorTests (upList f c) s (grow f P))) : False := by
  have hh : (s ∩ active (upList f c) (perp (byCols (grow f P)))) =
      s ∩ active c (perp (byCols P)) := by
    rw [← spread_cols,← spread_ann,active_up]
  have hu := exterior_sparse (n := 3) (H.extend f) C hst (fun t ht he =>
    hm t (ht.trans hh.le) fun i hi j hj => same_down f (he i hi j hj))
  rw [hh,up_width] at hu
  have hd := exteriorTests_dim H.cols
  rw [H.left] at hd
  omega

theorem rigid_of_many (f : K →+* E) (hf : Formula a b c) (H : Square a b c s P Q)
    (hl : S ≤ byCols P) (ha : active a S ∩ active c (perp (byCols P)) ⊆ s)
    (hm : ∀ t ⊆ s ∩ active c (perp (byCols P)),
      (∀ i ∈ t, ∀ j ∈ t, same a S i j) → t.ncard ≤ 3)
    (hc : 3 * width c s < (s ∩ active c (perp (byCols P))).ncard + 18) :
    Rigid (upList f a) (upList f b) (upList f c) s (grow f P) (grow f Q) := by
  intro z p q C
  by_contra ht
  apply no_exterior_stability f H hm hc C
  intro X
  refine extras (H.extend f) C ht (shorten_orth (hf.baseChange f) ?_ ?_ X.property)
  · rw [← spread_cols]
    exact spread_mono f hl
  rw [active_up,← spread_cols,← spread_ann,active_up]
  exact ha

namespace SquareCut

theorem small_exterior (H : SquareCut a b c u s P Q) :
    ∀ t ⊆ s ∩ active c (perp (byCols P)),
      (∀ i ∈ t, ∀ j ∈ t, same a (perp (hull a u)) i j) → t.ncard ≤ 3 :=
  fun _ ht => H.small (ht.trans (Set.inter_subset_left.trans H.subset))

theorem lifted (H : SquareCut a b c u s P Q) :
    Square (upList (extension K) a) (upList (extension K) b) (upList (extension K) c) s (grow (extension K) P) (grow (extension K) Q) :=
  H.square.extend (extension K)

theorem rigid (H : SquareCut a b c u s P Q) : Rigid (upList (extension K) a) (upList (extension K) b) (upList (extension K) c) s (grow (extension K) P) (grow (extension K) Q) := by
  refine rigid_of_many (extension K) H.formula H.square H.block ?_ H.small_exterior H.many
  rw [H.full]
  exact fun _ hi => (H.extras_active hi.2).resolve_right hi.1

theorem split (H : SquareCut a b c u s P Q) (i : I) :
    byCols (normal Q) ≤
      (byCols (normal Q) ⊓ perp (hull b (s \ cell a (rectangle P Q) i))) ⊔
      (byCols (normal Q) ⊓ perp (hull b (cell a (rectangle P Q) i))) := by
  exact split_down (extension K) (H.lifted.split H.rigid) H.scope i

theorem piece (H : SquareCut a b c u s P Q) (hY : Y ∈ byCols (normal Q)) (i : I) :
    ∃ V ∈ byCols (normal Q), seen b V ∩ s ⊆ cell a (rectangle P Q) i ∧
      ∀ j ∈ cell a (rectangle P Q) i, trace (b j * V) = trace (b j * Y) := by
  obtain ⟨V,⟨hV,hv⟩,W,⟨_,hw⟩,rfl⟩ := mem_sup.mp (H.split i hY)
  refine ⟨V,hV,fun j hj => by_contra fun hn => hj.1 (mem_perp_hull.mp hv j ⟨hj.2,hn⟩),?_⟩
  intro j hj
  rw [Matrix.mul_add,trace_add,mem_perp_hull.mp hw j hj,add_zero]

theorem mask (H : SquareCut a b c u s P Q) (ht : t ⊆ s) (i : I) :
    Stable (fun j : t => if j.val ∈ cell a (rectangle P Q) i then 1 else 0)
      (inputs b t Q) := by
  rintro _ ⟨Y,hY,rfl⟩
  obtain ⟨V,hV,hv,he⟩ := H.piece hY i
  refine ⟨V,hV,?_⟩
  funext j
  change trace (b j * V) =
    (if j.val ∈ cell a (rectangle P Q) i then 1 else 0) * trace (b j * Y)
  by_cases hj : j.val ∈ cell a (rectangle P Q) i
  · rw [ite_eq_left hj,one_mul];exact he _ hj
  rw [ite_eq_right hj,zero_mul]
  exact by_contra fun hh => hj (hv ⟨hh,ht j.property⟩)

theorem cover (H : SquareCut a b c u s P Q) {d : ℕ} (ht : t ⊆ s)
    (hcap : ∀ i ∈ t, (cell a (rectangle P Q) i).ncard ≤ d) :
    (t ∩ active b (byCols (normal Q))).ncard ≤ d * readWidth b (byCols (normal Q)) t := by
  rw [← active_on,Set.ncard_image_of_injective _ Subtype.val_injective]
  refine stable_card (H.mask ht) ?_ ?_
  · rintro i ⟨Y,hY,hi⟩
    exact ⟨_,⟨Y,hY,rfl⟩,hi⟩
  intro w _ he
  rcases w.eq_empty_or_nonempty with h0|⟨i,hi⟩
  · simp [h0]
  have hi' := in_cell (H.scope.ge (ht i.property))
  rw [← Set.ncard_image_of_injective w Subtype.val_injective]
  refine (Set.ncard_mono ?_).trans (hcap i i.property)
  rintro _ ⟨j,hj,rfl⟩
  by_contra hn
  have hh := he i i hi j hj
  rw [ite_eq_left hi',ite_eq_right hn] at hh
  exact one_ne_zero hh

end SquareCut

end

theorem square_left (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (h : Computes a b c s S) (hl : S ≤ rectangle P Q) (hd : 3 ≤ finrank K S) :
    byCols P ≤ hull c s := by
  have ht : turn S ≤ rectangle Q P := by
    refine le_inf ?_ ?_
    · rw [← turn_rows];exact flip_subset (hl.trans inf_le_right)
    rw [← turn_cols];exact flip_subset (hl.trans inf_le_left)
  have he := square_right hq hp h.flip ht (by rwa [turn_dim])
  rw [turn_hull] at he
  exact flip_subset he

omit [Fintype I] in
theorem ruling_read (hq : finrank K Q = 2) (hb : byRows Q ≤ hull b s) :
    readWidth b (byCols (normal Q)) s + 6 = width b s := by
  have hh := read_sum b (byCols (normal Q)) s
  rw [inf_eq_right.mpr (perp_hull_le_cols hb),cols_dim,normal_line hq] at hh
  have := dim_perp_hull b s
  omega

namespace SquareCut

variable {i : I}

theorem reads (H : SquareCut a b c u s P Q) :
    readWidth b (byCols (normal Q)) s + uᶜ.ncard = 3 + s.ncard ∧
    readWidth b (byCols (normal Q)) uᶜ = 3 := by
  have := H.b_dim
  have := ruling_read H.right H.square.rows
  have := ruling_read H.right (H.square.rows.trans (hull_mono b H.subset))
  have := H.b_full
  omega

theorem correct (H : SquareCut a b c u s P Q) (Y : M K) :
    ∃ V ∈ byCols (normal Q), V ∈ perp (hull b s) ∧
      ∀ j ∈ uᶜ \ s, trace (b j * V) = trace (b j * Y) := by
  let L := byCols (normal Q) ⊓ perp (hull b s)
  have hh : readWidth b L (uᶜ \ s) = (uᶜ \ s).ncard := by
    have := read_drop b (byCols (normal Q)) uᶜ s
    have := Set.ncard_sdiff_add_ncard_of_subset H.subset
    have := H.reads
    exact Nat.le_antisymm (read_le _ _ _) (by unfold L;omega)
  have he : L.map (words b (uᶜ \ s)) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard];exact hh)
  obtain ⟨V,hV,hv⟩ := (show words b (uᶜ \ s) Y ∈ L.map (words b (uᶜ \ s)) by
    rw [he];exact mem_top)
  exact ⟨V,hV.1,hV.2,fun j hj => congrFun hv ⟨j,hj⟩⟩

theorem full_piece (H : SquareCut a b c u s P Q) (hY : Y ∈ byCols (normal Q)) (i : I) :
    ∃ V ∈ byCols (normal Q), seen b V ∩ uᶜ ⊆ cell a (rectangle P Q) i ∧
      ∀ j ∈ cell a (rectangle P Q) i, trace (b j * V) = trace (b j * Y) := by
  obtain ⟨U,hU,hu,he⟩ := H.piece hY i
  obtain ⟨W,hW,hw,he'⟩ := H.correct U
  refine ⟨U-W,sub_mem hU hW,?_,?_⟩
  · intro j hj
    by_cases h : j ∈ s
    · exact hu ⟨by
        intro h0;apply hj.1
        rw [Matrix.mul_sub,trace_sub,h0,mem_perp_hull.mp hw j h,sub_self],h⟩
    exact (hj.1 (by rw [Matrix.mul_sub,trace_sub,he' j ⟨hj.2,h⟩,sub_self])).elim
  intro j hj
  rw [Matrix.mul_sub,trace_sub,mem_perp_hull.mp hw j (H.scope.le hj.1),sub_zero,he _ hj]

/-- The residual hyperplane still spans the true output plane.
Its joint rank bound controls the size of the deleted cell. -/
theorem cell_outside (H : SquareCut a b c u s P Q) (hi : i ∈ s) :
    let G := cell a (rectangle P Q) i
    byCols P ≤ hull c (s \ G) ∧
    G.ncard + width c (s \ G) + 6 ≤ uᶜ.ncard + readWidth b (byCols (normal Q)) G := by
  intro G
  let T := cut a (rectangle P Q) i
  have hd : finrank K T = 3 := by
    have hh := dim_cut a (rectangle P Q) (H.scope.ge hi)
    rw [rect_dim H.left,H.right] at hh
    unfold T cut
    omega
  have he : active a T = s \ G := by
    have hi' : active a T ⊆ s := (active_mono a cut_le).trans H.scope.le
    unfold G cell
    rw [H.scope]
    exact (Set.sdiff_sdiff_cancel_left hi').symm
  have hG : G ⊆ s := cell_sub_active.trans H.scope.le
  have heq := Set.ncard_sdiff_add_ncard_of_subset hG
  have hc := H.formula.computes he.le
  have hb := square_right H.left H.right hc cut_le hd.ge
  have hz := square_left H.left H.right hc cut_le hd.ge
  have hh := (square_hyperplane_lb I H.left H.right cut_le hd).joint hc he.ge
    (cut_le.trans inf_le_left) (cut_le.trans inf_le_right)
  rw [H.left,H.right] at hh
  have hb' := ruling_read H.right (hb.trans (hull_mono b Set.sdiff_subset))
  have := ruling_read H.right hb
  have he' := read_union b (byCols (normal Q)) (s \ G) G
  rw [Set.sdiff_union_of_subset hG] at he'
  have := H.b_dim
  exact ⟨hz,by omega⟩

end SquareCut

end

end Lemmata.MatmulRank23.Ternary.Five
