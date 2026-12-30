module

public import Lemmata.MatmulRank23.Ternary.RulingExtension1

/-!
# A ruling with one extra direction (2 of 3)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Panel

open Five Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I} {i j k : I}

theorem span_seven (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (ha : byCols P ≤ hull a s) (hs : 11 ≤ s.ncard) :
    7 ≤ width a s := by
  by_contra! hsmall
  have he := (Submodule.eq_of_le_of_finrank_le ha (by
    rw [cols_dim,hp];exact Nat.le_of_lt_succ hsmall)).ge
  have := h.physical hn hp he
  have := ncard_parts s
  omega

theorem long_fifteen (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hl : S ≤ byCols P) (hd : 5 ≤ finrank K S)
    (ha : active a S ⊆ s) : 15 ≤ s.ncard := by
  have hc := h.computes ha
  have hh := five_lb I hp hl hd
  have ht := hh hc
  have he := hh.output hc (cols_sends hl)
  rw [cols_dim,hp] at he
  have := span_seven h.cycle.cycle hn hp (hc.has_plane hp hl (by omega)) (by omega)
  omega

/-- Seven positions through a ruling. The unknown slot is a, the
ruling is defined by the normal of P and the inside positions are u.
The square is supported on s. -/
structure Seven (a b c : I → M K) (u s : Set I) (P Q : Lines K) : Prop
    extends SquareFrame a b c u s P Q where
  count : Fintype.card I ≤ 22
  size : u.ncard = 7
  outer : uᶜ.ncard = 15

theorem make (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hl : finrank K L = 1) (ha : byRows L ≤ hull a u)
    (hw : width a u ≤ 4) (hu : 7 ≤ u.ncard) :
    ∃ s Q, Seven a b c u s (normal L) Q := by
  have hp := plane_normal hl
  have hh := perp_hull_le_cols ha
  have := dim_perp_hull a u
  have := ncard_parts u
  have he := perp_scope a u
  have hf := long_fifteen h hn hp hh (by omega) (Set.Subset.refl _)
  have := Set.ncard_mono he
  have hd : 5 ≤ finrank K (perp (hull a u)) := by omega
  have hd' : finrank K (perp (hull a u)) = 5 := by
    by_contra hne
    have h' := (Submodule.eq_of_le_of_finrank_le hh (by rw [cols_dim,hp];omega)).ge
    have := h.block_support hn hp ((active_mono _ h').trans he)
    omega
  obtain ⟨Q,hq,hi⟩ := h.fifteen_rectangle hn hp hh hd (by omega)
  exact ⟨_,Q,⟨h,hp,hq,hd',hh,Set.eq_of_subset_of_ncard_le he (by omega),hi,rfl⟩,
    hn,by omega,by omega⟩

namespace Seven

theorem lower (H : Seven a b c u s P Q) : 13 ≤ s.ncard :=
  H.formula.square_support H.count H.left H.right H.scope.le

theorem c_full (H : Seven a b c u s P Q) : width c s = 7 ∧ width c uᶜ = 7 := by
  have hc := H.short.has_plane H.left inf_le_left (by rw [rect_dim H.left,H.right])
  have := span_seven H.formula.cycle.cycle H.count H.left hc
    ((by decide : 11 ≤ 13).trans H.lower)
  have hf := (five_lb I H.left H.block H.dim.ge).output H.long (cols_sends H.block)
  rw [H.outer,cols_dim,H.left] at hf
  have := width_mono c H.subset
  omega

theorem cutSquare (H : Seven a b c u s P Q) : SquareCut a b c u s P Q where
  toSquareFrame := H.toSquareFrame
  tight := by rw [H.c_full.1,H.outer]
  four hl hd ha := by
    have := H.formula.four_support H.count H.left hl hd ha
    have := H.outer
    omega
  ruling hv := by
    have := H.formula.cycle.cycle.ruling_support' H.count (normal_line H.left) hv
    have := H.c_full.1
    have := H.size
    omega

theorem square (H : Seven a b c u s P Q) : Square a b c s P Q := H.cutSquare.square

theorem b_dim (H : Seven a b c u s P Q) : width b s + 6 = s.ncard := by
  have := H.square.count
  have := H.c_full.1
  omega

end Seven

/-- A linear relation on the two retained factors. -/
def Rel (a b : I → M K) (s : Set I) (S : Family K) (v : I → K) :=
  ∀ ⦃X⦄, X ∈ S → ∀ Y : M K,
    ∑ i ∈ s.toFinset, trace (a i * X) * trace (b i * Y) * v i = 0

section

variable {v : I → K}

theorem output_rel (h : Computes a b c s S) (hl : SendsTo S T) (hz : Z ∈ perp T) :
    Rel a b s S (fun i => trace (c i * Z)) := by
  intro X hx Y
  rw [← h hx Y Z]
  exact mem_perp'.mp hz _ (hl hx Y)

theorem Rel.keep (hv : Rel a b s S v) (ha : i ∈ active a S) (hi : i ∈ s) (hvi : v i ≠ 0) :
    hull b (s \ {i}) = hull b s := by
  refine le_antisymm (hull_mono b Set.sdiff_subset) (hull_le.mpr fun j hj => ?_)
  by_cases hji : j = i
  · subst j
    by_contra hb
    obtain ⟨X,hx,hxi⟩ := ha
    obtain ⟨Y,hy,hyi⟩ := separator hb
    have hh := hv hx Y
    rw [sum_eq_single_of_mem i (idx_in hi)] at hh
    · exact mul_ne_zero (mul_ne_zero hxi hyi) hvi hh
    intro j hj hji
    rw [mem_perp_hull.mp hy j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_mul]
  exact mem_hull _ ⟨hj,hji⟩

theorem Rel.erase (hv : Rel a b s S v) (h : Computes a b c s S) (hvi : v i ≠ 0) :
    ∃ c' : I → M K, Computes a b c' (s \ {i}) S := by
  let c' := fun j => c j - (v j / v i) • c i
  refine ⟨c',?_⟩
  intro X hx Y Z
  rw [h hx Y Z]
  have he : ∀ j, trace (a j*X)*trace (b j*Y)*trace (c' j*Z) =
      trace (a j*X)*trace (b j*Y)*trace (c j*Z) -
      trace (a j*X)*trace (b j*Y)*v j*(trace (c i*Z) / v i) := by
    intro j
    rw [show c' j = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul]
    ring
  symm
  trans ∑ j ∈ s.toFinset, trace (a j*X)*trace (b j*Y)*trace (c' j*Z)
  · apply sum_subset (idx_sub Set.sdiff_subset)
    intro j hj hn
    have hj' : j = i := by_contra fun hne => hn (idx_in ⟨Set.mem_toFinset.mp hj,hne⟩)
    subst j
    simp [c',div_self hvi]
  simp_rw [he]
  rw [sum_sub_distrib,← sum_mul,hv hx Y,zero_mul,sub_zero]

theorem irreducible {n : ℕ} (hc : Cost I S n) (h : Computes a b c s S)
    (hr : S ≤ byRows Q) (ha : s ⊆ active a S)
    (he : s.ncard + 3 * finrank K Q ≤ n + width b s)
    (hv : Rel a b s S v) (hi : i ∈ s) : v i = 0 := by
  by_contra hvi
  obtain ⟨c',ht⟩ := hv.erase h hvi
  have hh := hc.input ht hr
  rw [width,hv.keep (ha hi) hi hvi] at hh
  have := delete_size hi
  unfold width at he
  omega

namespace Seven

theorem vanishing (H : Seven a b c u s P Q) (hv : Rel a b s (rectangle P Q) v)
    (hi : i ∈ s) (hci : c i ∉ byCols P) (hvi : v i = 0) (hj : j ∈ s) : v j = 0 := by
  by_cases hji : j = i
  · rwa [hji]
  have hl := cols_sends (show rectangle P Q ≤ byCols P from inf_le_left)
  obtain ⟨Z,hz,hiZ⟩ := separator hci
  refine irreducible (square_lb I H.left H.right) (H.short.move hl hz hiZ)
    inf_le_right (Set.sdiff_subset.trans H.scope.ge) ?_ ?_ ⟨hj,hji⟩
  · have hh := H.short.other_hull hl hi (H.scope.ge hi) hci
    rw [width,hh,← width,H.right]
    have := H.b_dim
    have := delete_size hi
    omega
  intro X hx Y
  rw [← hv hx Y]
  exact sum_subset (idx_sub Set.sdiff_subset) fun k hk hkn => by
    have he : k = i := by_contra fun hne => hkn (idx_in ⟨Set.mem_toFinset.mp hk,hne⟩)
    rw [he,hvi,mul_zero]

end Seven

omit [Fintype I] in
theorem cross_read (hi : i ∈ active a S) (hj : j ∈ cell a S i)
    (hx : X ∈ S) (hy : Y ∈ S) :
    trace (a j*X) * trace (a i*Y) = trace (a i*X) * trace (a j*Y) := by
  obtain ⟨d,hd⟩ := cell_ratio hi hj
  have hh (Z) (hz : Z ∈ S) : trace (a i * Z) = d * trace (a j * Z) := by
    have h := hd Z hz
    rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at h
    exact sub_eq_zero.mp h
  rw [hh _ hx,hh _ hy]
  ring

theorem cross_rel (hs : s ⊆ t) (ha : i ∈ active a S)
    (hx : X ∈ S) (hxi : i ∈ seen a X)
    (h : ∀ Y : M K, ∑ j ∈ t.toFinset, trace (b j * Y) * v j = 0)
    (hv : ∀ j ∈ t, v j ≠ 0 → j ∈ s ∧ j ∈ cell a S i) :
    Rel a b s S (fun j => v j / trace (a j*X)) := by
  intro W hw Y
  rw [sum_subset (idx_sub hs)]
  · rw [← mul_zero (trace (a i*W)/trace (a i*X)),← h Y,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hjv : v j = 0
    · simp [hjv]
    have hjc := (hv j (Set.mem_toFinset.mp hj) hjv).2
    have hv' : trace (a j*X) ≠ 0 := cell_seen hx hxi hjc
    have hxi' : trace (a i*X) ≠ 0 := hxi
    have he := cross_read ha hjc hw hx
    field_simp
    linear_combination trace (b j*Y) * he
  intro j hj hjn
  have hjv : v j = 0 := by_contra fun h0 => hjn (idx_in (hv j (Set.mem_toFinset.mp hj) h0).1)
  simp [hjv]

end

theorem swap_sum {v : I → K}
    (h : ∀ Y : M K, ∑ i ∈ s.toFinset, trace (a i*X)*trace (b i*Y)*v i = 0) :
    ∀ Y : M K, ∑ i ∈ s.toFinset, trace (b i*Y)*(trace (a i*X)*v i) = 0 := by
  intro Y
  rw [← h Y]
  apply sum_congr rfl
  intro i _
  ring

namespace Seven

theorem escape (H : Seven a b c u s P Q) (hi : i ∈ s) :
    ∃ k ∈ s \ cell a (rectangle P Q) i, c k ∉ byCols P := by
  let w := s ∩ active c (perp (byCols P))
  have hs : 4 ≤ w.ncard := by have := H.cutSquare.many;have := H.c_full.1;unfold w;omega
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero
    (show w.ncard ≠ 0 from by omega)
  have hc : c k ∉ byCols P := by
    intro hck
    rw [← perp_perp (byCols P)] at hck
    exact inactive.mpr hck hk.2
  obtain ⟨U,hu,hui⟩ := H.scope.ge hi
  by_contra! hno
  have hh (X) (hx : X ∈ cut a (perp (hull a u)) k) (j) (hj : j ∈ w) :
      trace (a j*X) = 0 := by
    obtain ⟨Z,hz,hzj⟩ := hj.2
    let v := fun l => trace (a l * X)*trace (c l * Z)
    have hv (l) (hl : l ∈ uᶜ) (hlv : v l ≠ 0) : l ∈ s ∧ l ∈ cell a (rectangle P Q) i := by
      have hl' : l ∈ seen c Z := (mul_ne_zero_iff.mp hlv).2
      have hh := (H.cutSquare.extras_active (seen_active c hz hl')).resolve_right hl
      exact ⟨hh,by_contra fun hn => hl' (mem_perp'.mp hz _ (hno l ⟨hh,hn⟩))⟩
    have hv' := cross_rel (v := v) (b := b) H.subset (H.scope.ge hi) hu hui
      (swap_sum (output_rel H.long (cols_sends H.block) hz hx.1)) hv
    have hh := H.vanishing hv' hk.1 hc (by
      simp only [v,show trace (a k*X) = 0 from hx.2,zero_mul,zero_div]) hj.1
    by_contra hn
    have hvj : v j ≠ 0 := mul_ne_zero hn hzj
    exact div_ne_zero hvj (cell_seen hu hui (hv j (H.subset hj.1) hvj).2) hh
  have he : active a (cut a (perp (hull a u)) k) ⊆ uᶜ \ w := by
    rintro j ⟨X,hx,hxj⟩
    exact ⟨H.full.le (seen_active a hx.1 hxj),fun hj => hxj (hh X hx j hj)⟩
  have hd := dim_cut a _ (H.full.ge (H.subset hk.1))
  have := H.dim
  have := H.formula.four_support H.count H.left (cut_le.trans H.block)
    (by unfold cut;omega) he
  have := Set.ncard_sdiff_add_ncard_of_subset
    (show w ⊆ uᶜ from Set.inter_subset_left.trans H.subset)
  have := H.outer
  omega

end Seven

omit [Fintype I] in
theorem rows_zero (hx : X ∈ byRows Q) (hy : Y ∈ byCols (normal Q)) :
    X * Y = 0 := by
  ext i j
  exact congrFun (normal_test.mp hy _ (hx i)) j

theorem read_cost (h : Gives a b c s X) (hx : X ∈ byRows Q) (ht : t ⊆ s)
    (ht' : t ⊆ seen a X)
    (hl : ∀ Y ∈ byCols (normal Q), ∃ V ∈ byCols (normal Q), seen b V ∩ s ⊆ t ∧
      ∀ j ∈ t, trace (b j * V) = trace (b j * Y)) :
    readWidth b (byCols (normal Q)) t + width c t ≤ t.ncard := by
  have hf : ∀ i : t, words a t X i ≠ 0 := fun i => ht' i.property
  rw [← read_top,readWidth,readWidth,← dim_inj ((⊤ : Family K).map (words c t)) _
    (scale_inj hf),← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,hy,rfl⟩ _ ⟨_,⟨Z,_,rfl⟩,rfl⟩
  obtain ⟨V,hV,hv,he⟩ := hl Y hy
  have hh : words b t Y = words b t V := funext fun i => (he i i.property).symm
  rw [hh]
  change words b t V ⬝ᵥ (words a t X * words c t Z) = 0
  trans trace (X * V * Z)
  · rw [h,dotProduct]
    trans ∑ i ∈ t.toFinset, trace (a i*X)*trace (b i*V)*trace (c i*Z)
    · rw [sum_subtype (p := (· ∈ t)) t.toFinset (fun i => Set.mem_toFinset)
        (fun i => trace (a i * X) * trace (b i * V) * trace (c i * Z))]
      apply sum_congr rfl
      intro i _
      change trace (b i * V) * (trace (a i * X) * trace (c i * Z)) = _
      ring
    apply sum_subset (idx_sub ht)
    intro i hi hin
    have hz : trace (b i*V) = 0 := by_contra fun hn =>
      hin (idx_in (hv ⟨hn,Set.mem_toFinset.mp hi⟩))
    rw [hz,mul_zero,zero_mul]
  rw [rows_zero hx hV,Matrix.zero_mul,trace_zero]

omit [Fintype I] in
theorem read_extra (a : I → M K) (S : Family K) (s : Set I) :
    readWidth a (perp S) s + finrank K (hull a s ⊓ S : Family K) = width a s := by
  have he : perp (hull a s ⊔ S) = perp S ⊓ perp (hull a s) := by
    refine le_antisymm (le_inf (perp_anti le_sup_right) (perp_anti le_sup_left)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_right) (le_perp.mp inf_le_left))
  have hr := read_sum a (perp S) s
  rw [← he] at hr
  have := perp_dim (hull a s ⊔ S)
  have := perp_dim S
  have := finrank_sup_add_finrank_inf_eq (hull a s) S
  unfold width
  omega

/-- All the hidden first inputs to the square can be read in the
extra dimension as one common ruling on the output side. -/
def Special (a : I → M K) (u : Set I) (Q L : Lines K) :=
  finrank K L = 1 ∧ ∃ X ∈ perp (hull a u),
    byCols L ≤ (byCols (normal Q)).map (LinearMap.mulLeft K X)

theorem supported_output (h : Formula a b c) (he : seen a X ∩ seen b Y ⊆ t) :
    X * Y ∈ hull c t := by
  rw [h.output]
  refine sum_mem fun i _ => ?_
  by_cases hx : trace (a i*X) = 0
  · rw [hx,zero_mul,zero_smul];exact zero_mem _
  by_cases hy : trace (b i*Y) = 0
  · rw [hy,mul_zero,zero_smul];exact zero_mem _
  exact smul_mem _ _ (mem_hull c (he ⟨hx,hy⟩))

end

end Lemmata.MatmulRank23.Ternary.Panel

namespace Lemmata.MatmulRank23.Ternary.Five.SquareCut

open Panel Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I} {i j k : I}

theorem cell_cost (H : SquareCut a b c u s P Q) (hi : i ∈ s) :
    readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i)
      + width c (cell a (rectangle P Q) i) ≤ (cell a (rectangle P Q) i).ncard := by
  obtain ⟨X,hx,hxi⟩ := H.scope.ge hi
  exact read_cost (H.short hx) hx.2 (cell_sub_active.trans H.scope.le)
    (cell_seen hx hxi) (fun _ hY => H.piece hY i)

theorem special (H : SquareCut a b c u s P Q) :
    ∃ L ≤ P, Special a u Q L := by
  obtain ⟨d,hd0,hd⟩ := line_shape (normal_line H.right)
  obtain ⟨X,hx,hx'⟩ : ∃ X ∈ perp (hull a u), X *ᵥ d ≠ 0 := by
    by_contra! hno
    have hl : perp (hull a u) ≤ rectangle P Q := by
      refine le_inf H.block ?_
      rw [← normal_normal Q,hd]
      intro Y hy i y hY
      obtain ⟨t,rfl⟩ := mem_span_singleton.mp hY
      rw [dotProduct_smul,show Y i ⬝ᵥ d = 0 from congrFun (hno Y hy) i,smul_zero]
    have := finrank_mono hl
    rw [H.dim,rect_dim H.left,H.right] at this
    omega
  have hxP := cPart_le.mpr (H.block hx)
  refine ⟨K ∙ (X *ᵥ d), (span_singleton_le_iff_mem _ _).mpr (hxP ?_),
    finrank_span_singleton hx',X,hx,cols_ray.mpr ?_⟩
  · exact ⟨d,rfl⟩
  intro f
  refine ⟨dy d f,?_,?_⟩
  · rw [hd];exact dy_cols (mem_span_singleton_self _) _
  change X * vecMulVec d f = vecMulVec (X *ᵥ d) f
  exact mul_vecMulVec X d f

theorem savings (H : SquareCut a b c u s P Q) (hl : Special a u Q L)
    (ht : ∀ Y ∈ byCols (normal Q), ∃ V ∈ byCols (normal Q), seen b V ∩ uᶜ ⊆ t ∧
      ∀ j ∈ t, trace (b j * V) = trace (b j * Y)) :
    readWidth b (byCols (normal Q)) t + readWidth c (perp (byCols L)) t ≤ width c t := by
  let T := byCols (normal Q)
  let F := T ⊓ perp (hull b (uᶜ \ t))
  obtain ⟨hd,X,hx,hxl⟩ := hl
  let f := LinearMap.mulLeft K X
  have he : byCols L = T.map f := Submodule.eq_of_le_of_finrank_le hxl
    ((Submodule.finrank_map_le f T).trans (by
      unfold T;rw [cols_dim,cols_dim,hd,normal_line H.right]))
  have hk : finrank K (T ⊓ f.ker : Family K) = 0 := by
    have hh := dim_map f T
    rw [← he,cols_dim,hd,show finrank K T = 3 from by
      unfold T;rw [cols_dim,normal_line H.right]] at hh
    omega
  have hm : finrank K (F.map f) = finrank K F := by
    have := finrank_mono (inf_le_inf (inf_le_left (a := T) (b := perp (hull b (uᶜ \ t))))
      (le_refl f.ker))
    have := dim_map f F
    unfold F at *
    omega
  have hf : F.map f ≤ hull c t ⊓ byCols L := by
    rw [he]
    refine le_inf ?_ (map_mono inf_le_left)
    rintro _ ⟨Y,hY,rfl⟩
    refine supported_output H.formula (X := X) (Y := Y) ?_
    intro j hj
    exact by_contra fun hn =>
      hj.2 (mem_perp_hull.mp hY.2 _ ⟨H.full.le (seen_active a hx hj.1),hn⟩)
  have hc : T.map (words b t) ≤ F.map (words b t) := by
    rintro _ ⟨Y,hY,rfl⟩
    obtain ⟨V,hV,hv,hv'⟩ := ht Y hY
    refine ⟨V,⟨hV,mem_perp_hull.mpr ?_⟩,funext fun j => hv' j j.property⟩
    intro j hj
    exact by_contra fun hn => hj.2 (hv ⟨hn,hj.1⟩)
  have hr : readWidth b (byCols (normal Q)) t ≤ finrank K (F.map f) :=
    (finrank_mono hc).trans ((Submodule.finrank_map_le _ _).trans hm.ge)
  have := finrank_mono hf
  have := read_extra c (byCols L) t
  omega

end

end Lemmata.MatmulRank23.Ternary.Five.SquareCut

namespace Lemmata.MatmulRank23.Ternary.Panel

open Five Hyper Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {P Q L : Lines K} {S T : Family K} {p q r x y z : V K} {s t u : Set I} {i j k : I}

namespace Seven

theorem cell_size (H : Seven a b c u s P Q) (hi : i ∈ s) :
    (cell a (rectangle P Q) i).ncard ≤
      2 + readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) := by
  let G := cell a (rectangle P Q) i
  obtain ⟨hz,hg⟩ := H.cutSquare.cell_outside hi
  change G.ncard + width c (s \ G) + 6 ≤ _ + readWidth b _ G at hg
  have hw : 7 ≤ width c (s \ G) := by
    obtain ⟨j,hj,hcj⟩ := H.escape hi
    by_contra! hsmall
    have hl := (Submodule.eq_of_le_of_finrank_le hz (by
      rw [cols_dim,H.left];exact Nat.le_of_lt_succ hsmall)).ge
    exact hcj (hl (mem_hull c hj))
  have := H.outer
  change G.ncard ≤ 2 + readWidth b _ G
  omega

theorem cell_width (H : Seven a b c u s P Q) (hi : i ∈ s) :
    width c (cell a (rectangle P Q) i) ≤ 2 :=
  by have := H.cutSquare.cell_cost hi;have := H.cell_size hi;omega

end Seven

namespace Seven

theorem reads (H : Seven a b c u s P Q) :
    readWidth b (byCols (normal Q)) s + 12 = s.ncard ∧
    readWidth b (byCols (normal Q)) uᶜ = 3 := by
  have := H.b_dim
  have := ruling_read H.right H.square.rows
  have := ruling_read H.right (H.square.rows.trans (hull_mono b H.subset))
  have := H.b_full
  omega

theorem cell_loss (H : Seven a b c u s P Q) (hl : Special a u Q L) (hi : i ∈ s) :
    readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i)
      + readWidth c (perp (byCols L)) (cell a (rectangle P Q) i) ≤ 2 :=
  (H.cutSquare.savings hl (fun _ hY => H.cutSquare.full_piece hY i)).trans (H.cell_width hi)

theorem special_only (H : Seven a b c u s P Q) (hl : Special a u Q L) :
    readWidth c (perp (byCols L)) (uᶜ \ s) = 0 := by
  have hh := H.cutSquare.savings (t := uᶜ \ s) hl fun Y _ => by
    obtain ⟨V,hV,hv,he⟩ := H.cutSquare.correct Y
    exact ⟨V,hV,fun j hj => ⟨hj.2,fun hj' => hj.1 (mem_perp_hull.mp hv j hj')⟩,he⟩
  have h₀ := (read_mono b (byCols (normal Q))
    (show uᶜ ⊆ uᶜ \ s ∪ s from (Set.sdiff_union_of_subset H.subset).ge)).trans (read_union _ _ _ _)
  have := H.reads
  have := width_le c (uᶜ \ s)
  have := Set.ncard_sdiff_add_ncard_of_subset H.subset
  have := H.outer
  omega

end Seven

omit [Fintype I] in
theorem ray_bound (hq : finrank K Q = 1) (hl : S ≤ byRows Q) :
    finrank K S ≤ finrank K (leftDirs S) := by
  have ht : turn S ≤ rectangle Q (leftDirs S) := by
    refine le_inf ?_ ?_
    · rw [← turn_rows];exact flip_subset hl
    rw [← turn_cols];exact flip_subset (left_min.mp le_rfl)
  obtain ⟨q,hq',he⟩ := line_shape hq
  have he' := finrank_mono ht
  rwa [turn_dim,he,ray_rectangle _ hq',dim_inj _ _ (dy_inj hq')] at he'

omit [Fintype I] in
theorem projected_ruling (hl : finrank K L = 1) (hp : finrank K P = 1)
    (hc : byRows P ≤ hull c t) : 2 ≤ readWidth c (perp (byCols L)) t := by
  have he := read_sum c (perp (byCols L)) t
  rw [perp_cols,rows_dim,plane_normal hl] at he
  have hh : byRows (normal L) ⊓ perp (hull c t) ≤ rectangle (normal P) (normal L) :=
    le_inf (inf_le_right.trans (perp_hull_le_cols hc)) inf_le_left
  have hh' := finrank_mono hh
  rw [rect_dim (plane_normal hp),plane_normal hl] at hh'
  rw [perp_cols]
  omega

namespace Seven

theorem interior (H : Seven a b c u s P Q) :
    ∃ U : Lines K, finrank K U = 2 ∧
      perp (hull c uᶜ) = rectangle U (normal P) ∧
      active c (rectangle U (normal P)) = u ∧ hull b u = byCols U := by
  let T := perp (hull c uᶜ)
  have he : finrank K T = 2 := by
    have := dim_perp_hull c uᶜ
    have := H.c_full.2
    unfold T
    omega
  have hf : T ≤ byRows (normal P) :=
    perp_hull_le_rows (H.long.has_plane H.left H.block (by rw [H.dim];decide))
  have hg : active c T = u := by
    have ht : active c T ⊆ u := by unfold T;simpa only [compl_compl] using perp_scope c uᶜ
    exact Set.eq_of_subset_of_ncard_le ht (H.size.le.trans
      (H.formula.cycle.cycle.pencil_seven H.count (normal_line H.left) hf he.ge (.refl _)))
  have ht := H.formula.cycle.cycle.computes hg.le
  let U := leftDirs T
  have hd : finrank K U = 2 := by
    have := ht.left_dim
    have := ray_bound (normal_line H.left) hf
    have := width_le b u
    have := H.size
    unfold U
    omega
  have hh : T = rectangle U (normal P) :=
    Submodule.eq_of_le_of_finrank_le (le_inf (left_min.mp le_rfl) hf)
      (by rw [he,rect_dim hd,normal_line H.left])
  refine ⟨U,hd,hh,hh ▸ hg,?_⟩
  have hc : Cost I T 6 := fun _ _ _ _ h' => by
    have := h'.on_row_ruling (normal_line H.left) hf
    omega
  have hz := hc.joint ht hg.ge (left_min.mp (le_refl U)) hf
  rw [normal_line H.left,hd,H.size] at hz
  have := H.dim
  have := dim_perp_hull a u
  exact (Submodule.eq_of_le_of_finrank_le ht.left_dirs (by
    change width b u ≤  _
    rw [cols_dim,hd];omega)).symm

theorem spread_marks (H : Seven a b c u s P Q) (hl : Special a u Q L) :
    2 ≤ readWidth c (perp (byCols L)) (s ∩ active b (byCols (normal Q))) := by
  obtain ⟨U,hU,_,_,hb⟩ := H.interior
  obtain ⟨d,hd,hd'⟩ := line_shape (normal_line H.right)
  obtain ⟨z,hz,hz'⟩ := line_shape (normal_line hU)
  let Y := dy d z
  have hy : Y ∈ byCols (normal Q) := hd'.symm ▸ dy_cols (mem_span_singleton_self d) z
  have hy' : Y ∈ perp (hull b u) := by
    rw [hb,perp_cols,hz'];exact dy_rows (mem_span_singleton_self z) d
  have ht : seen b Y ⊆ (s ∩ active b (byCols (normal Q))) ∪ (uᶜ \ s) := by
    intro i hi
    by_cases h : i ∈ s
    · exact Or.inl ⟨h,seen_active b hy hi⟩
    exact Or.inr ⟨fun hi' => hi (mem_perp_hull.mp hy' _ hi'),h⟩
  have h' := (H.formula.cycle.gives ht).right_space
  rw [rPart_dy hd] at h'
  have := (projected_ruling hl.1 (finrank_span_singleton hz) h').trans
    (read_union _ _ _ _)
  have := H.special_only hl
  omega

end Seven

theorem extend_basis (hc : hull c t ≤ S) (ht : t ⊆ s)
    (hw : t.ncard = width c t) (hd : finrank K S ≤ s.ncard) :
    ∃ (u : Set I) (c' : I → M K), t ⊆ u ∧ u ⊆ s ∧ Set.EqOn c' c t ∧
      hull c' u = S ∧ u.ncard = finrank K S := by
  induction t using WellFounded.induction
    (measure (fun t : Set I => s.ncard - t.ncard)).wf generalizing c with
  | h t ih =>
    by_cases he : finrank K S ≤ width c t
    · exact ⟨t,c,.refl _,ht,Set.eqOn_refl _ _,Submodule.eq_of_le_of_finrank_le hc he,
        hw.trans (le_antisymm (finrank_mono hc) he)⟩
    obtain ⟨X,hx,hx'⟩ := outside (B := hull c t) (lt_of_not_ge he)
    obtain ⟨i,hi,hi'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show t.ncard < s.ncard from by omega)
    let d := fun j => if j = i then X else c j
    have hc' : hull c t < hull d (insert i t) := by
      refine lt_of_le_of_ne (hull_le.mpr fun j hj => ?_) ?_
      · have : j ≠ i := fun e => hi' (e ▸ hj)
        simpa [d,this] using (mem_hull d (show j ∈ insert i t from Or.inr hj))
      intro h
      apply hx'
      rw [h]
      simpa [d] using (mem_hull d (Set.mem_insert i t))
    have ht' := Set.ncard_insert_of_notMem hi'
    have hh : hull d (insert i t) ≤ S := by
      refine hull_le.mpr fun j hj => ?_
      by_cases h : j = i
      · simpa [d,h] using hx
      simpa [d,h] using (hc (mem_hull c (hj.resolve_left h)))
    have hh' : (insert i t).ncard = width d (insert i t) := by
      have hl : width c t < width d (insert i t) := Submodule.finrank_lt_finrank_of_lt hc'
      have := width_le d (insert i t)
      omega
    obtain ⟨u,c',hu,hu',hv,hw',hd'⟩ := ih (insert i t)
      (show s.ncard - (insert i t).ncard < s.ncard - t.ncard by omega)
      hh (Set.insert_subset hi ht) hh'
    refine ⟨u,c',Set.subset_insert _ _ |>.trans hu,hu',?_,hw',hd'⟩
    intro j hj
    have hji : j ≠ i := fun e => hi' (e ▸ hj)
    exact (hv (Set.mem_insert_of_mem _ hj)).trans (ite_eq_right hji)

theorem any_basis (hd : finrank K S ≤ s.ncard) :
    ∃ (t : Set I) (c' : I → M K), t ⊆ s ∧ hull c' t = S ∧ t.ncard = finrank K S := by
  obtain ⟨t,c',_,ht,_,hc,hcard⟩ := extend_basis (c := fun _ => 0)
    (hull_le.mpr fun _ h => (h : False).elim) (Set.empty_subset s)
    (show (∅ : Set I).ncard = _ from Nat.le_antisymm (by simp) (width_le _ _)) hd
  exact ⟨t,c',ht,hc,hcard⟩

/-- A basis with prescribed numbers of entries on two nested subspaces. -/
structure Adapted (c : I → M K) (t : Set I) (S : Family K) (L P : Lines K) : Prop where
  cover : hull c t = S
  card : t.ncard = finrank K S
  lower : finrank K (S ⊓ byCols L : Family K) ≤ (t ∩ {j | c j ∈ byCols L}).ncard
  upper : finrank K (S ⊓ byCols P : Family K) ≤ (t ∩ {j | c j ∈ byCols P}).ncard

theorem adapted (hl : L ≤ P) (hd : finrank K S ≤ s.ncard) :
    ∃ (t : Set I) (c' : I → M K), t ⊆ s ∧ Adapted c' t S L P := by
  have hl₀ : S ⊓ byCols L ≤ S ⊓ byCols P := inf_le_inf le_rfl (cols_sub hl)
  have hl₁ : S ⊓ byCols P ≤ S := inf_le_left
  obtain ⟨u,f,hu,hu',hw⟩ := any_basis ((finrank_mono (hl₀.trans hl₁)).trans hd)
  obtain ⟨v,g,hv,hv',hg,hg',hg''⟩ := extend_basis
    (hu'.le.trans hl₀) hu (by rw [width,hu',hw]) ((finrank_mono hl₁).trans hd)
  obtain ⟨t,c',ht,ht',hc,hc',hc''⟩ := extend_basis
    (hg'.le.trans hl₁) hv' (by rw [width,hg',hg'']) hd
  refine ⟨t,c',ht',hc',hc'',hw.ge.trans (Set.ncard_mono ?_),
    hg''.ge.trans (Set.ncard_mono ?_)⟩
  · intro j hj
    refine ⟨ht (hv hj),?_⟩
    have hh := hull_le.mp hu'.le j hj
    change c' j ∈ byCols L
    rw [hc (hv hj),hg hj]
    exact hh.2
  intro j hj
  refine ⟨ht hj,?_⟩
  change c' j ∈ byCols P
  rw [hc hj]
  exact (hull_le.mp hg'.le j hj).2

section

variable {d e : I → M K} {v w : Set I}

theorem Adapted.eq_on (H : Adapted d t S L P) (h : Set.EqOn e d t) :
    Adapted e t S L P := by
  have he : hull e t = hull d t := by
    refine le_antisymm (hull_le.mpr fun i hi => ?_) (hull_le.mpr fun i hi => ?_)
    · rw [h hi];exact mem_hull d hi
    rw [← h hi];exact mem_hull e hi
  refine ⟨he.trans H.cover,H.card,H.lower.trans (Set.ncard_mono ?_),
    H.upper.trans (Set.ncard_mono ?_)⟩
  · intro j hj
    exact ⟨hj.1,(show e j ∈ byCols L from (h hj.1).symm ▸ (show d j ∈ byCols L from hj.2))⟩
  intro j hj
  exact ⟨hj.1,(show e j ∈ byCols P from (h hj.1).symm ▸ (show d j ∈ byCols P from hj.2))⟩

/-- Choose and place a basis in every cell simultaneously. -/
theorem Seven.allocate (H : Seven a b c u s P Q) (hl : L ≤ P)
    (hv : v ⊆ s) (hclosed : ∀ i ∈ v, cell a (rectangle P Q) i ⊆ v) :
    ∃ (t : Set I) (d : I → M K), t ⊆ v ∧
      t.ncard + readWidth b (byCols (normal Q)) v ≤ v.ncard ∧
      ∀ i ∈ v, Adapted d (t ∩ cell a (rectangle P Q) i)
        (hull c (cell a (rectangle P Q) i)) L P := by
  induction v using WellFounded.induction (measure (fun v : Set I => v.ncard)).wf with
  | h v ih =>
    rcases v.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · exact ⟨∅,c,Set.empty_subset _,by rw [Set.ncard_empty,zero_add];apply read_le,
        fun _ h => (show False from by simp [h0] at h).elim⟩
    let G := cell a (rectangle P Q) i
    have hg : G ⊆ v := hclosed i hi
    have hg₀ : 0 < G.ncard := (Set.ncard_pos (Set.toFinite G)).mpr ⟨i,in_cell (H.scope.ge (hv hi))⟩
    have hc := Set.ncard_sdiff_add_ncard_of_subset hg
    obtain ⟨w,d,hw,hc',hd⟩ := ih (v \ G) (show (v \ G).ncard < v.ncard by omega)
      (Set.sdiff_subset.trans hv) fun j hj k hk =>
        ⟨hclosed _ hj.1 hk,Set.disjoint_left.mp (distinct_cells hj.2).symm hk⟩
    obtain ⟨t,e,ht,he⟩ := adapted hl (width_le c G)
    refine ⟨w ∪ t,fun j => if j ∈ G then e j else d j,
      Set.union_subset (hw.trans Set.sdiff_subset) (ht.trans hg),?_,?_⟩
    · have h₁ := read_union b (byCols (normal Q)) (v \ G) G
      rw [Set.sdiff_union_of_subset hg] at h₁
      have h₂ : readWidth b (byCols (normal Q)) G + width c G ≤ G.ncard :=
        H.cutSquare.cell_cost (hv hi)
      have := Set.ncard_union_le w t
      have : t.ncard = width c G := he.card
      omega
    intro j hj
    by_cases hjG : j ∈ G
    · change j ∈ cell a (rectangle P Q) i at hjG
      have h₁ : (w ∪ t) ∩ cell a (rectangle P Q) j = t := by
        rw [← cell_eq hjG]
        exact Set.Subset.antisymm (fun _ h => h.1.resolve_left fun hw' => (hw hw').2 h.2)
          (fun _ h => ⟨Or.inr h,ht h⟩)
      rw [h₁,← cell_eq hjG]
      exact he.eq_on fun _ hk => ite_eq_left (ht hk)
    have h₁ : (w ∪ t) ∩ cell a (rectangle P Q) j = w ∩ cell a (rectangle P Q) j := by
      exact Set.Subset.antisymm (fun _ h =>
        ⟨h.1.resolve_right (fun hk => Set.disjoint_left.mp (distinct_cells hjG) (ht hk) h.2),h.2⟩)
        (fun _ h => ⟨Or.inl h.1,h.2⟩)
    rw [h₁]
    exact (hd j ⟨hj,hjG⟩).eq_on fun _ hk => ite_eq_right (hw hk.1).2

abbrev portion (s : Set I) := s.toFinset
theorem portion_mem : i ∈ portion s ↔ i ∈ s := Set.mem_toFinset

theorem hull_sum (hc : X ∈ hull c s) :
    ∃ f : I → K, X = ∑ i ∈ s.toFinset, f i • c i := by
  rw [← sum_image] at hc
  obtain ⟨f,rfl⟩ := hc
  refine ⟨fun i => if h : i ∈ s then f ⟨i,h⟩ else 0,?_⟩
  rw [sum_subtype (F := inferInstanceAs (Fintype s)) (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => (if h : i ∈ s then f ⟨i,h⟩ else 0) • c i)]
  simp [Fintype.linearCombination_apply,onSet]

theorem produce (hi : i ∈ active a S) (hc : c i ∈ hull d (t ∩ cell a S i)) :
    ∃ f : I → K, (∀ j, f j ≠ 0 → j ∈ cell a S i) ∧
      ∀ X ∈ S, ∀ Z : M K,
      trace (a i*X)*trace (c i*Z) =
        ∑ j ∈ t.toFinset, trace (a j*X)*f j*trace (d j*Z) := by
  obtain ⟨g,hg⟩ := hull_sum hc
  have hh (j : I) : ∃ t : K, j ∈ cell a S i →
      ∀ X ∈ S, trace (a i*X) = trace (a j*X)*t := by
    by_cases hj : j ∈ cell a S i
    · obtain ⟨r,hr⟩ := cell_ratio hi hj
      refine ⟨r,fun _ X hx => ?_⟩
      have := hr X hx
      rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul] at this
      rw [sub_eq_zero.mp this,mul_comm]
    exact ⟨0,fun h => (hj h).elim⟩
  choose r hr using hh
  let f := fun j => if j ∈ cell a S i then r j * g j else 0
  refine ⟨f,fun j hn => by_contra fun h => hn (ite_eq_right h),?_⟩
  intro X hx Z
  trans ∑ j ∈ portion (t ∩ cell a S i), trace (a j*X)*f j*trace (d j*Z)
  · rw [hg,Matrix.sum_mul,trace_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := (portion_mem.mp hj).2
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,hr j hj' X hx,show f j = _ from ite_eq_left hj']
    ring
  apply sum_subset (idx_sub (Set.inter_subset_left (s := t)))
  intro j hj hn
  have h : j ∉ cell a S i := fun hj' => hn (idx_in ⟨Set.mem_toFinset.mp hj,hj'⟩)
  simp [f,h]

/-- Equality of contributions for every union of cells. -/
def Replaces (a b c d e : I → M K) (s t : Set I) (S : Family K) :=
  ∀ v : Set I, (∀ i ∈ s, ∀ j ∈ cell a S i, i ∈ v ↔ j ∈ v) →
  ∀ X ∈ S, ∀ Y Z : M K,
    (∑ i ∈ portion (s ∩ v), trace (a i*X)*trace (b i*Y)*trace (c i*Z)) =
    ∑ i ∈ portion (t ∩ v), trace (a i*X)*trace (d i*Y)*trace (e i*Z)

theorem Replaces.computes (H : Replaces a b c d e s t S) (h : Computes a b c s S) :
    Computes a d e t S := by
  intro X hx Y Z
  rw [h hx Y Z]
  simpa only [Set.inter_univ] using H Set.univ (by simp) X hx Y Z

theorem replacement (ha : s ⊆ active a S)
    (hc : ∀ i ∈ s, c i ∈ hull e (t ∩ cell a S i)) :
    ∃ d : I → M K, Replaces a b c d e s t S ∧
      ∀ j, d j ∈ hull b (s ∩ cell a S j) := by
  have hh (i : I) : ∃ f : I → K, i ∈ s → (∀ j, f j ≠ 0 → j ∈ cell a S i) ∧
      ∀ X ∈ S, ∀ Z : M K, trace (a i*X)*trace (c i*Z) =
        ∑ j ∈ t.toFinset, trace (a j*X)*f j*trace (e j*Z) := by
    by_cases hi : i ∈ s
    · obtain ⟨f,hf⟩ := produce (ha hi) (hc i hi)
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using hh
  let d := fun j => ∑ i ∈ s.toFinset, f i j • b i
  refine ⟨d,?_,?_⟩
  · intro v hv X hx Y Z
    let F (i j : I) := trace (a j*X)*(f i j * trace (b i*Y))*trace (e j*Z)
    trans ∑ i ∈ portion (s ∩ v), ∑ j ∈ portion (t ∩ v), F i j
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi,hiv⟩ := portion_mem.mp hi
      rw [mul_right_comm, (hf i hi).2 _ hx,Finset.sum_mul]
      symm
      trans ∑ j ∈ t.toFinset, F i j
      · apply sum_subset (idx_sub (Set.inter_subset_left (s := t)))
        intro j hj hjn
        have h0 : f i j = 0 := by_contra fun h => hjn (idx_in
          ⟨Set.mem_toFinset.mp hj,(hv _ hi _ ((hf i hi).1 j h)).mp hiv⟩)
        simp [F,h0]
      apply sum_congr rfl
      intro j _
      unfold F
      ring
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    trans ∑ i ∈ s.toFinset, F i j
    · apply sum_subset (idx_sub (Set.inter_subset_left (s := s)))
      intro i hi hin
      have hi' := Set.mem_toFinset.mp hi
      have h0 : f i j = 0 := by_contra fun h => hin (idx_in
        ⟨hi',(hv _ hi' _ ((hf i hi').1 j h)).mpr (portion_mem.mp hj).2⟩)
      simp [F,h0]
    unfold d
    rw [Matrix.sum_mul,trace_sum,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul]
  intro j
  refine sum_mem fun i hi => ?_
  by_cases h : f i j = 0
  · rw [h,zero_smul];exact zero_mem _
  have hi' := Set.mem_toFinset.mp hi
  exact smul_mem _ _ (mem_hull b ⟨hi',(cell_eq ((hf i hi').1 j h)).le (in_cell (ha hi'))⟩)

/-- The two retained label lists after taking a basis on each square cell.
Here d is physical, e spans the old seven-space, and t has size twelve. -/
structure Collected (a b c d e : I → M K) (u s t : Set I) (P Q L : Lines K) : Prop where
  outer : Seven a b c u s P Q
  line : L ≤ P
  special : Special a u Q L
  sub : t ⊆ s
  localBasis : ∀ i ∈ s, Adapted e (t ∩ cell a (rectangle P Q) i)
      (hull c (cell a (rectangle P Q) i)) L P
  localInputs : ∀ j, d j ∈ hull b (s ∩ cell a (rectangle P Q) j)
  replaces : Replaces a b c d e s t (rectangle P Q)
  count : t.ncard = 12
  rows : hull d t = byRows Q
  same : hull e t = hull c s

theorem Seven.collect (H : Seven a b c u s P Q) :
    ∃ (d e : I → M K) (t : Set I) (L : Lines K), Collected a b c d e u s t P Q L := by
  obtain ⟨L,hL,hL'⟩ := H.cutSquare.special
  obtain ⟨t,e,ht,ht',he⟩ := H.allocate hL (Set.Subset.refl _)
    (fun _ _ => cell_sub_active.trans H.scope.le)
  have hc : ∀ i ∈ s, c i ∈ hull e (t ∩ cell a (rectangle P Q) i) := by
    intro i hi
    rw [(he i hi).cover]
    exact mem_hull c (in_cell (H.scope.ge hi))
  obtain ⟨d,hd,hd'⟩ := replacement H.scope.ge hc
  have ha := hd.computes H.short
  have hv : hull e t = hull c s := by
    refine le_antisymm (hull_le.mpr fun j hj => ?_) (hull_le.mpr fun i hi => ?_)
    · have hje := mem_hull e (show j ∈ t ∩ cell a (rectangle P Q) j from
        ⟨hj,in_cell (H.scope.ge (ht hj))⟩)
      rw [(he j (ht hj)).cover] at hje
      exact hull_mono c (cell_sub_active.trans H.scope.le) hje
    exact hull_mono e Set.inter_subset_left (hc i hi)
  have hr := square_right H.left H.right ha le_rfl (by rw [rect_dim H.left,H.right];decide)
  have hw : 6 ≤ width d t := by
    have := finrank_mono hr
    rwa [rows_dim,H.right] at this
  have hh := (square_lb I H.left H.right).joint ha (ht.trans H.scope.ge)
    inf_le_left inf_le_right
  have hw' : width e t = 7 := by rw [width,hv];exact H.c_full.1
  rw [H.left,H.right] at hh
  have := H.reads
  exact ⟨d,e,t,L,H,hL,hL',ht,he,hd',hd,by omega,
    (Submodule.eq_of_le_of_finrank_le hr (by
      change width d t ≤ _;rw [rows_dim,H.right];omega)).symm,hv⟩

namespace Collected

theorem computes (D : Collected a b c d e u s t P Q L) :
    Computes a d e t (rectangle P Q) := D.replaces.computes D.outer.short

theorem cols (D : Collected a b c d e u s t P Q L) : byCols P ≤ hull e t :=
  D.same.ge.trans' D.outer.square.cols

theorem left (D : Collected a b c d e u s t P Q L) : width e t = 7 := by
  rw [width,D.same];exact D.outer.c_full.1

theorem right (D : Collected a b c d e u s t P Q L) : width d t = 6 := by
  rw [width,D.rows,rows_dim,D.outer.right]

theorem square (D : Collected a b c d e u s t P Q L) : Square a d e t P Q := by
  refine ⟨D.outer.left,D.outer.right,D.computes,D.sub.trans D.outer.scope.ge,?_⟩
  rw [D.left,D.right,D.count]

end Collected

end

section

variable {d e : I → M K} {v : I → K}

/-- With one excess coordinate on the output side, every product relation
is determined by its coefficient at any label using that coordinate. -/
theorem one_rel (H : Square a b c s P Q) (hc : width c s = 7)
    (hv : Rel a b s (rectangle P Q) v)
    (hi : i ∈ s) (hci : c i ∉ byCols P) (hvi : v i = 0) (hj : j ∈ s) : v j = 0 := by
  by_cases hji : j = i
  · rwa [hji]
  have hl := cols_sends (show rectangle P Q ≤ byCols P from inf_le_left)
  obtain ⟨Z,hz,hiZ⟩ := separator hci
  refine irreducible (square_lb I H.left H.right) (H.computes.move hl hz hiZ)
    inf_le_right (Set.sdiff_subset.trans H.present) ?_ ?_ ⟨hj,hji⟩
  · have hh := H.computes.other_hull hl hi (H.present hi) hci
    rw [width,hh,← width,H.right]
    have := H.count
    have := delete_size hi
    omega
  intro X hx Y
  rw [← hv hx Y]
  exact sum_subset (idx_sub Set.sdiff_subset) fun k hk hkn => by
    have he : k = i := by_contra fun hne => hkn (idx_in ⟨Set.mem_toFinset.mp hk,hne⟩)
    rw [he,hvi,mul_zero]

theorem unused_relation (h : width b t < t.ncard) (ht : t ⊆ s) :
    ∃ v : I → K, (∃ i ∈ t, v i ≠ 0) ∧ (∀ j, v j ≠ 0 → j ∈ t) ∧
      ∀ Y : M K, ∑ j ∈ s.toFinset, trace (b j * Y) * v j = 0 := by
  have hh := (synth b t).finrank_range_add_finrank_ker
  have he : (synth b t).range = hull b t := sum_image b t
  rw [he,finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hh
  unfold width at h
  obtain ⟨w,hw,hw'⟩ := nonzero_of_dim (A := (synth b t).ker) (by omega)
  let v := fun j => if hj : j ∈ t then w ⟨j,hj⟩ else 0
  have hv (j) (hj : j ∈ t) : v j = w ⟨j,hj⟩ := dite_eq_left hj
  have hv' (j) (hj : v j ≠ 0) : j ∈ t := by_contra (fun hn => hj (dite_eq_right hn))
  refine ⟨v,?_,hv',?_⟩
  · by_contra! hno
    exact hw' (funext fun j => (hv _ j.property).symm.trans (hno _ j.property))
  intro Y
  rw [← sum_subset (idx_sub ht) (f := fun j => trace (b j * Y) * v j) ?_]
  · have hz : (∑ j ∈ t.toFinset, v j • b j) = 0 := by
      rw [sum_subtype (F := inferInstanceAs (Fintype t)) (p := (· ∈ t)) t.toFinset
        (fun i => Set.mem_toFinset) (fun j => v j • b j)]
      simp_rw [fun (j : t) => hv j j.property]
      exact hw
    have hz' : trace ((∑ j ∈ t.toFinset, v j • b j) * Y) = 0 := by
      rw [hz,Matrix.zero_mul,trace_zero]
    rw [Matrix.sum_mul,trace_sum] at hz'
    rw [← hz']
    apply sum_congr rfl
    intro j _
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_comm]
  intro j _ hj
  rw [show v j = 0 from by_contra fun hn => hj (idx_in (hv' _ hn)),mul_zero]

theorem independent_cell (H : Square a b c s P Q) (hc : width c s = 7)
    (hi : i ∈ active a (rectangle P Q)) (ht : t ⊆ s)
    (ht' : t ⊆ cell a (rectangle P Q) i)
    (h : ∃ k ∈ s \ t, c k ∉ byCols P) :
    width b t = t.ncard := by
  refine Nat.le_antisymm (width_le _ _) (le_of_not_gt fun hsmall => ?_)
  obtain ⟨v,⟨j,hj,hvj⟩,hv,hv'⟩ := unused_relation hsmall ht
  obtain ⟨k,hk,hck⟩ := h
  obtain ⟨X,hx,hxi⟩ := hi
  have hr := cross_rel (v := v) (b := b) (Set.Subset.refl s) ⟨X,hx,hxi⟩ hx hxi
    hv' (fun l hl hl' => ⟨hl,ht' (hv l hl')⟩)
  have he := one_rel H hc hr hk.1 hck (by
    simp [show v k = 0 from by_contra fun hn => hk.2 (hv _ hn)]) (ht hj)
  exact div_ne_zero hvj (cell_seen hx hxi (ht' hj)) he

end

section

variable {d e : I → M K} {v w : Set I}

theorem Seven.lower_basis (H : Seven a b c u s P Q)
    (he : ∀ i ∈ s, hull e (t ∩ cell a (rectangle P Q) i) = hull c (cell a (rectangle P Q) i)) :
    12 ≤ t.ncard := by
  have hc : ∀ i ∈ s, c i ∈ hull e (t ∩ cell a (rectangle P Q) i) := by
    intro i hi
    rw [he i hi]
    exact mem_hull c (in_cell (H.scope.ge hi))
  obtain ⟨d,hd,_⟩ := replacement H.scope.ge hc
  have hv : hull c s ≤ hull e t :=
    hull_le.mpr fun i hi => hull_mono e Set.inter_subset_left (hc i hi)
  have hc' : width c s ≤ width e t := finrank_mono hv
  have hh := (square_lb I H.left H.right).output (hd.computes H.short)
    (cols_sends inf_le_left)
  rw [cols_dim,H.left] at hh
  have := H.c_full.1
  omega

omit [Fintype I] in
theorem merge_eq (h : Set.EqOn e d t) : hull e t = hull d t := by
  refine le_antisymm (hull_le.mpr fun i hi => ?_) (hull_le.mpr fun i hi => ?_)
  · rw [h hi];exact mem_hull d hi
  rw [← h hi];exact mem_hull e hi

theorem Seven.cell_exact (H : Seven a b c u s P Q) (hi : i ∈ s) :
    width c (cell a (rectangle P Q) i) +
      readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) =
      (cell a (rectangle P Q) i).ncard := by
  let G := cell a (rectangle P Q) i
  have hg : G ⊆ s := cell_sub_active.trans H.scope.le
  obtain ⟨w,d,hw,hc',hd⟩ := H.allocate (le_refl P)
    (show s \ G ⊆ s from Set.sdiff_subset) fun j hj k hk =>
      ⟨H.scope.le hk.1,Set.disjoint_left.mp (distinct_cells hj.2).symm hk⟩
  obtain ⟨t,e,ht,he,hm⟩ := any_basis (width_le c G)
  have hsize : 12 ≤ (w ∪ t).ncard := by
    apply H.lower_basis (e := fun j => if j ∈ G then e j else d j)
    intro j hj
    by_cases hjG : j ∈ G
    · change j ∈ cell a (rectangle P Q) i at hjG
      have h₁ : (w ∪ t) ∩ cell a (rectangle P Q) j = t := by
        rw [← cell_eq hjG]
        exact Set.Subset.antisymm (fun _ h => h.1.resolve_left fun hw' => (hw hw').2 h.2)
          (fun _ h => ⟨Or.inr h,ht h⟩)
      rw [h₁,← cell_eq hjG]
      exact (merge_eq (d := e) (t := t) (fun _ hk => ite_eq_left (ht hk))).trans he
    have h₁ : (w ∪ t) ∩ cell a (rectangle P Q) j = w ∩ cell a (rectangle P Q) j := by
      exact Set.Subset.antisymm (fun _ h =>
        ⟨h.1.resolve_right (fun hk => Set.disjoint_left.mp (distinct_cells hjG) (ht hk) h.2),h.2⟩)
        (fun _ h => ⟨Or.inl h.1,h.2⟩)
    rw [h₁]
    exact ((hd j ⟨hj,hjG⟩).eq_on fun _ hk => ite_eq_right (hw hk.1).2).cover
  have h₁ := read_union b (byCols (normal Q)) (s \ G) G
  rw [Set.sdiff_union_of_subset hg] at h₁
  have := Set.ncard_sdiff_add_ncard_of_subset hg
  have := Set.ncard_union_le w t
  have := H.reads
  have h₂ : readWidth b (byCols (normal Q)) G + width c G ≤ G.ncard := H.cutSquare.cell_cost hi
  change t.ncard = width c G at hm
  change width c G + readWidth b (byCols (normal Q)) G = G.ncard
  omega

theorem Seven.free (H : Seven a b c u s P Q) (hi : i ∈ s) :
    width b (cell a (rectangle P Q) i) = (cell a (rectangle P Q) i).ncard :=
  independent_cell H.square H.c_full.1 (H.scope.ge hi)
    (cell_sub_active.trans H.scope.le) (Set.Subset.refl _) (H.escape hi)

namespace Collected

theorem escape (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    ∃ k ∈ t \ cell a (rectangle P Q) i, e k ∉ byCols P := by
  obtain ⟨j,hj,hcj⟩ := D.outer.escape hi
  by_contra! hno
  have he : hull e (t ∩ cell a (rectangle P Q) j) ≤ byCols P :=
    hull_le.mpr fun k hk => hno k
      ⟨hk.1,Set.disjoint_left.mp (distinct_cells hj.2).symm hk.2⟩
  rw [(D.localBasis _ hj.1).cover] at he
  exact hcj (he (mem_hull c (in_cell (D.outer.scope.ge hj.1))))

theorem free (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    width d (t ∩ cell a (rectangle P Q) i) = (t ∩ cell a (rectangle P Q) i).ncard := by
  obtain ⟨k,hk,hck⟩ := D.escape hi
  exact independent_cell D.square D.left (D.outer.scope.ge hi)
    Set.inter_subset_left Set.inter_subset_right ⟨k,⟨hk.1,fun h => hk.2 h.2⟩,hck⟩

theorem physical (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    hull d (t ∩ cell a (rectangle P Q) i) =
      hull b (cell a (rectangle P Q) i) ⊓ byRows Q := by
  let G := cell a (rectangle P Q) i
  have hd : hull d (t ∩ G) ≤ hull b G ⊓ byRows Q := by
    refine le_inf (hull_le.mpr ?_) ((hull_mono d Set.inter_subset_left).trans D.rows.le)
    intro j hj
    have hh := D.localInputs j
    rw [← cell_eq hj.2] at hh
    exact hull_mono _ Set.inter_subset_right hh
  apply Submodule.eq_of_le_of_finrank_le hd
  have hf : width d (t ∩ G) = width c G := (D.free hi).trans (D.localBasis _ hi).card
  have hg := read_extra b (byRows Q) G
  rw [perp_rows] at hg
  have he : width c G + readWidth b (byCols (normal Q)) G = G.ncard :=
    D.outer.cell_exact hi
  have hh : width b G = G.ncard := D.outer.free hi
  change finrank K (hull b G ⊓ byRows Q : Family K) ≤ width d (t ∩ G)
  omega

theorem size (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    (t ∩ cell a (rectangle P Q) i).ncard ≤ 2 :=
  (D.localBasis _ hi).card.le.trans (D.outer.cell_width hi)

theorem one_flag (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    (t ∩ cell a (rectangle P Q) i ∩ {j | e j ∉ byCols P}).ncard ≤ 1 := by
  let G := cell a (rectangle P Q) i
  have hh : readWidth c (perp (byCols P)) G ≤ 1 := by
    refine (read_mono c _ (show G ⊆ s from cell_sub_active.trans D.outer.scope.le)).trans ?_
    have he := read_extra c (byCols P) s
    rw [inf_eq_right.mpr D.outer.square.cols,cols_dim,D.outer.left,D.outer.c_full.1] at he
    omega
  have he : t ∩ G ∩ {j | e j ∉ byCols P} = (t ∩ G) \ (t ∩ G ∩ {j | e j ∈ byCols P}) :=
    by ext;simp
  have hc := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_left (s := t ∩ G) (t := {j | e j ∈ byCols P}))
  have hu : finrank K (hull c G ⊓ byCols P : Family K) ≤
      (t ∩ G ∩ {j | e j ∈ byCols P}).ncard := (D.localBasis i hi).upper
  have hw : (t ∩ G).ncard = width c G := (D.localBasis i hi).card
  have := read_extra c (byCols P) G
  rw [he]
  omega

theorem marks (D : Collected a b c d e u s t P Q L) (hi : i ∈ s) :
    readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) ≤
      (t ∩ cell a (rectangle P Q) i ∩ {j | e j ∈ byCols L}).ncard := by
  refine le_trans ?_ (D.localBasis i hi).lower
  have hs := D.outer.cutSquare.savings D.special (fun _ hY => D.outer.cutSquare.full_piece hY i)
  have := read_extra c (byCols L) (cell a (rectangle P Q) i)
  omega

end Collected

/-- The retained labels outside the physical output plane. -/
def flags (e : I → M K) (t : Set I) (P : Lines K) :=
  t ∩ {j | e j ∉ byCols P}

/-- One representative per nondegenerate marked cell, namely the retained
term whose partner is a special vector. -/
def marked (a e : I → M K) (t : Set I) (P Q L : Lines K) :=
  {j ∈ t | e j ∉ byCols L ∧ ∃ k ∈ t ∩ cell a (rectangle P Q) j, e k ∈ byCols L}

omit [Fintype I] in
theorem perp_join (S T : Family K) : perp (S ⊔ T) = perp S ⊓ perp T := by
  refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) ?_
  exact le_perp.mp (sup_le (le_perp.mp inf_le_left) (le_perp.mp inf_le_right))

namespace Collected

theorem flag_sep (D : Collected a b c d e u s t P Q L) (hi : i ∈ flags e t P)
    (hj : j ∈ flags e t P) (h : j ∈ cell a (rectangle P Q) i) : i = j :=
  (Set.ncard_le_one).mp (D.one_flag (D.sub hi.1)) i
    ⟨⟨hi.1,in_cell (D.square.present hi.1)⟩,hi.2⟩ j ⟨⟨hj.1,h⟩,hj.2⟩

theorem mark_cover (D : Collected a b c d e u s t P Q L) :
    hull c (s ∩ active b (byCols (normal Q))) ≤
      hull e (marked a e t P Q L) ⊔ byCols L := by
  refine hull_le.mpr fun i hi => ?_
  have hG := in_cell (D.outer.scope.ge hi.1)
  have he := D.localBasis i hi.1
  have hp : 0 < readWidth b (byCols (normal Q)) (cell a (rectangle P Q) i) := by
    exact Nat.pos_of_ne_zero fun h0 => (read_zero _ _ _).mp h0 hG hi.2
  obtain ⟨k,⟨hk,hk'⟩,hkL⟩ := (Set.ncard_pos).mp (hp.trans_le (D.marks hi.1))
  have hh : hull e (t ∩ cell a (rectangle P Q) i) ≤
      hull e (marked a e t P Q L) ⊔ byCols L := by
    refine hull_le.mpr fun j hj => ?_
    by_cases h : e j ∈ byCols L
    · exact mem_sup_right h
    exact mem_sup_left (mem_hull e ⟨hj.1,h,k,⟨hk,(cell_eq hj.2).le hk'⟩,hkL⟩)
  rw [he.cover] at hh
  exact hh (mem_hull _ hG)

theorem beta (D : Collected a b c d e u s t P Q L) :
    ∃ B : Lines K, finrank K B = 1 ∧ byRows B ≤ perp (hull b u) ∧
      byRows B ≤ hull e (marked a e t P Q L) ⊔ byCols L := by
  obtain ⟨U,hU,_,_,hb⟩ := D.outer.interior
  obtain ⟨x,hx,hx'⟩ := line_shape (normal_line D.outer.right)
  obtain ⟨z,hz,hz'⟩ := line_shape (normal_line hU)
  refine ⟨K ∙ z,finrank_span_singleton hz,?_,?_⟩
  · rw [hb,perp_cols,hz']
  let Y := dy x z
  have hy : Y ∈ byCols (normal Q) := hx'.symm ▸ dy_cols (mem_span_singleton_self x) z
  have hy' : Y ∈ perp (hull b u) := by
    rw [hb,perp_cols,hz'];exact dy_rows (mem_span_singleton_self z) x
  have ht : seen b Y ⊆ (s ∩ active b (byCols (normal Q))) ∪ (uᶜ \ s) := by
    intro i hi
    by_cases h : i ∈ s
    · exact Or.inl ⟨h,seen_active b hy hi⟩
    exact Or.inr ⟨fun hi' => hi (mem_perp_hull.mp hy' _ hi'),h⟩
  have h' := (D.outer.formula.cycle.gives ht).right_space
  rw [rPart_dy hx] at h'
  refine h'.trans (hull_le.mpr fun i hi => ?_)
  rcases hi with hi|hi
  · exact D.mark_cover (mem_hull _ hi)
  have hh := inactive.mp ((read_zero _ _ _).mp (D.outer.special_only D.special) hi)
  rw [perp_perp] at hh
  exact mem_sup_right hh

theorem mark_rank (D : Collected a b c d e u s t P Q L) :
    2 ≤ readWidth e (perp (byCols L)) (marked a e t P Q L) := by
  obtain ⟨B,hB,_,hb⟩ := D.beta
  have he := read_sum e (perp (byCols L)) (marked a e t P Q L)
  rw [inf_comm,← perp_join] at he
  have hh := perp_anti hb
  rw [perp_rows] at hh
  have h' := perp_anti (le_sup_right (a := hull e (marked a e t P Q L)) (b := byCols L))
  rw [perp_cols] at h'
  have hu := finrank_mono (le_inf hh h')
  rw [rect_dim (plane_normal hB),plane_normal D.special.1] at hu
  have := perp_dim (byCols L)
  rw [cols_dim,D.special.1] at this
  omega

end Collected

section

variable {B : Lines K}

namespace Collected

theorem mark_count (D : Collected a b c d e u s t P Q L) :
    2 ≤ (marked a e t P Q L).ncard := D.mark_rank.trans (read_le _ _ _)

theorem active_mark (D : Collected a b c d e u s t P Q L) :
    ∃ i ∈ marked a e t P Q L, i ∈ flags e t P := by
  obtain ⟨B,hB,_,hb⟩ := D.beta
  obtain ⟨r,hr,rfl⟩ := line_shape hB
  obtain ⟨x,_,hx⟩ := outside (A := ⊤) (B := P) (by rw [finrank_top,dimV,D.outer.left];decide)
  by_contra! hno
  have he : hull e (marked a e t P Q L) ≤ byCols P :=
    hull_le.mpr fun i hi => by_contra fun hn => hno i hi ⟨hi.1,hn⟩
  have hh := hb.trans (sup_le he (cols_sub D.line))
  exact hx ((dy_cols_iff hr).mp (hh (dy_rows (mem_span_singleton_self r) x)))

theorem mark_sep (D : Collected a b c d e u s t P Q L) (hi : i ∈ marked a e t P Q L)
    (hj : j ∈ marked a e t P Q L) (h : j ∈ cell a (rectangle P Q) i) : i = j := by
  obtain ⟨k,hk,hk'⟩ := hi.2.2
  by_contra hne
  have hh := D.size (D.sub hi.1)
  have he : 2 < (t ∩ cell a (rectangle P Q) i).ncard := (Set.two_lt_ncard).mpr
    ⟨i,⟨hi.1,in_cell (D.square.present hi.1)⟩,j,⟨hj.1,h⟩,k,hk,hne,
      fun h => hi.2.1 (h.symm ▸ hk'),fun h => hj.2.1 (h.symm ▸ hk')⟩
  omega

theorem special_count (D : Collected a b c d e u s t P Q L) :
    (marked a e t P Q L).ncard ≤ (t ∩ {j | e j ∈ byCols L}).ncard := by
  have hh (i : I) : ∃ k : I, i ∈ marked a e t P Q L →
      k ∈ t ∩ cell a (rectangle P Q) i ∧ e k ∈ byCols L := by
    by_cases hi : i ∈ marked a e t P Q L
    · obtain ⟨k,hk⟩ := hi.2.2;exact ⟨k,fun _ => hk⟩
    exact ⟨i,fun h => (hi h).elim⟩
  choose f hf using hh
  refine Set.ncard_le_ncard_of_injOn f (fun i hi => ⟨(hf i hi).1.1,(hf i hi).2⟩) ?_
  intro i hi j hj he
  apply D.mark_sep hi hj
  rw [cell_eq (hf i hi).1.2,he,← cell_eq (hf j hj).1.2]
  exact in_cell (D.square.present hj.1)

end Collected

end

theorem free_separate (hw : width b t = t.ncard) (hi : i ∈ t) :
    ∃ Y : M K, trace (b i*Y) ≠ 0 :=
  (unit_input b (lt_of_le_of_lt (width_le b (t \ {i})) (by
    rw [hw];have := delete_size hi;omega))) |>.imp fun _ h => h.1

namespace Collected

theorem input_present (D : Collected a b c d e u s t P Q L) (hi : i ∈ t) :
    ∃ Y : M K, trace (d i*Y) ≠ 0 :=
  free_separate (D.free (D.sub hi)) ⟨hi,in_cell (D.square.present hi)⟩

theorem flag_count (D : Collected a b c d e u s t P Q L) :
    3 ≤ (flags e t P).ncard := by
  obtain ⟨i,_,hi⟩ := D.active_mark
  obtain ⟨j,hj,hje⟩ := D.escape (D.sub hi.1)
  have hj' : j ∈ flags e t P := ⟨hj.1,hje⟩
  have hji : j ≠ i := fun h => hj.2 (h.symm ▸ in_cell (D.square.present hi.1))
  have ha : j ∈ active a (cut a (rectangle P Q) i) :=
    by_contra fun hn => hj.2 ⟨D.square.present hj.1,hn⟩
  obtain ⟨X,hx,hxj⟩ := ha
  obtain ⟨Y,hy⟩ := D.input_present hj.1
  obtain ⟨Z,hz,hzj⟩ := separator hje
  by_contra! hsmall
  have hu : flags e t P ⊆ {j,i} := (Set.eq_of_subset_of_ncard_le
    (Set.pair_subset_iff.mpr ⟨hj',hi⟩) (by rw [Set.ncard_pair hji];omega)).ge
  have he := output_rel D.computes (cols_sends inf_le_left) hz hx.1 Y
  rw [sum_eq_single_of_mem j (idx_in hj.1)] at he
  · exact mul_ne_zero (mul_ne_zero hxj hy) hzj he
  intro k hk hkj
  by_cases hk' : e k ∈ byCols P
  · simp only [mem_perp'.mp hz _ hk',mul_zero]
  have hki : k = i := (hu ⟨Set.mem_toFinset.mp hk,hk'⟩).resolve_left hkj
  rw [hki,show trace (a i * X) = 0 from hx.2,zero_mul,zero_mul]

end Collected

end

theorem basis_pivots (a : I → M K) (S : Family K) (s : Set I) :
    ∃ t ⊆ s, t.ncard = readWidth a S s ∧
      S.map (words a t) = ⊤ := by
  let A := { t : Set I | t ⊆ s ∧ readWidth a S t = t.ncard }
  have ha : A.Nonempty := ⟨∅,Set.empty_subset _,Nat.le_antisymm (read_le _ _ _) (by simp)⟩
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := Set.exists_max_image A Set.ncard (Set.toFinite _) ha
  have he : S ⊓ perp (hull a t) ≤ perp (hull a s) := by
    intro X hx
    refine mem_perp_hull.mpr fun i hi => by_contra fun hn => ?_
    have hi' : i ∉ t := fun h => hn (mem_perp_hull.mp hx.2 _ h)
    have hl : S ⊓ perp (hull a (insert i t)) < S ⊓ perp (hull a t) :=
      lt_of_le_not_ge (inf_le_inf le_rfl (perp_anti (hull_mono _ (Set.subset_insert _ _))))
        fun h => hn (mem_perp_hull.mp (h hx).2 i (Set.mem_insert _ _))
    have := Set.ncard_insert_of_notMem hi'
    have hh := Submodule.finrank_lt_finrank_of_lt hl
    have := read_sum a S t
    have := read_sum a S (insert i t)
    have := hm (insert i t) ⟨Set.insert_subset hi ht,
      Nat.le_antisymm (read_le _ _ _) (by omega)⟩
    omega
  have he' := finrank_mono (le_inf (inf_le_left (a := S) (b := perp (hull a t))) he)
  have := read_sum a S s
  have := read_sum a S t
  have := read_mono a S ht
  refine ⟨t,ht,by omega,?_⟩
  have he : S.map (words a t) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard];exact ht')
  exact he

theorem read_pivots (a : I → M K) (S : Family K) (s : Set I) :
    ∃ t ⊆ s, t.ncard = readWidth a S s ∧
      ∀ X, ∃ Y ∈ S, X-Y ∈ perp (hull a t) := by
  obtain ⟨t,ht,ht',he⟩ := basis_pivots a S s
  refine ⟨t,ht,ht',?_⟩
  intro X
  obtain ⟨Y,hy,hy'⟩ := (show words a t X ∈ S.map (words a t) by rw [he];exact mem_top)
  exact ⟨Y,hy,mem_perp_hull.mpr fun i hi => by
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero];exact (congrFun hy' ⟨i,hi⟩).symm⟩

omit [Fintype I] in
theorem read_zero_ruling (hq : finrank K Q = 2)
    (hy : ∀ Y ∈ perp (hull b s), ∀ q ∈ Q, q ᵥ* Y = 0) : 6 ≤ width b s := by
  have hl : perp (hull b s) ≤ byCols (normal Q) := fun _ h => normal_test.mpr (hy _ h)
  have := dim_perp_hull b s
  have he := finrank_mono hl
  rw [cols_dim,normal_line hq] at he
  omega

theorem hold_value (h : Gives a b c t X) (hy : Y ∈ perp (hull b s))
    (hl : ∀ i ∈ t, i ∈ seen a X → c i ∉ S → i ∈ s) : X * Y ∈ S := by
  rw [h.out]
  refine sum_mem fun i hi => ?_
  by_cases hx : trace (a i*X) = 0
  · rw [hx,zero_mul,zero_smul];exact zero_mem _
  by_cases hi' : c i ∈ S
  · exact smul_mem _ _ hi'
  rw [mem_perp_hull.mp hy _ (hl _ (Set.mem_toFinset.mp hi) hx hi'),mul_zero,zero_smul]
  exact zero_mem _

section

variable {d e : I → M K} {v w : Set I}

abbrev off (e : I → M K) (t : Set I) (L : Lines K) :=
  t ∩ {j | e j ∉ byCols L}

namespace Collected

theorem projected (D : Collected a b c d e u s t P Q L)
    (hv : ∀ X ∈ rectangle P Q, ∃ U ∈ rectangle L Q,
      seen a (X-U) ∩ off e t L ⊆ v) : 6 ≤ width d v := by
  refine read_zero_ruling D.outer.right fun Y hy q hq => ?_
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨U,hu,hv'⟩ := hv _ (dy_rect hx hq)
  have he : dy x q-U ∈ rectangle P Q :=
    sub_mem (dy_rect hx hq) ⟨cols_sub D.line hu.1,hu.2⟩
  have hh : (dy x q-U)*Y ∈ byCols L :=
    hold_value (D.computes he) hy fun _ hi ha he => hv' ⟨ha,hi,he⟩
  rw [Matrix.sub_mul] at hh
  have h := add_mem hh (cols_sends inf_le_left hu Y)
  rw [sub_add_cancel,dy,vecMulVec_mul] at h
  exact by_contra fun hn => hx' ((dy_cols_iff hn).mp h)

theorem single_flag (D : Collected a b c d e u s t P Q L)
    (hv : v.ncard = width d v)
    (hx : X ∈ rectangle P Q) (hh : seen a X ∩ off e t L ⊆ v)
    (hi : i ∈ seen a X) (hi' : i ∈ flags e t P) : False := by
  have hL : e i ∉ byCols L := fun h => hi'.2 (cols_sub D.line h)
  have hiv : i ∈ v := hh ⟨hi,hi'.1,hL⟩
  obtain ⟨Y,hy,hy'⟩ := unit_input d (i := i) (s := v)
    ((width_le _ _).trans_lt (by have := delete_size hiv;omega))
  obtain ⟨Z,hz,hzi⟩ := separator hi'.2
  have he := output_rel D.computes (cols_sends inf_le_left) hz hx Y
  rw [sum_eq_single_of_mem i (idx_in hi'.1)] at he
  · exact mul_ne_zero (mul_ne_zero hi hy) hzi he
  intro j hj hji
  by_cases hn : e j ∈ byCols P
  · simp only [mem_perp'.mp hz _ hn,mul_zero]
  by_cases hjx : trace (a j*X) = 0
  · rw [hjx,zero_mul,zero_mul]
  have hjv := hh (show j ∈ seen a X ∩ off e t L from
    ⟨hjx,Set.mem_toFinset.mp hj,fun h => hn (cols_sub D.line h)⟩)
  have hz : trace (d j * Y) = 0 := by_contra fun hn => hji (hy' ⟨hn,hjv⟩)
  rw [hz,mul_zero,zero_mul]

theorem projected_gain (D : Collected a b c d e u s t P Q L)
    (hsmall : (off e t L).ncard ≤ 8) :
    7 + readWidth a (rectangle L Q) (off e t L) ≤ (off e t L).ncard := by
  let V := off e t L
  obtain ⟨w,hw,hc,hv⟩ := read_pivots a (rectangle L Q) V
  have hs : ∀ X ∈ rectangle P Q, ∃ U ∈ rectangle L Q,
      seen a (X-U) ∩ off e t L ⊆ V \ w := by
    intro X _
    obtain ⟨U,hU,hu⟩ := hv X
    exact ⟨U,hU,fun j hj => ⟨hj.2,fun hj' => hj.1 (mem_perp_hull.mp hu j hj')⟩⟩
  have he := D.projected hs
  have := width_le d (V \ w)
  have := Set.ncard_sdiff_add_ncard_of_subset hw
  change 7 + readWidth a (rectangle L Q) V ≤ V.ncard
  by_contra! hsmall'
  have hf : 6 ≤ width d (V \ flags e t P) := by
    refine D.projected ?_
    intro X hx
    obtain ⟨U,hU,hu⟩ := hs X hx
    have hh : X-U ∈ rectangle P Q := sub_mem hx ⟨cols_sub D.line hU.1,hU.2⟩
    exact ⟨U,hU,fun _ hj => ⟨hj.2,fun h => D.single_flag (by omega) hh hu hj.1 h⟩⟩
  have hl : flags e t P ⊆ V := fun _ h => ⟨h.1,fun h' => h.2 (cols_sub D.line h')⟩
  have := Set.ncard_sdiff_add_ncard_of_subset hl
  have := width_le d (V \ flags e t P)
  have := D.flag_count
  change V.ncard ≤ 8 at hsmall
  omega

theorem absent (D : Collected a b c d e u s t P Q L)
    (hi : i ∈ marked a e t P Q L)
    (hj : j ∈ cell a (rectangle P Q) i)
    (hx : X ∈ rectangle P Q) (hx' : X ∈ perp (hull a (off e t L))) :
    j ∉ seen a X := by
  intro h
  have hh : i ∈ cell a (rectangle P Q) j :=
    (cell_eq hj).le (in_cell (D.square.present hi.1))
  exact cell_seen hx h hh (mem_perp_hull.mp hx' _ ⟨hi.1,hi.2.1⟩)

theorem nine (D : Collected a b c d e u s t P Q L) :
    9 ≤ (off e t L).ncard := by
  let V := off e t L
  let G := rectangle L Q ⊓ perp (hull a V)
  have hl : G ≤ rectangle P Q := inf_le_left.trans
    (inf_le_inf (cols_sub D.line) le_rfl)
  let W := t ∩ active a G
  have hw : 3 * finrank K G ≤ W.ncard :=
    ((D.computes.restrict hl).shrink Set.inter_subset_left (.refl _)).on_ruling
      D.special.1 (inf_le_left.trans inf_le_left)
  have he : finrank K (rectangle L Q) = 2 := by
    obtain ⟨x,hx,hx'⟩ := line_shape D.special.1
    rw [hx',ray_rectangle _ hx,dim_inj _ _ (dy_inj hx),D.outer.right]
  have h₀ : readWidth a (rectangle L Q) V + finrank K G = 2 :=
    (read_sum _ _ _).trans he
  have hd : Disjoint V W := by
    refine Set.disjoint_left.mpr ?_
    rintro i hi ⟨_,X,hx,hxi⟩
    exact hxi (mem_perp_hull.mp hx.2 _ hi)
  have hh (i : I) (hi : i ∈ marked a e t P Q L) :
      ∃ k ∈ t \ (V ∪ W), k ∈ cell a (rectangle P Q) i := by
    obtain ⟨k,⟨hk,hk'⟩,hkL⟩ := hi.2.2
    refine ⟨k,⟨hk,?_⟩,hk'⟩
    rintro (h|⟨_,X,hx,hxk⟩)
    · exact h.2 hkL
    exact D.absent hi hk' (hl hx) hx.2 hxk
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard).mp D.mark_count
  obtain ⟨k,hk,hk'⟩ := hh _ hi
  obtain ⟨l,hl',hl''⟩ := hh _ hj
  have hsize : 1 < (t \ (V ∪ W)).ncard :=
    (Set.one_lt_ncard).mpr ⟨k,hk,l,hl',fun h => hij (D.mark_sep hi hj (by
      rw [cell_eq hk',h,← cell_eq hl''];exact in_cell (D.square.present hj.1)))⟩
  have hm := Set.ncard_sdiff_add_ncard_of_subset (show V ∪ W ⊆ t from
    Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  rw [Set.ncard_union_eq hd,D.count] at hm
  by_contra! hsmall
  change V.ncard < 9 at hsmall
  have : 7 + readWidth a (rectangle L Q) V ≤ V.ncard :=
    D.projected_gain (Nat.le_of_lt_succ hsmall)
  omega

theorem special_bound (D : Collected a b c d e u s t P Q L) :
    2 ≤ (t ∩ {j | e j ∈ byCols L}).ncard ∧ (t ∩ {j | e j ∈ byCols L}).ncard ≤ 3 := by
  refine ⟨D.mark_count.trans D.special_count,?_⟩
  have hh := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_left (s := t) (t := {j | e j ∈ byCols L}))
  rw [show t \ (t ∩ {j | e j ∈ byCols L}) = off e t L by ext;simp [off],D.count] at hh
  have := D.nine
  omega

end Collected

theorem isolated_projection (h : Computes a d e t S) (hx : X ∈ S)
    (hz : ∀ Y : M K, trace (X*Y*Z) = 0)
    (hi : i ∈ t) (hxi : i ∈ seen a X) (hzi : i ∈ seen e Z)
    (hs : ∀ j ∈ t, j ∈ seen a X → j ∈ seen e Z → j ≠ i → j ∈ v) :
    d i ∈ hull d v := by
  by_contra hn
  obtain ⟨Y,hy,hyi⟩ := separator hn
  have he := h hx Y Z
  rw [hz,Finset.sum_eq_single_of_mem i (idx_in hi)] at he
  · exact mul_ne_zero (mul_ne_zero hxi hyi) hzi he.symm
  intro j hj hji
  by_cases ha : trace (a j*X) = 0
  · rw [ha,zero_mul,zero_mul]
  by_cases hb : trace (e j*Z) = 0
  · rw [hb,mul_zero]
  rw [mem_perp_hull.mp hy j (hs j (Set.mem_toFinset.mp hj) ha hb hji),mul_zero,zero_mul]

theorem pressure (a d : I → M K) (S : Family K) (s v : Set I)
    (hp : ∀ X ∈ S, ∀ i ∈ v, i ∈ seen a X →
      d i ∈ hull d (s ∪ ((v ∩ seen a X) \ {i}))) :
    width d (s ∪ v) + readWidth a S v ≤ width d s + v.ncard := by
  obtain ⟨w,hw,hm,hq⟩ := basis_pivots a S v
  have he : hull d (s ∪ v) ≤ hull d (s ∪ (v \ w)) := by
    refine hull_le.mpr fun i hi => ?_
    rcases hi with h|h
    · exact mem_hull _ (Or.inl h)
    by_cases hw' : i ∈ w
    · let f := fun j : w => if j.val = i then (1 : K) else 0
      obtain ⟨X,hx,hx'⟩ := (show f ∈ S.map (words a w) by rw [hq];exact mem_top)
      have hh : i ∈ seen a X := by
        have hv : trace (a i * X) = f ⟨i,hw'⟩ := congrFun hx' ⟨i,hw'⟩
        exact fun hn => one_ne_zero ((hv.trans (ite_eq_left rfl)).symm.trans hn)
      refine hull_mono _ ?_ (hp X hx i h hh)
      intro j hj
      apply hj.imp_right
      exact fun he => ⟨he.1.1,fun hjw =>
        he.1.2 ((show trace (a j*X) = f ⟨j,hjw⟩ from congrFun hx' ⟨j,hjw⟩).trans
          (ite_eq_right he.2))⟩
    exact mem_hull _ (Or.inr ⟨h,hw'⟩)
  have := (show width d (s ∪ v) ≤ width d (s ∪ (v \ w)) from finrank_mono he).trans
    (width_union _ _ _)
  have := width_le d (v \ w)
  have := Set.ncard_sdiff_add_ncard_of_subset hw
  omega

end

section

variable {d e : I → M K} {v w f m n l g : Set I}

/-- In a collected square with three special terms:
v are the nine others, w the three specials, f the flags in v, n the
remainder of v. The indices in m are seen on the special row, l is n minus m. -/
structure Three (a b c d e : I → M K) (u s t v w f n m l : Set I) (P Q L : Lines K) : Prop
    extends Collected a b c d e u s t P Q L where
  reduced : off e t L = v
  specials : t \ v = w
  flag : flags e t P = f
  nonflag : v \ f = n
  moving : n ∩ active a (rectangle L Q) = m
  fixed : n \ m = l
  three : w.ncard = 3

namespace Three

theorem subset (D : Three a b c d e u s t v w f n m l P Q L) : v ⊆ t :=
  D.reduced.ge.trans Set.inter_subset_left

theorem sp (D : Three a b c d e u s t v w f n m l P Q L) : w ⊆ t :=
  D.specials.ge.trans Set.sdiff_subset

theorem func (D : Three a b c d e u s t v w f n m l P Q L) : f ⊆ v :=
  fun _ h => D.reduced.le ⟨(D.flag.ge h).1,fun h' => (D.flag.ge h).2 (cols_sub D.line h')⟩

theorem neutral (D : Three a b c d e u s t v w f n m l P Q L) : n ⊆ v :=
  D.nonflag.ge.trans Set.sdiff_subset

theorem live (D : Three a b c d e u s t v w f n m l P Q L) : m ⊆ n :=
  D.moving.ge.trans Set.inter_subset_left

theorem part (D : Three a b c d e u s t v w f n m l P Q L) : v ∪ w = t := by
  rw [← D.specials,Set.union_comm];exact Set.sdiff_union_of_subset D.subset

theorem second (D : Three a b c d e u s t v w f n m l P Q L) : f ∪ n = v := by
  rw [← D.nonflag,Set.union_comm];exact Set.sdiff_union_of_subset D.func

theorem third (D : Three a b c d e u s t v w f n m l P Q L) : m ∪ l = n := by
  rw [← D.fixed,Set.union_comm];exact Set.sdiff_union_of_subset D.live

theorem counts (D : Three a b c d e u s t v w f n m l P Q L) :
    v.ncard = 9 ∧ f.ncard + n.ncard = 9 ∧ m.ncard + l.ncard = n.ncard ∧
    3 ≤ f.ncard := by
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset D.subset
  have h₂ := Set.ncard_sdiff_add_ncard_of_subset D.func
  have h₃ := Set.ncard_sdiff_add_ncard_of_subset D.live
  rw [D.specials,D.three,D.count] at h₁
  rw [D.nonflag] at h₂
  rw [D.fixed] at h₃
  have hh := D.flag_count
  rw [D.flag] at hh
  omega

theorem upper (D : Three a b c d e u s t v w f n m l P Q L) :
    rectangle L Q ≤ rectangle P Q := inf_le_inf (cols_sub D.line) le_rfl

theorem six (D : Three a b c d e u s t v w f n m l P Q L) :
    width d v = 6 := by
  refine Nat.le_antisymm ((width_mono d D.subset).trans D.right.le) (D.projected ?_)
  intro X _
  exact ⟨0,zero_mem _,Set.inter_subset_right.trans D.reduced.le⟩

variable (D : Three a b c d e u s t v w f n m l P Q L)
include D

theorem price_flags {g₁ g₂ : Set I} (h : g₁ ∪ g₂ = f) :
    width d f + readWidth a (rectangle P Q) g₂ ≤ width d g₁ + g₂.ncard := by
  rw [← h]
  apply pressure
  intro X hx i hi ha
  have hh := D.flag.ge (h.le (show i ∈ g₁ ∪ g₂ from Or.inr hi))
  obtain ⟨Z,hz,he⟩ := separator hh.2
  refine isolated_projection D.computes hx
    (fun Y => mem_perp'.mp hz _ (cols_sends inf_le_left hx Y)) hh.1 ha he ?_
  intro j hj hjx hjz hji
  have hjf : j ∈ f := D.flag.le ⟨hj,fun hj' => hjz (mem_perp'.mp hz _ hj')⟩
  exact (h.ge hjf).imp_right fun hj' => ⟨⟨hj',hjx⟩,hji⟩

theorem flag_width :
    width d f + readWidth a (rectangle P Q) f ≤ f.ncard := by
  have he := D.price_flags (Set.empty_union f)
  have := width_le d ∅
  rw [Set.ncard_empty] at this
  omega

theorem two_flags : 2 ≤ readWidth a (rectangle P Q) f := by
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := f)).mp
    (lt_of_lt_of_le (by decide : 1 < 3) D.counts.2.2.2)
  have ha := D.square.present (D.flag.ge hi).1
  have ha' := D.square.present (D.flag.ge hj).1
  have he := dim_cut a _ ha
  have hs : rectangle P Q ⊓ perp (hull a f) < cut a (rectangle P Q) i := by
    refine lt_of_le_not_ge (fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hi⟩) ?_
    intro h
    exact hij (D.flag_sep (D.flag.ge hi) (D.flag.ge hj)
      ⟨ha',fun ⟨_,hx,hh⟩ => hh (mem_perp_hull.mp (h hx).2 j hj)⟩)
  have hh := Submodule.finrank_lt_finrank_of_lt hs
  unfold cut at hh
  have := read_sum a (rectangle P Q) f
  omega

theorem row_mem (hx : X ∈ rectangle L Q) (hi : i ∈ t) (ha : i ∈ seen a X)
    (he : e i ∉ byCols L) : i ∈ f ∪ m := by
  have hv := D.reduced.le ⟨hi,he⟩
  exact (D.second.ge hv).imp_right fun hn => D.moving.le ⟨hn,seen_active _ hx ha⟩

theorem moving_a :
    width d (f ∪ m) + readWidth a (rectangle L Q) m ≤ width d f + m.ncard := by
  apply pressure
  intro X hx i hi ha
  have hh := D.reduced.ge (D.neutral (D.live hi))
  obtain ⟨Z,hz,he⟩ := separator hh.2
  refine isolated_projection D.computes (D.upper hx)
    (fun Y => mem_perp'.mp hz _ (cols_sends inf_le_left hx Y)) hh.1 ha he ?_
  intro j hj hjx hjz hji
  exact (D.row_mem hx hj hjx (fun h => hjz (mem_perp'.mp hz _ h))).imp_right
    fun h => ⟨⟨h,hjx⟩,hji⟩

theorem moving_e :
    width d (f ∪ m) + readWidth e (perp (byCols L)) m ≤ width d f + m.ncard := by
  apply pressure
  intro Z hz i hi he
  obtain ⟨X,hx,ha⟩ := (D.moving.ge hi).2
  refine isolated_projection D.computes (D.upper hx)
    (fun Y => mem_perp'.mp hz _ (cols_sends inf_le_left hx Y))
    (D.subset (D.neutral (D.live hi))) ha he ?_
  intro j hj hjx hjz hji
  exact (D.row_mem hx hj hjx (fun h => hjz (mem_perp'.mp hz _ h))).imp_right
    fun h => ⟨⟨h,hjz⟩,hji⟩

theorem room :
    width d (f ∪ m) + l.ncard ≥ 6 := by
  have hh := D.six.ge
  rw [← D.second,← D.third,← Set.union_assoc] at hh
  exact hh.trans ((width_union _ _ _).trans (Nat.add_le_add_left (width_le _ _) _))

theorem row_six : 6 ≤ width d ((f ∪ m) ∪ w) := by
  obtain ⟨x,hx,hx'⟩ := line_shape D.special.1
  refine read_zero_ruling D.outer.right fun Y hy q hq => ?_
  have hX : dy x q ∈ rectangle L Q := dy_rect (by rw [hx'];exact mem_span_singleton_self _) hq
  have hc : dy x q*Y ∈ (⊥ : Family K) := by
    refine hold_value (D.computes (D.upper hX)) hy ?_
    intro i hi ha _
    rcases D.part.ge hi with h|h
    · exact Or.inl (D.row_mem hX hi ha (D.reduced.ge h).2)
    exact Or.inr h
  rw [mem_bot,dy,vecMulVec_mul] at hc
  exact dy_inj hx (hc.trans (vecMulVec_zero x).symm)

theorem at_least : 3 ≤ width d (f ∪ m) := by
  have := D.row_six.trans (width_union _ _ _)
  have := width_le d w
  have := D.three
  omega

theorem row_dim : finrank K (rectangle L Q) = 2 := by
  obtain ⟨x,hx,hx'⟩ := line_shape D.special.1
  rw [hx',ray_rectangle _ hx,dim_inj _ _ (dy_inj hx),D.outer.right]

theorem row_two : readWidth a (rectangle L Q) (f ∪ m) = 2 := by
  let G := rectangle L Q ⊓ perp (hull a (f ∪ m))
  have hl : G ≤ rectangle P Q := inf_le_left.trans D.upper
  obtain ⟨i,hi,hf⟩ := D.active_mark
  obtain ⟨k,⟨hk,hk'⟩,hkL⟩ := hi.2.2
  have hkw : k ∈ w :=
    D.specials.le ⟨hk,fun hv => (D.reduced.ge hv).2 hkL⟩
  have h : t ∩ active a G ⊆ w \ {k} := by
    rintro j ⟨hj,X,hx,hxj⟩
    refine ⟨(D.part.ge hj).resolve_left (fun hv => hxj (mem_perp_hull.mp hx.2 _
      (D.row_mem hx.1 hj hxj (D.reduced.ge hv).2))),?_⟩
    intro he
    have hh : k ∈ seen a X := (show j = k from he) ▸ hxj
    exact cell_seen (hl hx) hh ((cell_eq hk').le (in_cell (D.square.present hi.1)))
      (mem_perp_hull.mp hx.2 _ (Or.inl (D.flag.le hf)))
  have hh := ((D.computes.restrict hl).shrink (Set.sdiff_subset.trans D.sp) h).on_ruling
    D.special.1 (inf_le_left.trans inf_le_left)
  have := delete_size hkw
  have := D.three
  have h₀ : readWidth a (rectangle L Q) (f ∪ m) + finrank K G = 2 :=
    (read_sum _ _ _).trans D.row_dim
  omega

theorem spare :
    readWidth a (rectangle P Q) f ≤ 3 ∧
    readWidth a (rectangle P Q) f + readWidth a (rectangle L Q) m ≤ 3 ∧
    readWidth a (rectangle P Q) f + readWidth e (perp (byCols L)) m ≤ 3 := by
  have := D.moving_a
  have := D.moving_e
  have := D.flag_width
  have := D.counts
  have := D.room
  omega

theorem live_dim :
    readWidth a (rectangle L Q) m ≤ 1 ∧ readWidth e (perp (byCols L)) m ≤ 1 ∧
    1 ≤ readWidth a (rectangle L Q) f := by
  have := D.spare
  have := D.two_flags
  have := read_union a (rectangle L Q) f m
  have := D.row_two
  omega

end Three

omit [Fintype I] in
theorem read_shorten (a : I → M K) (S : Family K) (hg : g ⊆ f) :
    readWidth a (S ⊓ perp (hull a g)) f + readWidth a S g = readWidth a S f := by
  have he : S ⊓ perp (hull a g) ⊓ perp (hull a f) = S ⊓ perp (hull a f) := by
    rw [inf_assoc,inf_eq_right.mpr (perp_anti (hull_mono a hg))]
  have hh := read_sum a (S ⊓ perp (hull a g)) f
  rw [he] at hh
  have := read_sum a S f
  have := read_sum a S g
  omega

omit [Fintype I] in
theorem read_single (hi : i ∈ active a S) (hi' : i ∈ f)
    (h : readWidth a S f ≤ 1) : f ∩ active a S ⊆ cell a S i := by
  have he : S ⊓ perp (hull a f) = cut a S i := by
    refine Submodule.eq_of_le_of_finrank_le
      (fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hi'⟩) ?_
    have := read_sum a S f
    have := dim_cut a S hi
    unfold cut
    omega
  exact fun _ hj => ⟨hj.2,fun ⟨X,hx,h⟩ => h (mem_perp_hull.mp (he.ge hx).2 _ hj.1)⟩

namespace Three

variable (D : Three a b c d e u s t v w f n m l P Q L)
include D

theorem flag_codim (hg : g ⊆ f) (hn : ∀ i ∈ g, i ∉ active a (rectangle L Q)) :
    readWidth a (rectangle L Q) f + readWidth a (rectangle P Q) g ≤
      readWidth a (rectangle P Q) f := by
  rw [← read_shorten a (rectangle P Q) hg]
  refine Nat.add_le_add_right (read_subspace _ _ (le_inf D.upper ?_)) _
  intro X hx
  exact mem_perp_hull.mpr fun i hi => by_contra fun h => hn i hi (seen_active a hx h)

theorem sparse (hg : g ⊆ f) (hr : readWidth a (rectangle P Q) g ≤ 1) :
    g.ncard ≤ readWidth a (rectangle P Q) g := by
  rcases g.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,Set.ncard_empty];exact Nat.zero_le _
  have ha (j) (hj : j ∈ g) := D.square.present (D.flag.ge (hg hj)).1
  have hp : 0 < readWidth a (rectangle P Q) g :=
    Nat.pos_of_ne_zero fun hn => (read_zero _ _ _).mp hn hi (ha _ hi)
  have he : g ⊆ {i} := by
    intro j hj
    exact (D.flag_sep (D.flag.ge (hg hi)) (D.flag.ge (hg hj))
      (read_single (ha i hi) hi hr ⟨hj,ha _ hj⟩)).symm
  have := Set.ncard_mono he
  rw [Set.ncard_singleton] at this
  omega

theorem flag_move (hm : m = ∅ ∨ readWidth a (rectangle L Q) f = 1)
    (hi : i ∈ f) (ha : i ∈ active a (rectangle L Q)) :
    ∃ X ∈ rectangle L Q, i ∈ seen a X ∧ ∀ j ∈ m, j ∉ seen a X := by
  rcases hm with hm|hf
  · obtain ⟨X,hx,hxi⟩ := ha
    exact ⟨X,hx,hxi,by simp [hm]⟩
  let G := rectangle L Q ⊓ perp (hull a m)
  have hh : ¬ (f ∪ m) ⊆ (active a G)ᶜ := by
    intro h
    have := (read_zero _ _ _).mpr h
    have he := read_shorten a (rectangle L Q) (Set.subset_union_right (s := f) (t := m))
    have := D.live_dim
    have := D.row_two
    unfold G at *
    omega
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hh
  obtain ⟨X,hx,hxj⟩ := not_not.mp (show ¬ j ∉ active a G from hj')
  have hjf : j ∈ f := hj.resolve_right fun h => hxj (mem_perp_hull.mp hx.2 _ h)
  have hji := read_single ha hi hf.le ⟨hjf,seen_active _ hx.1 hxj⟩
  exact ⟨X,hx.1,by_contra fun h => hji.2 ⟨X,⟨hx.1,not_not.mp h⟩,hxj⟩,
    fun k hk h => h (mem_perp_hull.mp hx.2 k hk)⟩

theorem price_moving (hm : m = ∅ ∨ readWidth a (rectangle L Q) f = 1)
    (hg : g = f ∩ active a (rectangle L Q)) :
    width d g + readWidth e (perp (byCols L)) g ≤ g.ncard := by
  suffices hh : width d (∅ ∪ g) + readWidth e (perp (byCols L)) g ≤ width d ∅ + g.ncard by
    have := width_le d ∅
    rw [Set.ncard_empty] at this
    rw [Set.empty_union] at hh
    omega
  apply pressure
  intro Z hz i hi he
  obtain ⟨X,hx,hxi,hxm⟩ := D.flag_move hm (hg.le hi).1 (hg.le hi).2
  refine isolated_projection D.computes (D.upper hx)
    (fun Y => mem_perp'.mp hz _ (cols_sends inf_le_left hx Y))
    (D.flag.ge (hg.le hi).1).1 hxi he ?_
  intro j hj hjx hjz hji
  have hjf := (D.row_mem hx hj hjx (fun h => hjz (mem_perp'.mp hz _ h))).resolve_right
    fun h => hxm j h hjx
  exact Or.inr ⟨⟨hg.ge ⟨hjf,seen_active _ hx hjx⟩,hjz⟩,hji⟩

theorem flag_read (hm : m = ∅ ∨ readWidth a (rectangle L Q) f = 1)
    (hr : readWidth a (rectangle P Q) f ≤ readWidth a (rectangle L Q) f + 1) :
    width d f + readWidth e (perp (byCols L)) f ≤ f.ncard := by
  let G := f ∩ active a (rectangle L Q)
  have hg : G ⊆ f := Set.inter_subset_left
  have hc := D.price_moving hm (g := G) rfl
  have h₀ : readWidth a (rectangle L Q) f + readWidth a (rectangle P Q) (f \ G) ≤
      readWidth a (rectangle P Q) f :=
    D.flag_codim Set.sdiff_subset fun i hi h => hi.2 ⟨hi.1,h⟩
  have := D.sparse (show f \ G ⊆ f from Set.sdiff_subset) (by omega)
  have he : G ∪ (f \ G) = f := by rw [Set.union_comm];exact Set.sdiff_union_of_subset hg
  have := D.price_flags he
  have hh := read_union e (perp (byCols L)) G (f \ G)
  rw [he] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset hg
  have := read_le e (perp (byCols L)) (f \ G)
  omega

theorem on_line (hf : readWidth a (rectangle L Q) f = 1) :
    width d m < m.ncard := by
  have hm := read_shorten a (rectangle L Q) (Set.subset_union_left (s := f) (t := m))
  rw [hf,D.row_two] at hm
  let G := rectangle L Q ⊓ perp (hull a f)
  have hh : ¬ (f ∪ m) ⊆ (active a G)ᶜ := by
    intro h
    have := (read_zero _ _ _).mpr h
    unfold G at *
    omega
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hh
  obtain ⟨X,hx,hxi⟩ := not_not.mp (show ¬ i ∉ active a G from hi')
  have him := hi.resolve_left fun h => hxi (mem_perp_hull.mp hx.2 _ h)
  obtain ⟨Z,hz,he⟩ := separator (D.reduced.ge (D.neutral (D.live him))).2
  have hdi : d i ∈ hull d (m \ {i}) := by
    refine isolated_projection D.computes (D.upper hx.1)
      (fun Y => mem_perp'.mp hz _ (cols_sends inf_le_left hx.1 Y))
      (D.subset (D.neutral (D.live him))) hxi he ?_
    intro j hj hjx hjz hji
    have hv := D.row_mem hx.1 hj hjx (fun h => hjz (mem_perp'.mp hz _ h))
    exact ⟨hv.resolve_left fun h => hjx (mem_perp_hull.mp hx.2 _ h),hji⟩
  have hle : hull d m ≤ hull d (m \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases h : j = i
    · rwa [h]
    exact mem_hull d ⟨hj,h⟩
  exact lt_of_le_of_lt ((finrank_mono hle).trans (width_le _ _)) (by
    have := delete_size him;omega)

end Three

end

section

variable {d e : I → M K} {v w f m n l g : Set I} {A B : Lines K}

abbrev shadow (e : I → M K) (f : Set I) (L : Lines K) (x : V K) :=
  fiber (hull e f ⊔ byCols L) x

omit [Fintype I] in
theorem shadow_join (hx : x ∉ L) :
    finrank K ((shadow e f L x).map (fan x) ⊔ byCols L : Family K) =
      finrank K (shadow e f L x) + finrank K (byCols L) := by
  have hh := finrank_sup_add_finrank_inf_eq ((shadow e f L x).map (fan x)) (byCols L)
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem _)
  rwa [inf_comm,ray_disjoint _ hx,finrank_bot,add_zero,dim_inj _ _ (dy_inj hx0)] at hh

omit [Fintype I] in
theorem shadow_span (e : I → M K) (f : Set I) (L : Lines K) (x : V K) :
    (shadow e f L x).map (fan x) ⊔ byCols L ≤ hull e f ⊔ byCols L :=
  sup_le (map_comap_le _ _) le_sup_right

omit [Fintype I] in
theorem shadow_le (hx : x ∉ L) :
    finrank K (shadow e f L x) ≤ readWidth e (perp (byCols L)) f := by
  have hh := finrank_mono (shadow_span e f L x)
  rw [shadow_join hx] at hh
  have := finrank_sup_add_finrank_inf_eq (hull e f) (byCols L)
  have hg := read_extra e (byCols L) f
  unfold width at hg
  omega

omit [Fintype I] in
theorem shadow_lt (hx : x ∉ L) (hxP : x ∈ P) (hl : L ≤ P)
    (hi : i ∈ f) (he : e i ∉ byCols P) :
    finrank K (shadow e f L x) < readWidth e (perp (byCols L)) f := by
  have hs : (shadow e f L x).map (fan x) ⊔ byCols L ≤ byCols P := by
    refine sup_le ?_ (cols_sub hl)
    rintro _ ⟨z,_,rfl⟩
    exact dy_cols hxP _
  have hh := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (shadow_span e f L x) fun h =>
      he (hs (h (mem_sup_left (mem_hull e hi)))))
  rw [shadow_join hx] at hh
  have := finrank_sup_add_finrank_inf_eq (hull e f) (byCols L)
  have hg := read_extra e (byCols L) f
  unfold width at hg
  omega

def viaRow (q : V K) : M K →ₗ[K] V K where
  toFun := fun Y => q ᵥ* Y
  map_add' _ _ := vecMul_add _ _ _
  map_smul' _ _ := vecMul_smul _ _ _

omit [Fintype I] in
theorem row_measure (d : I → M K) (l : Set I) (hQ : finrank K Q = 2)
    (hq : q ∈ Q) (hq0 : q ≠ 0)
    (ha : ∀ Y ∈ perp (hull d l), q ᵥ* Y ∈ A)
    (hb : ∀ Y ∈ perp (hull d l), q ᵥ* Y = 0 → ∀ r ∈ Q, r ᵥ* Y ∈ B) :
    6 ≤ width d l + finrank K A + finrank K B := by
  obtain ⟨z,hz,hqz⟩ := pair_inside hQ.ge hq hq0
  let S := perp (hull d l)
  let T := S ⊓ (viaRow q).ker
  have h₁ : S.map (viaRow q) ≤ A := by rintro _ ⟨Y,hy,rfl⟩;exact ha Y hy
  have h₂ : T.map (viaRow z) ≤ B := by rintro _ ⟨Y,hy,rfl⟩;exact hb Y hy.1 hy.2 z hz
  have h₃ : T ⊓ (viaRow z).ker ≤ byCols (normal Q) := by
    rintro Y ⟨⟨_,hy⟩,hz'⟩
    apply normal_test.mpr
    intro r hr
    obtain ⟨d,e,rfl⟩ := hqz.expand hQ hq hz hr
    rw [add_vecMul,smul_vecMul,smul_vecMul,show q ᵥ* Y = 0 from hy,
      show z ᵥ* Y = 0 from hz',smul_zero,smul_zero,zero_add]
  have h₄ := finrank_mono h₃
  rw [cols_dim,normal_line hQ] at h₄
  have := finrank_mono h₁
  have := finrank_mono h₂
  have := dim_map (viaRow z) T
  have h₅ : finrank K (S.map (viaRow q)) + finrank K T = finrank K S := dim_map _ _
  have h₆ : width d l + finrank K S = 9 := dim_perp_hull d l
  omega

end

section

variable {d e : I → M K} {v w f m n l g : Set I}

namespace Three

variable (D : Three a b c d e u s t v w f n m l P Q L)
include D

theorem shadow_value (hx : x ∈ P) (hq : q ∈ Q) (hU : X ∈ rectangle L Q)
    (hy : ∀ i ∈ v, i ∈ seen a (X + dy x q) → i ∈ seen d Y → i ∈ g) :
    q ᵥ* Y ∈ shadow e g L x := by
  let R := hull e g ⊔ byCols L
  have hh : (X + dy x q) * Y ∈ R := by
    rw [(D.computes (add_mem (D.upper hU) (dy_rect hx hq))).out]
    refine sum_mem fun i hi => ?_
    have hi' := Set.mem_toFinset.mp hi
    by_cases h : e i ∈ byCols L
    · exact smul_mem _ _ (mem_sup_right h)
    by_cases h0 : trace (a i * (X + dy x q)) = 0
    · rw [h0,zero_mul,zero_smul];exact zero_mem _
    by_cases h1 : trace (d i * Y) = 0
    · rw [h1,mul_zero,zero_smul];exact zero_mem _
    exact smul_mem _ _ (mem_sup_left (mem_hull e (hy _ (D.reduced.le ⟨hi',h⟩) h0 h1)))
  have hxY : X * Y ∈ R := mem_sup_right (cols_sends inf_le_left hU Y)
  rw [Matrix.add_mul,dy,vecMulVec_mul] at hh
  have he := sub_mem hh hxY
  rw [add_sub_cancel_left] at he
  exact he

theorem natural (hx : x ∈ P) (hq : q ∈ Q)
    (hy : ∀ i ∈ v, i ∈ seen d Y → i ∈ g) : q ᵥ* Y ∈ shadow e g L x :=
  D.shadow_value hx hq (zero_mem _) (fun i hi _ => hy i hi)

theorem one_direction (hx : x ∈ P) (hx' : x ∉ L)
    (he : readWidth a (rectangle P Q) f ≤ readWidth a (rectangle L Q) f + 1) :
    ∃ q ∈ Q, q ≠ 0 ∧ ∃ X ∈ rectangle L Q, X + dy x q ∈ perp (hull a f) := by
  have hh := read_sum a (rectangle P Q) f
  have hh' := read_sum a (rectangle L Q) f
  rw [rect_dim D.outer.left,D.outer.right] at hh
  rw [D.row_dim] at hh'
  obtain ⟨Z,hz,hz'⟩ := outside (A := rectangle P Q ⊓ perp (hull a f))
    (B := rectangle L Q ⊓ perp (hull a f)) (by omega)
  obtain ⟨p,hp,hp'⟩ := line_shape D.special.1
  have hpx : Apart K p x := ⟨hp,by rwa [← hp']⟩
  have hl : rectangle P Q ≤ rectangle L Q ⊔ Q.map (fan x) := by
    apply fiber_square D.outer.left (D.line (hp'.symm ▸ mem_span_singleton_self p)) hx hpx
    · exact fun _ h => mem_sup_left (dy_rect (hp'.symm ▸ mem_span_singleton_self p) h)
    exact fun _ h => mem_sup_right ⟨_,h,rfl⟩
  obtain ⟨X,hX,_,⟨q,hq,rfl⟩,rfl⟩ := mem_sup.mp (hl hz.1)
  refine ⟨q,hq,?_,X,hX,hz.2⟩
  intro h0
  apply hz'
  exact ⟨by rw [h0,map_zero,add_zero];exact hX,hz.2⟩

theorem erase (he : readWidth a (rectangle P Q) f = readWidth a (rectangle L Q) f)
    (hX : X ∈ rectangle P Q) : ∃ U ∈ rectangle L Q, X-U ∈ perp (hull a f) := by
  have hm := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono (f := words a f) D.upper) he.le
  obtain ⟨U,hU,hU'⟩ := hm.ge (Submodule.mem_map_of_mem hX)
  exact ⟨U,hU,mem_perp_hull.mpr fun i hi => by
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero];exact (congrFun hU' ⟨i,hi⟩).symm⟩

theorem moving_empty (he : readWidth a (rectangle P Q) f = 3) : m = ∅ := by
  have hh := D.spare
  have h := (read_zero a (rectangle L Q) m).mp (by omega)
  exact Set.eq_empty_of_forall_notMem fun _ hi => h hi (D.moving.ge hi).2

theorem flag_valid (hg : f ⊆ g) (hx : x ∈ P) (hx' : x ∉ L) :
    finrank K (shadow e g L x) < readWidth e (perp (byCols L)) g := by
  obtain ⟨i,_,hi⟩ := D.active_mark
  exact shadow_lt hx' hx D.line (hg (D.flag.le hi)) hi.2

theorem no_mass (he : readWidth a (rectangle P Q) f = 3) : False := by
  have hm := D.moving_empty he
  have hr : readWidth a (rectangle L Q) f = 2 := by
    have := D.row_two
    rwa [hm,Set.union_empty] at this
  have hsub := D.flag_read (Or.inl hm) (by omega)
  have hc : readWidth e (perp (byCols L)) f ≤ 3 := by
    have := D.six.ge
    rw [← D.second] at this
    have := width_union d f n
    have := width_le d n
    have := D.counts
    omega
  have hs : n.ncard ≤ 3 := by
    have he' := D.at_least
    rw [hm,Set.union_empty] at he'
    have := D.counts
    have := D.flag_width
    omega
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨q,hq,hq',X,hX,hX'⟩ := D.one_direction hx hx' (by omega)
  have hh : ∀ Y ∈ perp (hull d n), q ᵥ* Y ∈ (⊥ : Lines K) := by
    intro Y hy
    have hz : q ᵥ* Y ∈ shadow e ∅ L x := by
      refine D.shadow_value hx hq hX ?_
      intro i hi ha hd
      rcases D.second.ge hi with h|h
      · exact (ha (mem_perp_hull.mp hX' _ h)).elim
      exact (hd (mem_perp_hull.mp hy _ h)).elim
    have h0 := (shadow_le (e := e) (f := ∅) hx').trans (read_le _ _ _)
    rw [Set.ncard_empty] at h0
    rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)] at hz
  have h' : ∀ Y ∈ perp (hull d n), q ᵥ* Y = 0 →
      ∀ r ∈ Q, r ᵥ* Y ∈ shadow e f L x := by
    intro Y hy _ r hr
    exact D.natural hx hr fun i hi h => (D.second.ge hi).resolve_right
      fun hin => h (mem_perp_hull.mp hy _ hin)
  have ho := row_measure d n D.outer.right hq hq' hh h'
  rw [finrank_bot] at ho
  have := D.flag_valid (Set.Subset.refl f) hx hx'
  have := width_le d n
  omega

theorem two : readWidth a (rectangle P Q) f = 2 := by
  have := D.spare
  have h₀ : readWidth a (rectangle P Q) f ≠ 3 := D.no_mass
  have := D.two_flags
  omega

theorem full_movement : 1 ≤ readWidth e (perp (byCols L)) m := by
  by_contra! hsmall
  have hh := D.counts
  have h := (read_zero e (perp (byCols L)) m).mp (by omega)
  have he : m = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun i hi => ?_
    have he := Lemmata.MatmulRank23.Ternary.inactive.mp (h hi)
    rw [perp_perp] at he
    exact (D.reduced.ge (D.neutral (D.live hi))).2 he
  have hr : readWidth a (rectangle L Q) f = 2 := by
    have := D.row_two
    rwa [he,Set.union_empty] at this
  have hs : 6 ≤ width d n := by
    refine D.projected ?_
    intro X hx
    obtain ⟨U,hU,hU'⟩ := D.erase (D.two.trans hr.symm) hx
    exact ⟨U,hU,fun j hj => D.nonflag.le
      ⟨D.reduced.le hj.2,fun hf => hj.1 (mem_perp_hull.mp hU' _ hf)⟩⟩
  have hw := D.at_least
  rw [he,Set.union_empty] at hw
  have := D.flag_width
  have := D.two
  have := width_le d n
  omega

theorem small_fixed : l.ncard ≤ 3 := by
  have := D.flag_width
  have := D.two
  have := D.moving_e
  have := D.full_movement
  have := D.counts
  have := D.at_least
  omega

theorem not_equal (he : readWidth a (rectangle P Q) f = readWidth a (rectangle L Q) f) :
    False := by
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨q,hq,hq'⟩ := nonzero_of_dim (A := Q) (by rw [D.outer.right];decide)
  have hh (Y) (hy : Y ∈ perp (hull d l)) (r) (hr : r ∈ Q) :
      r ᵥ* Y ∈ shadow e m L x := by
    obtain ⟨U,hU,hU'⟩ := D.erase he (dy_rect hx hr)
    refine D.shadow_value hx hr (neg_mem hU) ?_
    intro i hi ha hd
    rw [neg_add_eq_sub] at ha
    have hn := D.nonflag.le ⟨hi,fun hf => ha (mem_perp_hull.mp hU' _ hf)⟩
    exact (D.third.ge hn).resolve_right fun hl => hd (mem_perp_hull.mp hy _ hl)
  have := row_measure d l D.outer.right hq hq' (fun Y h => hh Y h q hq)
    (fun Y h _ => hh Y h)
  have := (shadow_le (e := e) (f := m) hx').trans D.live_dim.2.1
  have := D.small_fixed
  have := width_le d l
  omega

theorem single : readWidth a (rectangle L Q) f = 1 := by
  have := D.live_dim
  have := D.two
  have := read_subspace a f D.upper
  have h : readWidth a (rectangle P Q) f ≠ readWidth a (rectangle L Q) f := D.not_equal
  omega

theorem low_flags : readWidth e (perp (byCols L)) f ≤ 2 := by
  have := D.flag_read (Or.inr D.single) (by rw [D.two,D.single])
  have := D.room
  have := D.on_line D.single
  have := width_union d f m
  have := D.counts
  omega

theorem overall (hx : x ∈ P) (hx' : x ∉ L) :
    finrank K (shadow e (f ∪ m) L x) ≤ 2 := by
  have := D.flag_valid (Set.subset_union_left (s := f) (t := m)) hx hx'
  have := read_union e (perp (byCols L)) f m
  have := D.low_flags
  have := D.live_dim
  omega

theorem shadow_total (hx : x ∈ P) (hy : Y ∈ perp (hull d l)) (hq : q ∈ Q) :
    q ᵥ* Y ∈ shadow e (f ∪ m) L x := by
  refine D.natural hx hq fun i hi h => (D.second.ge hi).imp_right ?_
  exact fun hn => (D.third.ge hn).resolve_right (fun hl => h (mem_perp_hull.mp hy _ hl))

theorem shadow_flags (hx : x ∈ P) (hy : Y ∈ perp (hull d l))
    (hy' : Y ∈ perp (hull d m)) (hq : q ∈ Q) : q ᵥ* Y ∈ shadow e f L x := by
  refine D.natural hx hq fun i hi h => (D.second.ge hi).resolve_right fun hn => ?_
  exact (D.third.ge hn).elim
    (fun hm => h (mem_perp_hull.mp hy' _ hm)) (fun hl => h (mem_perp_hull.mp hy _ hl))

theorem shadow_moving (hx : x ∈ P) (hy : Y ∈ perp (hull d (f ∪ l))) (hq : q ∈ Q) :
    q ᵥ* Y ∈ shadow e m L x := by
  refine D.natural hx hq fun i hi h => ?_
  have hn := (D.second.ge hi).resolve_left fun hf => h (mem_perp_hull.mp hy _ (Or.inl hf))
  exact (D.third.ge hn).resolve_right fun hl => h (mem_perp_hull.mp hy _ (Or.inr hl))

theorem special_direction (hx : x ∈ P) (hx' : x ∉ L) :
    ∃ q ∈ Q, q ≠ 0 ∧
      (∀ Y ∈ perp (hull d l), q ᵥ* Y ∈ shadow e m L x) ∧
      (∀ Y ∈ perp (hull d l), Y ∈ perp (hull d m) → q ᵥ* Y = 0) := by
  obtain ⟨q,hq,hq',X,hX,hX'⟩ := D.one_direction hx hx' (by rw [D.two,D.single])
  have he (Y) (hy : Y ∈ perp (hull d l)) (i) (hi : i ∈ v)
      (ha : i ∈ seen a (X + dy x q)) (hd : i ∈ seen d Y) : i ∈ m := by
    have hn := (D.second.ge hi).resolve_left fun hf => ha (mem_perp_hull.mp hX' _ hf)
    exact (D.third.ge hn).resolve_right fun hl => hd (mem_perp_hull.mp hy _ hl)
  refine ⟨q,hq,hq',fun Y h => D.shadow_value hx hq hX (he _ h),?_⟩
  intro Y hl hm
  have hh : q ᵥ* Y ∈ shadow e ∅ L x := D.shadow_value hx hq hX fun i hi ha hd =>
    (hd (mem_perp_hull.mp hm _ (he _ hl _ hi ha hd))).elim
  have h0 := (shadow_le (e := e) (f := ∅) hx').trans (read_le _ _ _)
  rw [Set.ncard_empty] at h0
  rwa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0),mem_bot] at hh

theorem flag_one (hx : x ∈ P) (hx' : x ∉ L) :
    finrank K (shadow e f L x) ≤ 1 := by
  have := D.flag_valid (Set.Subset.refl f) hx hx'
  have := D.low_flags
  omega

theorem moving_one (hx' : x ∉ L) :
    finrank K (shadow e m L x) ≤ 1 := (shadow_le hx').trans D.live_dim.2.1

theorem stiff : width d l = 3 ∧ width d m = 2 ∧ width d f = 1 ∧
    f.ncard = 3 ∧ m.ncard = 3 ∧ l.ncard = 3 := by
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨q,hq,hq',h₀,h₁⟩ := D.special_direction hx hx'
  have h₂ := row_measure d l D.outer.right hq hq' h₀
    (fun Y h _ _ r => D.shadow_total hx h r)
  have h₃ := row_measure d (m ∪ l) D.outer.right hq hq' (A := ⊥)
    (fun Y h => h₁ Y (perp_anti (hull_mono d Set.subset_union_right) h)
      (perp_anti (hull_mono d Set.subset_union_left) h))
    (fun Y h _ _ r => D.shadow_flags hx (perp_anti (hull_mono d Set.subset_union_right) h)
      (perp_anti (hull_mono d Set.subset_union_left) h) r)
  rw [finrank_bot] at h₃
  have := D.flag_one hx hx'
  have := D.moving_one hx'
  have := D.overall hx hx'
  have := D.on_line D.single
  have := D.flag_width
  have := D.two
  have := D.counts
  have := D.small_fixed
  have := D.at_least
  have := width_union d f m
  have := width_union d m l
  have := width_le d l
  omega

theorem moving_free (hq : q ∈ Q) (hq0 : q ≠ 0) : ¬ hull d m ≤ byRows (K ∙ q) := by
  intro hd
  have hh (Y : M K) (hy : q ᵥ* Y = 0) : Y ∈ perp (hull d m) := by
    refine perp_anti hd ?_
    rw [perp_rows]
    refine normal_test.mpr ?_
    intro r hr
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hr
    rw [smul_vecMul,hy,smul_zero]
  obtain ⟨x,hx,hx'⟩ := outside (A := P) (B := L)
    (by rw [D.outer.left,D.special.1];decide)
  obtain ⟨r,hr,hr',h₀,h₁⟩ := D.special_direction hx hx'
  have := D.stiff.1
  by_cases h : q ∈ K ∙ r
  · obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    have hu := row_measure d l D.outer.right hq hq0
      (A := shadow e m L x) (B := shadow e f L x) (by
        intro Y h
        rw [smul_vecMul]
        exact smul_mem _ _ (h₀ _ h))
      (fun Y h hy _ hz => D.shadow_flags hx h (hh _ hy) hz)
    have := D.flag_one hx hx'
    have := D.moving_one hx'
    omega
  have hrq : Apart K r q := ⟨hr',h⟩
  have hu := row_measure d l D.outer.right hq hq0 (B := ⊥)
    (fun Y h => D.shadow_total hx h hq) (by
      intro Y h hy z hz
      obtain ⟨b,c,rfl⟩ := hrq.expand D.outer.right hr hq hz
      rw [mem_bot,add_vecMul,smul_vecMul,smul_vecMul,h₁ _ h (hh _ hy),hy,
        smul_zero,smul_zero,zero_add])
  rw [finrank_bot] at hu
  have := D.overall hx hx'
  omega

theorem special_test (hx : X ∈ rectangle L Q) (hx0 : X ≠ 0)
    (hf : X ∈ perp (hull a f)) :
    (w \ seen a X).ncard ≤ 1 := by
  by_contra! hlarge
  obtain ⟨p,hp,hp'⟩ := line_shape D.special.1
  obtain ⟨q,hq,hq'⟩ := (show X ∈ Q.map (fan p) by
    rw [← ray_rectangle Q hp,← hp'];exact hx)
  have he : X = dy p q := hq'.symm
  have hq0 : q ≠ 0 := by
    intro h;apply hx0
    rw [he,h,dy,vecMulVec_zero]
  let g := m ∪ (w ∩ seen a X)
  have hg : g ⊆ t :=
    Set.union_subset (D.live.trans (D.neutral.trans D.subset)) (Set.inter_subset_left.trans D.sp)
  have hu : t ∩ active a (K ∙ X) ⊆ g := by
    rw [active_line]
    intro i hi
    rcases D.part.ge hi.1 with h|h
    · exact Or.inl ((D.row_mem hx hi.1 hi.2 (D.reduced.ge h).2).resolve_left
        (fun h => hi.2 (mem_perp_hull.mp hf _ h)))
    exact Or.inr ⟨h,hi.2⟩
  have hh := D.computes.restrict ((span_singleton_le_iff_mem _ _).mpr (D.upper hx))
  have hl := (hh.shrink hg hu (X := X) (mem_span_singleton_self _)).right_space
  rw [he,rPart_dy hp] at hl
  have hsize := Set.ncard_sdiff_add_ncard_of_subset (show w ∩ seen a X ⊆ w from Set.inter_subset_left)
  rw [show w \ (w ∩ seen a X) = w \ seen a X by ext;simp,D.three] at hsize
  have hw : width d g ≤ 3 := by
    have he := width_union d m (w ∩ seen a X)
    have := width_le d (w ∩ seen a X)
    have := D.stiff.2.1
    unfold g
    omega
  exact D.moving_free hq hq0 ((hull_mono d Set.subset_union_left).trans
    (Submodule.eq_of_le_of_finrank_le hl (by
      rw [rows_dim,finrank_span_singleton hq0];exact hw)).ge)

end Three

end

section

variable {d e : I → M K} {v w : Set I} {B : Lines K}

namespace Collected

variable (D : Collected a b c d e u s t P Q L)
include D

theorem basis_hit (hi : i ∈ s) (hj : j ∈ t ∩ cell a (rectangle P Q) i) :
    e j ∈ hull c (cell a (rectangle P Q) i) ∧ e j ≠ 0 := by
  have hh := D.localBasis _ hi
  refine ⟨hh.cover.le (mem_hull e hj),?_⟩
  have hw : width e (t ∩ cell a (rectangle P Q) i) = (t ∩ cell a (rectangle P Q) i).ncard := by
    rw [width,hh.cover,hh.card]
  obtain ⟨Z,hz⟩ := free_separate hw hj
  exact fun h => hz (by rw [h,Matrix.zero_mul,trace_zero])

theorem at_mark (hi : i ∈ marked a e t P Q L) :
    readWidth c (perp (byCols L)) (cell a (rectangle P Q) i) = 1 ∧
    finrank K (hull c (cell a (rectangle P Q) i) ⊓ byCols L : Family K) = 1 := by
  let G := cell a (rectangle P Q) i
  have hs := D.sub hi.1
  obtain ⟨j,hj,hje⟩ := hi.2.2
  obtain ⟨hj',hj0⟩ := D.basis_hit hs hj
  have hp : 1 ≤ finrank K (hull c G ⊓ byCols L : Family K) :=
    (finrank_span_singleton hj0).ge.trans (finrank_mono
      ((span_singleton_le_iff_mem _ _).mpr ⟨hj',hje⟩))
  have hl : 1 ≤ readWidth c (perp (byCols L)) G := by
    by_contra! h
    have hh : hull c G ≤ byCols L := by
      refine hull_le.mpr fun k hk => ?_
      have he := Lemmata.MatmulRank23.Ternary.inactive.mp
        ((read_zero c (perp (byCols L)) G).mp (by omega) hk)
      rwa [perp_perp] at he
    exact hi.2.1 (hh (D.basis_hit hs ⟨hi.1,in_cell (D.square.present hi.1)⟩).1)
  have := read_extra c (byCols L) G
  have he : width c G ≤ 2 := D.outer.cell_width hs
  unfold G at *
  omega

theorem mark_visible (hm : (marked a e t P Q L).ncard ≤ 2)
    (hi : i ∈ marked a e t P Q L) :
    ∃ Y ∈ byCols (normal Q), ∃ k ∈ cell a (rectangle P Q) i, k ∈ seen b Y := by
  by_contra! hn
  have hh : hull c (s ∩ active b (byCols (normal Q))) ≤
      hull e (marked a e t P Q L \ {i}) ⊔ byCols L := by
    refine hull_le.mpr fun j hj => ?_
    have hG := in_cell (D.outer.scope.ge hj.1)
    have hp : 0 < readWidth b (byCols (normal Q)) (cell a (rectangle P Q) j) := by
      exact Nat.pos_of_ne_zero fun h0 => (read_zero _ _ _).mp h0 hG hj.2
    obtain ⟨k,⟨hk,hk'⟩,hkL⟩ := (Set.ncard_pos).mp (hp.trans_le (D.marks hj.1))
    have hh : hull e (t ∩ cell a (rectangle P Q) j) ≤
        hull e (marked a e t P Q L \ {i}) ⊔ byCols L := by
      refine hull_le.mpr fun r hr => ?_
      by_cases h : e r ∈ byCols L
      · exact mem_sup_right h
      have hri : r ≠ i := by
        rintro rfl
        obtain ⟨Y,hY,hjY⟩ := hj.2
        exact hn _ hY j ((cell_eq hr.2).le hG) hjY
      exact mem_sup_left (mem_hull e ⟨⟨hr.1,h,k,⟨hk,(cell_eq hr.2).le hk'⟩,hkL⟩,hri⟩)
    rw [(D.localBasis _ hj.1).cover] at hh
    exact hh (mem_hull _ hG)
  have hx := D.outer.spread_marks D.special
  have he := perp_anti hh
  rw [perp_join] at he
  have hp := finrank_mono (le_inf (inf_le_right (a := perp (hull e (marked a e t P Q L \ {i})))) he)
  rw [inf_comm (a := perp (hull e (marked a e t P Q L \ {i})))] at hp
  have := read_sum c (perp (byCols L)) (s ∩ active b (byCols (normal Q)))
  have := read_sum e (perp (byCols L)) (marked a e t P Q L \ {i})
  have := read_le e (perp (byCols L)) (marked a e t P Q L \ {i})
  have := delete_size hi
  omega

theorem lift_test (hY : Y ∈ byCols (normal Q)) (hY0 : Y ≠ 0) :
    ∃ X ∈ perp (hull a u), X * Y ∈ byCols L ∧ X * Y ≠ 0 := by
  obtain ⟨hl,X,hx,hxl⟩ := D.special
  let T := byCols (normal Q)
  let f := LinearMap.mulLeft K X
  have he : byCols L = T.map f := Submodule.eq_of_le_of_finrank_le hxl
    ((Submodule.finrank_map_le f T).trans (by
      unfold T;rw [cols_dim,cols_dim,hl,normal_line D.outer.right]))
  have hk : finrank K (T ⊓ f.ker : Family K) = 0 := by
    have hh := dim_map f T
    rw [← he,cols_dim,hl,show finrank K T = 3 from by
      unfold T;rw [cols_dim,normal_line D.outer.right]] at hh
    omega
  refine ⟨X,hx,he.ge ⟨Y,hY,rfl⟩,fun h => hY0 ?_⟩
  exact (Submodule.finrank_eq_zero.mp hk).le ⟨hY,h⟩

theorem special_out (_hB : finrank K B = 1) (hu : byRows B ≤ perp (hull b u))
    (hm : (marked a e t P Q L).ncard ≤ 2)
    (hi : i ∈ marked a e t P Q L)
    (hj : j ∈ t ∩ cell a (rectangle P Q) i) (hs : e j ∈ byCols L) :
    e j ∉ byRows B := by
  intro hn
  obtain ⟨Y,hY,k,hk,hk'⟩ := D.mark_visible hm hi
  obtain ⟨V,hV,hv,hv'⟩ := D.outer.cutSquare.full_piece hY i
  have hv0 : V ≠ 0 := by
    intro h
    apply hk'
    rw [← hv' k hk,h,Matrix.mul_zero,trace_zero]
  obtain ⟨X,hx,hXL,hx0⟩ := D.lift_test hV hv0
  let G := cell a (rectangle P Q) i
  obtain ⟨hj',hj0⟩ := D.basis_hit (D.sub hi.1) hj
  have hh : K ∙ e j = hull c G ⊓ byCols L := Submodule.eq_of_le_of_finrank_le
    ((span_singleton_le_iff_mem _ _).mpr ⟨hj',hs⟩)
    ((D.at_mark hi).2.le.trans (finrank_span_singleton hj0).ge)
  have he : X * V ∈ hull c G :=
    supported_output D.outer.formula fun _ h => hv ⟨h.2,D.outer.full.le (seen_active a hx h.1)⟩
  have hb : X * V ∈ byRows B :=
    (span_singleton_le_iff_mem _ _).mpr hn (hh.ge ⟨he,hXL⟩)
  obtain ⟨x,hx',hx''⟩ := line_shape (normal_line D.outer.right)
  obtain ⟨y,_,he⟩ := (show V ∈ (⊤ : Lines K).map (fan x) by
    rw [← ray_rectangle ⊤ hx',← hx''];exact ⟨hV,fun _ => mem_top⟩)
  have hvy : V = dy x y := he.symm
  rw [hvy,dy,mul_vecMulVec] at hb hx0
  have hxy : y ∈ B := (dy_rows_iff (p := X *ᵥ x)
    (fun h => hx0 (by rw [h,zero_vecMulVec]))).mp hb
  have hvu : V ∈ perp (hull b u) := hu (hvy ▸ dy_rows hxy _)
  have hit : seen b V ⊆ G :=
    fun r hr => hv ⟨hr,fun h => hr (mem_perp_hull.mp hvu _ h)⟩
  have hyl : byRows (K ∙ y) ≤ hull c G := by
    have := (D.outer.formula.cycle.gives hit).right_space
    rwa [hvy,rPart_dy hx'] at this
  have hy : y ≠ 0 := fun h => hx0 (by rw [h,vecMulVec_zero])
  have := projected_ruling D.special.1 (finrank_span_singleton hy) hyl
  have hh : readWidth c (perp (byCols L)) G = 1 := (D.at_mark hi).1
  omega

end Collected

end

namespace Seven

theorem flag_readout (H : Seven a b c u s P Q) :
    ∃ Z ∈ perp (byCols P), ∀ j ∈ uᶜ, trace (c j*Z) ≠ 0 ↔ j ∈ flags c uᶜ P := by
  obtain ⟨i,hi,hci⟩ : ∃ i ∈ uᶜ, c i ∉ byCols P := by
    by_contra! hno
    have hh : width c uᶜ ≤ finrank K (byCols P) := finrank_mono (hull_le.mpr hno)
    rw [H.c_full.2,cols_dim,H.left] at hh
    omega
  obtain ⟨Z,hz,hzi⟩ := separator hci
  refine ⟨Z,hz,fun j hj => ⟨fun h => ⟨hj,fun hj' => h (mem_perp'.mp hz _ hj')⟩,?_⟩⟩
  intro hj' hjz
  have he : byCols P ⊔ K ∙ c j ≤ hull c uᶜ := sup_le
    (H.long.has_plane H.left H.block (by rw [H.dim];decide))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull c hj))
  have hd : byCols P < byCols P ⊔ K ∙ c j :=
    lt_of_le_of_ne le_sup_left fun h => hj'.2 (h.symm ▸ mem_sup_right (mem_span_singleton_self _))
  have hb : hull c uᶜ ≤ byCols P ⊔ K ∙ c j := (Submodule.eq_of_le_of_finrank_le he (by
    have := Submodule.finrank_lt_finrank_of_lt hd
    rw [cols_dim,H.left] at this
    change width c uᶜ ≤ _
    rw [H.c_full.2]
    omega)).ge
  apply hzi
  have hv : K ∙ c j ≤ (pairing Z).ker :=
    (span_singleton_le_iff_mem _ _).mpr (trace_mul_comm _ _ |>.trans hjz)
  have hl : byCols P ≤ (pairing Z).ker := fun _ h => mem_perp.mp hz _ h
  exact (trace_mul_comm _ _).trans ((sup_le hl hv) (hb (mem_hull c hi)))

theorem flag_column (H : Seven a b c u s P Q)
    (hu : T ≤ perp (hull b u))
    (hf : ∀ Y ∈ T, seen b Y ∩ flags c uᶜ P ⊆ t) :
    readWidth b T t = finrank K T := by
  have he : T ⊓ perp (hull b t) = (⊥ : Family K) := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro Y ⟨hy,hyt⟩
    have hh : hull c (seen b Y) ≤ byCols P := by
      refine hull_le.mpr fun i hi => by_contra fun hn =>
        hi (mem_perp_hull.mp hyt _ (hf Y hy ⟨hi,fun hi' => hi
          (mem_perp_hull.mp (hu hy) _ hi'),hn⟩))
    obtain ⟨x,_,hx⟩ := outside (A := ⊤) (B := P) (by rw [finrank_top,dimV,H.left];decide)
    have hzero (y : V K) : y ᵥ* Y = 0 := by
      have := hh (supported_output H.formula (X := dy x y) (Y := Y) Set.inter_subset_right)
      rw [dy,vecMulVec_mul] at this
      exact by_contra fun hn => hx ((dy_cols_iff hn).mp this)
    have hz : Y ∈ byCols (normal ⊤) := normal_test.mpr fun y _ => hzero y
    have hz' := normal_dim (⊤ : Lines K)
    rw [finrank_top,dimV] at hz'
    have h : finrank K (byCols (normal (⊤ : Lines K))) = 0 := by rw [cols_dim];omega
    exact (Submodule.finrank_eq_zero.mp h).le hz
  have := read_sum b T t
  rwa [he,finrank_bot,add_zero] at this

theorem flag_bound (H : Seven a b c u s P Q)
    (hu : T ≤ perp (hull b u)) (ht : t ⊆ flags c uᶜ P)
    (hf : ∀ Y ∈ T, seen b Y ∩ flags c uᶜ P ⊆ t) :
    readWidth a (byCols P) t + finrank K T ≤ t.ncard := by
  obtain ⟨Z,hz,hz'⟩ := H.flag_readout
  have h₀ : ∀ i : t, words c t Z i ≠ 0 :=
    fun i => (hz' _ (ht i.property).1).mpr (ht i.property)
  rw [← H.flag_column hu hf,readWidth,readWidth,← dim_inj (T.map (words b t)) _
    (scale_inj h₀),← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨X,hx,rfl⟩ _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
  change words a t X ⬝ᵥ (words c t Z * words b t Y) = 0
  trans trace (X * Y * Z)
  · rw [H.formula,dotProduct]
    trans ∑ i ∈ t.toFinset, trace (a i*X)*trace (b i*Y)*trace (c i*Z)
    · rw [sum_subtype (p := (· ∈ t)) t.toFinset (fun i => Set.mem_toFinset)
        (fun i => trace (a i * X) * trace (b i * Y) * trace (c i * Z))]
      apply sum_congr rfl
      intro i _
      change trace (a i * X) * (trace (c i * Z) * trace (b i * Y)) = _
      ring
    apply sum_subset (subset_univ _)
    intro i _ hin
    by_cases h : trace (b i*Y) = 0
    · rw [h,mul_zero,zero_mul]
    have hi : i ∈ uᶜ := fun h' => h (mem_perp_hull.mp (hu hy) _ h')
    have hz : trace (c i*Z) = 0 := by_contra fun hn =>
      hin (idx_in (hf Y hy ⟨h,(hz' _ hi).mp hn⟩))
    rw [hz,mul_zero]
  exact mem_perp'.mp hz _ (cols_sends le_rfl hx Y)

end Seven

section

variable {d e : I → M K} {v w : Set I} {B : Lines K}

namespace Collected

variable (D : Collected a b c d e u s t P Q L)
include D

theorem beta_cell (hi : i ∈ marked a e t P Q L) :
    (cell a (rectangle P Q) i).ncard ≤
      readWidth a (byCols P) (cell a (rectangle P Q) i) + 1 := by
  let G := cell a (rectangle P Q) i
  have ha : 1 ≤ readWidth a (rectangle P Q) G := by
    refine Nat.pos_of_ne_zero fun h0 => (read_zero _ _ _).mp h0 ?_ (D.square.present hi.1)
    exact in_cell (D.square.present hi.1)
  have hl := read_subspace a G (show rectangle P Q ≤ byCols P from inf_le_left)
  have he : width c G + readWidth b (byCols (normal Q)) G = G.ncard :=
    D.outer.cell_exact (D.sub hi.1)
  have h₁ : width c G ≤ 2 := D.outer.cell_width (D.sub hi.1)
  have h₂ : readWidth b (byCols (normal Q)) G ≤ 1 := by
    have := D.outer.cell_loss D.special (D.sub hi.1)
    have := (D.at_mark hi).1
    unfold G
    omega
  by_contra! hsmall
  change readWidth a (byCols P) G + 1 < G.ncard at hsmall
  obtain ⟨k,hk,hk'⟩ : ∃ k ∈ G, k ∈ active b (byCols (normal Q)) := by
    by_contra! hn
    have hh := (read_zero b (byCols (normal Q)) G).mpr (fun j hj => hn j hj)
    omega
  obtain ⟨Y,hY,hkY⟩ := hk'
  obtain ⟨V,hV,hv,hv'⟩ := D.outer.cutSquare.full_piece hY i
  have hv0 : V ≠ 0 := by
    intro h
    apply hkY
    rw [← hv' k hk,h,Matrix.mul_zero,trace_zero]
  obtain ⟨X,hx,_,hx0⟩ := D.lift_test hV hv0
  have hh : (byCols P).map (words a G) ≤ (rectangle P Q).map (words a G) :=
    (Submodule.eq_of_le_of_finrank_le (map_mono inf_le_left) (by
      change readWidth a (byCols P) G ≤ readWidth a (rectangle P Q) G
      omega)).ge
  obtain ⟨W,hw,hW⟩ := hh (show words a G X ∈ (byCols P).map (words a G) from
    ⟨X,D.outer.block hx,rfl⟩)
  have hm : (X-W)*V ∈ hull c ∅ := by
    refine supported_output D.outer.formula fun j hj => (hj.1 ?_).elim
    have hj' : j ∈ G := hv ⟨hj.2,D.outer.full.le
      (seen_active a (sub_mem hx (D.outer.incl hw)) hj.1)⟩
    rw [Matrix.mul_sub,trace_sub,show trace (a j*W) = trace (a j*X)
      from congrFun hW ⟨j,hj'⟩,sub_self]
  rw [Matrix.sub_mul,rows_zero hw.2 hV,sub_zero] at hm
  exact hx0 ((show hull c ∅ ≤ ⊥ from hull_le.mpr (by simp)) hm)

theorem beta_local (hi : i ∈ marked a e t P Q L)
    (hu : T ≤ perp (hull b u))
    (hf : ∀ Y ∈ T, seen b Y ∩ flags c uᶜ P ⊆ cell a (rectangle P Q) i) :
    finrank K T ≤ 1 := by
  let G := cell a (rectangle P Q) i
  let v := flags c uᶜ P ∩ G
  have hh : readWidth a (byCols P) v + finrank K T ≤ v.ncard :=
    D.outer.flag_bound hu Set.inter_subset_left fun Y hY j hj => ⟨hj.2,hf Y hY hj⟩
  have he := read_union a (byCols P) (G \ v) v
  have hv : v ⊆ G := Set.inter_subset_right
  rw [Set.sdiff_union_of_subset hv] at he
  have := read_le a (byCols P) (G \ v)
  have := Set.ncard_sdiff_add_ncard_of_subset hv
  have h₁ : G.ncard ≤ readWidth a (byCols P) G + 1 := D.beta_cell hi
  omega

theorem carries_flag (hi : i ∈ flags c uᶜ P) :
    i ∈ s ∧ ∃ j ∈ flags e t P, j ∈ cell a (rectangle P Q) i := by
  have hs : i ∈ s := by
    by_contra hn
    have hh := D.outer.special_only D.special
    have he := Lemmata.MatmulRank23.Ternary.inactive.mp
      ((read_zero _ _ _).mp hh (show i ∈ uᶜ \ s from ⟨hi.1,hn⟩))
    rw [perp_perp] at he
    exact hi.2 (cols_sub D.line he)
  refine ⟨hs,?_⟩
  by_contra! hno
  have hh : hull e (t ∩ cell a (rectangle P Q) i) ≤ byCols P :=
    hull_le.mpr fun j hj => by_contra fun hn => hno j ⟨hj.1,hn⟩ hj.2
  rw [(D.localBasis _ hs).cover] at hh
  exact hi.2 (hh (mem_hull c (in_cell (D.outer.scope.ge hs))))

theorem unmarked_cell (hi : i ∈ s)
    (hu : t ∩ cell a (rectangle P Q) i ⊆ off e t L) :
    hull b (cell a (rectangle P Q) i) = hull d (t ∩ cell a (rectangle P Q) i) := by
  have he := D.marks hi
  rw [Set.eq_empty_of_forall_notMem (s := t ∩ cell a (rectangle P Q) i ∩
    {j | e j ∈ byCols L}) (fun j hj => (hu hj.1).2 hj.2), Set.ncard_empty] at he
  have hh : hull b (cell a (rectangle P Q) i) ≤ byRows Q := by
    refine hull_le.mpr fun j hj => ?_
    have hl := Lemmata.MatmulRank23.Ternary.inactive.mp
      ((read_zero _ _ _).mp (Nat.eq_zero_of_le_zero he) hj)
    rwa [perp_cols,normal_normal] at hl
  rw [D.physical hi,inf_eq_left.mpr hh]

/-- At one marked flag, the other flag cells must carry at least
two dimensions of physical second inputs in the line furnished by the interior. -/
theorem beta_spread (hB : finrank K B = 1) (hu : byRows B ≤ perp (hull b u))
    (hi : i ∈ marked a e t P Q L)
    (hf : ∀ j ∈ flags e t P, j ≠ i →
      t ∩ cell a (rectangle P Q) j ⊆ v ∩ off e t L) :
    2 ≤ readWidth d (byRows B) v := by
  let T := byRows B ⊓ perp (hull d v)
  have he : finrank K T ≤ 1 := by
    refine D.beta_local hi (inf_le_left.trans hu) ?_
    intro Y hy k hk
    obtain ⟨hs,j,hj,hj'⟩ := D.carries_flag hk.2
    by_cases h : j = i
    · rw [← h,← cell_eq hj']
      exact in_cell (D.outer.scope.ge hs)
    have hg := hf _ hj h
    rw [← cell_eq hj'] at hg
    have hh := (D.unmarked_cell hs (hg.trans Set.inter_subset_right)).le.trans
      (hull_mono d (hg.trans Set.inter_subset_left))
    exact (hk.1 (mem_perp'.mp hy.2 _ (hh (mem_hull b (in_cell (D.outer.scope.ge hs)))))).elim
  have hh : readWidth d (byRows B) v + finrank K T = 3 := by
    rw [show (3 : ℕ) = finrank K (byRows B) by rw [rows_dim,hB]]
    exact read_sum _ _ _
  omega

end Collected

end

variable {d e : I → M K} {v w f m n l g : Set I}

namespace Three

variable (D : Three a b c d e u s t v w f n m l P Q L)
include D

theorem quiet_direction :
    ∃ X ∈ rectangle L Q, X ≠ 0 ∧ X ∈ perp (hull a f) := by
  have hh := read_sum a (rectangle L Q) f
  rw [D.single,D.row_dim] at hh
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := rectangle L Q ⊓ perp (hull a f)) (by omega)
  exact ⟨X,hx.1,hx',hx.2⟩

theorem motion_seen (hx : X ∈ rectangle L Q) (hx0 : X ≠ 0)
    (hf : X ∈ perp (hull a f)) : v ∩ seen a X = m := by
  apply Set.Subset.antisymm
  · intro j hj
    exact (D.row_mem hx (D.subset hj.1) hj.2 (D.reduced.ge hj.1).2).resolve_left
      fun h => hj.2 (mem_perp_hull.mp hf _ h)
  intro j hj
  refine ⟨D.neutral (D.live hj),fun h => hx0 ?_⟩
  have hj' := (D.moving.ge hj).2
  have he : rectangle L Q ⊓ perp (hull a m) ≤ cut a (rectangle L Q) j :=
    fun Y hY => ⟨hY.1,mem_perp_hull.mp hY.2 _ hj⟩
  have h₁ := read_sum a (rectangle L Q) m
  have h₂ := dim_cut _ _ hj'
  have := D.live_dim
  have h₃ : X ∈ perp (hull a m) :=
    ((Submodule.eq_of_le_of_finrank_le he (by unfold cut;omega)).ge ⟨hx,h⟩).2
  have hh := read_sum a (rectangle L Q) (f ∪ m)
  rw [D.row_two,D.row_dim] at hh
  refine (Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (hh.trans (Nat.add_zero 2).symm))).le ⟨hx,?_⟩
  exact mem_perp_hull.mpr fun k hk => hk.elim
    (mem_perp_hull.mp hf _) (mem_perp_hull.mp h₃ _)

theorem marked_motion (hi : i ∈ marked a e t P Q L) (hif : i ∈ flags e t P)
    (hj : j ∈ marked a e t P Q L) (hji : j ≠ i) : j ∈ m := by
  obtain ⟨X,hx,hx0,hf⟩ := D.quiet_direction
  obtain ⟨r,⟨hr,hr'⟩,hrL⟩ := hi.2.2
  obtain ⟨k,⟨hk,hk'⟩,hkL⟩ := hj.2.2
  have hrs : r ∈ w \ seen a X :=
    ⟨D.specials.le ⟨hr,fun h => (D.reduced.ge h).2 hrL⟩,fun h =>
      cell_seen (D.upper hx) h ((cell_eq hr').le (in_cell (D.square.present hi.1)))
        (mem_perp_hull.mp hf _ (D.flag.le hif))⟩
  rw [← D.motion_seen hx hx0 hf]
  refine ⟨D.reduced.le ⟨hj.1,hj.2.1⟩,by_contra fun hn => ?_⟩
  have hks : k ∈ w \ seen a X :=
    ⟨D.specials.le ⟨hk,fun h => (D.reduced.ge h).2 hkL⟩,fun h =>
      hn (cell_seen (D.upper hx) h ((cell_eq hk').le (in_cell (D.square.present hj.1))))⟩
  have ehr := (Set.ncard_le_one).mp (D.special_test hx hx0 hf) _ hrs _ hks
  apply hji
  refine D.mark_sep hj hi ?_
  rw [cell_eq hk',← ehr,← cell_eq hr']
  exact in_cell (D.square.present hi.1)

theorem quiet_cells (hi : i ∈ marked a e t P Q L) (hif : i ∈ flags e t P)
    (hj : j ∈ flags e t P) (hji : j ≠ i) :
    t ∩ cell a (rectangle P Q) j ⊆ (f ∪ l) ∩ off e t L := by
  obtain ⟨X,hx,hx0,hf⟩ := D.quiet_direction
  intro k hk
  have he : k ∈ off e t L := by
    refine ⟨hk.1,fun h => ?_⟩
    have hh := D.marked_motion hi hif
      (show j ∈ marked a e t P Q L from ⟨hj.1,fun h => hj.2 (cols_sub D.line h),k,hk,h⟩) hji
    exact (D.nonflag.ge (D.live hh)).2 (D.flag.le hj)
  have hkv := D.reduced.le he
  refine ⟨(D.second.ge hkv).imp_right fun hn => D.fixed.le ⟨hn,?_⟩,he⟩
  intro hm
  have ha := ((D.motion_seen hx hx0 hf).ge hm).2
  exact cell_seen (D.upper hx) ha ((cell_eq hk.2).le (in_cell (D.square.present hj.1)))
    (mem_perp_hull.mp hf _ (D.flag.le hj))

theorem aligned {B : Lines K} (hB : finrank K B = 1)
    (hb : byRows B ≤ hull e (marked a e t P Q L) ⊔ byCols L)
    (hx : x ∈ P) (hx' : x ∉ L) :
    shadow e m L x = B := by
  obtain ⟨i,hi,hif⟩ := D.active_mark
  have hm : hull e m ⊔ byCols L ≤ byCols P := by
    refine sup_le (hull_le.mpr fun j hj => by_contra fun hn => ?_) (cols_sub D.line)
    exact (D.nonflag.ge (D.live hj)).2
      (D.flag.le ⟨D.subset (D.neutral (D.live hj)),hn⟩)
  have hh : byRows B ≤ (K ∙ e i) ⊔ (hull e m ⊔ byCols L) := by
    refine hb.trans (sup_le (hull_le.mpr fun k hk => ?_) (le_sup_right.trans le_sup_right))
    by_cases h : k = i
    · rw [h];exact mem_sup_left (mem_span_singleton_self _)
    exact mem_sup_right (mem_sup_left (mem_hull e (D.marked_motion hi hif hk h)))
  refine (Submodule.eq_of_le_of_finrank_le ?_ ((D.moving_one hx').trans hB.ge)).symm
  intro y hy
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_sup.mp (hh (dy_rows hy x))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hU
  have hp := sub_mem (dy_cols hx y) (hm hV)
  rw [← hUV,add_sub_cancel_right] at hp
  have hr : r = 0 := by_contra fun hn => hif.2 (((byCols P).smul_mem_iff hn).mp hp)
  rw [hr,zero_smul,zero_add] at hUV
  change dy x y ∈ hull e m ⊔ byCols L
  exact hUV ▸ hV

end Three

end

end Lemmata.MatmulRank23.Ternary.Panel
