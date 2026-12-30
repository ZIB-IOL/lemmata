module

public import Lemmata.MatmulRank23.Ternary.ResidualAtoms

/-!
# Disjoint atoms in different slots (1 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

/-- Two blocks whose mixed products are supported on sixteen positions. -/
structure Skew (a b c : I → M K) (P Q : Lines K) (s : Set I) : Prop where
  formula : Formula a b c
  plane : finrank K P = 2
  other : finrank K Q = 2
  align : normal P ≤ Q
  size : s.ncard = 16
  scope : active a (byCols P) ∩ active c (byRows Q) ⊆ s
  atom : ∃ X ∈ byCols (normal Q), X ≠ 0 ∧ Disjoint s (seen a X)
  atom' : ∃ Z ∈ byRows (normal P), Z ≠ 0 ∧ Disjoint s (seen c Z)

namespace Skew

theorem dual (h : Skew a b c P Q s) : Skew (flipList c) (flipList b) (flipList a) Q P s := by
  refine ⟨h.formula.cycle.cycle.flip,h.other,h.plane,?_,h.size,?_,?_,?_⟩
  · intro p hp
    rw [← normal_normal P]
    exact normal_mem.mpr fun x hx => normal_mem.mp hp x (h.align hx)
  · rw [← turn_rows,flip_active,← turn_cols P,flip_active,Set.inter_comm]
    exact h.scope
  · obtain ⟨Z,hZ,hz,he⟩ := h.atom'
    exact ⟨Zᵀ,by rwa [← turn_rows,turn_mem,transpose_transpose],
      fun hn => hz (by simpa using congrArg transpose hn),by rwa [seen_transpose]⟩
  obtain ⟨Z,hZ,hz,he⟩ := h.atom
  exact ⟨Zᵀ,by rwa [← turn_cols,turn_mem,transpose_transpose],
    fun hn => hz (by simpa using congrArg transpose hn),by rwa [seen_transpose]⟩

theorem product (h : Skew a b c P Q s) (hX : X ∈ byCols P) (hZ : Z ∈ byRows Q) :
    synth b s (words c s Z * words a s X) = Z * X := by
  rw [h.formula.cycle.cycle.output,Fintype.linearCombination_apply]
  refine Eq.trans (sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset)
    (fun i => (trace (c i * Z) * trace (a i * X)) • b i)).symm ?_
  refine Fintype.sum_subset ?_
  intro i hi
  apply Set.mem_toFinset.mpr
  by_contra hn
  by_cases hx : trace (a i * X) = 0
  · exact hi (by simp [hx])
  have hz : trace (c i * Z) = 0 := by_contra fun hz => hn (h.scope ⟨⟨X,hX,hx⟩,⟨Z,hZ,hz⟩⟩)
  exact hi (by simp [hz])

theorem seven (h : Skew a b c P Q s) : finrank K (synth b s).ker ≤ 7 := by
  have hh := corner_bound (S := byCols P) (L := hull b s) h.plane h.other h.align le_rfl
    (fun X hx Z hz => h.formula.pair_image fun i hi => h.scope
      ⟨seen_active a hx hi.2,seen_active c hz hi.1⟩)
  have he := finrank_mono (inf_le_right (a := byCols P) (b := byCols (normal Q)))
  rw [cols_dim,normal_line h.other] at he
  rw [cols_dim,h.plane] at hh
  have := synth_dim b s
  have := h.size
  unfold width at *;omega

abbrev weighted (a c : I → M K) (s : Set I) (Z : M K) :=
  (scale (words c s Z)).comp (words a s)

abbrev code (a c : I → M K) (s : Set I) (S : Family K) (Z : M K) :=
  S.map (weighted a c s Z)

omit [Fintype I] in
theorem dim_code (a c : I → M K) (s : Set I) (S : Family K) (Z : M K) :
    finrank K (code a c s S Z) = readWidth a S (s ∩ seen c Z) := by
  have he : (weighted a c s Z).ker = perp (hull a (s ∩ seen c Z)) := by
    ext X
    rw [LinearMap.mem_ker,mem_perp_hull]
    constructor
    · intro h i hi
      have hh : trace (c i * Z) * trace (a i * X) = 0 := congrFun h ⟨i,hi.1⟩
      exact (mul_eq_zero.mp hh).resolve_left hi.2
    intro h
    funext i
    change trace (c i * Z) * trace (a i * X) = 0
    by_cases hz : trace (c i * Z) = 0
    · rw [hz,zero_mul]
    rw [h _ ⟨i.property,hz⟩,mul_zero]
  have hh := dim_map (weighted a c s Z) S
  rw [he] at hh
  have := read_sum a S (s ∩ seen c Z)
  unfold code;omega

theorem neutral (h : Skew a b c P Q s) (Z : M K) :
    finrank K (code a c s (byCols (normal Q)) Z) ≤ 2 := by
  obtain ⟨X,hX,hx,hxs⟩ := h.atom
  have hk : X ∈ perp (hull a (s ∩ seen c Z)) :=
    mem_perp_hull.mpr fun _ hi => by_contra fun hh => Set.disjoint_left.mp hxs hi.1 hh
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show X ∈ byCols (normal Q) ⊓ perp (hull a (s ∩ seen c Z)) from ⟨hX,hk⟩))
  rw [finrank_span_singleton hx] at hh
  have := read_sum a (byCols (normal Q)) (s ∩ seen c Z)
  rw [cols_dim,normal_line h.other] at this
  rw [dim_code];omega

theorem neutral' (h : Skew a b c P Q s) (X : M K) :
    finrank K (code c a s (byRows (normal P)) X) ≤ 2 := by
  have hh := h.dual.neutral Xᵀ
  rw [dim_code,← turn_rows,seen_transpose,turn_read] at hh
  rwa [dim_code]

section

variable {U W : M K}

theorem three (h : Skew a b c P Q s) (hU : U ∈ byCols (normal Q)) (hW : W ∈ byRows (normal P))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ seen c W))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ seen a U)) :
    3 ≤ finrank K (code a c s (byCols P) W ⊓ code c a s (byRows Q) U :
      Submodule K (s → K)) := by
  let L := code a c s (byCols P) W
  let R := code c a s (byRows Q) U
  have he : L ⊔ R ≤ (synth b s).ker := by
    apply sup_le
    · rintro _ ⟨X,hX,rfl⟩
      change synth b s (words c s W * words a s X) = 0
      rw [h.product hX (rows_sub h.align hW),normal_product hX hW]
    rintro _ ⟨Z,hZ,rfl⟩
    change synth b s (words a s U * words c s Z) = 0
    have hu := h.product (cols_sub h.dual.align hU) hZ
    rw [mul_comm,hu]
    exact normal_product hU (by rwa [normal_normal])
  have := (finrank_mono he).trans h.seven
  have heq := finrank_sup_add_finrank_inf_eq L R
  rw [← dim_code] at ha hc
  change 3 ≤ finrank K (L ⊓ R : Submodule K (s → K))
  unfold L R at *;omega

end

section

variable {W : M K}

theorem scalar (h : Skew a b c P Q s) (hX : X ∈ byCols P) (hY : Y ∈ byCols P)
    (hZ : Z ∈ byRows Q) (hW : W ∈ byRows Q) (hz : Z ∉ byRows (normal P))
    (he : Z * Y = W * X) : ∃ t : K, Y - t • X ∈ byCols (normal Q) := by
  obtain ⟨i,hi⟩ : ∃ i, Z i ∉ normal P := by
    by_contra! hsmall
    exact hz (mem_rows.mpr hsmall)
  have heq : normal P ⊔ K ∙ Z i = Q :=
    Submodule.eq_of_le_of_finrank_eq (sup_le h.align
      ((span_singleton_le_iff_mem _ _).mpr (mem_rows.mp hZ i)))
      (by rw [dim_extend hi,normal_line h.plane,h.other])
  obtain ⟨p,hp,x,hx,h₀⟩ := mem_sup.mp (heq.ge (mem_rows.mp hW i))
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx
  refine ⟨d,mem_cols.mpr fun j => normal_mem.mpr ?_⟩
  have hh : Z i ⬝ᵥ Yᵀ j = W i ⬝ᵥ Xᵀ j := congrFun (congrFun he i) j
  rw [← h₀,add_dotProduct,smul_dotProduct,normal_mem.mp hp _ (mem_cols.mp hX j),zero_add] at hh
  intro v hv
  obtain ⟨q,hq,y,hy,rfl⟩ := mem_sup.mp (heq.ge hv)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_comm,add_dotProduct,smul_dotProduct,transpose_sub,transpose_smul]
  change q ⬝ᵥ (Yᵀ j - d • Xᵀ j) + r • (Z i ⬝ᵥ (Yᵀ j - d • Xᵀ j)) = 0
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    normal_mem.mp hq _ (mem_cols.mp hY j),normal_mem.mp hq _ (mem_cols.mp hX j),hh]
  simp

theorem neutral_mul (h : Skew a b c P Q s) (hX : X ∈ byCols P) (hZ : Z ∈ byRows Q)
    (hx : X ∉ byCols (normal Q)) (he : Z * X = 0) : Z ∈ byRows (normal P) := by
  by_contra hz
  obtain ⟨t,ht⟩ := h.scalar (zero_mem _) hX hZ (zero_mem _) hz (by rw [he,Matrix.zero_mul])
  exact hx (by simpa using ht)

end

section

variable {U W A B : M K}

theorem exchange (h : Skew a b c P Q s) (hu : s ⊆ seen a U ∪ seen c W)
    (hx : X ∈ byCols P) (hz : Z ∈ byRows Q) (ha : A ∈ byCols P) (hb : B ∈ byRows Q)
    (he : weighted a c s W X = weighted c a s U Z)
    (hf : weighted a c s W A = weighted c a s U B) :
    Z * A = B * X := by
  rw [← h.product ha hz,← h.product hx hb]
  congr 1
  funext i
  have he' : trace (c i * W) * trace (a i * X) = trace (a i * U) * trace (c i * Z) := congrFun he i
  have hf' : trace (c i * W) * trace (a i * A) = trace (a i * U) * trace (c i * B) := congrFun hf i
  change trace (c i * Z) * trace (a i * A) = trace (c i * B) * trace (a i * X)
  rcases hu i.property with hi|hi
  · apply mul_left_cancel₀ (show trace (a i * U) ≠ 0 from hi)
    rw [← mul_assoc,← he',← mul_assoc,← hf']
    ring
  apply mul_left_cancel₀ (show trace (c i * W) ≠ 0 from hi)
  rw [mul_left_comm,hf',mul_left_comm (trace (c i * W)),he']
  ring

theorem neutral_match (h : Skew a b c P Q s) (hu : s ⊆ seen a U ∪ seen c W)
    (hx : X ∈ byCols P) (hz : Z ∈ byRows Q)
    (hx' : X ∉ byCols (normal Q)) (hz' : Z ∉ byRows (normal P))
    (he : weighted a c s W X = weighted c a s U Z)
    (h3 : 3 ≤ finrank K (code a c s (byCols P) W ⊓ code c a s (byRows Q) U :
      Submodule K (s → K))) :
    code a c s (byCols (normal Q)) W ≤ code c a s (byRows (normal P)) U := by
  let L := code a c s (byCols (normal Q)) W
  let H := code a c s (byCols P) W ⊓ code c a s (byRows Q) U
  let v := weighted a c s W X
  have hv : H ≤ L ⊔ K ∙ v := by
    rintro w ⟨⟨A,hA,hAw⟩,B,hB,hBw⟩
    obtain ⟨d,hd⟩ := h.scalar hx hA hz hB hz'
      (h.exchange hu hx hz hA hB he (hAw.trans hBw.symm))
    exact mem_sup.mpr ⟨_,⟨_,hd,rfl⟩,d • v,smul_mem _ _ (mem_span_singleton_self _),
      by rw [map_sub,map_smul,sub_add_cancel,hAw]⟩
  have hdim := finrank_sup_add_finrank_inf_eq L (K ∙ v)
  have := dim_line_le (K := K) v
  have : finrank K L ≤ 2 := h.neutral W
  have hH : 3 ≤ finrank K H := h3
  have hh := Submodule.eq_of_le_of_finrank_le hv (by omega)
  have ht : L ≤ code c a s (byRows Q) U :=
    le_trans le_sup_left (hh.ge.trans inf_le_right)
  rintro w ⟨A,hA,hAw⟩
  obtain ⟨B,hB,hBw⟩ := ht (show w ∈ L from ⟨A,hA,hAw⟩)
  have hv' := h.exchange hu hx hz (cols_sub h.dual.align hA) hB he (hAw.trans hBw.symm)
  rw [normal_product hA (by rwa [normal_normal] : Z ∈ byRows (normal (normal Q)))] at hv'
  exact ⟨_,h.neutral_mul hx hB hx' hv'.symm,hBw⟩

end

section

variable {U W : M K}

theorem matching (h : Skew a b c P Q s) (hu : s ⊆ seen a U ∪ seen c W)
    (hU : U ∈ byCols (normal Q)) (hW : W ∈ byRows (normal P))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ seen c W))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ seen a U)) :
    code a c s (byCols (normal Q)) W ≤ code c a s (byRows (normal P)) U := by
  let L := code a c s (byCols (normal Q)) W
  let R := code c a s (byRows (normal P)) U
  let H := code a c s (byCols P) W ⊓ code c a s (byRows Q) U
  have h3 := h.three hU hW ha hc
  obtain ⟨x,hx,hxl⟩ := outside (lt_of_le_of_lt (h.neutral W) (lt_of_lt_of_le (by decide : 2 < 3) h3))
  obtain ⟨y,hy,hyr⟩ := outside (lt_of_le_of_lt (h.neutral' U) (lt_of_lt_of_le (by decide : 2 < 3) h3))
  obtain ⟨w,⟨⟨A,hA,hAw⟩,B,hB,hBw⟩,hl,hr⟩ : ∃ w ∈ H, w ∉ L ∧ w ∉ R := by
    by_cases hxr : x ∈ R
    · by_cases hyl : y ∈ L
      · exact ⟨x+y,add_mem hx hy,
          fun h => hxl (by simpa only [add_sub_cancel_right] using sub_mem h hyl),
          fun h => hyr (by simpa only [add_sub_cancel_left] using sub_mem h hxr)⟩
      exact ⟨y,hy,hyl,hyr⟩
    exact ⟨x,hx,hxl,hxr⟩
  exact h.neutral_match hu hA hB (fun hn => hl ⟨_,hn,hAw⟩) (fun hn => hr ⟨_,hn,hBw⟩)
    (hAw.trans hBw.symm) h3

end

theorem two [Infinite K] (h : Skew a b c P Q s)
    (hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ active a (byCols (normal Q)))) :
    ∃ H : Submodule K (s → K), finrank K H ≤ 2 ∧
      ∀ X ∈ byCols (normal Q), ∀ Z ∈ byRows (normal P), words c s Z * words a s X ∈ H := by
  obtain ⟨U,hU,hUa⟩ := generic a (byCols (normal Q))
  obtain ⟨W,hW,hWc⟩ := generic c (byRows (normal P))
  let H := code c a s (byRows (normal P)) U
  refine ⟨H,h.neutral' U,?_⟩
  intro X hx Z hz
  have hh : ∀ B ∈ byRows (normal P), seen c B = active c (byRows (normal P)) →
      B ∈ H.comap (weighted c a s X) := by
    intro B hB hBc
    have hh := h.matching (U := U) (W := B) (by rwa [hUa,hBc]) hU hB
      (by rwa [hBc]) (by rwa [hUa])
    change words a s X * words c s B ∈ H
    rw [mul_comm]
    exact hh ⟨_,hx,rfl⟩
  obtain ⟨r,t,_,hrt,_,_,he,_⟩ := three_colors fun z : K => seen c (W + z • Z)
  have heq : seen c (W + r • Z) = active c (byRows (normal P)) := by
    refine Set.Subset.antisymm (seen_active c (add_mem hW (smul_mem _ _ hz))) ?_
    intro i hi
    by_contra hn
    have ht := he ▸ hn
    have hm := line_recover (A := (pairing (c i)).ker) hrt (x := W) (y := Z)
      (not_not.mp hn) (not_not.mp ht)
    exact (hWc.ge hi) hm.1
  rw [mul_comm]
  exact (line_recover hrt (hh _ (add_mem hW (smul_mem _ r hz)) heq)
    (hh _ (add_mem hW (smul_mem _ t hz)) (he.symm.trans heq))).2

section

variable {E : Type} [Field E] (f : K →+* E)

theorem grow_normal (P : Lines K) : grow f (normal P) = normal (grow f P) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine (grow_le f).mpr fun p hp => ?_
    rw [normal_mem]
    change grow f P ≤ (dotProductBilin E E (upVec f p)).ker
    refine (grow_le f).mpr fun x hx => ?_
    change upVec f p ⬝ᵥ upVec f x = 0
    simpa [dotProduct,upVec,map_sum] using congrArg f (normal_mem.mp hp _ hx)
  rw [grow_dim]
  have := normal_dim (grow f P)
  rw [grow_dim] at this
  have := normal_dim P
  omega

omit [Fintype I] in
theorem lift_vanish (hx : X ≠ 0) (hd : Disjoint s (seen a X)) :
    up f X ≠ 0 ∧ Disjoint s (seen (upList f a) (up f X)) := by
  constructor
  · intro hn
    apply hx
    apply Matrix.map_injective f.injective
    change X.map f = Matrix.map 0 f
    rw [Matrix.map_zero _ (map_zero f)]
    exact hn
  have hs : seen (upList f a) (up f X) = seen a X := by
    ext i
    change trace (up f (a i) * up f X) ≠ 0 ↔ trace (a i * X) ≠ 0
    rw [← up_mul,up_trace,map_ne_zero_iff f f.injective]
  rwa [hs]

theorem lift (h : Skew a b c P Q s) :
    Skew (upList f a) (upList f b) (upList f c) (grow f P) (grow f Q) s := by
  refine ⟨h.formula.baseChange f,(grow_dim f _).trans h.plane,(grow_dim f _).trans h.other,
    ?_,h.size,?_,?_,?_⟩
  · rw [← grow_normal]
    exact (grow_le f).mpr fun x hx => (grow_le f).mp le_rfl _ (h.align hx)
  · rw [← spread_cols,← spread_rows,active_up,active_up]
    exact h.scope
  · obtain ⟨X,hX,hx,hd⟩ := h.atom
    rw [← grow_normal]
    exact ⟨_,up_cols f hX,lift_vanish f hx hd⟩
  obtain ⟨Z,hZ,hz,hd⟩ := h.atom'
  rw [← grow_normal]
  exact ⟨_,up_rows f hZ,lift_vanish f hz hd⟩

def down (H : Submodule E (I → E)) : Submodule K (I → K) where
  carrier := {x | f ∘ x ∈ H}
  add_mem' := by
    intro x y hx hy
    change f ∘ (x + y) ∈ H
    rw [show f ∘ (x + y) = f ∘ x + f ∘ y from by ext;simp]
    exact add_mem hx hy
  smul_mem' := by
    intro d x hx
    change f ∘ (d • x) ∈ H
    rw [show f ∘ (d • x) = f d • (f ∘ x) from by ext;simp]
    exact smul_mem _ _ hx
  zero_mem' := by simp

theorem down_dim (H : Submodule E (I → E)) : finrank K (down f H) ≤ finrank E H := by
  induction H using WellFounded.induction (measure (fun H : Submodule E (I → E) => finrank E H)).wf with
  | h H ih =>
    by_cases hz : H = ⊥
    · have h₀ : down f H = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        have h₁ : f ∘ x ∈ H := hx
        rw [hz,mem_bot] at h₁
        rw [mem_bot]
        funext i
        apply f.injective
        rw [Pi.zero_apply,map_zero]
        exact congrFun h₁ i
      rw [h₀,finrank_bot]
      exact Nat.zero_le _
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx'
    let p : (I → E) →ₗ[E] E := LinearMap.proj i
    let q : (I → K) →ₗ[K] K := LinearMap.proj i
    have hl : H ⊓ p.ker < H := lt_of_le_not_ge inf_le_left fun hn => hi (hn hx).2
    have hlt := finrank_lt_finrank_of_lt hl
    have hm := ih _ hlt
    have he : down f (H ⊓ p.ker) = down f H ⊓ q.ker := by
      ext w
      change f ∘ w ∈ H ∧ f (w i) = 0 ↔ f ∘ w ∈ H ∧ w i = 0
      rw [map_eq_zero_iff f f.injective]
    rw [he] at hm
    have := dim_map q (down f H)
    have hh := ((down f H).map q).finrank_le
    rw [Module.finrank_self] at hh
    omega

end

theorem two_finite (h : Skew a b c P Q s)
    (hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ active a (byCols (normal Q)))) :
    ∃ H : Submodule K (s → K), finrank K H ≤ 2 ∧
      ∀ X ∈ byCols (normal Q), ∀ Z ∈ byRows (normal P), words c s Z * words a s X ∈ H := by
  let f := extension K
  obtain ⟨H,hd,hh⟩ := (h.lift f).two
    (by rwa [← grow_normal,← grow_normal,← spread_cols,← spread_rows,active_up,active_up])
    (by rwa [← grow_normal,← spread_cols,← spread_rows,active_up,Diag.spread_read])
    (by rwa [← grow_normal,← spread_cols,← spread_rows,active_up,Diag.spread_read])
  refine ⟨down f H,(down_dim f _).trans hd,?_⟩
  intro X hx Z hz
  have ha := up_cols f hx
  have hc := up_rows f hz
  rw [grow_normal] at ha hc
  change f ∘ (words c s Z * words a s X) ∈ H
  have he : f ∘ (words c s Z * words a s X) =
      words (upList f c) s (up f Z) * words (upList f a) s (up f X) := by
    funext i
    change f (trace (c i * Z) * trace (a i * X)) =
      trace (up f (c i) * up f Z) * trace (up f (a i) * up f X)
    rw [← up_mul,← up_mul,up_trace,up_trace,map_mul]
  rw [he]
  exact hh _ ha _ hc

theorem limit (h : Skew a b c P Q s) (hx : X ∈ byCols (normal Q)) :
    width b (s ∩ seen a X) + readWidth c (byRows Q) (s ∩ seen a X) ≤ (s ∩ seen a X).ncard := by
  have hh := h.formula.read_orth hx (cols_sends le_rfl) (Set.Subset.refl _)
    (t := seen a X \ s) (by exact Set.sdiff_subset) (C := byRows Q) (B := ⊤)
    (by rw [perp_cols,normal_normal]) (by
      intro Y _ Z hz i hi
      apply mul_eq_zero_of_right
      exact by_contra fun hn => hi.2 (h.scope ⟨⟨_,cols_sub h.dual.align hx,hi.1⟩,_,hz,hn⟩))
  rwa [read_top,Set.sdiff_sdiff_right_self,Set.inter_comm] at hh

omit [Fintype I] in
theorem private_test (a : I → M K) (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (ht : (t ∩ active a (byCols (normal Q))).Nonempty)
    (hr : readWidth a (byCols P) t ≤ 3) :
    ∃ Y ∈ byCols P, Y ∉ byCols (normal Q) ∧ Y ∈ perp (hull a t) := by
  let R := byCols P ⊓ perp (hull a t)
  have he : 3 ≤ finrank K R := by
    have := read_sum a (byCols P) t
    rw [cols_dim,hp] at this
    unfold R;omega
  by_contra! h
  have hl : R ≤ byCols (normal Q) := fun Y hy => by_contra fun hn => h Y hy.1 hn hy.2
  have hh := Submodule.eq_of_le_of_finrank_le hl (by rw [cols_dim,normal_line hq];omega)
  obtain ⟨i,hi,U,hU,hUi⟩ := ht
  exact hUi (mem_perp_hull.mp (hh.ge hU).2 _ hi)

theorem ruling (h : Skew a b c P Q s)
    (ht : (t ∩ active a (byCols (normal Q))).Nonempty)
    (hr : readWidth a (byCols P) t ≤ 3) (hu : s ⊆ t ∪ u) :
    ∃ R : Lines K, finrank K R = 1 ∧ byRows R ≤ hull b u := by
  obtain ⟨Y,hY,hy,hy'⟩ := private_test a h.plane h.other ht hr
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ Q, v ᵥ* Y ≠ 0 := by
    by_contra! hh
    apply hy
    refine mem_cols.mpr fun i => normal_mem.mpr fun v hv => ?_
    rw [dotProduct_comm]
    exact congrFun (hh v hv) i
  refine ⟨_,finrank_span_singleton hv',rows_ray.mpr fun p => ?_⟩
  have hh : dy p v * Y ∈ hull b u := h.formula.pair_image fun i hi =>
    (hu (h.scope ⟨⟨_,hY,hi.2⟩,_,dy_rows hv p,hi.1⟩)).resolve_left fun hi' =>
      hi.2 (mem_perp_hull.mp hy' _ hi')
  unfold dy at *
  rwa [vecMulVec_mul] at hh

end Skew

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace Skew

theorem no_cover (h : Skew a b c P Q s) (hn : Fintype.card I ≤ 22)
    (he : s ⊆ t ∪ u) (hf : t.ncard = 8) (hg : u.ncard = 8)
    (ha : width b t + readWidth c (byRows Q) t ≤ t.ncard)
    (hc : width b u + readWidth a (byCols P) u ≤ u.ncard)
    (ht' : (u ∩ active a (byCols (normal Q))).Nonempty)
    (hu' : (t ∩ active c (byRows (normal P))).Nonempty) : False := by
  have hw := read_union b ⊤ t u
  have hv := read_mono b ⊤ he
  rw [read_top,read_top,read_top] at hw
  rw [read_top,read_top] at hv
  have := h.seven
  have := synth_dim b s
  have := h.size
  by_cases hl : readWidth a (byCols P) u ≤ 3
  · obtain ⟨R,hr,hr'⟩ := h.ruling ht' hl (by rwa [Set.union_comm])
    have hr'' : readWidth c (byRows Q) t ≤ 3 := by
      by_contra! hsmall
      have := h.formula.cycle.panel_cut hn hr hr' (by omega)
      omega
    obtain ⟨Y,hY,hy,hy'⟩ := private_test a h.plane h.other ht' hl
    have hu'' := hu'
    rw [← flip_active,turn_rows] at hu''
    rw [← turn_read,turn_rows] at hr''
    obtain ⟨B,hB,hb,hb'⟩ := private_test (flipList c) h.other h.plane hu'' hr''
    rw [← turn_rows,turn_mem] at hB hb
    apply hb
    apply h.neutral_mul hY hB hy
    rw [← h.product hY hB]
    have hz : words c s Bᵀ * words a s Y = 0 := by
      funext i
      rcases he i.property with hi|hi
      · have hb0 := mem_perp_hull.mp hb' _ hi
        have hbo : trace (c i * Bᵀ) = 0 := by
          by_contra h₀
          exact (seen_transpose c Bᵀ).ge h₀ (by rwa [transpose_transpose])
        exact mul_eq_zero_of_left hbo _
      exact mul_eq_zero_of_right _ (mem_perp_hull.mp hy' _ hi)
    rw [hz,map_zero]
  have hr : readWidth c (byRows Q) t ≤ 3 := by omega
  rw [← flip_active,turn_rows] at hu'
  rw [← turn_read,turn_rows] at hr
  obtain ⟨R,hr,hr'⟩ := h.dual.ruling hu' hr he
  have := h.dual.formula.cycle.panel_cut hn hr hr' (by rw [flip_width];omega)
  omega

end Skew

end

namespace Skew

omit [Fintype I] in
theorem separates (a : I → M K) (hS : finrank K S = 6) (hT : finrank K T = 3)
    (ht : T ≤ S) (hr : 5 ≤ readWidth a S t) (i : I) :
    ∃ X ∈ T, i ∉ seen a X ∧ (t ∩ seen a X).Nonempty := by
  have hc : 2 ≤ finrank K (cut a T i) := by
    by_cases hi : i ∈ active a T
    · have h := dim_cut a T hi
      unfold cut
      omega
    have hh : T ≤ cut a T i := fun X hx => ⟨hx,by_contra fun hn => hi ⟨_,hx,hn⟩⟩
    exact le_trans (by omega) (finrank_mono hh)
  have := read_sum a S t
  obtain ⟨X,hx,hx'⟩ := outside (A := cut a T i) (B := S ⊓ perp (hull a t)) (by omega)
  refine ⟨X,hx.1,fun h => h hx.2,?_⟩
  by_contra hn
  exact hx' ⟨ht hx.1,mem_perp_hull.mpr fun j hj => by_contra fun he => hn ⟨_,hj,he⟩⟩

theorem at_two {H : Submodule K (I → K)} (hd : finrank K H ≤ 2)
    {x y w : I → K} (hx : x ∈ H) (hy : y ∈ H) (hw : w ∈ H)
    (hi : x i ≠ 0) (hy0 : y i = 0) (hj : y j ≠ 0)
    (hwi : w i = 0) (hwj : w j = 0) : w = 0 := by
  let p : (I → K) →ₗ[K] K := LinearMap.proj i
  let q : (I → K) →ₗ[K] K := LinearMap.proj j
  have h₁ : H ⊓ p.ker < H := lt_of_le_not_ge inf_le_left fun hn => hi (hn hx).2
  have h₂ : (H ⊓ p.ker) ⊓ q.ker < H ⊓ p.ker :=
    lt_of_le_not_ge inf_le_left fun hn => hj (hn (show y ∈ H ⊓ p.ker from ⟨hy,hy0⟩)).2
  have := finrank_lt_finrank_of_lt h₁
  have := finrank_lt_finrank_of_lt h₂
  have he : (H ⊓ p.ker) ⊓ q.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hh : w ∈ (H ⊓ p.ker) ⊓ q.ker := ⟨⟨hw,hwi⟩,hwj⟩
  rwa [he,mem_bot] at hh

theorem separate (h : Skew a b c P Q s)
    (hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ active a (byCols (normal Q)))) :
    ∃ X ∈ byCols (normal Q), ∃ Z ∈ byRows (normal P),
      ((s ∩ seen a X) ∩ active c (byRows (normal P))).Nonempty ∧
      ((s ∩ seen c Z) ∩ active a (byCols (normal Q))).Nonempty ∧
      Disjoint (s ∩ seen a X) (s ∩ seen c Z) := by
  obtain ⟨H,hd,hh⟩ := h.two_finite hu ha hc
  have ea := separates a (show finrank K (byCols P) = 6 by rw [cols_dim,h.plane])
    (show finrank K (byCols (normal Q)) = 3 by rw [cols_dim,normal_line h.other])
    (cols_sub h.dual.align) ha
  have ec := separates c (show finrank K (byRows Q) = 6 by rw [rows_dim,h.other])
    (show finrank K (byRows (normal P)) = 3 by rw [rows_dim,normal_line h.plane])
    (rows_sub h.align) hc
  obtain ⟨k,_⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by rw [h.size];decide)
  obtain ⟨A,hA,_,i,⟨hi,B,hB,hBi⟩,hAi⟩ := ea k
  obtain ⟨X,hX,hXi,j,⟨hj,C,hC,hCj⟩,hXj⟩ := ea i
  obtain ⟨Z,hZ,hZj,l,⟨hl,hl'⟩,hZl⟩ := ec j
  have hw := at_two (i := (⟨i,hi⟩ : s)) (j := (⟨j,hj⟩ : s)) hd
    (hh _ hA _ hB) (hh _ hX _ hC) (hh _ hX _ hZ)
    (mul_ne_zero hBi hAi) (mul_eq_zero_of_right _ (not_not.mp hXi))
    (mul_ne_zero hCj hXj) (mul_eq_zero_of_right _ (not_not.mp hXi))
    (mul_eq_zero_of_left (not_not.mp hZj) _)
  exact ⟨_,hX,_,hZ,⟨j,⟨hj,hXj⟩,_,hC,hCj⟩,⟨l,⟨hl,hZl⟩,hl'⟩,Set.disjoint_left.mpr fun m hm hm' =>
    mul_ne_zero hm'.2 hm.2 (congrFun hw ⟨m,hm.1⟩)⟩

end Skew

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace Skew

theorem short (h : Skew a b c P Q s) (hn : Fintype.card I ≤ 22)
    (hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)))
    (ha : 5 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))))
    (hc : 5 ≤ readWidth c (byRows Q) (s ∩ active a (byCols (normal Q)))) :
    (∃ X ∈ byCols (normal Q), (s ∩ seen a X).Nonempty ∧ (s ∩ seen a X).ncard ≤ 7) ∨
    (∃ Z ∈ byRows (normal P), (s ∩ seen c Z).Nonempty ∧ (s ∩ seen c Z).ncard ≤ 7) := by
  obtain ⟨X,hX,Z,hZ,ht,hu',hd⟩ := h.separate hu ha hc
  let t := s ∩ seen a X
  let u := s ∩ seen c Z
  by_cases hsmall : t.ncard ≤ 7
  · exact Or.inl ⟨_,hX,ht.mono Set.inter_subset_left,hsmall⟩
  by_cases hsmall' : u.ncard ≤ 7
  · exact Or.inr ⟨_,hZ,hu'.mono Set.inter_subset_left,hsmall'⟩
  have hsub : t ∪ u ⊆ s := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have he : (t ∪ u).ncard = t.ncard + u.ncard := Set.ncard_union_eq hd
  have := Set.ncard_mono hsub
  have := h.size
  have hh := h.dual.limit (X := Zᵀ) (by rwa [← turn_rows,turn_mem,transpose_transpose])
  rw [seen_transpose,flip_width,← turn_cols,turn_read] at hh
  exact (h.no_cover hn (Set.eq_of_subset_of_ncard_le hsub (by omega)).ge (by omega)
    (by omega) (h.limit hX) hh hu' ht).elim

end Skew

end

namespace Skew

theorem charge (h : Formula a b c) (hl : S ≤ byCols P)
    (hm : active a S ∩ active c (byRows (normal P)) ⊆ s) (ht : t ⊆ s) :
    width b s + readWidth a S ((s \ t) ∩ active c (byRows (normal P))) + t.ncard ≤
      width b t + s.ncard := by
  let f := extension K
  let V := byRows (normal P)
  let u := (s \ t) ∩ active c V
  let r := t ∪ u
  obtain ⟨Z,hz,he⟩ := generic (upList f c) (spread f V)
  rw [active_up] at he
  have hz' : Z ∈ perp (byCols (grow f P)) := by
    rwa [← spread_cols,← spread_ann,perp_cols]
  have H : Formula (upList f a) (upList f b) (upList f c) := h.baseChange f
  have h₁ := H.projected_relations
    (cols_sends (show spread f S ≤ byCols (grow f P) by
      rw [← spread_cols];exact spread_mono f hl))
    (Set.subset_union_left (t := s)) hz' (u := u) (t := t)
    (by rw [he];exact Set.inter_subset_right) (by
      rw [active_up,he]
      intro i hi
      by_cases hi' : i ∈ t
      · exact Or.inr hi'
      exact Or.inl ⟨⟨hi.1.elim (fun h => hm ⟨h,hi.2⟩) id,hi'⟩,hi.2⟩)
    (fun _ hi => Or.inr hi.1.1)
  rw [up_hull,← spread_ann,Diag.spread_read,Diag.spread_read] at h₁
  have hr : r ⊆ s := Set.union_subset ht fun _ hi => hi.1.1
  have h₂ : width b r ≤ readWidth b (perp (hull b t)) (r \ t) + width b t :=
    dim_shortened _ _ _
  have hs : r \ t = u := Set.ext fun i => ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,h.1.2⟩⟩
  have hd := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ r from Set.subset_union_left)
  rw [hs] at h₂ hd
  have := width_drop b hr
  change width b s + readWidth a S u + t.ncard ≤ _
  omega

theorem wide (h : Skew a b c P Q s) : 9 ≤ width b s := by
  have := h.seven
  have := h.size
  have := synth_dim b s
  omega

theorem bound (h : Skew a b c P Q s) (ht : t ⊆ s) :
    9 + readWidth a (byCols P) ((s \ t) ∩ active c (byRows (normal P))) + t.ncard ≤
      width b t + 16 := by
  have := h.wide
  have := h.size
  have := charge h.formula (le_refl (byCols P)) (fun _ hi =>
    h.scope ⟨hi.1,active_mono _ (rows_sub h.align) hi.2⟩) ht
  omega

theorem narrow (h : Skew a b c P Q s) (ht : t ⊆ s)
    (hy : readWidth a (byCols P) t ≤ readWidth a (byCols (normal Q)) t)
    (ha : 4 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))))
    (hd : readWidth a (byCols P) t ≤ 2) : t.ncard ≤ 5 := by
  let S := byCols P ⊓ perp (hull a t)
  have he : 9 ≤ width b (s \ t) := by
    have hh := corner_bound (S := S) (L := hull b (s \ t)) h.plane h.other h.align inf_le_left
      (fun X hx Z hz => h.formula.pair_image fun i hi =>
        ⟨h.scope ⟨seen_active a hx.1 hi.2,seen_active c hz hi.1⟩,
          fun hi' => hi.2 (mem_perp_hull.mp hx.2 _ hi')⟩)
    have he := finrank_mono (show S ⊓ byCols (normal Q) ≤ byCols (normal Q) ⊓ perp (hull a t)
      from fun _ hx => ⟨hx.2,hx.1.2⟩)
    have h₁ := read_sum a (byCols P) t
    have h₂ := read_sum a (byCols (normal Q)) t
    rw [cols_dim,h.plane] at h₁
    rw [cols_dim,normal_line h.other] at h₂
    unfold width S at *
    omega
  have hh := charge h.formula (show S ≤ byCols P from inf_le_left)
    (s := s \ t) (by
      rintro i ⟨⟨X,hx,hi⟩,hi'⟩
      exact ⟨h.scope ⟨⟨X,hx.1,hi⟩,active_mono _ (rows_sub h.align) hi'⟩,
        fun hi' => hi (mem_perp_hull.mp hx.2 _ hi')⟩)
    (Set.empty_subset _)
  rw [Set.sdiff_empty,Set.ncard_empty,add_zero] at hh
  have h₁ := read_drop a (byCols P) (s ∩ active c (byRows (normal P))) t
  rw [show (s ∩ active c (byRows (normal P))) \ t =
    (s \ t) ∩ active c (byRows (normal P)) by ext;simp;tauto] at h₁
  have := h.size
  have := width_le b (∅ : Set I)
  rw [Set.ncard_empty] at this
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  unfold S at hh
  omega

end Skew

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

section

variable {d e G H R D : Set I}

namespace Skew

structure View (a b c : I → M F₃) (P Q : Lines F₃) (s d t : Set I) (T : Family F₃) : Prop
    extends Skew a b c P Q s where
  length : Fintype.card I ≤ 22
  extra : d.ncard = 3
  inside : active a (byCols P) ⊆ s ∪ d
  support : t = s ∩ active c (byRows (normal P))
  pencil : T ≤ byRows (normal P)
  dim : finrank F₃ T = 2
  reads : ∀ Z ∈ T, Z ≠ 0 → 8 ≤ (s ∩ seen c Z).ncard
  large : ∀ X ∈ byCols (normal Q), (s ∩ seen a X).Nonempty → 8 ≤ (s ∩ seen a X).ncard
  covers : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P))

namespace View

theorem sub (h : View a b c P Q s d t T) : t ⊆ s := h.support.le.trans Set.inter_subset_left

theorem hits (h : View a b c P Q s d t T) (hz : Z ∈ T) : s ∩ seen c Z ⊆ t :=
  fun _ hi => h.support.ge ⟨hi.1,Z,h.pencil hz,hi.2⟩

theorem eleven (h : View a b c P Q s d t T) : 11 ≤ t.ncard := by
  have he (Z) (hz : Z ∈ T) (hz' : Z ≠ 0) : 8 ≤ wt (maskList c t) Z := by
    rw [wt,mask_seen]
    exact (h.reads Z hz hz').trans (Set.ncard_mono fun i hi => ⟨h.hits hz hi,hi.2⟩)
  have := (counts (by decide) (mask_sub _ _ _) he).2.1 h.dim
  omega

theorem limits (h : View a b c P Q s d t T) (hu : u ⊆ s) :
    (4 ≤ u.ncard → 2 ≤ readWidth a (byCols P) u) ∧
    (8 ≤ u.ncard → 3 ≤ readWidth a (byCols P) u) ∧
    (11 ≤ u.ncard → 4 ≤ readWidth a (byCols P) u) := by
  let L := byCols P ⊓ perp (hull a u)
  have he : readWidth a (byCols P) u + finrank F₃ L = 6 := by
    rw [show L = _ from rfl, read_sum,cols_dim,h.plane]
  have ha : active a L ⊆ (s \ u) ∪ d := by
    rintro i ⟨X,⟨hx,hy⟩,hi⟩
    exact (h.inside ⟨X,hx,hi⟩).imp_left fun hu =>
      ⟨hu,fun ht => hi (mem_perp_hull.mp hy _ ht)⟩
  have := Set.ncard_union_le (s \ u) d
  have := Set.ncard_sdiff_add_ncard_of_subset hu
  have := h.size
  have := h.extra
  have hl : L ≤ byCols P := inf_le_left
  refine ⟨?_,?_,?_⟩ <;> intro hn <;> by_contra! hsmall
  · have := h.formula.panel_five h.length h.plane hl (by omega) ha
    omega
  · have := h.formula.four_support h.length h.plane hl (by omega) ha
    omega
  have := three_lb I h.plane hl (by omega) (h.formula.computes ha)
  omega

theorem four (h : View a b c P Q s d t T) : 4 ≤ readWidth a (byCols P) t :=
  (h.limits h.sub).2.2 h.eleven

theorem projected (h : View a b c P Q s d t T)
    (hsmall : (s \ u).ncard ≤ 7) :
    2 ≤ readWidth a (byCols (normal Q)) u := by
  by_contra! hlow
  let L := byCols (normal Q) ⊓ perp (hull a u)
  have he := read_sum a (byCols (normal Q)) u
  rw [cols_dim,normal_line h.other] at he
  have ha : active a L ⊆ d := by
    rintro i ⟨X,⟨hx,hy⟩,hi⟩
    refine (h.inside ⟨X,cols_sub h.dual.align hx,hi⟩).resolve_left fun his => ?_
    have hl := h.large X hx ⟨_,his,hi⟩
    have hh : s ∩ seen a X ⊆ s \ u := fun j hj =>
      ⟨hj.1,fun h => hj.2 (mem_perp_hull.mp hy j h)⟩
    have := Set.ncard_mono hh
    omega
  have := h.formula.panel_pencil_cols h.length (normal_line h.other)
    (show L ≤ byCols (normal Q) from inf_le_left) (by unfold L;omega) ha
  have := h.extra
  omega

theorem private_cost (h : View a b c P Q s d t T) (hr : readWidth a (byCols P) t ≤ 4) :
    3 ≤ readWidth c (byRows Q) (s \ t) := by
  have := h.eleven
  have := h.size
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have hp := h.projected (u := t) (by omega)
  have h₁ := read_sum a (byCols P) t
  have h₂ := read_sum a (byCols (normal Q)) t
  rw [cols_dim,h.plane] at h₁
  rw [cols_dim,normal_line h.other] at h₂
  obtain ⟨X,⟨hx,hx'⟩,he⟩ := outside (A := byCols P ⊓ perp (hull a t))
    (B := byCols (normal Q) ⊓ perp (hull a t)) (by omega)
  have hl : byRows Q ⊓ perp (hull c (s \ t)) ≤ byRows (normal P) := by
    rintro Z ⟨hz,hz'⟩
    apply h.toSkew.neutral_mul hx hz (fun hn => he ⟨hn,hx'⟩)
    rw [← h.toSkew.product hx hz]
    have hw : words c s Z * words a s X = 0 := by
      funext i
      by_cases hi : i.val ∈ t
      · exact mul_eq_zero_of_right _ (mem_perp_hull.mp hx' _ hi)
      exact mul_eq_zero_of_left (mem_perp_hull.mp hz' _ ⟨i.property,hi⟩) _
    rw [hw,map_zero]
  have hh := finrank_mono hl
  have hm := read_sum c (byRows Q) (s \ t)
  rw [rows_dim,h.other] at hm
  rw [rows_dim,normal_line h.plane] at hh
  omega

theorem ceiling (h : View a b c P Q s d t T) (hr : readWidth a (byCols P) t ≤ 4) :
    t.ncard ≤ width b t + 4 := by
  have hh := h.toSkew.dual.bound h.sub
  have he : s \ t ⊆ active a (byCols (normal Q)) := fun i hi =>
    (h.covers hi.1).resolve_right (fun hc => hi.2 (h.support.ge ⟨hi.1,hc⟩))
  rw [← turn_cols,flip_active,Set.inter_eq_self_of_subset_left he,← turn_rows,turn_read,flip_width] at hh
  have := h.private_cost hr
  omega

theorem group (h : View a b c P Q s d t T) (hr : readWidth a (byCols P) t ≤ 4)
    (hz : Z ∈ T) (hz' : Z ≠ 0) :
    readWidth a (byCols P) (t \ seen c Z) ≤ 1 ∧ (t \ seen c Z).ncard ≤ 3 := by
  let v := s ∩ seen c Z
  have hh := h.toSkew.dual.limit (X := Zᵀ)
    (by rw [← turn_rows,turn_mem,transpose_transpose];exact h.pencil hz)
  rw [seen_transpose,flip_width,← turn_cols,turn_read] at hh
  have hu := charge h.formula (le_refl (byCols P)) (s := t)
    (fun i hi => h.support.ge ⟨h.scope ⟨hi.1,active_mono _ (rows_sub h.align) hi.2⟩,hi.2⟩)
    (h.hits hz)
  have he : (t \ (s ∩ seen c Z)) ∩ active c (byRows (normal P)) = t \ seen c Z := by
    ext i
    exact ⟨fun hi => ⟨hi.1.1,fun hn => hi.1.2 ⟨h.sub hi.1.1,hn⟩⟩,
      fun hi => ⟨⟨hi.1,fun hn => hi.2 hn.2⟩,(h.support.le hi.1).2⟩⟩
  rw [he] at hu
  have := (h.limits (u := s ∩ seen c Z) Set.inter_subset_left).2.1 (h.reads _ hz hz')
  have := h.ceiling hr
  have hw : readWidth a (byCols P) (t \ seen c Z) ≤ 1 := by omega
  have := (h.limits (u := t \ seen c Z) (Set.sdiff_subset.trans h.sub)).1
  exact ⟨hw,by omega⟩

theorem on_pencil (h : View a b c P Q s d t T) : t ⊆ active c T := by
  obtain ⟨Z,hZ,hz,hs⟩ := h.atom'
  have hn : Z ∉ T := by
    intro ht
    have := h.reads Z ht hz
    rw [Set.disjoint_iff_inter_eq_empty.mp hs,Set.ncard_empty] at this
    omega
  have he : T ⊔ F₃ ∙ Z = byRows (normal P) := Submodule.eq_of_le_of_finrank_eq
    (sup_le h.pencil ((span_singleton_le_iff_mem _ _).mpr hZ))
    (by rw [dim_extend hn,h.dim,rows_dim,normal_line h.plane])
  intro i hi
  obtain ⟨his,Y,hy,hy'⟩ := h.support.le hi
  obtain ⟨A,hA,B,hB,rfl⟩ := mem_sup.mp (he.ge hy)
  refine ⟨A,hA,fun ha => hy' ?_⟩
  have hh : i ∉ seen c B := fun hb => Set.disjoint_left.mp hs his
    (by rw [← active_line];exact ⟨_,hB,hb⟩)
  rw [Matrix.mul_add,trace_add,ha,not_not.mp hh,zero_add]

abbrev triples (c : I → M F₃) (t : Set I) (T : Family F₃) : Set I :=
  {i | ∃ Z ∈ T, Z ≠ 0 ∧ (t \ seen c Z).ncard = 3 ∧ i ∈ t \ seen c Z}

omit [Fintype I] in
theorem triples_sub : triples c t T ⊆ t := by
  rintro i ⟨_,_,_,_,hi⟩
  exact hi.1

theorem many (h : View a b c P Q s d t T) (hr : readWidth a (byCols P) t ≤ 4) :
    9 ≤ (triples c t T).ncard := by
  let R := triples c t T
  have cap (Z) (hz : Z ∈ T) (hz' : Z ≠ 0) :
      2 * (t \ seen c Z).ncard + ((t \ seen c Z) \ R).ncard ≤ 6 := by
    have := (h.group hr hz hz').2
    by_cases he : (t \ seen c Z).ncard = 3
    · have hsub : t \ seen c Z ⊆ R := fun _ hi => ⟨Z,hz,hz',he,hi⟩
      rw [Set.sdiff_eq_empty.mpr hsub,Set.ncard_empty,he]
    have := Set.ncard_mono (Set.sdiff_subset : (t \ seen c Z) \ R ⊆ _)
    omega
  obtain ⟨X,hx,hx'⟩ := nonzero_of_dim (A := T) (by rw [h.dim];decide)
  obtain ⟨Y,hy,hy'⟩ := outside (A := T) (B := F₃ ∙ X)
    (by rw [h.dim,finrank_span_singleton hx'];decide)
  have he : Apart F₃ X Y := ⟨hx',hy'⟩
  let A := t \ seen c X
  let B := t \ seen c Y
  let C := t \ seen c (X + Y)
  let D := t \ seen c (X - Y)
  have hsub : t ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro i hi
    have hz : ∀ r s : F₃, r = 0 ∨ s = 0 ∨ r+s = 0 ∨ r-s = 0 := by decide
    rcases hz (trace (c i * X)) (trace (c i * Y)) with h|h|h|h
    · exact Or.inl (Or.inl ⟨hi,not_not.mpr h⟩)
    · exact Or.inl (Or.inr ⟨hi,not_not.mpr h⟩)
    · exact Or.inr (Or.inl ⟨hi,not_not.mpr (by rw [Matrix.mul_add,trace_add,h])⟩)
    exact Or.inr (Or.inr ⟨hi,not_not.mpr (by rw [Matrix.mul_sub,trace_sub,h])⟩)
  have count {s a b c d : Set I} (hs : s ⊆ (a ∪ b) ∪ (c ∪ d)) :
      s.ncard ≤ a.ncard + b.ncard + (c.ncard + d.ncard) :=
    (Set.ncard_mono hs).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)))
  have hh := Set.sdiff_subset_sdiff hsub (Set.Subset.refl R)
  rw [Set.union_sdiff_distrib,Set.union_sdiff_distrib,Set.union_sdiff_distrib] at hh
  have := count hh
  have := count hsub
  have := cap _ hx hx'
  have := cap _ hy he.ne
  have := cap _ (add_mem hx hy) he.add_nonzero
  have := cap _ (sub_mem hx hy) he.sub_nonzero
  have := Set.ncard_sdiff_add_ncard_of_subset (show R ⊆ t from triples_sub)
  have := h.eleven
  change 9 ≤ R.ncard
  unfold A B C D at *
  omega

omit [Fintype I] in
theorem two_points (a : I → M F₃) (hr : 2 ≤ readWidth a S R) :
    ∃ i ∈ R, ∃ j ∈ R, 2 ≤ readWidth a S {i,j} := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp (show ¬ R ⊆ (active a S)ᶜ by
    intro he;have := (read_zero _ _ _).mpr he;omega)
  have hc := dim_cut a S (not_not.mp hi')
  obtain ⟨X,hx,hx'⟩ := outside (A := cut a S i) (B := S ⊓ perp (hull a R))
    (by have := read_sum a S R;unfold cut;omega)
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ R, j ∈ seen a X := by
    by_contra! h
    exact hx' ⟨hx.1,mem_perp_hull.mpr fun j hj => not_not.mp (h j hj)⟩
  have he : S ⊓ perp (hull a {i,j}) < cut a S i := by
    refine lt_of_le_not_ge (fun _ h => ⟨h.1,mem_perp_hull.mp h.2 _ (by simp : i ∈ ({i,j} : Set I))⟩)
      fun hn => hj' (mem_perp_hull.mp (hn hx).2 _ (by simp))
  have hh := finrank_lt_finrank_of_lt he
  unfold cut at hh
  have := read_sum a S {i,j}
  exact ⟨_,hi,_,hj,by omega⟩

theorem five (h : View a b c P Q s d t T) : 5 ≤ readWidth a (byCols P) t := by
  by_contra! hsmall
  have hr : readWidth a (byCols P) t ≤ 4 := by omega
  have hsub : triples c t T ⊆ s := triples_sub.trans h.sub
  have hh := h.projected (u := triples c t T) (by
    have := h.size; have := h.many hr;have := Set.ncard_sdiff_add_ncard_of_subset hsub;omega)
  obtain ⟨i,⟨X,hX,hx,hG,hi⟩,j,⟨Y,hY,hy,hH,hj⟩,hij⟩ := two_points a hh
  let G := t \ seen c X
  let H := t \ seen c Y
  have he : ({i,j} : Set I) ⊆ G ∪ H := by
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk
    · exact Or.inl hi
    rw [Set.mem_singleton_iff.mp hk]
    exact Or.inr hj
  have hw := hij.trans (read_mono a (byCols (normal Q)) he)
  have h' := (read_subspace a (G ∪ H) (cols_sub h.dual.align))
  have hx' : readWidth a (byCols P) G ≤ 1 := (h.group hr hX hx).1
  have hy' : readWidth a (byCols P) H ≤ 1 := (h.group hr hY hy).1
  have ha : Apart F₃ X Y := by
    refine ⟨hx,fun hn => ?_⟩
    have hc : G ⊆ H := fun k hk => ⟨hk.1,fun h => hk.2
      (by rw [← active_line];exact ⟨_,hn,h⟩)⟩
    rw [Set.union_eq_self_of_subset_left hc] at hw
    have := read_subspace a H (cols_sub h.dual.align)
    omega
  have hd : Disjoint G H := Set.disjoint_left.mpr fun k hk hk' =>
    ((ha.seen_union h.dim hX hY c).ge (h.on_pencil hk.1)).elim hk.2 hk'.2
  have hsz : (G ∪ H).ncard = 6 := by rw [Set.ncard_union_eq hd,hG,hH]
  have := read_union a (byCols P) G H
  have h₄ := h.four
  rw [h.support] at h₄
  have h₅ := h.toSkew.narrow (t := G ∪ H)
    (Set.union_subset (Set.sdiff_subset.trans h.sub) (Set.sdiff_subset.trans h.sub))
    (by omega) h₄ (by omega)
  omega

end View

end Skew

end

theorem Formula.skew (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hw : wt a X = 3) (hz : Z.rank = 1) (hu : wt c Z = 3)
    (hd : Disjoint (seen a X) (seen c Z)) :
    Skew a b c (normal (rPart Z)) (normal (cPart X)) ((seen a X ∪ seen c Z)ᶜ) := by
  let d := seen a X
  let e := seen c Z
  let s := (d ∪ e)ᶜ
  let P := normal (rPart Z)
  let Q := normal (cPart X)
  have hp := plane_normal ((rPart_dim Z).trans hz)
  have hq := plane_normal ((cPart_dim X).trans hx)
  have hp' : normal P = rPart Z := normal_normal _
  have hq' : normal Q = cPart X := normal_normal _
  have he : byCols P = perp (hull a e) := by
    have := h.cycle.cycle.right_at_min (X := Z) (by rw [hu,hz])
    rw [show hull a e = _ from this,perp_rows]
  have hf : byRows Q = perp (hull c d) := by
    have := h.left_at_min (X := X) (by rw [hw,hx])
    rw [show hull c d = _ from this,perp_cols]
  have ha : Z ∈ byRows Q := by
    rw [hf]
    exact mem_perp_hull.mpr fun i hi => by_contra fun he => Set.disjoint_left.mp hd hi he
  refine ⟨h,hp,hq,hp'.le.trans (rPart_le.mpr ha),?_,?_,
    ⟨X,by rw [hq'];exact columns X,?_,Set.disjoint_left.mpr fun i hi hi' => hi (Or.inl hi')⟩,
    ⟨Z,by rw [hp'];exact row_space Z,?_,Set.disjoint_left.mpr fun i hi hi' => hi (Or.inr hi')⟩⟩
  · have hh := ncard_parts (d ∪ e)
    rw [Set.ncard_union_eq hd,show d.ncard = 3 from hw,show e.ncard = 3 from hu] at hh
    have := Near.twenty_two h
    change (d ∪ e)ᶜ.ncard = 16
    omega
  · change active a (byCols P) ∩ active c (byRows Q) ⊆ s
    rw [he,hf]
    exact fun _ hi hh => hh.elim (perp_scope _ _ hi.2) (perp_scope _ _ hi.1)
  · rintro rfl; simp at hx
  rintro rfl; simp at hz

variable {d e G H R D : Set I}

namespace Skew

structure Sides (a b c : I → M F₃) (P Q : Lines F₃) (s d e : Set I) : Prop
    extends Skew a b c P Q s where
  length : Fintype.card I ≤ 22
  left : d.ncard = 3
  right : e.ncard = 3
  outer : active a (byCols P) ⊆ s ∪ d
  outer' : active c (byRows Q) ⊆ s ∪ e

namespace Sides

theorem swap (h : Sides a b c P Q s d e) :
    Sides (flipList c) (flipList b) (flipList a) Q P s e d := by
  refine ⟨h.dual,h.length,h.right,h.left,?_,?_⟩
  · rw [← turn_rows,flip_active];exact h.outer'
  rw [← turn_cols,flip_active];exact h.outer

theorem five (h : Sides a b c P Q s d e)
    (hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)))
    (ha : ∀ X ∈ byCols (normal Q), (s ∩ seen a X).Nonempty → 8 ≤ (s ∩ seen a X).ncard)
    (hc : ∀ Z ∈ byRows (normal P), (s ∩ seen c Z).Nonempty → 8 ≤ (s ∩ seen c Z).ncard) :
    5 ≤ readWidth a (byCols P) (s ∩ active c (byRows (normal P))) := by
  obtain ⟨Z,hZ,hz,hs⟩ := h.atom'
  have he : seen c Z ⊆ e := fun _ hi =>
    (h.outer' ⟨Z,rows_sub h.align hZ,hi⟩).resolve_left (fun hn => Set.disjoint_left.mp hs hn hi)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen c Z).ncard ≠ 0 by
    have := h.formula.cycle.cycle.weight Z
    have := rank_nonzero hz
    unfold wt at *;omega)
  let T := cut c (byRows (normal P)) i
  have ht : finrank F₃ T = 2 := by
    have hh := dim_cut c (byRows (normal P)) (show i ∈ _ from ⟨Z,hZ,hi⟩)
    rw [rows_dim,normal_line h.plane] at hh
    unfold T cut;omega
  apply View.five (T := T) (d := d) (s := s)
  refine ⟨h.toSkew,h.length,h.left,h.outer,rfl,cut_le,ht,?_,ha,hu⟩
  intro Y hY hy
  refine hc Y hY.1 ?_
  by_contra hn
  have hh : seen c Y ⊆ e \ {i} := by
    intro j hj
    refine ⟨(h.outer' ⟨Y,rows_sub h.align hY.1,hj⟩).resolve_left fun h => hn ⟨_,h,hj⟩,?_⟩
    rintro rfl
    exact hj hY.2
  have hm := Set.ncard_mono hh
  rw [Set.ncard_sdiff_singleton_of_mem (he hi),h.right] at hm
  have := h.formula.cycle.cycle.weight Y
  have := rank_nonzero hy
  unfold wt at *;omega

end Sides

end Skew

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Ds

open Matrix Module Submodule Finset Splice
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}

/-- Adjoining a word from E to U costs at most the dimension of F modulo V
  when products with V are already included in S. -/
theorem one_more (hx : x ∈ E) (hv : V ≤ F)
    (hs : crossed E V ≤ S) (hu : crossed U F ≤ S) :
    finrank K (crossed (U ⊔ K ∙ x) F ⊔ S : Space K I) + finrank K V ≤
      finrank K S + finrank K F := by
  have he : crossed (U ⊔ K ∙ x) F ≤ S ⊔ action F x := by
    refine cross_le.mpr ?_
    intro z hz y hy
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hz
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hq
    rw [add_mul,smul_mul_assoc]
    exact add_mem (mem_sup_left (hu (crossing hp hy)))
      (mem_sup_right (smul_mem _ _ ⟨y,hy,rfl⟩))
  have hm := finrank_mono (sup_le he le_sup_left)
  have hh : action V x ≤ S ⊓ action F x := by
    rintro _ ⟨v,hv',rfl⟩
    exact ⟨hs (crossing hx hv'),v,hv hv',rfl⟩
  have := finrank_mono hh
  have := finrank_mono (inf_le_inf hv (le_refl (scale x).ker))
  have := dim_map (scale x) V
  have := dim_map (scale x) F
  have := finrank_sup_add_finrank_inf_eq S (action F x)
  unfold action at *
  omega

theorem grow_left (hu : U ≤ E) (hv : V ≤ F) (hs : crossed E V ≤ S)
    (hw : crossed U F ≤ S) :
    finrank K (crossed E F ⊔ S : Space K I) ≤
      finrank K S + (finrank K E - finrank K U) * (finrank K F - finrank K V) := by
  induction U using WellFounded.induction
    (measure (fun U : Space K I => finrank K E - finrank K U)).wf generalizing S with
  | h U ih =>
    by_cases h : finrank K E ≤ finrank K U
    · have h' := (Submodule.eq_of_le_of_finrank_le hu h).ge
      rw [sup_eq_right.mpr ((cross_mono h' le_rfl).trans hw)]
      exact Nat.le_add_right _ _
    obtain ⟨x,hx,hx'⟩ := outside (lt_of_not_ge h)
    let L := U ⊔ K ∙ x
    let T := crossed L F ⊔ S
    have hl : L ≤ E := sup_le hu ((span_singleton_le_iff_mem _ _).mpr hx)
    have hl' : finrank K L = finrank K U + 1 := dim_extend hx'
    have hlt : finrank K E - finrank K L < finrank K E - finrank K U := by omega
    have ht := ih L hlt (S := T) hl (hs.trans le_sup_right) le_sup_left
    have he : finrank K T + finrank K V ≤ finrank K S + finrank K F := one_more hx hv hs hw
    have hm := finrank_mono (show crossed E F ⊔ S ≤ crossed E F ⊔ T from
      sup_le_sup_left (show S ≤ T from le_sup_right) _)
    have := finrank_mono hv
    rw [show finrank K E - finrank K U = finrank K E - finrank K L + 1 by omega,
      Nat.add_mul,one_mul]
    omega

theorem products_bound (hu : U ≤ E) (hv : V ≤ F) (he : crossed E V ≤ S)
    (hf : crossed U F ≤ S) :
    finrank K (crossed E F) ≤
      finrank K S + (finrank K E - finrank K U) * (finrank K F - finrank K V) :=
  (finrank_mono le_sup_left).trans (grow_left hu hv he hf)

theorem cross_bound (A B : Space K I) :
    finrank K (crossed A B) ≤ finrank K A * finrank K B := by
  have he (A : Space K I) : crossed A ⊥ ≤ ⊥ := by
    refine cross_le.mpr ?_
    intro _ _ _ hy
    rw [(mem_bot _).mp hy,mul_zero]
    exact zero_mem _
  have := products_bound (bot_le : (⊥ : Space K I) ≤ A) (bot_le : (⊥ : Space K I) ≤ B)
    (he _) (by rw [cross_comm];exact he _)
  simpa only [finrank_bot,Nat.sub_zero,zero_add] using this

omit [Fintype I] in
theorem retained_product (A B : Space K I) (s : Set I) :
    (crossed A B).map (retain K s) =
      crossed (A.map (retain K s)) (B.map (retain K s)) := by
  have he (x y : I → K) : retain K s (x * y) = retain K s x * retain K s y := by
    funext i
    rw [Pi.mul_apply,hold,hold,hold,Pi.mul_apply]
    split <;> simp
  apply le_antisymm
  · rw [map_le_iff_le_comap,cross_le]
    intro x hx y hy
    rw [mem_comap,he]
    exact crossing ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩
  apply cross_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,crossing hx hy,he x y⟩

theorem cost_bound_product (hu : U ≤ E) (hv : V ≤ F)
    (he : crossed E V ≤ S) (hf : crossed U F ≤ S) (t : Set I) :
    cost (crossed E F) t ≤
      cost S t + (cost E t - cost U t) * (cost F t - cost V t) := by
  unfold cost
  rw [retained_product]
  apply products_bound (Submodule.map_mono hu) (Submodule.map_mono hv)
  · rw [← retained_product]
    exact Submodule.map_mono he
  rw [← retained_product]
  exact Submodule.map_mono hf

theorem cost_le (A : Space K I) (t : Set I) : cost A t ≤ t.ncard := by
  let L : (I → K) →ₗ[K] (t → K) := LinearMap.pi fun i => LinearMap.proj i.val
  have h : (retain K t).ker = L.ker := by
    ext x
    rw [Splice.discard,LinearMap.mem_ker]
    exact ⟨fun h => funext fun i => h i.val i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩
  have := dim_map L A
  have ht := cost_pay A t
  rw [h] at ht
  have hk := (A.map L).finrank_le
  rw [finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at hk
  omega

theorem cost_drop (A : Space K I) (s : Set I) :
    finrank K A + s.ncard ≤ cost A s + Fintype.card I := by
  have := combined (A := A) (S := s) (T := sᶜ) (by simp)
  have := cost_le A sᶜ
  have := ncard_parts s
  omega

theorem cost_clear_on (h : spots A ⊆ s) : cost A s = finrank K A := by
  refine cost_clear fun x hx hx' => funext fun i => ?_
  exact by_contra fun hn => hn (hx' i (h ⟨x,hx,hn⟩))

theorem cost_supported (h : spots A ⊆ s) : finrank K A ≤ s.ncard := by
  rw [← cost_clear_on h]
  exact cost_le _ _

omit [Fintype I] in
theorem cross_sites (A B : Space K I) : spots (crossed A B) = spots A ∩ spots B := by
  ext i
  constructor
  · intro hi
    have hh := hi
    rw [cross_comm] at hh
    exact ⟨hit_cross hi,hit_cross hh⟩
  exact fun hi => hit_mult hi.1 hi.2 le_rfl

/-- Multiplication by a space supported throughout the retained positions
    cannot reduce rank. -/
theorem cost_increase (A : Space K I) (hs : s ⊆ spots B) :
    cost A s ≤ cost (crossed A B) s := by
  induction s using WellFounded.induction (measure (fun s : Set I => s.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,cost_zero (A := A) (by simp)]
      exact Nat.zero_le _
    obtain ⟨x,hx,hx'⟩ := hs hi
    let t := {j ∈ s | x j = 0}
    let u := {j ∈ s | x j ≠ 0}
    have ht : t ⊂ s := ⟨fun _ h => h.1,fun hn => hx' (hn hi).2⟩
    have he : u ∪ t = s := by ext; simp [u,t];tauto
    have hh := ih t (Set.ncard_lt_ncard ht (Set.toFinite _)) (ht.1.trans hs)
    have hm := disjoint_cost (A := A) he.le hx (fun _ h => h.2) (fun _ h => h.2)
    have hk := cost_split A u t
    rw [he] at hk
    omega

/-- Coordinatewise products with at least one neutral factor. -/
def joint (U V E F : Space K I) := crossed U F ⊔ crossed E V

omit [Fintype I] in
theorem joint_symm (U V E F : Space K I) : joint U V E F = joint V U F E := by
  rw [joint,joint,cross_comm U,cross_comm E,sup_comm]

/-- On the sixteen remaining positions the two five-dimensional codes have
two-dimensional neutral subcodes. Their quotient products lose no dimension. -/
structure Engine (U V E F : Space K I) : Prop where
  size : Fintype.card I = 16
  left : U ≤ E
  right : V ≤ F
  two : finrank K U = 2
  two' : finrank K V = 2
  five : finrank K E = 5
  five' : finrank K F = 5
  enough : finrank K (joint U V E F) + 9 ≤ finrank K (crossed E F)

namespace Engine

variable (h : Engine U V E F)
include h

theorem swap : Engine V U F E :=
  ⟨h.size,h.right,h.left,h.two',h.two,h.five',h.five,
    by rw [← joint_symm,cross_comm];exact h.enough⟩

theorem exact_size : finrank K (crossed E F) = finrank K (joint U V E F) + 9 := by
  refine le_antisymm ?_ h.enough
  have he := products_bound h.left h.right (le_sup_right (a := crossed U F)) le_sup_left
  rw [h.five,h.five',h.two,h.two'] at he
  exact he

theorem seven : finrank K (joint U V E F) ≤ 7 := by
  have hh := (crossed E F).finrank_le
  rw [finrank_fintype_fun_eq_card,h.size] at hh
  have := h.enough
  omega

theorem seven_left : finrank K (crossed U F) ≤ 7 :=
  (finrank_mono le_sup_left).trans h.seven

theorem lower (s : Set I) :
    s.ncard + finrank K (joint U V E F) ≤ cost (crossed E F) s + 7 := by
  have := cost_drop (crossed E F) s
  have := h.enough
  have := h.size
  omega

theorem upper (s : Set I) :
    cost (crossed E F) s ≤
      cost (joint U V E F) s + (cost E s - cost U s) * (cost F s - cost V s) :=
  cost_bound_product h.left h.right le_sup_right le_sup_left s

theorem lower_left (hu : U ≤ A) (ha : A ≤ E) :
    finrank K (joint U V E F) + (finrank K A - 2) * 3 ≤
      finrank K (crossed A F ⊔ joint U V E F : Space K I) := by
  have hh := grow_left ha h.right
    (show crossed E V ≤ crossed A F ⊔ joint U V E F from le_sup_right.trans le_sup_right)
    le_sup_left
  rw [h.five,h.five',h.two',show 5-2 = 3 by decide] at hh
  have := finrank_mono (show crossed E F ≤ crossed E F ⊔ (crossed A F ⊔ joint U V E F) from
    le_sup_left)
  have := h.enough
  have := finrank_mono hu
  have := finrank_mono ha
  have := h.five
  have := h.two
  omega

theorem lower_local (hu : U ≤ A) (ha : A ≤ E) (hv : V ≤ B) (hb : B ≤ F) :
    finrank K (joint U V E F) + (finrank K A - 2) * (finrank K B - 2) ≤
      finrank K (crossed A B ⊔ joint U V E F : Space K I) := by
  let T := crossed A B ⊔ joint U V E F
  have hv' : crossed F U ≤ T := by rw [cross_comm]; exact le_sup_left.trans le_sup_right
  have hb' : crossed B A ≤ T := by rw [cross_comm]; exact le_sup_left
  have hh := grow_left hb hu hv' hb'
  have he : crossed A F ⊔ joint U V E F ≤ crossed F A ⊔ T := by
    rw [cross_comm A F]
    exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
  have hp := (h.lower_left hu ha).trans ((finrank_mono he).trans hh)
  rw [h.five',h.two] at hp
  have h₁ := finrank_mono hv
  have h₂ := finrank_mono hb
  rw [h.two'] at h₁
  rw [h.five'] at h₂
  rw [show 3 = finrank K B - 2 + (5 - finrank K B) by omega,Nat.mul_add,
    Nat.mul_comm _ (5 - finrank K B)] at hp
  unfold T at hp
  omega

theorem independent (ha : A ≤ E) (hb : B ≤ F) :
    finrank K (joint U V E F) +
      (finrank K A - finrank K (A ⊓ U : Space K I)) *
      (finrank K B - finrank K (B ⊓ V : Space K I)) ≤
      finrank K (crossed A B ⊔ joint U V E F : Space K I) := by
  have hh := h.lower_local (le_sup_right (a := A)) (sup_le ha h.left)
    (le_sup_right (a := B)) (sup_le hb h.right)
  have he : crossed (A ⊔ U) (B ⊔ V) ≤ crossed A B ⊔ joint U V E F := by
    refine cross_le.mpr ?_
    intro f hf g hg
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_sup.mp hf
    obtain ⟨y,hy,v,hv,rfl⟩ := mem_sup.mp hg
    rw [add_mul,mul_add]
    refine add_mem (add_mem (mem_sup_left (crossing hx hy))
      (mem_sup_right (mem_sup_right (crossing (ha hx) hv)))) ?_
    exact mem_sup_right (mem_sup_left (crossing hu (add_mem (hb hy) (h.right hv))))
  have h₁ := finrank_sup_add_finrank_inf_eq A U
  have h₂ := finrank_sup_add_finrank_inf_eq B V
  have := h.two
  have := h.two'
  rw [show finrank K ↥(A ⊔ U) - 2 = finrank K A - finrank K ↥(A ⊓ U) by omega,
    show finrank K ↥(B ⊔ V) - 2 = finrank K B - finrank K ↥(B ⊓ V) by omega] at hh
  exact hh.trans (finrank_mono (sup_le he le_sup_right))

theorem inside (ha : A ≤ E) (hb : B ≤ F) (hu : Disjoint A U) (hv : Disjoint B V) :
    finrank K (joint U V E F) + finrank K A * finrank K B ≤
      finrank K (crossed A B ⊔ joint U V E F : Space K I) := by
  have hh := h.independent ha hb
  rwa [disjoint_iff.mp hu,disjoint_iff.mp hv,finrank_bot,Nat.sub_zero,Nat.sub_zero] at hh

omit h [Fintype I] in
theorem line_free (hx : x ∉ A) : Disjoint (K ∙ x) A := by
  rw [Submodule.disjoint_def]
  intro y hy hy'
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
  by_cases hr : r = 0
  · rw [hr,zero_smul]
  exact (hx (by simpa only [inv_smul_smul₀ hr] using smul_mem _ r⁻¹ hy')).elim

theorem avoid (hx : x ∈ E) (hy : y ∈ F) (hu : x ∉ U) (hv : y ∉ V) :
    x*y ∉ joint U V E F := by
  have hm := h.inside ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy) (line_free hu) (line_free hv)
  have hx0 : x ≠ 0 := by rintro rfl; exact hu (zero_mem _)
  have hy0 : y ≠ 0 := by rintro rfl; exact hv (zero_mem _)
  intro hxy
  have hs : crossed (K ∙ x) (K ∙ y) ≤ joint U V E F := by
    refine cross_le.mpr ?_
    intro _ ha _ hb
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ha
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp hb
    rw [smul_mul_assoc,mul_smul_comm]
    exact smul_mem _ _ (smul_mem _ _ hxy)
  rw [finrank_span_singleton hx0,finrank_span_singleton hy0,sup_eq_right.mpr hs] at hm
  omega

end Engine

def absent (A : Space K I) : Set I := (spots A)ᶜ
def supp (x : I → K) : Set I := {i | x i ≠ 0}
def zeros (x : I → K) : Set I := (supp x)ᶜ
def same (U V : Space K I) := absent U ∩ absent V
def gap (U V : Space K I) := absent U ∩ spots V
def band (U : Space K I) (x : I → K) := spots U \ supp x

omit [Fintype I] in
theorem abs_zero (hi : i ∈ absent U) (hx : x ∈ U) : x i = 0 :=
  by_contra fun hn => hi ⟨_,hx,hn⟩

omit [Fintype I] in
theorem miss_zero : i ∈ zeros x ↔ x i = 0 := not_not

omit [Fintype I] in
theorem supp_sub (hx : x ∈ U) : supp x ⊆ spots U := fun _ h => ⟨_,hx,h⟩

omit [Fintype I] in
theorem zeros_as_union (hx : x ∈ U) : zeros x = absent U ∪ band U x := by
  ext i
  simp only [zeros,absent,band,Set.mem_compl_iff,Set.mem_union,Set.mem_sdiff]
  have := @supp_sub _ _ _ _ _ hx i
  tauto

theorem zeros_card (x : I → K) : (supp x).ncard + (zeros x).ncard = Fintype.card I :=
  ncard_parts _

theorem seats_card (U : Space K I) : (spots U).ncard + (absent U).ncard = Fintype.card I :=
  ncard_parts _

theorem band_card (hx : x ∈ U) :
    (band U x).ncard + (absent U).ncard = (zeros x).ncard := by
  have := Set.ncard_sdiff_add_ncard_of_subset (supp_sub hx)
  have := seats_card U
  have := zeros_card x
  unfold band
  omega

theorem gap_card (U V : Space K I) :
    (gap U V).ncard + (same U V).ncard = (absent U).ncard := by
  unfold gap same absent
  have he := Set.ncard_sdiff_add_ncard_of_subset (show (spots U)ᶜ ∩ (spots V)ᶜ ⊆ (spots U)ᶜ from Set.inter_subset_left)
  rwa [show (spots U)ᶜ \ ((spots U)ᶜ ∩ (spots V)ᶜ) = (spots U)ᶜ ∩ spots V by ext; simp] at he

/-- Support and dimension estimates for one of the opposite codes.
    The second five-space appears only in the weight-eight and saturation clauses. -/
structure Face (U E F : Space K I) : Prop where
  full : ∀ i, Hit E i
  small : ∀ t, cost E t ≤ 1 → t.ncard ≤ 2
  medium : ∀ t, cost E t ≤ 2 → t.ncard ≤ 4
  big : ∀ t, cost E t ≤ 3 → t.ncard ≤ 8
  few : (absent U).ncard ≤ 4
  weight : ∀ x ∈ U, x ≠ 0 →
    8 ≤ (supp x).ncard ∧ ((supp x).ncard = 8 → cost F (supp x) ≤ 3)
  saturation : ∀ A ≤ E, finrank K A = 2 →
    ∀ t, spots A ⊆ t → t.ncard ≤ finrank K (crossed A F) → t.ncard ≤ 7

structure Frame (U V E F : Space K I) : Prop extends Engine U V E F where
  face : Face U E F
  back : Face V F E
  common : (same U V).Nonempty

namespace Frame

variable (h : Frame U V E F)
include h

theorem swap : Frame V U F E :=
  ⟨h.toEngine.swap,h.back,h.face,by rw [same,Set.inter_comm];exact h.common⟩

theorem clean : Clean U V := by
  intro x hx hx0 y hy hy0 he
  have hd : Disjoint (supp x) (supp y) :=
    Set.disjoint_left.mpr fun i hi hj => mul_ne_zero hi hj (congrFun he i)
  obtain ⟨i,hi,hj⟩ := h.common
  have hs : supp x ∪ supp y ⊆ {i}ᶜ := by
    rintro j hji rfl
    exact hji.elim (fun h => hi (supp_sub hx h)) (fun h => hj (supp_sub hy h))
  have hs' := Set.ncard_mono hs
  rw [Set.ncard_union_eq hd] at hs'
  have := (h.face.weight x hx hx0).1
  have := (h.back.weight y hy hy0).1
  have := ncard_parts ({i} : Set I)
  rw [Set.ncard_singleton,h.size] at this
  omega

theorem uv : 3 ≤ finrank K (crossed U V) ∧ finrank K (crossed U V) ≤ 4 := by
  have := h.clean.bound (by rw [h.two];decide) (by rw [h.two'];decide)
  have hh := cross_bound U V
  rw [h.two,h.two'] at this hh
  omega

end Frame

/-- Dimensional cost of a test confined to a set of positions. -/
theorem Engine.private_cost (h : Engine U V E F)
    (hx : x ∈ F) (hv : x ∉ V) (ht : supp x ⊆ t) :
    3 + cost U t ≤ cost E t := by
  have he : E ⊓ (retain K t).ker ≤ U ⊓ (retain K t).ker := by
    rintro y ⟨hy,hk⟩
    refine ⟨by_contra fun hn => h.avoid hy hx hn hv ?_,hk⟩
    suffices he : y*x = 0 by rw [he];exact zero_mem _
    funext i
    by_cases hh : x i = 0
    · exact mul_eq_zero_of_right _ hh
    exact mul_eq_zero_of_left (Splice.discard.mp hk i (ht hh)) _
  have := finrank_mono he
  have := cost_pay E t
  have := cost_pay U t
  have := h.two
  have := h.five
  omega

theorem Engine.big_plane (h : Engine U V E F)
    (hb : B ≤ F) (hd : Disjoint B V) :
    finrank K (crossed U B) + 3 * finrank K B ≤ finrank K (crossed E B) := by
  have hh := h.independent le_rfl hb
  rw [inf_eq_right.mpr h.left,disjoint_iff.mp hd,h.five,h.two,finrank_bot,Nat.sub_zero] at hh
  have := finrank_sup_add_finrank_inf_eq (crossed E B) (joint U V E F)
  have := finrank_mono (le_inf (cross_mono h.left (le_refl B))
    (show crossed U B ≤ joint U V E F from (cross_mono le_rfl hb).trans le_sup_left))
  omega

namespace Frame

variable (h : Frame U V E F)
include h

theorem isolated (hx : x ∈ F) (hx0 : x ≠ 0) (ht : supp x ⊆ absent U) :
    x ∉ V ∧ 3 ≤ cost E (absent U) ∧ 3 ≤ (absent U).ncard := by
  have hv : x ∉ V := by
    intro hy
    have := (h.back.weight x hy hx0).1
    have := Set.ncard_mono ht
    have := h.face.few
    omega
  have := h.private_cost hx hv ht
  have := cost_le E (absent U)
  exact ⟨hv,by omega,by omega⟩

theorem none_zero (hc : 5 ≤ cost F (spots U)) (hx : x ∈ F)
    (he : ∀ i ∈ spots U, x i = 0) : x = 0 := by
  have hh : F ⊓ (retain K (spots U)).ker = ⊥ := Submodule.finrank_eq_zero.mp (by
    have := cost_pay F (spots U)
    have := h.five'
    omega)
  exact (mem_bot _).mp (hh.le ⟨hx,Splice.discard.mpr he⟩)

theorem one_private : 4 ≤ cost F (spots U) := by
  have := h.face.few
  have := seats_card U
  have := h.size
  exact by_contra fun hn => by
    have := h.back.big (spots U) (by omega)
    omega

theorem alt_private (hc : cost F (spots U) ≤ 4) :
    3 ≤ cost E (absent U) ∧ 3 ≤ (absent U).ncard := by
  have := cost_pay F (spots U)
  have := h.five'
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := F ⊓ (retain K (spots U)).ker) (by omega)
  exact (h.isolated hx.1 hx0 (fun i hi hj => hi (Splice.discard.mp hx.2 _ hj))).2

/-- Two independent private words on the omitted set of a neutral word
would produce every word on that set. -/
theorem private_plane (hx : x ∈ U) (hx0 : x ≠ 0)
    (hc : 5 ≤ cost F (spots U)) (hb : B ≤ F)
    (ht : spots B ⊆ zeros x) (hb' : finrank K B = 2) : False := by
  have hd : Disjoint B V := by
    rw [Submodule.disjoint_def]
    intro y hy hv
    by_contra hy0
    apply h.clean _ hx hx0 _ hv hy0
    funext i
    by_cases h : y i = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (miss_zero.mp (ht ⟨_,hy,h⟩)) _
  have hh : cost B (spots U) = 2 :=
    (cost_clear fun _ hy => h.none_zero hc (hb hy)).trans hb'
  have hm := (cost_increase B (Set.Subset.refl (spots U))).trans (cost_bound _ _)
  rw [cross_comm B U] at hm
  have he := h.big_plane hb hd
  rw [cross_comm E B] at he
  have := (h.face.weight x hx hx0).1
  have := zeros_card x
  have := h.size
  have hl : spots (crossed B E) ⊆ zeros x := by
    rw [cross_sites]
    exact Set.inter_subset_left.trans ht
  have := cost_supported hl
  have := h.back.saturation B hb hb' _ ht (by omega)
  omega

end Frame

theorem one_band (hd : finrank K U = 2) (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost U (band U x) ≤ 1 := by
  have he : x ∈ U ⊓ (retain K (band U x)).ker :=
    ⟨hx,Splice.discard.mpr fun _ hi => not_not.mp hi.2⟩
  have hm := finrank_mono ((span_singleton_le_iff_mem _ _).mpr he)
  rw [finrank_span_singleton hx0] at hm
  have := cost_pay U (band U x)
  omega

theorem band_sum (A : Space K I) (hx : x ∈ U) :
    cost A (supp x) + cost A (band U x) ≤ finrank K (crossed U A) := by
  have he := disjoint_cost (A := A) (Set.subset_univ (supp x ∪ band U x))
    hx (fun _ hi => hi) (fun _ hi => not_not.mp hi.2)
  have := cost_increase A (show band U x ⊆ spots U from Set.sdiff_subset)
  rw [cross_comm U A]
  have := cost_bound (crossed A U) Set.univ
  omega

namespace Frame

variable (h : Frame U V E F)
include h

theorem band_cost (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost F (spots U) ≤ cost F (supp x) + 1 := by
  have hh := cost_pay F (supp x)
  have := h.five'
  have := cost_bound F (spots U)
  by_contra! hsmall
  have ht := (h.face.weight x hx hx0).1
  by_cases hc : 5 ≤ cost F (spots U)
  · let A := F ⊓ (retain K (supp x)).ker
    obtain ⟨p,hp,q,hq,hpq⟩ := some_pair (A := A) (by unfold A;omega)
    let B := K ∙ p ⊔ K ∙ q
    have hl : B ≤ A := sup_le ((span_singleton_le_iff_mem _ _).mpr hp)
      ((span_singleton_le_iff_mem _ _).mpr hq)
    refine h.private_plane hx hx0 hc (hl.trans inf_le_left) ?_ hpq.dim
    rintro i ⟨x,hx,he⟩ hi
    exact he (Splice.discard.mp (hl hx).2 i hi)
  have hm := h.back.medium (supp x) (by omega)
  omega

theorem band_upper (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost F (band U x) + cost F (spots U) ≤ finrank K (crossed U F) + 1 := by
  have := band_sum F hx
  have := h.band_cost hx hx0
  omega

theorem group_rank (hx : x ∈ U) (hx0 : x ≠ 0) (hc : 5 ≤ cost F (spots U)) :
    4 ≤ cost F (supp x) ∧ (band U x).ncard + (absent U).ncard ≤ 7 := by
  have hh := h.band_cost hx hx0
  have he := h.face.weight x hx hx0
  have := zeros_card x
  have := h.size
  rw [band_card hx]
  exact ⟨by omega,by by_contra! hn;have := he.2 (by omega);omega⟩

theorem equality_band (hx : x ∈ U) (hx0 : x ≠ 0)
    (hc : cost F (spots U) ≤ 4) (hm : finrank K (crossed U F) ≤ 5)
    (ha : 2 ≤ cost F (band U x)) :
    cost F (band U x) = 2 ∧ cost F (supp x) = 3 ∧ (supp x).ncard = 8 ∧
      (band U x).ncard + (absent U).ncard = 8 := by
  have := band_sum F hx
  have := h.band_cost hx hx0
  have := h.one_private
  have := h.back.big (supp x) (by omega)
  have := (h.face.weight x hx hx0).1
  have := zeros_card x
  have := h.size
  rw [band_card hx]
  omega

theorem spare (hx : x ∈ U) (hx0 : x ≠ 0) (hc : cost F (spots U) ≤ 4)
    (hm : finrank K (crossed U F) ≤ 5) (ha : 2 ≤ cost F (band U x)) :
    ∃ y ∈ F, supp y ⊆ zeros x ∧ band U x ⊆ supp y := by
  obtain ⟨_,h₂,h₃,_⟩ := h.equality_band hx hx0 hc hm ha
  have h₄ := cost_pay F (spots U)
  have h₅ := cost_pay F (supp x)
  have := h.one_private
  obtain ⟨y,hy,hy'⟩ := outside (A := F ⊓ (retain K (supp x)).ker)
    (B := F ⊓ (retain K (spots U)).ker) (by omega)
  refine ⟨y,hy.1,fun i hi hn => hi (Splice.discard.mp hy.2 i hn),fun i hi h0 => ?_⟩
  have hm := h.back.big (insert i (supp x)) (by
    by_contra! hn
    have hinc : insert i (supp x) ⊆ spots U := Set.insert_subset hi.1 (supp_sub hx)
    have hc' := subcost F hinc
    exact hy' ⟨hy.1,Splice.discard.mpr (cost_no_loss hinc (by omega) hy.1
      (Set.forall_mem_insert.mpr ⟨h0,Splice.discard.mp hy.2⟩))⟩)
  rw [Set.ncard_insert_of_notMem hi.2] at hm
  omega

end Frame

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

/-- Four possible directions of the smaller code on exterior positions. -/
structure Quartet (U : Space F₃ I) where
  dim : finrank F₃ U = 2
  word : Fin 4 → I → F₃
  mem : ∀ i, word i ∈ U
  nz : ∀ i, word i ≠ 0
  apart : ∀ i j, i ≠ j → Apart F₃ (word i) (word j)
  covers : ∀ k, ∃ i, word i k = 0

def first : Fin 4 → F₃ := ![1,0,1,1]
def last : Fin 4 → F₃ := ![0,1,1,-1]

theorem quartet (hd : finrank F₃ U = 2) : Nonempty (Quartet U) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := some_pair hd.ge
  let v := fun i : Fin 4 => first i • x + last i • y
  have hn (i) : v i ≠ 0 := by
    intro he
    exact (show ∀ i, ¬ (first i = 0 ∧ last i = 0) by decide) i (hxy.cancel _ _ he)
  refine ⟨hd,v,fun i => add_mem (smul_mem _ _ hx) (smul_mem _ _ hy),hn,?_,?_⟩
  · intro i j h
    refine ⟨hn _,?_⟩
    intro hj
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hj
    have he : (r * first i - first j) • x + (r * last i - last j) • y = 0 := by
      rw [sub_smul,sub_smul,← add_sub_add_comm,← smul_smul,← smul_smul,← smul_add]
      exact sub_eq_zero.mpr hr
    exact (show ∀ i j, i ≠ j → ∀ r : F₃,
      ¬ (r * first i - first j = 0 ∧ r * last i - last j = 0) by decide)
      i j h r (hxy.cancel _ _ he)
  intro k
  exact (show ∀ a b : F₃, ∃ i, first i * a + last i * b = 0 by decide) (x k) (y k)

namespace Quartet

variable (q : Quartet U)

abbrev set (g : Fin 4) := band U (q.word g)

omit [Fintype I] in
theorem sub (g : Fin 4) : q.set g ⊆ spots U := Set.sdiff_subset

omit [Fintype I] in
theorem cover : ⋃ g, q.set g = spots U := by
  refine Set.Subset.antisymm (Set.iUnion_subset q.sub) ?_
  intro i hi
  obtain ⟨g,hg⟩ := q.covers i
  exact Set.mem_iUnion.mpr ⟨g,hi,fun hn => hn hg⟩

theorem disjoint {g l : Fin 4} (hne : g ≠ l) : Disjoint (q.set g) (q.set l) := by
  refine Set.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨v,hv,hv'⟩ := hi.1
  obtain ⟨a,b,rfl⟩ := (q.apart _ _ hne).expand q.dim (q.mem _) (q.mem _) hv
  exact hv' (by simp [not_not.mp hi.2,not_not.mp hj.2])

theorem total : (q.set 0).ncard + (q.set 1).ncard + (q.set 2).ncard + (q.set 3).ncard =
    (spots U).ncard := by
  have he : q.set 0 ∪ q.set 1 ∪ q.set 2 ∪ q.set 3 = spots U := by
    apply Set.Subset.antisymm (Set.union_subset
      (Set.union_subset (Set.union_subset (q.sub _) (q.sub _)) (q.sub _)) (q.sub _))
    exact q.cover.ge.trans (Set.iUnion_subset (by
      intro i
      fin_cases i
      · exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
      · exact Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
      · exact Set.subset_union_right.trans Set.subset_union_left
      exact Set.subset_union_right))
  rw [← he,Set.ncard_union_eq (by simp only [Set.disjoint_union_left];exact
    ⟨⟨q.disjoint (by decide),q.disjoint (by decide)⟩,q.disjoint (by decide)⟩),
    Set.ncard_union_eq (by rw [Set.disjoint_union_left];exact
    ⟨q.disjoint (by decide),q.disjoint (by decide)⟩),Set.ncard_union_eq (q.disjoint (by decide))]

end Quartet

namespace Frame

variable (h : Frame U V E F)
include h

theorem long : 12 ≤ (spots U).ncard := by
  have := seats_card U
  have := h.size
  have := h.face.few
  omega

theorem large_band : ∃ x ∈ U, x ≠ 0 ∧ 3 ≤ (band U x).ncard := by
  obtain ⟨q⟩ := quartet h.two
  by_contra! hsmall
  have hh (g) : (q.set g).ncard < 3 := hsmall _ (q.mem g) (q.nz g)
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have := q.total
  have := h.long
  omega

theorem gain : cost F (spots U) + 1 ≤ finrank F₃ (crossed U F) := by
  obtain ⟨x,hx,hx0,hg⟩ := h.large_band
  have := h.band_upper hx hx0
  have ha := h.back.small (band U x)
  omega

theorem five_left : 5 ≤ finrank F₃ (crossed U F) := by
  have := h.gain
  have := h.one_private
  omega

omit h in
theorem gap_limit (U V E F : Space F₃ I) :
    finrank F₃ (crossed U F) + cost E (gap U V) ≤ finrank F₃ (joint U V E F) := by
  have hs : crossed U F ≤ joint U V E F := le_sup_left
  have ht : crossed E V ≤ joint U V E F := le_sup_right
  have he : cost (crossed U F) (gap U V) = 0 := by
    refine cost_zero ?_
    intro i hi hj
    exact hi.1 (hit_cross hj)
  have := cost_gap hs (gap U V)
  have := cost_mono ht (gap U V)
  have := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  omega

theorem extra (hg : (gap U V).Nonempty) :
    finrank F₃ (crossed U F) + 1 ≤ finrank F₃ (joint U V E F) := by
  obtain ⟨i,hi⟩ := hg
  have := cost_pos hi (h.face.full i)
  have := gap_limit U V E F
  omega

theorem private_gap (hc : cost F (spots U) ≤ 4) :
    3 ≤ cost E (gap U V) + (same U V).ncard := by
  have := (h.alt_private hc).1
  have he : gap U V ∪ same U V = absent U := by
    ext; simp [gap,same,absent]
  have hh := cost_split E (gap U V) (same U V)
  rw [he] at hh
  have := cost_le E (same U V)
  omega

theorem sole_private (hc : cost F (spots U) ≤ 4) (ht : (same U V).ncard = 1) :
    finrank F₃ (joint U V E F) = 7 ∧ finrank F₃ (crossed U F) = 5 ∧
      cost E (gap U V) = 2 := by
  have := h.private_gap hc
  have := gap_limit U V E F
  have := h.five_left
  have := h.seven
  omega

theorem low_extra (hk : finrank F₃ (joint U V E F) ≤ 6) (hg : (gap U V).Nonempty) :
    finrank F₃ (joint U V E F) = 6 ∧ finrank F₃ (crossed U F) = 5 ∧
      cost F (spots U) = 4 ∧ cost E (gap U V) = 1 := by
  obtain ⟨i,hi⟩ := hg
  have := cost_pos hi (h.face.full i)
  have := gap_limit U V E F
  have := h.gain
  have := h.one_private
  omega

theorem big_partner (hx : x ∈ U) (hx0 : x ≠ 0)
    (ht : (same U V).ncard < (absent U).ncard) :
    cost F (band U x) + cost F (spots U) ≤ 7 := by
  have he : (gap U V).Nonempty := Set.nonempty_of_ncard_ne_zero (by have := gap_card U V;omega)
  have := h.extra he
  have := h.band_upper hx hx0
  have := h.seven
  omega

end Frame

end

section

variable {a b c : I → M K} {P Q L : Lines K} {X Y Z : M K}
    {H G : Family K} {d e : Set I}

abbrev cRead (a : I → M K) (s : Set I) (P : Lines K) :=
  (byCols P).map (words a s)
abbrev rRead (c : I → M K) (s : Set I) (Q : Lines K) :=
  (byRows Q).map (words c s)

omit [Fintype I] in
theorem hit_read (a : I → M K) (H : Family K) (i : s) :
    Hit (H.map (words a s)) i ↔ i.val ∈ active a H := by
  constructor
  · rintro ⟨_,⟨X,hx,rfl⟩,hi⟩
    exact ⟨X,hx,hi⟩
  rintro ⟨X,hx,hi⟩
  exact ⟨_,⟨X,hx,rfl⟩,hi⟩

omit [Fintype I] in
theorem spots_read (a : I → M K) (H : Family K) (s : Set I) :
    Subtype.val '' spots (H.map (words a s)) = s ∩ active a H := by
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.property,(hit_read _ _ j).mp hj⟩
  intro hi
  exact ⟨⟨i,hi.1⟩,(hit_read _ _ _).mpr hi.2,rfl⟩

omit [Fintype I] in
theorem supp_words (a : I → M K) (s : Set I) (X : M K) :
    Subtype.val '' supp (words a s X) = s ∩ seen a X := by
  ext i
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.property,hj⟩
  intro hi
  exact ⟨⟨i,hi.1⟩,hi.2,rfl⟩

omit [Fintype I] in
theorem cost_read (a : I → M K) (H : Family K) (s : Set I) (u : Set s) :
    cost (H.map (words a s)) u = readWidth a H (Subtype.val '' u) := by
  let L := (retain K u).comp (words a s)
  have he : L.ker = perp (hull a (Subtype.val '' u)) := by
    ext X
    rw [LinearMap.mem_ker,mem_perp_hull]
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := hi
      exact Splice.discard.mp (LinearMap.mem_ker.mpr h) _ hj
    intro h
    exact Splice.discard.mpr fun i hi => h _ ⟨i,hi,rfl⟩
  have hh := dim_map L H
  rw [he] at hh
  have := read_sum a H (Subtype.val '' u)
  rw [cost,← Submodule.map_comp]
  unfold L at hh
  omega

omit [Fintype I] in
theorem reverse_read (a : I → M K) (H : Family K) (s : Set I) :
    (turn H).map (words (flipList a) s) = H.map (words a s) := by
  have he (X : M K) : words (flipList a) s Xᵀ = words a s X := by
    funext i
    change trace ((a i)ᵀ * Xᵀ) = trace (a i * X)
    rw [← transpose_mul,trace_transpose,trace_mul_comm]
  ext w
  constructor
  · rintro ⟨X,hx,rfl⟩
    exact ⟨Xᵀ,turn_mem.mp hx,(he Xᵀ).symm.trans (by rw [transpose_transpose])⟩
  rintro ⟨X,hx,rfl⟩
  exact ⟨Xᵀ,turn_mem.mpr (by rw [transpose_transpose];exact hx),he X⟩

omit [Fintype I] in
theorem reverse_cols (a : I → M K) (s : Set I) (P : Lines K) :
    cRead (flipList a) s P = rRead a s P := by
  rw [cRead,rRead,← turn_rows,reverse_read]
omit [Fintype I] in
theorem reverse_rows (a : I → M K) (s : Set I) (P : Lines K) :
    rRead (flipList a) s P = cRead a s P := by
  rw [cRead,rRead,← turn_cols,reverse_read]

namespace Output

variable (h : Skew a b c P Q s)
include h

theorem neutral :
    joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q) ≤ (synth b s).ker := by
  apply sup_le
  · apply cross_le.mpr
    rintro _ ⟨X,hx,rfl⟩ _ ⟨Z,hz,rfl⟩
    rw [LinearMap.mem_ker,mul_comm,h.product (cols_sub h.dual.align hx) hz]
    exact normal_product hx (by rwa [normal_normal])
  apply cross_le.mpr
  rintro _ ⟨X,hx,rfl⟩ _ ⟨Z,hz,rfl⟩
  rw [LinearMap.mem_ker,mul_comm,h.product hx (rows_sub h.align hz),normal_product hx hz]

theorem nine : 9 ≤ finrank K ((crossed (cRead a s P) (rRead c s Q)).map (synth b s)) := by
  have hh := corner_bound (S := byCols P)
    (L := (crossed (cRead a s P) (rRead c s Q)).map (synth b s))
    h.plane h.other h.align le_rfl (fun X hx Z hz =>
      ⟨_,crossing ⟨X,hx,rfl⟩ ⟨Z,hz,rfl⟩,by rw [mul_comm,h.product hx hz]⟩)
  have he := finrank_mono (inf_le_right (a := byCols P) (b := byCols (normal Q)))
  rw [cols_dim,normal_line h.other] at he
  rw [cols_dim,h.plane] at hh
  omega

theorem enough :
    finrank K (joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q)) + 9 ≤ finrank K (crossed (cRead a s P) (rRead c s Q)) := by
  have hl : cRead a s (normal Q) ≤ cRead a s P := Submodule.map_mono (cols_sub h.dual.align)
  have hr : rRead c s (normal P) ≤ rRead c s Q := Submodule.map_mono (rows_sub h.align)
  have hm := finrank_mono (le_inf (sup_le (cross_mono hl (le_refl (rRead c s Q)))
    (cross_mono (le_refl (cRead a s P)) hr)) (neutral h))
  have := nine h
  have := dim_map (synth b s) (crossed (cRead a s P) (rRead c s Q))
  unfold joint
  omega

theorem exact_recovery
    (hk : finrank K (joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q)) = 7) :
    joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q) = (synth b s).ker :=
  Submodule.eq_of_le_of_finrank_le (neutral h) (hk.symm ▸ h.seven)

end Output

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I}

structure Stage (a b c : I → M F₃) (P Q : Lines F₃) (s d e : Set I) : Prop
    extends Skew.Sides a b c P Q s d e where
  caps : AtCaps I

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem swap : Stage (flipList c) (flipList b) (flipList a) Q P s e d :=
  ⟨h.toSides.swap,h.caps⟩

theorem exact_atom : ∃ X ∈ byCols (normal Q), X.rank = 1 ∧ wt a X = 3 ∧
    seen a X = d ∧ Disjoint s d := by
  obtain ⟨X,hx,hx0,hxs⟩ := h.atom
  have hr := pure_cols (normal_line h.other) le_rfl _ hx hx0
  have he : seen a X = d := by
    refine Set.eq_of_subset_of_ncard_le (fun _ hi =>
      (h.outer ⟨X,cols_sub h.dual.align hx,hi⟩).resolve_left
        (fun hn => Set.disjoint_left.mp hxs hn hi)) ?_
    have := h.formula.weight X
    have := h.left
    unfold wt at *;omega
  exact ⟨X,hx,hr,by rw [wt,he,h.left],he,he ▸ hxs⟩

theorem read_dims : finrank F₃ (cRead a s P) = 5 ∧ finrank F₃ (cRead a s (normal Q)) = 2 := by
  obtain ⟨X,hx,hr,hw,he,hd⟩ := h.exact_atom
  have ha : byCols P ⊓ perp (hull a s) ≤ byCols (normal Q) := by
    rintro Y ⟨hy,hk⟩
    by_contra hn
    have he : ∀ Z ∈ byRows Q, Z * Y = 0 := by
      intro Z hz
      have hh : words a s Y = 0 := by
        funext i
        exact mem_perp_hull.mp hk _ i.property
      rw [← h.toSkew.product hy hz,hh,mul_zero,map_zero]
    have hl : byRows Q ≤ byRows (normal P) := fun Z hz => h.toSkew.neutral_mul hy hz hn (he _ hz)
    have hm := finrank_mono hl
    rw [rows_dim,rows_dim,h.other,normal_line h.plane] at hm
    omega
  have hk : X ∈ perp (hull a s) := mem_perp_hull.mpr fun i hi =>
    by_contra fun hm => Set.disjoint_left.mp hd hi (he.le hm)
  have heq : byCols P ⊓ perp (hull a s) = byCols (normal Q) ⊓ perp (hull a s) :=
    le_antisymm (le_inf ha inf_le_right) (inf_le_inf (cols_sub h.dual.align) le_rfl)
  let A := byCols (normal Q) ⊓ perp (hull a s)
  have hm : finrank F₃ A = 1 := by
    have hn : X ≠ 0 := by rintro rfl;simp at hr
    have hl := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (show X ∈ A from ⟨hx,hk⟩))
    rw [finrank_span_singleton hn] at hl
    by_contra! hsmall
    have ht : active a A ⊆ d := by
      rintro i ⟨Y,hY,hi⟩
      exact (h.outer ⟨_,cols_sub h.dual.align hY.1,hi⟩).resolve_left
        fun ht => hi (mem_perp_hull.mp hY.2 _ ht)
    have := h.formula.panel_pencil_cols h.length (normal_line h.other) (S := A)
      inf_le_left (by omega) ht
    have := h.left
    omega
  have he := read_sum a (byCols P) s
  have hf := read_sum a (byCols (normal Q)) s
  rw [heq,cols_dim,h.plane] at he
  rw [cols_dim,normal_line h.other] at hf
  unfold readWidth at he hf
  unfold A at hm
  unfold cRead
  omega

theorem engine : Engine (cRead a s (normal Q)) (rRead c s (normal P))
    (cRead a s P) (rRead c s Q) := by
  obtain ⟨hl,hu⟩ := h.read_dims
  have hr := h.swap.read_dims
  rw [reverse_cols,reverse_cols] at hr
  exact ⟨(Set.fintypeCard_eq_ncard _).trans h.size,Submodule.map_mono (cols_sub h.dual.align),
    Submodule.map_mono (rows_sub h.align),hu,hr.2,hl,hr.1,Output.enough h.toSkew⟩

theorem full (i : s) : Hit (cRead a s P) i := by
  rw [cRead,hit_read]
  have hc : hull a (active a (byCols P))ᶜ ≤ byRows (normal P) := by
    rw [← perp_cols]
    exact hull_le.mpr fun _ hj => inactive.mp hj
  have hh := Residual.row_cap h.formula h.length (normal_line h.plane) hc
  have he := ncard_parts (active a (byCols P))
  have hl := Near.twenty_two h.formula
  have ht := Set.ncard_union_le s d
  have := h.size
  have := h.left
  exact (Set.eq_of_subset_of_ncard_le h.outer (by omega)).ge (Or.inl i.property)

theorem sizes (u : Set s) :
    (cost (cRead a s P) u ≤ 1 → u.ncard ≤ 2) ∧ (cost (cRead a s P) u ≤ 2 → u.ncard ≤ 4) ∧
      (cost (cRead a s P) u ≤ 3 → u.ncard ≤ 8) := by
  let t := Subtype.val '' u
  let T := byCols P ⊓ perp (hull a t)
  have he : active a T ⊆ (s \ t) ∪ d := by
    rintro i ⟨X,hx,hi⟩
    exact (h.outer ⟨X,hx.1,hi⟩).imp_left fun hu => ⟨hu,fun ht =>
      hi (mem_perp_hull.mp hx.2 _ ht)⟩
  have hb := h.caps.block h.formula h.plane (S := T) inf_le_left he
  have hm := read_sum a (byCols P) t
  rw [cols_dim,h.plane] at hm
  have hn := Set.ncard_union_le (s \ t) d
  have := h.size
  have := h.left
  have := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ s from fun _ ⟨i,_,he⟩ => he ▸ i.property)
  have : t.ncard = u.ncard := Set.ncard_image_of_injective _ Subtype.val_injective
  rw [cRead,cost_read]
  unfold T t at *
  omega

theorem few : (absent (cRead a s (normal Q))).ncard ≤ 4 := by
  let t := Subtype.val '' absent (cRead a s (normal Q))
  have he : hull a (t ∪ e) ≤ byRows Q := by
    rw [← normal_normal Q,← perp_cols]
    refine hull_le.mpr fun i hi => inactive.mp fun hx => ?_
    have ht : i ∉ t := by
      rintro ⟨j,hj,rfl⟩
      exact hj ((hit_read _ _ j).mpr hx)
    obtain ⟨Z,hz,hr,hw,he,_⟩ := h.swap.exact_atom
    have hm : rPart Zᵀ ≤ normal P := rPart_le.mpr (by rw [← turn_cols,turn_mem,transpose_transpose];exact hz)
    have hc : i ∈ active c (byRows Q) := ⟨Zᵀ,rows_sub (hm.trans h.align) (row_space _),
      by rw [← seen_transpose,transpose_transpose,he];exact hi.resolve_left ht⟩
    obtain ⟨_,_,_,_,_,he⟩ := h.swap.exact_atom
    exact Set.disjoint_left.mp he
      (h.scope ⟨active_mono _ (cols_sub h.dual.align) hx,hc⟩) (hi.resolve_left ht)
  have := h.caps.physical h.formula h.other he
  obtain ⟨_,_,_,_,_,he⟩ := h.swap.exact_atom
  have hsub : t ⊆ s := fun _ ⟨j,_,hj⟩ => hj ▸ j.property
  rw [Set.ncard_union_eq (he.mono_left hsub),h.right] at this
  unfold t at this
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at this
  omega

theorem pencil (hx : X ∈ byCols (normal Q)) (hy : Y ∈ byCols (normal Q))
    (_hr : X.rank = 1) (hw : wt a X = 3) (he : seen a X = d)
    (hap : Apart F₃ X Y) :
    11 ≤ (d ∪ seen a Y).ncard ∧
      ((d ∪ seen a Y).ncard = 11 → width c (d ∪ seen a Y) = 6) := by
  let T := F₃ ∙ X ⊔ F₃ ∙ Y
  have ht : T ≤ byCols (normal Q) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have he' : active a T = d ∪ seen a Y := he ▸ (hap.seen_union hap.dim
    (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _)) a).symm
  exact (h.caps.pencil h.formula (normal_line h.other) ht hap.dim.ge he').2.2 X
    (mem_sup_left (mem_span_singleton_self _)) hw

theorem common_width (hx : X ∈ byCols (normal Q)) (hr : X.rank = 1)
    (hw : wt a X = 3) (he : seen a X = d) (hu : d ⊆ t) :
    readWidth c (byRows Q) t + 3 = width c t := by
  have he' : cPart X = normal Q := Submodule.eq_of_le_of_finrank_eq
    (cPart_le.mpr hx) ((cPart_dim _).trans (hr.trans (normal_line h.other).symm))
  have hd : hull c d = byCols (normal Q) := by
    rw [← he,h.formula.left_at_min (by rw [hr,hw]),he']
  have hl : perp (hull c t) ≤ byRows Q := by
    have hh := perp_anti (hull_mono c hu)
    rwa [hd,perp_cols,normal_normal] at hh
  have hh := read_sum c (byRows Q) t
  rw [inf_eq_right.mpr hl,rows_dim,h.other] at hh
  have := perp_dim (hull c t)
  unfold width
  omega

theorem weight (v : s → F₃) (hv : v ∈ cRead a s (normal Q)) (hv0 : v ≠ 0) :
    8 ≤ (supp v).ncard ∧ ((supp v).ncard = 8 → cost (rRead c s Q) (supp v) ≤ 3) := by
  obtain ⟨Y,hy,rfl⟩ := hv
  obtain ⟨X,hx,hr,hw,he,hd⟩ := h.exact_atom
  have hap : Apart F₃ X Y := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
    exact (apart_by_index (X := Y) (Y := X) (a := a) (i := i.val)
      (by rintro rfl;simp at hr) hi (fun hj => Set.disjoint_left.mp hd i.property (he.le hj))).symm
  have ht := h.pencil hx hy hr hw he hap
  have hu : d ∪ seen a Y ⊆ d ∪ (s ∩ seen a Y) := by
    refine Set.union_subset Set.subset_union_left ?_
    intro i hi
    exact (h.outer ⟨Y,cols_sub h.dual.align hy,hi⟩).elim (fun hs => Or.inr ⟨hs,hi⟩) Or.inl
  have hn := Set.ncard_mono hu
  have := Set.ncard_union_le d (s ∩ seen a Y)
  have := h.left
  have hk : (supp (words a s Y)).ncard = (s ∩ seen a Y).ncard := by
    rw [← supp_words,Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨by omega,fun heq => ?_⟩
  have hh := h.common_width hx hr hw he (t := d ∪ seen a Y) Set.subset_union_left
  rw [ht.2 (by omega)] at hh
  have := read_mono c (byRows Q) (show s ∩ seen a Y ⊆ d ∪ seen a Y from
    Set.inter_subset_right.trans Set.subset_union_right)
  rw [rRead,cost_read,supp_words]
  omega

end Stage

end

section

variable {a b c : I → M K} {P Q L : Lines K} {X Y Z : M K}
    {H G : Family K} {d e : Set I}

theorem one_column (P : Lines K) (hp : finrank K P ≤ 2) :
    ∃ L : Lines K, finrank K L = 2 ∧ P ≤ L := by
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := normal P) (by have := normal_dim P;omega)
  refine ⟨_,plane_normal (finrank_span_singleton hq0),?_⟩
  intro p hp
  refine normal_mem.mpr ?_
  intro r hr
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hr
  rw [dotProduct_smul,dotProduct_comm,normal_mem.mp hq _ hp,smul_zero]

theorem single_space [DecidableEq I] (ht : spots A ⊆ t) (hd : t.ncard ≤ finrank K A) (hi : i ∈ t) :
    Pi.single i (1 : K) ∈ A := by
  let L := (retain K tᶜ).ker
  have he : A ≤ L := fun x hx => Splice.discard.mpr fun j hj =>
    by_contra fun hn => hj (ht ⟨_,hx,hn⟩)
  have hl : spots L ⊆ t := by
    rintro j ⟨x,hx,hx0⟩
    exact by_contra fun hj => hx0 (Splice.discard.mp hx _ hj)
  have ha := Submodule.eq_of_le_of_finrank_le he ((cost_supported hl).trans hd)
  refine ha.ge (Splice.discard.mpr fun j hj => ?_)
  exact Pi.single_eq_of_ne (by rintro rfl; exact hj hi) _

theorem single_sum (b : I → M K) (s : Set I) (i : s) :
    synth b s (Pi.single i (1 : K)) = b i := by
  rw [Fintype.linearCombination_apply,sum_eq_single i]
  · rw [Pi.single_eq_same,one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  simp

namespace Output

variable (h : Skew a b c P Q s)
include h

theorem projected (A : Space K s) (hd : finrank K A ≤ 2) :
    ∃ L : Lines K, finrank K L = 2 ∧
      ∀ X ∈ byCols P, words a s X ∈ A → ∀ Z ∈ byRows Q, Z * X ∈ byRows L := by
  obtain ⟨q,hq,hn⟩ := outside (A := Q) (B := normal P) (by rw [h.other,normal_line h.plane];decide)
  have he : normal P ⊔ K ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    (sup_le h.align ((span_singleton_le_iff_mem _ _).mpr hq))
    (by rw [dim_extend hn,normal_line h.plane,h.other])
  let D := byCols P ⊓ A.comap (words a s)
  have hl : D ⊓ (words a s).ker ≤ D ⊓ (alongRow q).ker := by
    rintro X ⟨hx,hx0⟩
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    have hh := h.product hx.1 (dy_rows hq (Pi.single 0 1))
    rw [LinearMap.mem_ker.mp hx0,mul_zero,map_zero,dy,vecMulVec_mul] at hh
    funext j
    have h' := congrFun (congrFun hh.symm 0) j
    rw [vecMulVec_apply,Pi.single_eq_same,one_mul] at h'
    exact h'
  have hm := finrank_mono hl
  have h₁ := dim_map (words a s) D
  have h₂ := dim_map (alongRow q) D
  have hf := finrank_mono (show D.map (words a s) ≤ A from
    Submodule.map_le_iff_le_comap.mpr inf_le_right)
  obtain ⟨L,hL,hL'⟩ := one_column (D.map (alongRow q)) (by omega)
  refine ⟨L,hL,fun X hx hw Z hz => mem_rows.mpr fun i => ?_⟩
  obtain ⟨u,hu,v,hv,he'⟩ := mem_sup.mp (he.ge (mem_rows.mp hz i))
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  have hh : u ᵥ* X = 0 := funext fun j => normal_mem.mp hu _ (mem_cols.mp hx j)
  change Z i ᵥ* X ∈ L
  rw [← he',add_vecMul,smul_vecMul,hh,zero_add]
  exact smul_mem _ _ (hL' ⟨X,⟨hx,hw⟩,rfl⟩)

end Output

end

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I}

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem saturation (A : Space F₃ s) (ha : A ≤ cRead a s P)
    (hd : finrank F₃ A = 2) (t : Set s) (ht : spots A ⊆ t)
    (hn : t.ncard ≤ finrank F₃ (crossed A (rRead c s Q))) : t.ncard ≤ 7 := by
  obtain ⟨L,hL,hL'⟩ := Output.projected h.toSkew A hd.le
  have he : crossed A (rRead c s Q) ≤ (byRows L).comap (synth b s) := by
    refine cross_le.mpr ?_
    rintro x hx _ ⟨Z,hz,rfl⟩
    obtain ⟨X,hX,rfl⟩ := ha hx
    rw [Submodule.mem_comap,mul_comm,h.toSkew.product hX hz]
    exact hL' _ hX hx _ hz
  have hm : hull b (Subtype.val '' t) ≤ byRows L := by
    apply hull_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hh := he (single_space (by rw [cross_sites];exact Set.inter_subset_left.trans ht) hn hi)
    rw [← single_sum b s i]; exact hh
  have := h.caps.physical h.formula.cycle hL hm
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at this

theorem face : Face (cRead a s (normal Q)) (cRead a s P) (rRead c s Q) :=
  ⟨h.full,fun t => (h.sizes t).1,fun t => (h.sizes t).2.1,fun t => (h.sizes t).2.2,
    h.few,h.weight,h.saturation⟩

theorem least (X : M F₃) (hx : X ∈ byCols (normal Q))
    (ht : (s ∩ seen a X).Nonempty) : 8 ≤ (s ∩ seen a X).ncard := by
  obtain ⟨j,hj,hj'⟩ := ht
  have hh := (h.weight _ ⟨X,hx,rfl⟩ fun hn => hj' (congrFun hn ⟨j,hj⟩)).1
  rwa [← Set.ncard_image_of_injective _ Subtype.val_injective,supp_words] at hh

theorem common : (same (cRead a s (normal Q)) (rRead c s (normal P))).Nonempty := by
  by_contra hn
  have hu : s ⊆ active a (byCols (normal Q)) ∪ active c (byRows (normal P)) := by
    intro i hi
    by_contra hh
    exact hn ⟨⟨i,hi⟩,fun hn => hh (Or.inl ((hit_read a (byCols (normal Q)) (⟨i,hi⟩ : s)).mp hn)),
      fun hn => hh (Or.inr ((hit_read c (byRows (normal P)) (⟨i,hi⟩ : s)).mp hn))⟩
  have hc : ∀ Z ∈ byRows (normal P), (s ∩ seen c Z).Nonempty → 8 ≤ (s ∩ seen c Z).ncard := by
    intro Z hz ht
    have := h.swap.least Zᵀ (by rwa [← turn_rows,turn_mem,transpose_transpose])
    rw [seen_transpose] at this; exact this ht
  have hm := h.swap.toSides.five (by
      rwa [← turn_rows,← turn_cols (normal Q),flip_active,flip_active,Set.union_comm]) (by
      intro A hA
      rw [← turn_rows,turn_mem] at hA
      rw [← transpose_transpose A,seen_transpose];exact hc _ hA) (by
      intro A hA
      rw [← turn_cols,turn_mem] at hA
      rw [← transpose_transpose A,seen_transpose];exact h.least _ hA)
  rw [← turn_cols (normal Q),flip_active,← turn_rows,turn_read] at hm
  rcases h.toSkew.short h.length hu (h.toSides.five hu h.least hc) hm with
    ⟨X,hx,hx',hf⟩|⟨Z,hz,hz',hf⟩
  · have := h.least X hx hx'
    omega
  have := hc Z hz hz'
  omega

theorem frame : Frame (cRead a s (normal Q)) (rRead c s (normal P))
    (cRead a s P) (rRead c s Q) := by
  have hr := h.swap.face
  rw [reverse_cols,reverse_cols,reverse_rows] at hr
  exact ⟨h.engine,h.face,hr,h.common⟩

end Stage

theorem stage (H : AtCaps I) (hn : Fintype.card I ≤ 22) (h : Formula a b c)
    (hx : X.rank = 1) (hw : wt a X = 3) (hz : Z.rank = 1) (hu : wt c Z = 3)
    (hd : Disjoint (seen a X) (seen c Z)) :
    Stage a b c (normal (rPart Z)) (normal (cPart X))
      ((seen a X ∪ seen c Z)ᶜ) (seen a X) (seen c Z) := by
  refine ⟨⟨h.skew hn hx hw hz hu hd,hn,hw,hu,?_,?_⟩,H⟩
  · have he := h.cycle.cycle.right_at_min (X := Z) (by rw [hu,hz])
    rw [← perp_rows,← he]
    intro i hi
    by_cases hi' : i ∈ seen a X
    · exact Or.inr hi'
    exact Or.inl (fun h => perp_scope _ _ hi (h.resolve_left hi'))
  have hf := h.left_at_min (X := X) (by rw [hw,hx])
  rw [← perp_cols,← hf]
  intro i hi
  by_cases hi' : i ∈ seen c Z
  · exact Or.inr hi'
  exact Or.inl (fun h => perp_scope _ _ hi (h.resolve_right hi'))

end

omit [Fintype I] in
theorem grow_joint (ha : U ≤ A) (hb : V ≤ B) :
    joint U V E F ≤ joint A B E F := sup_le_sup (cross_mono ha le_rfl) (cross_mono le_rfl hb)

theorem enlarge_left
    (hl : U ≤ A) (ha : A ≤ E) (hv : V ≤ F)
    (he : finrank K (joint U V E F) +
      (finrank K E - finrank K U) * (finrank K F - finrank K V) ≤ finrank K (crossed E F)) :
    finrank K (joint A V E F) +
      (finrank K E - finrank K A) * (finrank K F - finrank K V) ≤ finrank K (crossed E F) := by
  have hh := grow_left hl hv (show crossed A V ≤ joint U V E F from
    (cross_mono ha le_rfl).trans le_sup_right) le_sup_left
  have hm := finrank_mono (show joint A V E F ≤ crossed A F ⊔ joint U V E F from
    sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have := finrank_mono hl
  have := finrank_mono ha
  rw [show finrank K E - finrank K U =
    (finrank K A - finrank K U) + (finrank K E - finrank K A) by omega,Nat.add_mul] at he
  omega

namespace Engine

variable (h : Engine U V E F)
include h

theorem enlarge (hu : U ≤ A) (ha : A ≤ E) (hv : V ≤ B) (hb : B ≤ F) :
    finrank K (joint A B E F) +
      (finrank K E - finrank K A) * (finrank K F - finrank K B) ≤ finrank K (crossed E F) := by
  have he : finrank K (joint U V E F) +
      (finrank K E - finrank K U) * (finrank K F - finrank K V) ≤ finrank K (crossed E F) := by
    rw [h.two,h.two',h.five,h.five']
    exact h.enough
  have hh := enlarge_left hu ha h.right he
  rw [joint_symm,mul_comm,cross_comm E F] at hh ⊢
  exact enlarge_left hv hb ha hh

theorem avoid_mixed (hu : U ≤ A) (ha : A ≤ E) (hv : V ≤ B) (hb : B ≤ F)
    (hx : x ∈ E) (hy : y ∈ F) (hn : x ∉ A) (hm : y ∉ B) :
    x*y ∉ joint A B E F := by
  intro he
  let L := A ⊔ K ∙ x
  have hl : L ≤ E := sup_le ha ((span_singleton_le_iff_mem _ _).mpr hx)
  have he' : crossed (K ∙ x) (B ⊔ K ∙ y) ≤ joint A B E F := by
    refine cross_le.mpr ?_
    intro z hz w hw
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hz
    obtain ⟨b,hb',v,hv',rfl⟩ := mem_sup.mp hw
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv'
    rw [smul_mul_assoc,mul_add,mul_smul_comm]
    exact smul_mem _ _ (add_mem (mem_sup_right (crossing hx hb')) (smul_mem _ _ he))
  have h₁ := one_more (mem_span_singleton_self x)
    (sup_le hb ((span_singleton_le_iff_mem _ _).mpr hy)) he'
    (show crossed A F ≤ joint A B E F from le_sup_left)
  have h₂ := finrank_mono (show joint L B E F ≤ crossed L F ⊔ joint A B E F from
    sup_le le_sup_left (le_sup_right.trans le_sup_right))
  have h₃ := h.enlarge hu ha hv hb
  have h₄ := products_bound hl hb (le_sup_right (a := crossed L F)) le_sup_left
  have := finrank_mono hl
  have := finrank_mono hb
  rw [dim_extend hm] at h₁
  have hL : finrank K L = finrank K A + 1 := dim_extend hn
  rw [show finrank K E - finrank K A = finrank K E - finrank K L + 1 by omega,
    Nat.add_mul,one_mul] at h₃
  change finrank K (crossed L F ⊔ joint A B E F : Space K I) + _ ≤ _ at h₁
  change _ ≤ finrank K (joint L B E F) + _ at h₄
  omega

end Engine

/-- Independence after quotienting by the neutral words. -/
def Separate (U : Space K I) (x y : I → K) := x ∉ U ∧ y ∉ U ⊔ K ∙ x

omit [Fintype I] in
theorem Separate.right (h : Separate U x y) : y ∉ U := fun hy => h.2 (mem_sup_left hy)

omit [Fintype I] in
theorem Separate.symm (h : Separate U x y) : Separate U y x := by
  refine ⟨h.right,fun hx => ?_⟩
  obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_smul,add_zero] at he
    exact h.1 (he ▸ hu)
  apply h.2
  have hh : r • y ∈ U ⊔ K ∙ x :=
    he ▸ (by
      have := sub_mem (show u + r • y ∈ U ⊔ K ∙ (u + r • y) from
        mem_sup_right (mem_span_singleton_self _)) (mem_sup_left hu)
      simpa only [add_sub_cancel_left] using this)
  simpa only [inv_smul_smul₀ hr] using smul_mem _ r⁻¹ hh

theorem Separate.dim (h : Separate U x y) :
    finrank K (U ⊔ K ∙ x ⊔ K ∙ y : Space K I) = finrank K U + 2 := by
  rw [dim_extend h.2,dim_extend h.1]

omit [Fintype I] in
theorem in_extra {u : I → K} (h : u ∈ U ⊔ K ∙ x) : ∃ t : K, u - t • x ∈ U := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp h
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
  exact ⟨t,by rw [add_sub_cancel_right];exact hy⟩

omit [Fintype I] in
theorem common_outside (hs : ¬ A ≤ B) (ht : ¬ A ≤ C) : ∃ x ∈ A, x ∉ B ∧ x ∉ C := by
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ A, x ∉ B := by_contra fun hn =>
    hs (fun x hx => by_contra fun h => hn ⟨x,hx,h⟩)
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ A, y ∉ C := by_contra fun hn =>
    ht (fun y hy => by_contra fun h => hn ⟨y,hy,h⟩)
  by_cases hx'' : x ∈ C
  · by_cases hy'' : y ∈ B
    · exact ⟨x+y,add_mem hx hy,fun h => hx' (by simpa using sub_mem h hy''),
        fun h => hy' (by simpa using sub_mem h hx'')⟩
    exact ⟨_,hy,hy'',hy'⟩
  exact ⟨_,hx,hx',hx''⟩

def wedge (x y z w : I → K) := x*w - z*y

namespace Engine

variable (h : Engine U V E F)
include h

theorem strip (hu : U ≤ A) (ha : A ≤ E)
    (hx : x ∈ E) (hz : z ∈ E) (hy : y ∈ F) (hw : w ∈ F) (hs : Separate V y w)
    (he : wedge x y z w ∈ joint A V E F) : x ∈ A := by
  by_contra hn
  have hb : V ⊔ K ∙ y ≤ F := sup_le h.right ((span_singleton_le_iff_mem _ _).mpr hy)
  apply h.avoid_mixed hu ha le_sup_left hb hx hw hn hs.2
  have hh : z*y ∈ joint A (V ⊔ K ∙ y) E F :=
    mem_sup_right (crossing hz (mem_sup_right (mem_span_singleton_self _)))
  simpa only [wedge,sub_add_cancel] using add_mem
    (grow_joint (le_refl A) (show V ≤ V ⊔ K ∙ y from le_sup_left) he) hh

theorem strip_both (hu : U ≤ A) (ha : A ≤ E)
    (hx : x ∈ E) (hz : z ∈ E) (hy : y ∈ F) (hw : w ∈ F) (hs : Separate V y w)
    (he : wedge x y z w ∈ joint A V E F) : x ∈ A ∧ z ∈ A :=
  ⟨h.strip hu ha hx hz hy hw hs he,h.strip hu ha hz hx hw hy hs.symm
    (by simpa only [wedge,neg_sub] using neg_mem he)⟩

theorem bar_right (hx : x ∈ E) (hy : y ∈ F) (hv : V ≤ B) (hb : B ≤ F)
    (hn : x ∉ U) (he : x*y ∈ joint U B E F) : y ∈ B :=
  by_contra fun hm => h.avoid_mixed le_rfl h.left hv hb hx hy hn hm he

theorem rank_two (hx : x ∈ E) (hz : z ∈ E) (hy : y ∈ F) (hw : w ∈ F)
    (hs : Separate U x z) (ht : Separate V y w)
    (hu : U ≤ A) (ha : A ≤ E) (hd : finrank K A ≤ 3) :
    wedge x y z w ∉ joint A V E F := by
  intro he
  obtain ⟨h₁,h₂⟩ := h.strip_both hu ha hx hz hy hw ht he
  have := finrank_mono (sup_le (sup_le hu ((span_singleton_le_iff_mem _ _).mpr h₁))
    ((span_singleton_le_iff_mem _ _).mpr h₂))
  have := h.two
  have := hs.dim
  omega

end Engine

open High

variable {L : Type} [Field L] (f : K →+* L)

abbrev induced (A : Space K I) : Space L I := span L ((fun x => f ∘ x) '' A)

omit [Fintype I] in
theorem in_induced (hx : x ∈ A) : f ∘ x ∈ induced f A := subset_span ⟨_,hx,rfl⟩

omit [Fintype I] in
theorem induced_le {T : Space L I} :
    induced f A ≤ T ↔ ∀ x ∈ A, f ∘ x ∈ T := by
  simp [induced,span_le,Set.subset_def]

omit [Fintype I] in
theorem induced_mono (h : A ≤ B) : induced f A ≤ induced f B :=
  (induced_le f).mpr fun _ hx => in_induced f (h hx)

omit [Fintype I] in
theorem induced_sup (A B : Space K I) :
    induced f (A ⊔ B) = induced f A ⊔ induced f B := by
  refine le_antisymm ((induced_le f).mpr ?_) (sup_le (induced_mono f le_sup_left)
    (induced_mono f le_sup_right))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
  exact mem_sup.mpr ⟨_,in_induced f hy,_,in_induced f hz,by ext;simp⟩

theorem induced_lower (A : Space K I) : finrank K A ≤ finrank L (induced f A) :=
  (finrank_mono (show A ≤ Skew.down f (induced f A) from fun _ hx => in_induced f hx)).trans
    (Skew.down_dim f _)

theorem induced_dim (A : Space K I) : finrank L (induced f A) = finrank K A := by
  have hh : induced f (ann A) ≤ ann (induced f A) := by
    refine (induced_le f).mpr fun x hx => ?_
    have he : induced f A ≤ (dotProductBilin L L (f ∘ x)).ker := by
      refine (induced_le f).mpr fun y hy => ?_
      change (f ∘ x) ⬝ᵥ (f ∘ y) = 0
      simpa only [dotProduct,map_sum,map_mul,Function.comp_apply,map_zero] using
        congrArg f (mem_ann.mp hx _ hy)
    exact mem_ann.mpr fun _ hy => he hy
  have := finrank_mono hh
  have := ann_dim A
  have := ann_dim (induced f A)
  have := induced_lower f (ann A)
  have := induced_lower f A
  omega

omit [Fintype I] in
theorem induced_cross (A B : Space K I) :
    induced f (crossed A B) = crossed (induced f A) (induced f B) := by
  have he (x y : I → K) : f ∘ (x*y) = (f ∘ x) * (f ∘ y) := by ext;simp
  apply le_antisymm
  · rw [induced_le]
    change crossed A B ≤ Skew.down f (crossed (induced f A) (induced f B))
    refine cross_le.mpr ?_
    intro x hx y hy
    change f ∘ (x*y) ∈ crossed (induced f A) (induced f B)
    rw [he]
    exact crossing (in_induced _ hx) (in_induced _ hy)
  have hh (x : I → K) (hx : x ∈ A) :
      induced f B ≤ (induced f (crossed A B)).comap (scale (f ∘ x)) := by
    refine (induced_le f).mpr fun y hy => ?_
    change (f ∘ x)*(f ∘ y) ∈ induced f (crossed A B)
    rw [← he]
    exact in_induced f (crossing hx hy)
  refine cross_le.mpr ?_
  intro x hx y hy
  have hm : induced f A ≤ (induced f (crossed A B)).comap (scale y) := by
    refine (induced_le f).mpr fun u hu => ?_
    change y*(f ∘ u) ∈ induced f (crossed A B)
    rw [mul_comm]
    exact hh _ hu hy
  rw [mul_comm]
  exact hm hx

omit [Fintype I] in
theorem induced_joint (U V E F : Space K I) :
    induced f (joint U V E F) = joint (induced f U) (induced f V) (induced f E) (induced f F) := by
  rw [joint,joint,induced_sup,induced_cross,induced_cross]

end

end Lemmata.MatmulRank23.Ternary.Ds
