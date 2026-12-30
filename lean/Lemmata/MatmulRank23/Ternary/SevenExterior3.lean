module

public import Lemmata.MatmulRank23.Ternary.SevenExterior2

/-!
# The exterior of a weight-seven test (3 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}
variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace SmallRay

theorem private_rank (h : SmallRay a b c s P S)
    (hx : X ∈ S) (hw : wt a X = 7) (ht : t ⊆ s \ seen a X)
    (hm : t.ncard + 9 ≤ s.ncard) : t.ncard ≤ readWidth c (perp (byCols P)) t := by
  have hx0 : X ≠ 0 := by intro h0;simp [wt,h0,seen] at hw
  obtain ⟨Y,hy,hxy⟩ := pair_inside h.dim.ge hx hx0
  have hu := (hxy.seen_union h.dim hx hy a).trans h.scope
  have hs : seen a X ⊆ s := (seen_active a hx).trans h.scope.le
  let v := seen a X ∪ t
  have hv : v ⊆ s := Set.union_subset hs (ht.trans Set.sdiff_subset)
  have he : v.ncard = 7 + t.ncard := (Set.ncard_union_eq
    (show Disjoint (seen a X) t from Set.disjoint_right.mpr fun _ hi => (ht hi).2)).trans
      (congrArg (· + t.ncard) hw)
  have hh := Set.ncard_sdiff_add_ncard_of_subset hv
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ v).ncard ≠ 0 by omega)
  have hc : s \ v ⊆ cell a S i := by
    have hxi : i ∉ seen a X := fun he => hi.2 (Or.inl he)
    have hX : X ∈ cut a S i := ⟨hx,not_not.mp hxi⟩
    have hcut : F₃ ∙ X = cut a S i := by
      refine Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hX) ?_
      rw [finrank_span_singleton hx0]
      have := dim_cut a S (h.scope.ge hi.1)
      have := h.dim
      unfold cut;omega
    rw [cell,← hcut,active_line,h.scope]
    exact Set.sdiff_subset_sdiff_right Set.subset_union_left
  have hb := h.pair hi.1 hc (by omega)
  have hr := pure_cols h.line h.sub _ hx hx0
  have hl := (h.formula.gives (Set.Subset.refl (seen a X))).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (h.sub hx))
    ((cPart_dim _).trans (hr.trans h.line.symm))] at hl
  have hy' : s \ v ⊆ seen a Y := fun _ h => (hu.ge h.1).resolve_left (fun hh => h.2 (.inl hh))
  have hp := h.formula.read_orth hy (cols_sends h.sub)
    ((seen_active a hy).trans h.scope.le) hy' (perp_anti (hl.trans (hull_mono c Set.subset_union_left)))
    (B := ⊤) (fun _ _ _ hz j hj => by rw [mem_perp_hull.mp hz j hj,mul_zero])
  rw [read_top] at hp
  have hk : width c s ≤ readWidth c (perp (hull c v)) (s \ v) + width c v := dim_shortened _ _ _
  have hv' : width c v ≤ readWidth c (perp (byCols P)) t + width c (seen a X) := by
    have hv' : width c v ≤ readWidth c (perp (hull c (seen a X))) (v \ seen a X) +
        width c (seen a X) := dim_shortened _ _ _
    exact hv'.trans (Nat.add_le_add_right ((read_subspace c _ (perp_anti hl)).trans
      (read_mono _ _ fun _ hi => hi.1.resolve_left hi.2)) _)
  have := h.data.2.2.1
  have := (h.min h.formula).small22 h.length hr (by omega)
  unfold v at *
  omega

theorem heavy (h : SmallRay a b c s P S) (hx : X ∈ S) (hx0 : X ≠ 0)
    (hi : i ∈ s) (hix : i ∉ seen a X) (hc : c i ∈ byCols P) : 9 ≤ wt a X := by
  have hr := pure_cols h.line h.sub _ hx hx0
  have := (h.min h.formula).fst X hr
  have := h.min.no_eight h.formula h.length hr
  by_contra! hsmall
  have := h.data.1
  have hv := h.private_rank hx (by omega) (Set.singleton_subset_iff.mpr ⟨hi,hix⟩)
    (by rw [Set.ncard_singleton];omega)
  have he : readWidth c (perp (byCols P)) {i} = 0 := by
    refine (read_zero _ _ _).mpr ?_
    rintro j rfl ⟨Z,hz,hiZ⟩
    exact hiZ (mem_perp'.mp hz _ hc)
  rw [Set.ncard_singleton,he] at hv
  omega

theorem dyad_pair (h : SmallRay a b c s P S) (hx : X ∈ S) (ht : t ⊆ seen a X)
    (hy : seen a X ∩ seen b Y ⊆ t) (ht' : t ⊆ seen b Y) (hm : t.ncard = 2) :
    readWidth c (perp (byCols P)) t ≤ 1 := by
  have he : seen a X \ (seen a X \ t) = t := Set.sdiff_sdiff_cancel_left ht
  have hd := h.formula.read_orth hx (cols_sends h.sub)
    (Set.Subset.refl _) (t := seen a X \ t) (he.le.trans ht)
    (le_refl (perp (byCols P))) (B := F₃ ∙ Y) (by
      rintro M hv Z _ i hi
      obtain ⟨d,rfl⟩ := mem_span_singleton.mp hv
      have hi' : trace (b i * Y) = 0 := by
        by_contra hn
        exact hi.2 (hy ⟨hi.1,hn⟩)
      simp [trace_smul,hi'])
  rw [he] at hd
  have hh : readWidth b (F₃ ∙ Y) t ≠ 0 := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    exact fun he => (read_zero _ _ _).mp he hi (seen_active b (mem_span_singleton_self Y) (ht' hi))
  omega

theorem blocked (h : SmallRay a b c s P S)
    (hx : X ∈ S) (hy : Y ∈ S) (hxy : Apart F₃ X Y)
    (hi : i ∈ s) (hix : i ∉ seen a X) (hci : c i ∈ byCols P)
    (hj : j ∈ s) (hjy : j ∉ seen a Y) (hcj : c j ∈ byCols P)
    (ht : t ⊆ s \ seen a (X-Y)) (hm : t.ncard = 2)
    (hr : readWidth c (perp (byCols P)) t ≤ 1) : False := by
  have := h.heavy hx hxy.1 hi hix hci
  have := h.heavy hy hxy.ne hj hjy hcj
  have he := four_weights a X Y
  rw [hxy.seen_union h.dim hx hy,h.scope] at he
  have := (h.min h.formula).fst _ (pure_cols h.line h.sub _ (add_mem hx hy) hxy.add_nonzero)
  have := (h.min h.formula).fst _ (pure_cols h.line h.sub _ (sub_mem hx hy) hxy.sub_nonzero)
  have := h.min.no_eight h.formula h.length (pure_cols h.line h.sub _ (sub_mem hx hy) hxy.sub_nonzero)
  have := h.size
  have := h.private_rank (sub_mem hx hy) (ht := ht)
  omega

end SmallRay

section

variable {g v w d : Set I}

theorem quad_bound (h : Quads u s t v w) (hd : (u ∩ d).ncard ≤ 3)
    (he : u.ncard = 14 → (u ∩ d).ncard ≤ 2)
    (hl : s.ncard ≤ 4) (ht : t.ncard ≤ 4) (hv : v.ncard ≤ 4) (hw : w.ncard ≤ 4)
    (hp : ∀ X ∈ ({s,t,v,w} : Set (Set I)), ∀ Y ∈ ({s,t,v,w} : Set (Set I)),
      Disjoint X Y → 4 ≤ X.ncard → 4 ≤ Y.ncard →
      3 ≤ (X ∩ d).ncard ∨ 3 ≤ (Y ∩ d).ncard) :
    u.ncard ≤ 13 := by
  have hs : s ∈ ({s,t,v,w} : Set (Set I)) := by simp
  have ht' : t ∈ ({s,t,v,w} : Set (Set I)) := by simp
  have hv' : v ∈ ({s,t,v,w} : Set (Set I)) := by simp
  have hw' : w ∈ ({s,t,v,w} : Set (Set I)) := by simp
  have := hp _ hs _ ht' h.st
  have := hp _ hs _ hv' h.sv
  have := hp _ hs _ hw' h.sw
  have := hp _ ht' _ hv' h.tv
  have := hp _ ht' _ hw' h.tw
  have := hp _ hv' _ hw' h.vw
  have := h.size
  have := (h.restrict d).size
  omega

namespace FarSeven

theorem large (h : FarSeven a b c s P S T u) : u.ncard ≤ 13 := by
  by_contra! hbig
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair h.two.ge
  let f := maskList c s
  have he := (hxy.seen_union h.two hx hy f).trans h.total
  let D := deficient a S s
  have ha (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : (u \ seen f Z).ncard ≤ 4 := by
    have := h.no_six hz hz0 rfl
    have := h.size_cases hz hz0 rfl
    unfold f;omega
  have hm : (u ∩ D).ncard ≤ 3 := (Set.ncard_mono Set.inter_subset_right).trans h.faults
  have hb : u.ncard = 14 → (u ∩ D).ncard ≤ 2 := by
    intro hh
    by_cases hw : width b u ≤ 8
    · have hD : u ∩ D ∪ (s \ u) ⊆ D := Set.union_subset Set.inter_subset_right (h.void hh hw)
      have hd := (Set.ncard_mono hD).trans h.faults
      rw [Set.ncard_union_eq (by grind : Disjoint (u ∩ D) (s \ u))] at hd
      have := Set.ncard_sdiff_add_ncard_of_subset h.sub
      have := h.size
      omega
    have hsmall (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : 11 ≤ wt f Z := by
      have hv := ha _ hz hz0
      have hs := (seen_active f hz).trans h.total.le
      have := Set.ncard_sdiff_add_ncard_of_subset hs
      have hh0 := h.sum hz hz0 rfl
      have := (h.toOuterSeven.limits (show u \ seen f Z ⊆ s from Set.sdiff_subset.trans h.sub)).2.1
      have := h.nine (by omega) (hs.trans h.sub)
      change width b u + readWidth a S (seen f Z) + readWidth a S (u \ seen f Z) ≤ _ at hh0
      unfold wt;omega
    have hv := four_weights f X Y
    rw [he] at hv
    have := hsmall _ hx hxy.1
    have := hsmall _ hy hxy.ne
    have := hsmall _ (add_mem hx hy) hxy.add_nonzero
    have := hsmall _ (sub_mem hx hy) hxy.sub_nonzero
    omega
  apply hbig.not_ge
  refine quad_bound (quad f X Y he) hm hb (ha _ hx hxy.1) (ha _ hy hxy.ne)
    (ha _ (add_mem hx hy) hxy.add_nonzero) (ha _ (sub_mem hx hy) hxy.sub_nonzero) ?_
  have hQ (v) (hv : v ∈ ({u \ seen f X,u \ seen f Y,u \ seen f (X+Y),u \ seen f (X-Y)} :
      Set (Set I))) (hv' : 4 ≤ v.ncard) : ∃ Q, FarArm a b c s P S v Q := by
    rcases hv with rfl|rfl|rfl|rfl
    · exact h.arm hx hxy.1 rfl hbig hv'
    · exact h.arm hy hxy.ne rfl hbig hv'
    · exact h.arm (add_mem hx hy) hxy.add_nonzero rfl hbig hv'
    exact h.arm (sub_mem hx hy) hxy.sub_nonzero rfl hbig hv'
  intro v hv w hw hd hv' hw'
  obtain ⟨Q,hQ'⟩ := hQ _ hv hv'
  obtain ⟨R,hR⟩ := hQ _ hw hw'
  exact hQ'.one_regular hR hd

end FarSeven

end

section

variable {g v : Set I} {k l : I}

theorem FarSeven.ordinary (h : FarSeven a b c s P S T u) :
    ∃ t ⊆ s \ u, t.ncard + u.ncard ≥ 14 ∧ ∀ i ∈ t, b i ∈ hull b (s \ {i}) := by
  obtain ⟨t,ht,_,ht',hb⟩ := h.toFourSection.ordinary h.toOuterSeven.wide h.sub
  exact ⟨t,ht,ht' h.size,hb⟩

/-- Two proportional readings in a common exterior group. -/
structure RepeatPair (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (u : Set I) (i k : I) : Prop extends OuterSeven a b c s P S where
  sub : u ⊆ s
  left : i ∈ u
  right : k ∈ u
  distinct : i ≠ k
  same : k ∈ cell a S i
  pivot : ∀ L ≤ cut a S i, finrank F₃ L ≤ finrank F₃ (rightDirs L)
  short : width b (u \ {i,k}) + 6 ≤ u.ncard
  projected : ∃ Z ∈ byRows (normal P), {i,k} ⊆ seen c Z ∧ s ∩ seen c Z ⊆ u

namespace RepeatPair

theorem first (h : RepeatPair a b c s P S u i k) : i ∈ s := h.sub h.left
theorem second (h : RepeatPair a b c s P S u i k) : k ∈ s := h.sub h.right

theorem miss (h : RepeatPair a b c s P S u i k) (hx : X ∈ cut a S i) :
    k ∉ seen a X := fun he => h.same.2 (seen_active a hx he)

theorem input (h : RepeatPair a b c s P S u i k) (hj : j ∈ s \ u)
    (hb : b j ∈ hull b (s \ {j})) :
    ∃ Y ∈ perp (hull b (s \ insert j {i,k})), Y ≠ 0 ∧ j ∈ seen b Y ∧
      (i ∈ seen b Y ∨ k ∈ seen b Y) := by
  have hi := h.left
  have hk := h.right
  have hik := h.distinct
  have hu := h.sub
  have h1 : u \ ({i,k} : Set I) ⊆ s \ insert j {i,k} := by grind
  have := width_drop b h1
  have he := Set.ncard_sdiff_add_ncard_of_subset (show ({i,k} : Set I) ⊆ u by grind)
  rw [Set.ncard_pair hik] at he
  have he' := Set.ncard_sdiff_add_ncard_of_subset (show insert j {i,k} ⊆ s by grind)
  rw [Set.ncard_insert_of_notMem (by grind),Set.ncard_pair hik,h.size] at he'
  have := h.short
  have := dim_perp_hull b (s \ insert j {i,k})
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b (s \ insert j {i,k}))) (by omega)
  refine ⟨Y,hy,hy0,?_,?_⟩
  · by_contra hn
    have ht : active a (cut a S i) ⊆ s \ {i,k} := by
      rintro r ⟨X,hx,hX⟩
      refine ⟨h.scope.le (seen_active a hx.1 hX),?_⟩
      rintro (rfl|rfl)
      · exact hX hx.2
      exact h.miss hx hX
    have hY : Y ∈ perp (hull b (s \ {i,k})) := by
      refine mem_perp_hull.mpr (fun l hl => ?_)
      by_cases hlj : l = j
      · rw [hlj];exact not_not.mp hn
      exact mem_perp_hull.mp hy _ ⟨hl.1,fun e => e.elim hlj hl.2⟩
    have := rank_le_cols (perp_hull_le_cols (h.formula.computes ht).right_dirs hY)
    have := rank_nonzero hy0
    have : finrank F₃ (rightDirs (cut a S i)) + finrank F₃ (normal (rightDirs (cut a S i))) = 3 := normal_dim _
    have := h.pivot _ le_rfl
    have := dim_cut a S (h.scope.ge h.first)
    have := h.dim
    unfold cut at *
    omega
  by_contra! hn
  have hY : Y ∈ perp (hull b (s \ {j})) := by
    refine mem_perp_hull.mpr (fun l hl => ?_)
    by_contra hl'
    have hli : l ≠ i := by rintro rfl;exact hn.1 hl'
    have hlk : l ≠ k := by rintro rfl;exact hn.2 hl'
    exact hl' (mem_perp_hull.mp hy _ ⟨hl.1,fun e => (e.resolve_left hl.2).elim hli hlk⟩)
  have he : Y ∈ perp (hull b s) := by
    refine mem_perp_hull.mpr (fun l hl => ?_)
    by_cases hlj : l = j
    · rw [hlj];exact mem_perp'.mp hY _ hb
    exact mem_perp_hull.mp hY _ ⟨hl,hlj⟩
  have := dim_perp_hull b s
  have := h.toOuterSeven.wide
  have := finrank_mono ((span_singleton_le_iff_mem _ _).mpr he)
  rw [finrank_span_singleton hy0] at this
  omega

theorem parallel (h : RepeatPair a b c s P S u i k)
    (hy : seen b Y ∩ u ⊆ {i,k}) : i ∈ seen b Y ↔ k ∈ seen b Y := by
  obtain ⟨Z,hz,hz',hz''⟩ := h.projected
  obtain ⟨X,hx,hxi⟩ := h.scope.ge h.first
  have hh := h.formula X Y Z
  have hv : trace (X * Y * Z) = 0 := mem_perp'.mp
    (show Z ∈ perp (byCols P) by rwa [perp_cols]) _ (cols_sends h.block hx Y)
  rw [hv,← Finset.sum_subset (Finset.subset_univ ({i,k} : Finset I)),
    Finset.sum_pair h.distinct] at hh
  · have hi := hz' (show i ∈ ({i,k} : Set I) by simp)
    have hk := hz' (show k ∈ ({i,k} : Set I) by simp)
    have hxk := cell_seen hx hxi h.same
    constructor
    · intro hyi hyk
      rw [hyk,mul_zero,zero_mul,add_zero] at hh
      exact mul_ne_zero (mul_ne_zero hxi hyi) hi hh.symm
    intro hyk hyi
    rw [hyi,mul_zero,zero_mul,zero_add] at hh
    exact mul_ne_zero (mul_ne_zero hxk hyk) hk hh.symm
  intro l _ hl
  by_contra hn
  simp only [mul_eq_zero,not_or] at hn
  obtain ⟨⟨hxl,hyl⟩,hzl⟩ := hn
  have hv := hy (show l ∈ seen b Y ∩ u from ⟨hyl,hz'' ⟨h.scope.le (seen_active a hx hxl),hzl⟩⟩)
  exact hl (by simpa using hv)

theorem normalized (h : RepeatPair a b c s P S u i k) (hj : j ∈ s \ u)
    (hb : b j ∈ hull b (s \ {j})) :
    ∃ Y, seen b Y ∩ s ⊆ insert j {i,k} ∧ trace (b i * Y) = 1 ∧
      k ∈ seen b Y ∧ j ∈ seen b Y := by
  obtain ⟨Y,hy,_,hyj,he⟩ := h.input hj hb
  have hm : seen b Y ∩ s ⊆ insert j {i,k} :=
    fun l hl => by_contra fun hn => hl.1 (mem_perp_hull.mp hy _ ⟨hl.2,hn⟩)
  have he' := h.parallel (Y := Y) (fun l hl =>
    (hm ⟨hl.1,h.sub hl.2⟩).resolve_left (by rintro rfl;exact hj.2 hl.2))
  have hi := he.elim id he'.mpr
  let d := (trace (b i * Y))⁻¹
  have hd : d ≠ 0 := inv_ne_zero hi
  refine ⟨d • Y,?_,by rw [Matrix.mul_smul,trace_smul,smul_eq_mul];exact inv_mul_cancel₀ hi,?_,?_⟩
  · intro l hl
    refine hm ⟨fun h0 => hl.1 ?_,hl.2⟩
    rw [Matrix.mul_smul,trace_smul,h0,smul_zero]
  · change trace (b k * (d • Y)) ≠ 0
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
    exact mul_ne_zero hd (he'.mp hi)
  change trace (b j * (d • Y)) ≠ 0
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul]
  exact mul_ne_zero hd hyj

end RepeatPair

end

section

variable {k l : I}

structure Linked (a b : I → M F₃) (S : Family F₃) (s : Set I) (i k j : I)
    (X Y : M F₃) : Prop where
  mem : X ∈ S
  first : trace (a i * X) = 1
  avoid : j ∉ seen a X
  scope : seen b Y ∩ s ⊆ insert j {i,k}
  norm : trace (b i * Y) = 1
  next : k ∈ seen b Y
  last : j ∈ seen b Y

omit [Fintype I] in
theorem Linked.sees (h : Linked a b S s i k j X Y) : i ∈ seen b Y := by
  change trace (b i * Y) ≠ 0
  rw [h.norm];exact one_ne_zero

namespace RepeatPair

theorem link (h : RepeatPair a b c s P S u i k) (hj : j ∈ s \ u)
    (hb : b j ∈ hull b (s \ {j})) :
    ∃ X Y, Linked a b S s i k j X Y ∧ rPart (c j) = rPart Y ∧ finrank F₃ (rPart (c j)) = 1 := by
  obtain ⟨Y,hy,hyi,hyk,hyj⟩ := h.normalized hj hb
  have hs : ∀ A ∈ cut a S i, seen a A ∩ seen b Y ⊆ {j} := by
    intro A hA l hl
    have hli := hy (show l ∈ seen b Y ∩ s from ⟨hl.2,h.scope.le (seen_active a hA.1 hl.1)⟩)
    exact hli.resolve_right (by rintro (rfl|rfl);exact hl.1 hA.2;exact h.miss hA hl.1)
  obtain ⟨⟨A,hA,hAi⟩,hrow,hr''⟩ :=
    row_of_cut h.formula h.dim h.scope h.toOuterSeven.least h.first hj.1 h.pivot hyj hs
  let d := (trace (a i * A))⁻¹
  refine ⟨d • A,Y,⟨smul_mem _ _ hA.1,?_,?_,hy,hyi,hyk,hyj⟩,hrow,hrow.symm ▸ hr''⟩
  · rw [Matrix.mul_smul,trace_smul,smul_eq_mul];exact inv_mul_cancel₀ hAi
  intro hn
  exact hn (by rw [Matrix.mul_smul,trace_smul,show trace (a j * A) = 0 from hA.2,smul_zero])

theorem product (h : RepeatPair a b c s P S u i k) (p : Linked a b S s i k j X Y) :
    X * Y = c i + (trace (a k * X) * trace (b k * Y)) • c k ∧ X * Y ≠ 0 := by
  have he : X * Y = c i + (trace (a k * X) * trace (b k * Y)) • c k := by
    rw [h.formula.output,← Finset.sum_subset (Finset.subset_univ ({i,k} : Finset I)),
      Finset.sum_pair h.distinct,p.first,p.norm,one_mul,one_smul]
    intro l _ hl
    by_cases hxl : trace (a l * X) = 0
    · simp [hxl]
    have hyl : trace (b l * Y) = 0 := by
      by_contra hn
      have hh := p.scope (show l ∈ seen b Y ∩ s from
        ⟨hn,h.scope.le (seen_active a p.mem hxl)⟩)
      have hlj := hh.resolve_left (by rintro rfl;exact p.avoid hxl)
      exact hl (by simpa using hlj)
    simp [hyl]
  refine ⟨he,?_⟩
  have hf : LeastSupport (flipList a) (turn S) := by
    intro a' b' c' h'
    have hh := h.toOuterSeven.least h'.flip
    rw [flip_active,← flip_active a' (turn S)]
    rwa [show turn (turn S) = S by ext X;simp]
  have hc := hf.apart h.formula.flip (i := i) (j := k)
    (by rw [flip_active];exact h.scope.ge h.first) (by rw [turn_cell];exact h.same) h.distinct
  intro hn
  rw [hn] at he
  apply hc.2
  refine mem_span_singleton.mpr ⟨-(trace (a k * X) * trace (b k * Y)),?_⟩
  have := add_eq_zero_iff_eq_neg.mp he.symm
  simp [flipList,neg_smul,this]

theorem same_row (h : RepeatPair a b c s P S u i k)
    (hj : j ∈ s \ u) (hl : l ∈ s \ u) {A B : M F₃}
    (p : Linked a b S s i k j X Y) (q : Linked a b S s i k l A B)
    (hy : finrank F₃ (rPart Y) = 1) (hb : finrank F₃ (rPart B) = 1) :
    rPart Y = rPart B ∧ ({i,k} : Set I) ⊆ (seen b (Y-B))ᶜ := by
  have hh : seen b (Y-B) ∩ u ⊆ {i,k} := by
    intro r hr
    by_contra hn
    have hij : r ≠ j := by rintro rfl;exact hj.2 hr.2
    have hil : r ≠ l := by rintro rfl;exact hl.2 hr.2
    have he : r ∈ s := h.sub hr.2
    have h₁ : trace (b r * Y) = 0 := by_contra fun hx => hn ((p.scope ⟨hx,he⟩).resolve_left hij)
    have h₂ : trace (b r * B) = 0 := by_contra fun hx => hn ((q.scope ⟨hx,he⟩).resolve_left hil)
    exact hr.1 (by rw [Matrix.mul_sub,trace_sub,h₁,h₂,sub_zero])
  have hi : i ∉ seen b (Y-B) := fun h0 => h0 (by rw [Matrix.mul_sub,trace_sub,p.norm,q.norm,sub_self])
  have hk : k ∉ seen b (Y-B) := mt (h.parallel hh).mpr hi
  refine ⟨?_,by rintro _ (rfl|rfl);exact hi;exact hk⟩
  obtain ⟨d,hd⟩ := cell_ratio (h.scope.ge h.second)
    (show i ∈ cell a S k from (cell_eq h.same).le (in_cell (h.scope.ge h.first)))
  have he (V) (hv : V ∈ S) (hi : trace (a i * V) = 1) : trace (a k * V) = d := by
    have := hd _ hv
    rwa [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,hi,smul_eq_mul,mul_one,sub_eq_zero] at this
  have hv : X * Y = A * B := by
    have h₁ := not_not.mp (show ¬ trace (b k * (Y-B)) ≠ 0 from hk)
    rw [Matrix.mul_sub,trace_sub,sub_eq_zero] at h₁
    rw [(h.product p).1,(h.product q).1,he _ p.mem p.first,he _ q.mem q.first,h₁]
  have hrow (U V : M F₃) (hV : finrank F₃ (rPart V) = 1) (hne : U*V ≠ 0) :
      rPart (U*V) = rPart V := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (by rw [hV,rPart_dim];exact rank_nonzero hne)
    rintro _ ⟨v,rfl⟩
    exact ⟨v ᵥ* U,vecMul_vecMul v U V⟩
  rw [← hrow _ _ hy (h.product p).2,← hrow _ _ hb (h.product q).2,hv]

end RepeatPair

theorem RepeatPair.two (h : RepeatPair a b c s P S u i k)
    (hj : j ∈ s \ u) (hl : l ∈ s \ u) (hjl : j ≠ l)
    (hb : b j ∈ hull b (s \ {j})) (hb' : b l ∈ hull b (s \ {l})) : False := by
  obtain ⟨X,Y,p,hY,hd⟩ := h.link hj hb
  obtain ⟨A,B,q,hB,he⟩ := h.link hl hb'
  have hy : finrank F₃ (rPart Y) = 1 := hY ▸ hd
  have hb : finrank F₃ (rPart B) = 1 := hB ▸ he
  obtain ⟨hr,ht⟩ := h.same_row hj hl p q hy hb
  have hlY : l ∉ seen b Y := by
    intro hn
    rcases (p.scope ⟨hn,hl.1⟩).resolve_left hjl.symm with rfl|rfl
    · exact hl.2 h.left
    exact hl.2 h.right
  have hjB : j ∉ seen b B := by
    intro hn
    rcases (q.scope ⟨hn,hj.1⟩).resolve_left hjl with rfl|rfl
    · exact hj.2 h.left
    exact hj.2 h.right
  have hpair : Apart F₃ Yᵀ Bᵀ := by
    refine ⟨fun h0 => p.last ?_,fun h0 => ?_⟩
    · have hY : Y = 0 := by simpa using congrArg Matrix.transpose h0
      simp [hY]
    obtain ⟨d,h0⟩ := mem_span_singleton.mp h0
    have hh : d • Y = B := by simpa using congrArg Matrix.transpose h0
    apply q.last
    rw [← hh,Matrix.mul_smul,trace_smul,not_not.mp (show ¬ trace (b l * Y) ≠ 0 from hlY),smul_zero]
  let W := F₃ ∙ Yᵀ ⊔ F₃ ∙ Bᵀ
  let E := seen b Y ∪ seen b B
  have h₁ : Yᵀ ∈ W := mem_sup_left (mem_span_singleton_self _)
  have h₂ : Bᵀ ∈ W := mem_sup_right (mem_span_singleton_self _)
  have hw : W ≤ byCols (rPart Y) := by
    rw [← turn_rows]
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)
    · rw [turn_mem,transpose_transpose];exact row_space _
    rw [turn_mem,transpose_transpose,hr];exact row_space _
  have hs : active (flipList b) W = E := by
    rw [← hpair.seen_union hpair.dim h₁ h₂,seen_transpose,seen_transpose]
  have hE : E.ncard ≤ 11 := by
    have hm : E ⊆ sᶜ ∪ ({i,k} ∪ ({j,l} : Set I)) := by
      intro r h'
      by_cases hr : r ∈ s
      · right
        rcases h' with h'|h'
        · have := p.scope ⟨h',hr⟩
          grind
        have := q.scope ⟨h',hr⟩
        grind
      exact Or.inl hr
    have := Set.ncard_mono hm
    have := Set.ncard_union_le sᶜ ({i,k} ∪ ({j,l} : Set I))
    have := Set.ncard_union_le ({i,k} : Set I) {j,l}
    rw [Set.ncard_pair hjl,Set.ncard_pair h.distinct] at this
    have := h.inner
    omega
  have r : SmallRay (flipList b) (flipList a) (flipList c) E (rPart Y) W :=
    ⟨h.min,h.formula.cycle.flip,h.length,hy,hw,hpair.dim,hs,hE⟩
  have he : ({i,k} : Set I) ⊆ seen b Y := by rintro _ (rfl|rfl);exact p.sees;exact p.next
  have hv : ({i,k} : Set I) ⊆ seen a X := by
    have hi : i ∈ seen a X := by change trace (a i * X) ≠ 0;rw [p.first];exact one_ne_zero
    rintro _ (rfl|rfl)
    · exact hi
    exact cell_seen p.mem hi h.same
  refine r.blocked h₁ h₂ hpair (i := l) (.inr q.last) (by rwa [seen_transpose]) ?_
    (j := j) (.inl p.last) (by rwa [seen_transpose]) ?_ (t := {i,k}) ?_ (Set.ncard_pair h.distinct) ?_
  · rw [← turn_rows,turn_mem]
    change (c l)ᵀᵀ ∈ _
    rw [transpose_transpose,hr,← hB];exact row_space _
  · rw [← turn_rows,turn_mem]
    change (c j)ᵀᵀ ∈ _
    rw [transpose_transpose,← hY];exact row_space _
  · rw [← transpose_sub,seen_transpose]
    exact Set.subset_inter (he.trans Set.subset_union_left) ht
  apply r.dyad_pair (Y := Xᵀ) h₁ (by rwa [seen_transpose]) _ (by rwa [seen_transpose]) (Set.ncard_pair h.distinct)
  rw [seen_transpose,seen_transpose]
  intro l hl
  exact (p.scope ⟨hl.1,h.scope.le (seen_active a p.mem hl.2)⟩).resolve_left
    (by rintro rfl;exact p.avoid hl.2)

end

section

variable {g v w : Set I} {k l : I}

def Usable (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (u v : Set I) := ∃ i k, RepeatPair a b c s P S u i k ∧ v = {i,k}

theorem Usable.make (h : Usable a b c s P S u v)
    (hj : j ∈ s \ u) (hb : b j ∈ hull b (s \ {j})) :
    v.ncard = 2 ∧ v ⊆ u ∧ finrank F₃ (rPart (c j)) = 1 ∧
    ∃ Y ∈ byRows (rPart (c j)), v ⊆ seen b Y ∧ seen b Y ∩ s ⊆ insert j v := by
  obtain ⟨i,k,h,rfl⟩ := h
  obtain ⟨X,Y,p,hY,hd⟩ := h.link hj hb
  refine ⟨Set.ncard_pair h.distinct,Set.insert_subset h.left (Set.singleton_subset_iff.mpr h.right),
    hd,Y,by rw [hY];exact row_space _,?_,p.scope⟩
  exact Set.insert_subset p.sees (Set.singleton_subset_iff.mpr p.next)

theorem FarSeven.no_pair12 (h : FarSeven a b c s P S T u)
    (hu : u.ncard = 12) (hv : Usable a b c s P S u v) : False := by
  obtain ⟨t,ht,ht',htb⟩ := h.ordinary
  obtain ⟨i,k,p,_⟩ := hv
  obtain ⟨j,hj,l,hl,hjl⟩ := (Set.one_lt_ncard (s := t)).mp (by omega)
  exact p.two (ht hj) (ht hl) hjl (htb j hj) (htb l hl)

theorem FarSeven.no_three (h : FarSeven a b c s P S T u)
    (hv : Usable a b c s P S u v) (hw : Usable a b c s P S u w) (hg : Usable a b c s P S u g)
    (hvw : Disjoint v w) (hvg : Disjoint v g) (hwg : Disjoint w g) : False := by
  obtain ⟨t,ht,ht',htb⟩ := h.ordinary
  have := h.large
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hj' := ht hj
  obtain ⟨hv',hv₀,hr,X,hX,hx,hx'⟩ := hv.make hj' (htb j hj)
  obtain ⟨hw',hw₀,_,Y,hY,hy,hy'⟩ := hw.make hj' (htb j hj)
  obtain ⟨hg',hg₀,_,Z,hZ,hz,hz'⟩ := hg.make hj' (htb j hj)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by omega)
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show w.ncard ≠ 0 by omega)
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show g.ncard ≠ 0 by omega)
  have hu := h.sub
  have hk' : k ∉ seen b X := by
    intro hn
    have := hx' (show k ∈ seen b X ∩ s from ⟨hn,hu (hw₀ hk)⟩)
    grind
  have hxy : Apart F₃ X Y := by
    refine ⟨fun h0 => hx hi (by simp [h0]),fun hn => ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hn
    apply hy hk
    rw [Matrix.mul_smul,trace_smul,not_not.mp (show ¬ trace (b k * X) ≠ 0 from hk'),smul_zero]
  have hlx : trace (b l * X) = 0 := by
    by_contra hn
    have := hx' (show l ∈ seen b X ∩ s from ⟨hn,hu (hg₀ hl)⟩)
    grind
  have hly : trace (b l * Y) = 0 := by
    by_contra hn
    have := hy' (show l ∈ seen b Y ∩ s from ⟨hn,hu (hg₀ hl)⟩)
    grind
  have hZ' : Z ∉ F₃ ∙ X ⊔ F₃ ∙ Y := by
    intro hn
    obtain ⟨_,h₁,_,h₂,rfl⟩ := mem_sup.mp hn
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp h₁
    obtain ⟨e,rfl⟩ := mem_span_singleton.mp h₂
    exact hz hl (by simp [Matrix.mul_add,trace_add,hlx,hly])
  have he := Submodule.eq_of_le_of_finrank_eq
    (sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hX) ((span_singleton_le_iff_mem _ _).mpr hY))
      ((span_singleton_le_iff_mem _ _).mpr hZ)) (by rw [dim_extend hZ',hxy.dim,rows_dim,hr])
  let D := sᶜ ∪ insert j ((v ∪ w) ∪ g)
  have hs : active b (byRows (rPart (c j))) ⊆ D := by
    rw [← he]
    refine (active_join b _ _).trans (Set.union_subset ?_ ?_)
    · rw [← hxy.seen_union hxy.dim (mem_sup_left (mem_span_singleton_self X))
        (mem_sup_right (mem_span_singleton_self Y))]
      unfold D;grind
    rw [active_line]
    unfold D;grind
  have hh := h.min.ray15 h.formula.cycle.flip h.length hr (s := D)
    (by rw [← turn_rows,flip_active];exact hs)
  have := Set.ncard_union_le sᶜ (insert j ((v ∪ w) ∪ g))
  have := Set.ncard_insert_le j ((v ∪ w) ∪ g)
  have := Set.ncard_union_le (v ∪ w) g
  have := Set.ncard_union_le v w
  have := h.inner
  unfold D at hh;omega

end

section

variable {g v w : Set I} {k : I}

structure FarBlock (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S T : Family F₃)
    (u g : Set I) : Prop extends FarSeven a b c s P S T u where
  group : ∃ Z ∈ T, Z ≠ 0 ∧ g = u \ seen (maskList c s) Z

namespace FarBlock

theorem sub (h : FarBlock a b c s P S T u g) : g ⊆ u := by
  obtain ⟨_,_,_,rfl⟩ := h.group
  exact Set.sdiff_subset

theorem inside (h : FarBlock a b c s P S T u g) : g ⊆ s := h.sub.trans h.toFarSeven.sub

theorem word (h : FarBlock a b c s P S T u g) :
    ∃ Z ∈ T, Z ≠ 0 ∧ seen (maskList c s) Z = u \ g := by
  obtain ⟨Z,hz,hz0,rfl⟩ := h.group
  exact ⟨Z,hz,hz0,(Set.sdiff_sdiff_cancel_left ((seen_active _ hz).trans h.total.le)).symm⟩

theorem cover (h : FarBlock a b c s P S T u g) :
    ∃ Z ∈ byRows (normal P), g ⊆ seen c Z ∧ s ∩ seen c Z ⊆ u := by
  obtain ⟨Z,hz,hz0,rfl⟩ := h.group
  obtain ⟨Y,hy,hzy⟩ := pair_inside h.two.ge hz hz0
  have he := (hzy.symm.seen_union h.two hy hz (maskList c s)).trans h.total
  rw [mask_seen] at he
  exact ⟨Y,h.pencil hy,fun _ hi => ((he.ge hi.1).resolve_right hi.2).2,Set.subset_union_left.trans he.le⟩

theorem bounds (h : FarBlock a b c s P S T u g) :
    g.ncard ≤ 5 ∧ (u.ncard = 13 → 4 ≤ g.ncard → g.ncard = 5) ∧
    readWidth a S g ≤ 2 ∧ (g.ncard ≤ 3 → readWidth a S g ≤ 1) ∧
    (4 ≤ g.ncard → readWidth a S g = 2 ∧ readWidth a S (u \ g) = 3) := by
  obtain ⟨Z,hz,hz0,ht⟩ := h.word
  have hh := h.toFarSeven
  obtain ⟨_,_,_,he⟩ := hh.ranks hz hz0 ht
  have hv := hh.size_cases hz hz0 ht
  rw [Set.sdiff_sdiff_cancel_left h.sub] at he hv
  have := hh.twelve
  have := hh.large
  have := hh.small_loss hh.large
  have := hh.nine (by omega) (show u \ g ⊆ s from Set.sdiff_subset.trans hh.sub)
  have := (h.toOuterSeven.limits h.inside).2.1
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  omega

theorem short (h : FarBlock a b c s P S T u g) (hg : 4 ≤ g.ncard)
    (hv : v ⊆ g) (hr : readWidth a S v ≤ 1) :
    width b (u \ v) + 4 + v.ncard ≤ u.ncard := by
  obtain ⟨Z,hz,hz0,ht⟩ := h.word
  obtain ⟨Y,hy,hY,hY'⟩ := h.cover
  obtain ⟨hrg,hrt⟩ := h.bounds.2.2.2.2 hg
  have hb := h.toOuterSeven.on_word (h.pencil hz) ht
  have hu := h.sub
  have hy' : Y ∈ perp (byCols P) := by rwa [perp_cols]
  let L := S ⊓ perp (hull a v)
  have ha : active a L ⊆ s \ v := Set.subset_inter
    ((active_mono a inf_le_left).trans h.scope.le) ((active_mono a inf_le_right).trans (perp_scope a v))
  have hs := h.formula.projected_relations (cols_sends (show L ≤ byCols P from inf_le_left.trans h.block))
    ha hy' (show g \ v ⊆ seen c Y from Set.sdiff_subset.trans hY)
    (show (s \ v) ∩ seen c Y ⊆ (g \ v) ∪ (u \ g) by grind)
    (Set.sdiff_subset_sdiff_left h.inside)
  have hd : width b (u \ v) ≤ readWidth b (perp (hull b (u \ g))) (g \ v) + width b (u \ g) := by
    have := dim_shortened b (u \ v) (u \ g)
    rwa [show (u \ v) \ (u \ g) = g \ v by grind] at this
  have := read_drop a S g v
  have := Set.ncard_sdiff_add_ncard_of_subset h.sub
  have := Set.ncard_sdiff_add_ncard_of_subset hv
  unfold L at *
  omega

end FarBlock

def Twin (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (u v : Set I) := v.ncard = 2 ∧ (Usable a b c s P S u v ∨ v ⊆ deficient a S s)

theorem FarBlock.twin (h : FarBlock a b c s P S T u g) (hg : 4 ≤ g.ncard)
    (hv : v ⊆ g) (hv' : v.ncard = 2) (hr : readWidth a S v ≤ 1) : Twin a b c s P S u v := by
  refine ⟨hv',or_iff_not_imp_right.mpr (fun hn => ?_)⟩
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
  obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show (v \ {i}).ncard ≠ 0 by
    have := Set.ncard_sdiff_singleton_add_one hi
    omega)
  have he : v = {i,k} := by
    refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset hi (Set.singleton_subset_iff.mpr hk.1)) ?_).symm
    rw [Set.ncard_pair (Ne.symm hk.2),hv']
  have hs := hv.trans h.inside
  have hh : k ∈ cell a S i := by
    refine ⟨h.scope.ge (hs hk.1),?_⟩
    rintro ⟨A,hA,hkA⟩
    exact all_if_one (hs.trans h.scope.ge) hr hk.1 hA.1 hkA hi hA.2
  obtain ⟨Z,hz,hz',hz''⟩ := h.cover
  refine ⟨i,k,⟨h.toOuterSeven,h.toFarSeven.sub,h.sub (hv hi),h.sub (hv hk.1),Ne.symm hk.2,hh,?_,
    by rw [← he];have := h.short hg hv hr;omega,⟨Z,hz,he ▸ hv.trans hz',hz''⟩⟩,he⟩
  intro L hl
  exact le_of_not_gt (fun hm => hi' ⟨hs hi,L,hl,hm⟩)

theorem Twin.choose₂ (h : FarSeven a b c s P S T u) (hv : Twin a b c s P S u v)
    (hw : Twin a b c s P S u w) (hd : Disjoint v w) :
    Usable a b c s P S u v ∨ Usable a b c s P S u w := by
  by_contra! hh
  have hm := (Set.ncard_mono (Set.union_subset (hv.2.resolve_left hh.1)
    (hw.2.resolve_left hh.2))).trans h.faults
  rw [Set.ncard_union_eq hd,hv.1,hw.1] at hm
  omega

theorem Twin.four (h : FarSeven a b c s P S T u) (hg : Twin a b c s P S u g)
    (hv : Twin a b c s P S u v) (hw : Twin a b c s P S u w) (ht : Twin a b c s P S u t)
    (hgv : Disjoint g v) (hgw : Disjoint g w) (hgt : Disjoint g t)
    (hvw : Disjoint v w) (hvt : Disjoint v t) (hwt : Disjoint w t) : False := by
  by_cases hn : Usable a b c s P S u g
  · by_cases hv' : Usable a b c s P S u v
    · rcases choose₂ h hw ht hwt with hw'|ht'
      · exact h.no_three hn hv' hw' hgv hgw hvw
      exact h.no_three hn hv' ht' hgv hgt hvt
    exact h.no_three hn ((choose₂ h hv hw hvw).resolve_left hv')
      ((choose₂ h hv ht hvt).resolve_left hv') hgw hgt hwt
  exact h.no_three ((choose₂ h hg hv hgv).resolve_left hn)
    ((choose₂ h hg hw hgw).resolve_left hn) ((choose₂ h hg ht hgt).resolve_left hn) hvw hvt hwt

end

section

variable {g v w : Set I}

theorem FarSeven.unchanged (h : FarSeven a b c s P S T u) (hz : Z ∈ T) (hz0 : Z ≠ 0)
    (ht : seen (maskList c s) Z = t) (hv : v ⊆ t) (hb : v.ncard ≤ width b v) :
    3 ≤ readWidth a S (t \ v) := by
  obtain ⟨ht',_,hr,_⟩ := h.ranks hz hz0 ht
  let L := S ⊓ perp (hull a (t \ v))
  have ha : active a L ⊆ s \ (t \ v) := Set.subset_inter
    ((active_mono a inf_le_left).trans h.scope.le) ((active_mono a inf_le_right).trans (perp_scope a _))
  have hz' : Z ∈ perp (byCols P) := by rw [perp_cols];exact h.pencil hz
  rw [mask_seen] at ht
  have hh := h.formula.projected_relations
    (cols_sends (show L ≤ byCols P from inf_le_left.trans h.block)) ha hz'
    (show v ⊆ seen c Z from hv.trans (ht.ge.trans Set.inter_subset_right))
    (show (s \ (t \ v)) ∩ seen c Z ⊆ v ∪ ∅ by
      exact fun _ hh => Or.inl (not_not.mp (fun hn => hh.1.2 ⟨ht.le ⟨hh.1.1,hh.2⟩,hn⟩)))
    (show v ⊆ s \ (t \ v) from fun _ hi => ⟨h.sub (ht' (hv hi)),fun hh => hh.2 hi⟩)
  rw [show perp (hull b ∅) = ⊤ by simp [hull,perp],read_top] at hh
  have hm := read_drop a S t (t \ v)
  rw [Set.sdiff_sdiff_cancel_left hv] at hm
  unfold L at *
  omega

theorem FarBlock.weight (h : FarBlock a b c s P S T u g) (hg : 4 ≤ g.ncard) :
    ∃ X ∈ S, 7 ≤ wt a X ∧ seen a X ⊆ g ∪ (s \ u) ∧ 4 ≤ (g ∩ seen a X).ncard := by
  have hh := h.toFarSeven
  have := read_sum a S (u \ g)
  have := h.dim
  have := h.bounds.2.2.2.2 hg
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ perp (hull a (u \ g))) (by omega)
  have he : seen a X ⊆ g ∪ (s \ u) := by
    intro i hi
    by_cases hi' : i ∈ g
    · exact Or.inl hi'
    exact Or.inr ⟨h.scope.le (seen_active a hx.1 hi),fun hu => hi (mem_perp_hull.mp hx.2 _ ⟨hu,hi'⟩)⟩
  have hs : seen a X ⊆ s := (seen_active a hx.1).trans h.scope.le
  have hm : 7 ≤ wt a X := by
    unfold wt
    by_contra! hsmall
    have := Set.ncard_sdiff_add_ncard_of_subset hs
    have := hh.twelve
    have := h.size
    have := hh.nine (by omega) (show s \ seen a X ⊆ s from Set.sdiff_subset) (by omega)
    have hX : X ∈ S ⊓ perp (hull a (s \ seen a X)) :=
      ⟨hx.1,mem_perp_hull.mpr (fun _ hi => not_not.mp hi.2)⟩
    have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hX)
    rw [finrank_span_singleton hx0] at he
    have := read_sum a S (s \ seen a X)
    omega
  have := Set.ncard_mono (show seen a X ⊆ (g ∩ seen a X) ∪ (s \ u) by grind)
  have := Set.ncard_union_le (g ∩ seen a X) (s \ u)
  have := Set.ncard_sdiff_add_ncard_of_subset hh.sub
  have := hh.twelve
  have := h.size
  exact ⟨_,hx.1,hm,he,by unfold wt at hm;omega⟩

theorem colour_two (hg : readWidth a S g = 2) (hx : X ∈ S) :
    ∃ f : I → F₃, ∀ v ⊆ g ∩ seen a X, ∀ d, (∀ i ∈ v, f i = d) → readWidth a S v ≤ 1 := by
  obtain ⟨_,⟨Y,hy,rfl⟩,hY⟩ := outside (A := S.map (words a g))
    (B := F₃ ∙ (words a g X)) (show finrank F₃ (F₃ ∙ (words a g X)) < readWidth a S g by
      have := dim_line_le (K := F₃) (words a g X);omega)
  refine ⟨fun i => trace (a i * Y) / trace (a i * X),fun v hv d hd => ?_⟩
  have hh : Y - d • X ∈ S ⊓ perp (hull a v) := by
    refine ⟨sub_mem hy (smul_mem _ _ hx),mem_perp_hull.mpr (fun i hi => ?_)⟩
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,sub_eq_zero]
    exact (div_eq_iff (show trace (a i * X) ≠ 0 from (hv hi).2)).mp (hd _ hi)
  have he : S ⊓ perp (hull a g) < S ⊓ perp (hull a v) := by
    refine lt_of_le_not_ge (inf_le_inf le_rfl (perp_anti (hull_mono _
      (hv.trans Set.inter_subset_left)))) fun ht => hY ?_
    refine mem_span_singleton.mpr ⟨d,funext fun i => ?_⟩
    have := mem_perp_hull.mp (ht hh).2 i.val i.property
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul] at this
    exact (sub_eq_zero.mp this).symm
  have hlt : finrank F₃ (S ⊓ perp (hull a g) : Family F₃) <
      finrank F₃ (S ⊓ perp (hull a v) : Family F₃) := finrank_lt_finrank_of_lt he
  have := read_sum a S v
  have := read_sum a S g
  omega

theorem two_equal (f : I → F₃) (g : Set I) (hg : 4 ≤ g.ncard ∨
    (3 ≤ g.ncard ∧ ∃ d, ∀ i ∈ g, f i ≠ d)) :
    ∃ v ⊆ g, v.ncard = 2 ∧ ∃ d, ∀ i ∈ v, f i = d := by
  have hh : ∃ i j : g, i ≠ j ∧ f i = f j := by
    rcases hg with h|⟨h,d,hd⟩
    · exact Fintype.exists_ne_map_eq_of_card_lt (fun i : g => f i)
        (by rw [Set.fintypeCard_eq_ncard,show Fintype.card F₃ = 3 by decide];omega)
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : g => (⟨f i,hd _ i.property⟩ : {x : F₃ // x ≠ d})) (by
        rw [Set.fintypeCard_eq_ncard,Fintype.card_subtype_compl (p := (· = d)),
          Fintype.card_subtype_eq,show Fintype.card F₃ = 3 by decide];omega)
    exact ⟨i,j,hij,congrArg Subtype.val he⟩
  obtain ⟨i,j,hij,he⟩ := hh
  refine ⟨{i.val,j.val},Set.insert_subset i.property (Set.singleton_subset_iff.mpr j.property),
    Set.ncard_pair (fun e => hij (Subtype.ext e)),f j,?_⟩
  rintro _ (rfl|rfl)
  · exact he
  rfl

namespace FarBlock

theorem once (h : FarBlock a b c s P S T u g) (hg : 4 ≤ g.ncard) :
    ∃ r ⊆ g, Twin a b c s P S u r := by
  obtain ⟨X,hx,_,_,hm⟩ := h.weight hg
  obtain ⟨f,hf⟩ := colour_two (h.bounds.2.2.2.2 hg).1 hx
  obtain ⟨r,hr,hr',d,hd⟩ := two_equal f _ (Or.inl hm)
  exact ⟨r,hr.trans Set.inter_subset_left,h.twin hg (hr.trans Set.inter_subset_left) hr' (hf _ hr d hd)⟩

end FarBlock

theorem OuterSeven.loss_one (h : OuterSeven a b c s P S)
    (ht : readWidth a S t ≤ 1) (hs : t ⊆ s) (hb : width b (s \ t) ≤ 8) :
    t ⊆ deficient a S s := by
  let L := S ⊓ perp (hull a t)
  have he : readWidth a S t + finrank F₃ L = 4 := (read_sum _ _ _).trans h.dim
  have ha : active a L ⊆ s \ t := Set.subset_inter
    ((active_mono a inf_le_left).trans h.scope.le) ((active_mono a inf_le_right).trans (perp_scope a _))
  have := (h.formula.computes ha).right_dim
  exact fun _ hi => ⟨hs hi,L,fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hi⟩,by omega⟩

theorem FarSeven.spare (h : FarSeven a b c s P S T u) (hv : Usable a b c s P S u v) :
    u.ncard = 13 ∧ (u ∩ deficient a S s).ncard ≤ 2 := by
  have := h.twelve
  have := h.large
  have hu : u.ncard = 13 := by have hh : u.ncard ≠ 12 := fun h12 => h.no_pair12 h12 hv;omega
  have ha : ∃ i ∈ s \ u, b i ∉ hull b (s \ {i}) := by
    by_contra! hno
    have := Set.ncard_sdiff_add_ncard_of_subset h.sub
    have := h.size
    obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := s \ u)).mp (by omega)
    obtain ⟨_,_,p,_⟩ := hv
    exact p.two hi hj hij (hno _ hi) (hno _ hj)
  obtain ⟨i,hi,hb⟩ := ha
  have hs : ({i} : Set I) ⊆ s := Set.singleton_subset_iff.mpr hi.1
  have hb' : hull b (s \ {i}) < hull b s :=
    lt_of_le_not_ge (hull_mono b Set.sdiff_subset) (fun hh => hb (hh (mem_hull b hi.1)))
  have he : width b (s \ {i}) < width b s := finrank_lt_finrank_of_lt hb'
  have := h.toOuterSeven.wide
  have hd := h.toOuterSeven.loss_one ((read_le _ _ _).trans (Set.ncard_singleton _).le) hs (by omega)
  have hh := (Set.ncard_mono (Set.union_subset
    (show u ∩ deficient a S s ⊆ deficient a S s from Set.inter_subset_right) hd)).trans h.faults
  rw [Set.ncard_union_eq (by grind : Disjoint (u ∩ deficient a S s) {i}),Set.ncard_singleton] at hh
  exact ⟨hu,by omega⟩

theorem FarBlock.repeat_bound (h : FarBlock a b c s P S T u g)
    (hd : (u ∩ deficient a S s).ncard ≤ 2) (hg : 4 ≤ g.ncard)
    (hv : v ⊆ g) (hr : readWidth a S v ≤ 1) : v.ncard ≤ 2 := by
  by_contra! hbig
  have := h.short hg hv hr
  have := width_drop b (Set.sdiff_subset_sdiff_left (t := v) h.toFarSeven.sub)
  have hvs := hv.trans h.inside
  have := Set.ncard_sdiff_add_ncard_of_subset hvs
  have := Set.ncard_sdiff_add_ncard_of_subset (hv.trans h.sub)
  have := h.size
  exact hbig.not_ge ((Set.ncard_mono (Set.subset_inter (hv.trans h.sub)
    (h.toOuterSeven.loss_one hr hvs (by omega)))).trans hd)

theorem FarBlock.twice (h : FarBlock a b c s P S T u g)
    (hu : u.ncard = 13) (hd : (u ∩ deficient a S s).ncard ≤ 2) (hg : 4 ≤ g.ncard) :
    ∃ r ⊆ g, ∃ t ⊆ g, Twin a b c s P S u r ∧ Twin a b c s P S u t ∧ Disjoint r t := by
  obtain ⟨X,hx,hm,he,_⟩ := h.weight hg
  have hh := h.bounds.2.1 hu hg
  have hX : g ⊆ seen a X := by
    have := Set.ncard_union_le g (s \ u)
    have := Set.ncard_sdiff_add_ncard_of_subset h.toFarSeven.sub
    have := h.size
    exact Set.subset_union_left.trans (Set.eq_of_subset_of_ncard_le he (by unfold wt at hm;omega)).ge
  obtain ⟨f,hf⟩ := colour_two (h.bounds.2.2.2.2 hg).1 hx
  obtain ⟨r,hr,hr',d,hdr⟩ := two_equal f g (.inl hg)
  have he' : ∀ i ∈ g \ r, f i ≠ d := by
    intro i hi heq
    have hv := Set.insert_subset hi.1 hr
    have hw := h.repeat_bound hd hg hv (hf _ (Set.subset_inter hv (hv.trans hX)) d (by
      rintro _ (rfl|hk)
      · exact heq
      exact hdr _ hk))
    rw [Set.ncard_insert_of_notMem hi.2,hr'] at hw
    omega
  obtain ⟨t,ht,ht',e,het⟩ := two_equal f (g \ r) (.inr ⟨by
    have := Set.ncard_sdiff_add_ncard_of_subset hr
    omega,d,he'⟩)
  have ht₀ := ht.trans Set.sdiff_subset
  exact ⟨r,hr,t,ht₀,h.twin hg hr hr' (hf _ (Set.subset_inter hr (hr.trans hX)) d hdr),
    h.twin hg ht₀ ht' (hf _ (Set.subset_inter ht₀ (ht₀.trans hX)) e het),
    Set.disjoint_right.mpr (fun _ hi => (ht hi).2)⟩

theorem FarBlock.alone (h : FarBlock a b c s P S T u g)
    (h' : FarBlock a b c s P S T u v) (hd : Disjoint g v)
    (hg : 4 ≤ g.ncard) (hv : 4 ≤ v.ncard) : False := by
  obtain ⟨r,hr,hr'⟩ := h.once hg
  obtain ⟨r',hh,hh'⟩ := h'.once hv
  have hu : u.ncard = 13 ∧ (u ∩ deficient a S s).ncard ≤ 2 := by
    rcases Twin.choose₂ h.toFarSeven hr' hh' (hd.mono hr hh) with h₁|h₁ <;> exact h.toFarSeven.spare h₁
  obtain ⟨t₁,ht₁,t₂,ht₂,h₁,h₂,hd₁⟩ := h.twice hu.1 hu.2 hg
  obtain ⟨t₃,ht₃,t₄,ht₄,h₃,h₄,hd₂⟩ := h'.twice hu.1 hu.2 hv
  exact Twin.four h.toFarSeven h₁ h₂ h₃ h₄ hd₁ (hd.mono ht₁ ht₃) (hd.mono ht₁ ht₄)
    (hd.mono ht₂ ht₃) (hd.mono ht₂ ht₄) hd₂

namespace FarBlock

theorem three_small (h : FarBlock a b c s P S T u g)
    (ht : FarBlock a b c s P S T u t) (ht' : t.ncard ≤ 3) (hd : Disjoint g t)
    (hrest : readWidth a S ((u \ g) \ t) ≤ 2) : 3 ≤ t.ncard := by
  obtain ⟨Z,hz,hz0,hZ⟩ := h.word
  have hh := h.toFarSeven.unchanged hz hz0 hZ (show t ⊆ u \ g from
    fun _ hi => ⟨ht.sub hi,Set.disjoint_right.mp hd hi⟩)
  have he : ¬t.ncard ≤ width b t := fun hle => by have := hh hle;omega
  have hr := ht.bounds.2.2.2.1 ht'
  have := h.toOuterSeven.pair_width ht.inside (hr := hr)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hn := h.toOuterSeven.least.nonzero h.formula (h.scope.ge (ht.inside hi))
  have hm := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton hn] at hm
  change 1 ≤ width b t at hm
  omega

theorem others (h : FarBlock a b c s P S T u g)
    (ht : FarBlock a b c s P S T u t) (hv : FarBlock a b c s P S T u v) (hw : FarBlock a b c s P S T u w)
    (hgt : Disjoint g t) (hgv : Disjoint g v) (hgw : Disjoint g w)
    (hc : u \ g ⊆ (t ∪ v) ∪ w) (hm : u.ncard = g.ncard + t.ncard + v.ncard + w.ncard) :
    g.ncard ≤ 3 := by
  by_contra! hbig
  have ht' : t.ncard ≤ 3 := le_of_not_gt (h.alone ht hgt hbig)
  have hv' : v.ncard ≤ 3 := le_of_not_gt (h.alone hv hgv hbig)
  have hw' : w.ncard ≤ 3 := le_of_not_gt (h.alone hw hgw hbig)
  have := ht.bounds.2.2.2.1 ht'
  have := hv.bounds.2.2.2.1 hv'
  have := hw.bounds.2.2.2.1 hw'
  have := read_union a S v w
  have := read_union a S t w
  have := read_union a S t v
  have := h.three_small ht ht' hgt ((read_mono a S
    (show (u \ g) \ t ⊆ v ∪ w by grind)).trans (by omega))
  have := h.three_small hv hv' hgv ((read_mono a S
    (show (u \ g) \ v ⊆ t ∪ w by grind)).trans (by omega))
  have := h.three_small hw hw' hgw ((read_mono a S
    (show (u \ g) \ w ⊆ t ∪ v by grind)).trans (by omega))
  have := h.toFarSeven.large
  have := h.bounds.2.1
  omega

end FarBlock

theorem FarSeven.impossible (h : FarSeven a b c s P S T u) : False := by
  obtain ⟨d,e,l,m,hq,hd,hE,hl,hm⟩ := quad_groups h.two h.total
    (FarBlock a b c s P S T u) fun X hx hn => ⟨h,X,hx,hn,rfl⟩
  have := hq.cover
  have := hq.size
  have hd' := hd.others hE hl hm hq.st hq.sv hq.sw (by grind) (by omega)
  have he' := hE.others hd hl hm hq.st.symm hq.tv hq.tw (by grind) (by omega)
  have hl' := hl.others hd hE hm hq.sv.symm hq.tv.symm hq.vw (by grind) (by omega)
  have hm' := hm.others hd hE hl hq.sw.symm hq.tw.symm hq.vw.symm (by grind) (by omega)
  have := h.twelve
  have := h.nine (by omega) (show u \ d ⊆ s from Set.sdiff_subset.trans h.sub)
    (by have := Set.ncard_sdiff_add_ncard_of_subset hd.sub;omega)
  have := hE.bounds.2.2.2.1 he'
  have := hl.bounds.2.2.2.1 hl'
  have := hm.bounds.2.2.2.1 hm'
  have := read_union a S e l
  have := read_union a S (e ∪ l) m
  have := read_mono a S (show u \ d ⊆ (e ∪ l) ∪ m by grind)
  omega

end

/-- Each seven in a prescribed ruling lies on a pencil of length at most twelve. -/
theorem Uniform.through_rows (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hx : X ∈ byRows P) (hw : wt a X = 7) :
    ∃ S ≤ byRows P, finrank F₃ S = 2 ∧ X ∈ S ∧ (active a S).ncard ≤ 12 := by
  have hr := hu.weight_seven_dyad h hn hw
  have hx0 : X ≠ 0 := by intro h0;rw [h0,rank_zero] at hr;contradiction
  have he := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx) ((rPart_dim _).trans (hr.trans hp.symm))
  let s := (seen a X)ᶜ
  obtain ⟨Y,hy,hxy,hy'⟩ : ∃ Y ∈ byRows P, Y ∉ F₃ ∙ X ∧ (s ∩ seen a Y).ncard ≤ 5 := by
    by_contra! hfar
    have hh := hu.outerSeven h.cycle hn hr hw
    rw [he] at hh
    obtain ⟨_,_,h'⟩ := hh.far (Z := X) (by rwa [normal_normal]) (compl_compl _).symm
      (by rw [normal_normal];exact hfar)
    exact h'.impossible
  have hap : Apart F₃ X Y := ⟨hx0,hxy⟩
  have hp' := sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy)
  have hl : X ∈ F₃ ∙ X ⊔ F₃ ∙ Y := mem_sup_left (mem_span_singleton_self _)
  refine ⟨_,hp',hap.dim,hl,?_⟩
  rw [← hap.seen_union hap.dim hl (mem_sup_right (mem_span_singleton_self _))]
  have hh : seen a X ∪ seen a Y ⊆ seen a X ∪ (s ∩ seen a Y) := by unfold s;grind
  have := Set.ncard_mono hh
  have := Set.ncard_union_le (seen a X) (s ∩ seen a Y)
  unfold wt at hw
  omega

theorem Uniform.through_cols (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hx : X ∈ byCols P) (hw : wt a X = 7) :
    ∃ S ≤ byCols P, finrank F₃ S = 2 ∧ X ∈ S ∧ (active a S).ncard ≤ 12 := by
  obtain ⟨S,hs,hd,hx',ha⟩ := hu.through_rows h.flip hn hp (X := Xᵀ)
    (by rw [← turn_cols,turn_mem,transpose_transpose];exact hx) (by rwa [wt_transpose])
  exact ⟨turn S,by rw [← turn_rows];exact flip_subset hs,by rwa [turn_dim],
    turn_mem.mpr hx',by rwa [← flip_active,show flipList (flipList a) = a by ext;simp [flipList]] at ha⟩

structure WideRay (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  line : finrank F₃ P = 1
  sub : S ≤ byCols P
  dim : finrank F₃ S = 2
  scope : active a S = s
  size : s.ncard ≤ 12

namespace WideRay

theorem data (h : WideRay a b c s P S) :
    10 ≤ s.ncard ∧ 7 ≤ width b s ∧
    readWidth c (perp (byCols P)) s + 3 = width c s ∧
    width b s + readWidth c (perp (byCols P)) s ≤ s.ncard ∧
    3 ≤ readWidth c (perp (byCols P)) s ∧
    (11 ≤ s.ncard → 4 ≤ readWidth c (perp (byCols P)) s) := by
  obtain ⟨hs,hb,hw,ha,hr,hf,_⟩ :=
    h.min.seven_pencil h.formula h.length h.line h.sub h.dim h.scope
  exact ⟨hs,hb,hw,ha,hr,hf⟩

theorem seven (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7) :
    width b (seen a X) = 5 ∧ width c (seen a X) = 5 ∧
    readWidth c (perp (byCols P)) (seen a X) = 2 := by
  exact (h.min h.formula).seven_read h.length h.line (h.sub hx)
    (by intro h0; simp [h0,wt,seen] at hw) hw

end WideRay

section

variable {a : I → M K} {S : Family K}

omit [Fintype I] in
theorem read_submod (a : I → M K) (S : Family K) (s t : Set I) :
    readWidth a S (s ∪ t) + readWidth a S (s ∩ t) ≤ readWidth a S s + readWidth a S t := by
  let A := S ⊓ perp (hull a s)
  let B := S ⊓ perp (hull a t)
  have he : A ⊓ B ≤ S ⊓ perp (hull a (s ∪ t)) := by
    rintro X ⟨⟨hx,hs⟩,_,ht⟩
    refine ⟨hx,mem_perp_hull.mpr ?_⟩
    rintro i (hi|hi)
    · exact mem_perp_hull.mp hs i hi
    exact mem_perp_hull.mp ht i hi
  have hh : A ⊔ B ≤ S ⊓ perp (hull a (s ∩ t)) := by
    apply sup_le
    · exact inf_le_inf le_rfl (perp_anti (hull_mono _ Set.inter_subset_left))
    exact inf_le_inf le_rfl (perp_anti (hull_mono _ Set.inter_subset_right))
  have := finrank_mono he
  have := finrank_mono hh
  have := finrank_sup_add_finrank_inf_eq A B
  have := read_sum a S s
  have := read_sum a S t
  have := read_sum a S (s ∩ t)
  have := read_sum a S (s ∪ t)
  unfold A B at *
  omega

end

namespace WideRay

theorem alone (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7) :
    ∃ Z ∈ perp (byCols P), (s ∩ seen c Z).Nonempty ∧ s ∩ seen c Z ⊆ seen a X := by
  have hx0 : X ≠ 0 := by intro h0;simp [wt,h0,seen] at hw
  obtain ⟨Y,hy,hxy⟩ := pair_inside h.dim.ge hx hx0
  have hu := (hxy.seen_union h.dim hx hy a).trans h.scope
  have hs : seen a X ⊆ s := (seen_active a hx).trans h.scope.le
  let t := s \ seen a X
  let C := perp (byCols P)
  have ht : t ⊆ seen a Y := fun _ hi => (hu.ge hi.1).resolve_left hi.2
  have hp := h.formula.read_orth hy (cols_sends h.sub)
    ((seen_active a hy).trans h.scope.le) ht (le_refl C)
    (B := perp (hull b (seen a X))) (fun _ hz _ _ j hj => by rw [mem_perp_hull.mp hz j hj,zero_mul])
  have hk : width b s ≤ readWidth b (perp (hull b (seen a X))) (s \ seen a X) + width b (seen a X) :=
    dim_shortened _ _ _
  have hn : readWidth c (C ⊓ perp (hull c t)) (s \ t) ≠ 0 := by
    obtain ⟨_,hb,_,_,hl,hm⟩ := h.data
    have := h.size
    have := (h.seven hx hw).1
    have := read_drop c C s t
    have hh := Set.ncard_sdiff_add_ncard_of_subset hs
    rw [show (seen a X).ncard = 7 from hw] at hh
    unfold C t at *
    omega
  rw [ne_eq,read_zero] at hn
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
  obtain ⟨Z,⟨hz,hz'⟩,hiZ⟩ := not_not.mp hi'
  exact ⟨Z,hz,⟨i,hi.1,hiZ⟩,fun j hj => by_contra fun he =>
    hj.2 (mem_perp_hull.mp hz' _ ⟨hj.1,he⟩)⟩

theorem hit (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7)
    (hl : 6 ≤ (seen a X ∩ active c (perp (byCols P))).ncard)
    (ht : t ⊆ seen a X) (hm : 4 ≤ t.ncard) (hy : Y ∈ S) (hy0 : Y ≠ 0) :
    (t ∩ seen a Y).Nonempty := by
  by_contra hn
  have hh : t ⊆ s \ seen a Y :=
    fun k hk => ⟨h.scope.le (seen_active a hx (ht hk)),fun h => hn ⟨k,hk,h⟩⟩
  have hy' := (seen_active a hy).trans h.scope.le
  have hr := pure_cols h.line h.sub _ hy hy0
  have hby := (h.min h.formula).fst Y hr
  have hh' := h.min.no_eight h.formula h.length hr
  have hsy := Set.ncard_sdiff_add_ncard_of_subset hy'
  have := Set.ncard_mono hh
  have := h.size
  change (s \ seen a Y).ncard + wt a Y = s.ncard at hsy
  have hwy : wt a Y = 7 := by omega
  have hxy : Apart F₃ X Y := by
    apply Apart.symm
    refine ⟨hy0,fun h => ?_⟩
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
    apply ht hi
    rw [Matrix.mul_smul,trace_smul,not_not.mp (hh hi).2,smul_zero]
  have he := read_submod c (perp (byCols P)) (seen a X) (seen a Y)
  rw [hxy.seen_union h.dim hx hy,h.scope,(h.seven hx hw).2.2,(h.seven hy hwy).2.2] at he
  have := h.data.2.2.2.2.2 (by omega)
  have he' := (read_zero c (perp (byCols P)) (seen a X ∩ seen a Y)).mp (by omega)
  have hv : seen a X ∩ active c (perp (byCols P)) ⊆ s \ seen a Y :=
    fun k hk => ⟨h.scope.le (seen_active a hx hk.1),fun h => he' ⟨hk.1,h⟩ hk.2⟩
  have := Set.ncard_mono hv
  omega

end WideRay

end

end Lemmata.MatmulRank23.Ternary
