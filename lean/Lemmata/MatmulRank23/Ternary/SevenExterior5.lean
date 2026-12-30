module

public import Lemmata.MatmulRank23.Ternary.Nineteen
public import Lemmata.MatmulRank23.Ternary.SevenExterior4

/-!
# The exterior of a weight-seven test (5 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem read_piece (a : I → M K) (S : Family K) (ht : t ⊆ s) (hu : u ⊆ s)
    (he : readWidth a S t + readWidth a S (s \ t) ≤ readWidth a S s) :
    readWidth a S (u ∩ t) + readWidth a S (u \ t) ≤ readWidth a S u := by
  have hh := read_submod a S u t
  have hv := read_submod a S (u ∪ t) (s \ t)
  rw [show (u ∪ t) ∪ s \ t = s by grind, show (u ∪ t) ∩ (s \ t) = u \ t by grind] at hv
  omega

omit [Fintype I] in
theorem read_growth (a : I → M K) (L : Family K) (ht : t ⊆ s) :
    readWidth a (perp L) s + width a t ≤ readWidth a (perp L) t + width a s := by
  have := finrank_mono (inf_le_inf (le_refl L) (hull_mono a ht))
  have := read_ext a L t
  have := read_ext a L s
  omega

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

namespace WideRay

theorem shrink (h : WideRay a b c s P S) (hi : i ∈ s) (ht : t ⊆ s) :
    readWidth c (perp (byCols P)) (t ∩ cell a S i) +
      readWidth c (perp (byCols P)) (t \ cell a S i) ≤ readWidth c (perp (byCols P)) t :=
  read_piece _ _ (cell_sub_active.trans h.scope.le) ht (h.pieces hi).2.2.ge

theorem orth (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7)
    (ht : t ⊆ seen a X) :
    width b t + 2 ≤ readWidth c (perp (byCols P)) (seen a X \ t) + t.ncard := by
  let C := perp (byCols P)
  let v := seen a X \ t
  have he : seen a X \ v = t := Set.sdiff_sdiff_cancel_left ht
  have hp := h.formula.read_orth hx (cols_sends h.sub)
    (Set.Subset.refl (seen a X)) (t := v) (he.le.trans ht)
    (B := ⊤) (inf_le_left (a := C) (b := perp (hull c v)))
    (fun _ _ _ hz i hi => by rw [mem_perp_hull.mp hz.2 i hi,mul_zero])
  have hh := read_drop c C (seen a X) v
  rw [he,read_top] at hp
  rw [he] at hh
  have := (h.seven hx hw).2.2
  unfold C v at *
  omega

theorem many (h : WideRay a b c s P S) (hx : X ∈ S) (hw : wt a X = 7)
    (ht : t ⊆ seen a X) (ht' : readWidth c (perp (byCols P)) t ≤ 1) :
    t.ncard ≤ 4 := by
  let v := seen a X \ t
  have hv : v ⊆ seen a X := Set.sdiff_subset
  have hvs : seen a X \ v = t := Set.sdiff_sdiff_cancel_left ht
  have he := h.orth hx hw hv
  rw [hvs] at he
  have hm : 3 ≤ v.ncard := by
    by_cases hsmall : 2 ≤ v.ncard
    · have := h.min.saw_pair h.formula (h.min.weight_seven_dyad h.formula h.length hw) hw hv hsmall
      omega
    have := width_drop b hv
    have := (h.seven hx hw).1
    have := width_le b v
    have : width b v = v.ncard := by
      by_cases hn : v.Nonempty
      · obtain ⟨i,hi⟩ := hn
        have hne := (h.min.least_seven h.formula h.length hw).nonzero h.formula
          ((active_line a X).ge (hv hi))
        have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
        rw [finrank_span_singleton hne] at hh
        change 1 ≤ width b v at hh
        omega
      rw [Set.not_nonempty_iff_eq_empty.mp hn] at *
      simp [width,hull]
    omega
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [show (seen a X).ncard = 7 from hw] at this
  unfold v at hm
  omega

end WideRay

variable {D G H e v : Set I} {k l : I}

structure OnSeven (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (X : M F₃) (D : Set I) : Prop extends WideRay a b c s P S where
  mem : X ∈ S
  onD : seen a X = D
  sevenD : D.ncard = 7

namespace OnSeven

theorem wt7 (h : OnSeven a b c s P S X D) : wt a X = 7 := by rw [wt,h.onD,h.sevenD]

theorem subD (h : OnSeven a b c s P S X D) : D ⊆ s :=
  h.onD.ge.trans ((seen_active _ h.mem).trans h.scope.le)

theorem switch (h : OnSeven a b c s P S X D) :
    ∃ e T, OnSeven (flipList a) (flipList c) (flipList b) e (rPart X) T Xᵀ D := by
  have hr := (rPart_dim X).trans (h.min.weight_seven_dyad h.formula h.length h.wt7)
  obtain ⟨L,hl,hd,hx',hm⟩ := h.min.through_cols h.formula.flip h.length hr
    (show Xᵀ ∈ byCols (rPart X) by rw [← turn_rows,turn_mem,transpose_transpose];exact row_space X)
    ((wt_transpose a X).trans h.wt7)
  exact ⟨_,_,⟨⟨h.min,h.formula.flip,h.length,hr,hl,hd,rfl,hm⟩,hx',
    (seen_transpose a X).trans h.onD,h.sevenD⟩⟩

theorem rankD (h : OnSeven a b c s P S X D) : readWidth c (perp (byCols P)) D = 2 := by
  rw [← h.onD]
  exact (h.seven h.mem h.wt7).2.2

theorem five (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hm : 5 ≤ t.ncard) :
    2 ≤ readWidth c (perp (byCols P)) t := by
  by_contra! hn
  have := h.many h.mem h.wt7 (ht.trans h.onD.ge) (Nat.le_of_lt_succ hn)
  omega

theorem pair (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hm : 2 ≤ t.ncard) :
    2 ≤ width b t :=
  h.min.saw_pair h.formula (h.min.weight_seven_dyad h.formula h.length h.wt7)
    h.wt7 (ht.trans h.onD.ge) hm

theorem single (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hi : i ∈ t)  :
    1 ≤ width b t := by
  have hne := (h.min.least_seven h.formula h.length h.wt7).nonzero h.formula
    ((active_line a X).ge (h.onD.ge (ht hi)))
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton hne] at hh
  exact hh

theorem group (h : OnSeven a b c s P S X D) (hi : i ∈ D) (he : cell a S i = G) :
    G ⊆ D ∧ G.ncard ≤ 5 ∧
    width b G + readWidth c (perp (byCols P)) G = G.ncard ∧
    readWidth c (perp (byCols P)) G + readWidth c (perp (byCols P)) (D \ G) ≤ 2 := by
  subst G
  have ht := (cell_seen h.mem (h.onD.ge hi)).trans h.onD.le
  have := h.size
  have := h.limit (h.subD hi)
  have he := h.shrink (h.subD hi) h.subD
  rw [Set.inter_eq_self_of_subset_right ht,h.rankD] at he
  exact ⟨ht,by omega,(h.pieces (h.subD hi)).1,he⟩

theorem powered (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hw : width c t = 2)
    (hp : readWidth c (perp (byCols P)) t = 2)
    (hu : ∀ u ⊆ t, 2 ≤ u.ncard → 2 ≤ width c u)
    (hm : 3 ≤ t.ncard) : ∃ i ∈ t, t ⊆ cell a S i := by
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ t, i ∈ active c (perp (byCols P)) := by
    by_contra! hn
    have := (read_zero _ _ t).mpr hn
    omega
  have hh (u) (hut : u ⊆ t) (hmu : 2 ≤ u.ncard) : 2 ≤ readWidth c (perp (byCols P)) u := by
    have := hu u hut hmu
    have := read_growth c (byCols P) hut
    omega
  have h₁ : 1 ≤ readWidth c (perp (byCols P)) (t ∩ cell a S i) := by
    by_contra! hn
    exact (read_zero _ _ _).mp (Nat.lt_one_iff.mp hn) ⟨hi,in_cell (h.scope.ge (h.subD (ht hi)))⟩ hi'
  have he := h.shrink (h.subD (ht hi)) (ht.trans h.subD)
  have := Set.ncard_sdiff_add_ncard_of_subset (show t ∩ cell a S i ⊆ t from Set.inter_subset_left)
  rw [show t \ (t ∩ cell a S i) = t \ cell a S i by grind] at this
  have := hh _ (show t \ cell a S i ⊆ t from Set.sdiff_subset)
  have := hh _ (show t ∩ cell a S i ⊆ t from Set.inter_subset_left)
  have hz : readWidth c (perp (byCols P)) (t \ cell a S i) = 0 := by omega
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hn
  have hj' : j ∉ active c (perp (byCols P)) := (read_zero _ _ _).mp hz ⟨hj,hn⟩
  have hjc : c j ∈ byCols P := by
    rw [← perp_perp (byCols P),mem_perp]
    exact fun Z hz => by_contra fun h => hj' ⟨Z,hz,h⟩
  have hh0 : c j ≠ 0 := (h.min.least_seven h.formula h.length h.wt7).last_nonzero h.formula
    ((active_line a X).ge (h.onD.ge (ht hj)))
  have hh1 := finrank_mono ((span_singleton_le_iff_mem _ _).mpr
    (show c j ∈ byCols P ⊓ hull c t from ⟨hjc,mem_hull c hj⟩))
  rw [finrank_span_singleton hh0] at hh1
  have := read_ext c (byCols P) t
  omega

theorem narrow (h : OnSeven a b c s P S X D) (r : OnSeven (flipList a) (flipList c) (flipList b) e Q T Xᵀ D)
    (hi : i ∈ D) (he : cell a S i = G) (hm : 3 ≤ G.ncard) (hb : width b G = 2) :
    readWidth (flipList b) (perp (byCols Q)) G ≤ 1 := by
  obtain ⟨hg,_,hd,_⟩ := h.group hi he
  have hc : width c G = G.ncard := by
    rw [← he] at hb ⊢
    exact h.independent h.mem h.wt7 (h.onD.ge hi) hb
  by_contra! hn
  have hh := read_mono (flipList b) (perp (byCols Q)) hg
  rw [r.rankD] at hh
  obtain ⟨j,hj,hgj⟩ := r.powered hg (by rwa [flip_width]) (by omega)
    (fun u hu hu' => by rw [flip_width];exact h.pair (hu.trans hg) hu') hm
  obtain ⟨hj',hl,hw,hv⟩ := r.group (hg hj) rfl
  rw [flip_width] at hw
  have ht := read_mono (flipList b) (perp (byCols Q)) hgj
  have hc' : width c G ≤ width c (cell (flipList a) T j) := finrank_mono (hull_mono c hgj)
  have := h.five hj' (by omega)
  have := read_growth c (byCols P) hgj
  omega

theorem direction (h : OnSeven a b c s P S X D)
    (hi : i ∈ D) (he : cell a S i = G) (hm : 3 ≤ G.ncard) (hb : width b G = 2) :
    1 ≤ finrank F₃ (byRows (rPart X) ⊓ hull b G : Family F₃) := by
  obtain ⟨e,T,r⟩ := h.switch
  have hh := h.narrow r hi he hm hb
  have hh' := read_ext (flipList b) (byCols (rPart X)) G
  rw [flip_width] at hh'
  have ht : byCols (rPart X) ⊓ hull (flipList b) G =
      turn (byRows (rPart X) ⊓ hull b G) := by
    rw [← turn_rows]
    have hb' : hull (flipList b) G = turn (hull b G) := by
      refine le_antisymm (hull_le.mpr ?_) ?_
      · intro k hk
        exact turn_mem.mpr (by rw [flipList,transpose_transpose];exact mem_hull b hk)
      intro A ha
      have hh : hull b G ≤ turn (hull (flipList b) G) :=
        hull_le.mpr fun k hk => turn_mem.mpr (mem_hull (flipList b) hk)
      have := turn_mem.mp (hh (turn_mem.mp ha))
      rwa [transpose_transpose] at this
    rw [hb']
    ext Y
    simp only [Submodule.mem_inf,turn_mem]
  rw [ht,turn_dim] at hh'
  omega

theorem four_low (h : OnSeven a b c s P S X D) (hg : G ⊆ D) (hm : G.ncard = 4)
    (hb : width b G = 4) (hc : width c G = 2)
    (hu : ∀ u ⊆ G, 2 ≤ u.ncard → 2 ≤ width c u)
    (hw : readWidth c (perp (byCols P)) G ≤ 1) : False := by
  let C := perp (byCols P)
  have he : readWidth c C G = 1 := by
    obtain ⟨i,hi,hi'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show G.ncard < D.ncard by rw [hm,h.sevenD];decide)
    have hv := h.five (Set.insert_subset hi hg) (by rw [Set.ncard_insert_of_notMem hi',hm])
    have hh := read_union c C {i} G
    rw [Set.singleton_union] at hh
    have := read_le c C {i}
    rw [Set.ncard_singleton] at this
    unfold C at *
    omega
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ G, i ∈ active c C := by
    by_contra! hn
    have := (read_zero c C G).mpr hn
    omega
  let U := cell a S i
  have hiu : i ∈ U := in_cell (h.scope.ge (h.subD (hg hi)))
  obtain ⟨hus,hm',ht,hv⟩ := h.group (hg hi) (rfl : cell a S i = U)
  change U ⊆ D at hus
  change U.ncard ≤ 5 at hm'
  have hp : 1 ≤ readWidth c C (G ∩ U) := by
    by_contra! hn
    exact (read_zero c C _).mp (Nat.lt_one_iff.mp hn) ⟨hi,hiu⟩ hi'
  have hz : readWidth c C (G \ U) = 0 := by
    have hh := h.shrink (h.subD (hg hi)) (hg.trans h.subD)
    change readWidth c C (G ∩ U) + readWidth c C (G \ U) ≤ readWidth c C G at hh
    omega
  have hr : (G \ U).ncard ≤ 1 := by
    by_contra! hn
    have := read_growth c (byCols P) (show G \ U ⊆ G from Set.sdiff_subset)
    have := hu _ Set.sdiff_subset hn
    unfold C at he hz
    omega
  have hm'' : 3 ≤ (G ∩ U).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset (show G ∩ U ⊆ G from Set.inter_subset_left)
    rw [show G \ (G ∩ U) = G \ U by grind] at this
    omega
  change width b U + readWidth c C U = U.ncard at ht
  change readWidth c C U + readWidth c C (D \ U) ≤ 2 at hv
  have hn := read_mono c C (show G ∩ U ⊆ U from Set.inter_subset_right)
  have ha := width_drop b (show G ∩ U ⊆ G from Set.inter_subset_left)
  have hu' : width b (G ∩ U) ≤ width b U := finrank_mono (hull_mono b Set.inter_subset_right)
  have h₁ : 2 ≤ readWidth c C (G ∪ U) := by
    apply h.five (Set.union_subset hg hus)
    have := Set.ncard_union_add_ncard_inter G U
    omega
  have h₂ : 2 ≤ readWidth c C (G ∪ (D \ U)) := by
    apply h.five (Set.union_subset hg Set.sdiff_subset)
    rw [show G ∪ (D \ U) = (G ∩ U) ∪ (D \ U) by grind,
      Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hj hk => hk.2 hj.2)]
    have := Set.ncard_sdiff_add_ncard_of_subset hus
    have := h.sevenD
    omega
  have h₃ := read_union c C U (G \ U)
  rw [show U ∪ (G \ U) = G ∪ U by grind] at h₃
  have := read_union c C G (D \ U)
  omega

theorem four (h : OnSeven a b c s P S X D) (hi : i ∈ D)
    (hm : (cell a S i).ncard = 4) : 3 ≤ width b (cell a S i) := by
  obtain ⟨hg,_⟩ := h.group hi rfl
  have := h.pair hg (by omega)
  by_contra! hn
  have hb : width b (cell a S i) = 2 := by omega
  obtain ⟨e,T,r⟩ := h.switch
  exact r.four_low hg hm (by rw [flip_width,h.independent h.mem h.wt7 (h.onD.ge hi) hb,hm])
    (by rwa [flip_width]) (fun u hu hu' => by rw [flip_width];exact h.pair (hu.trans hg) hu')
    (h.narrow r hi rfl (by omega) hb)

end OnSeven

end

omit [Fintype I] in
theorem rows_apart (hp : finrank K P = 1) (hs : S ≤ byCols P)
    (hx : X ∈ S) (hy : Y ∈ S) (hxy : Apart K X Y) :
    Disjoint (byRows (rPart X)) (byRows (rPart Y)) := by
  apply Submodule.disjoint_def.mpr
  intro Z hzx hzy
  by_contra hz
  have hh (A : M K) (ha : A ∈ S) (ha0 : A ≠ 0) (hza : Z ∈ byRows (rPart A)) :
      rPart A = rPart Z := by
    refine (Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hza) ?_).symm
    rw [rPart_dim,rPart_dim,pure_cols hp hs _ ha ha0]
    exact rank_nonzero hz
  have h₁ := hh X hx hxy.1 hzx
  have h₂ := hh Y hy hxy.symm.1 hzy
  have hv : K ∙ X ⊔ K ∙ Y ≤ byRows (rPart X) := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (row_space X)) ?_
    rw [h₁,← h₂]
    exact (span_singleton_le_iff_mem _ _).mpr (row_space Y)
  have := column_ruling_dim hp (show K ∙ X ⊔ K ∙ Y ≤ byCols P from
    sup_le ((span_singleton_le_iff_mem _ _).mpr (hs hx)) ((span_singleton_le_iff_mem _ _).mpr (hs hy)))
  have ht := this.trans (finrank_mono (right_min.mpr hv))
  rw [hxy.dim,rPart_dim,pure_cols hp hs _ hx hxy.1] at ht
  contradiction

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

section

variable {D G H e v : Set I} {k l : I}

namespace OnSeven

theorem missed (h : OnSeven a b c s P S X D) (hi : i ∈ s \ D) :
    cell a S i = s \ D ∧ width b (s \ D) + 5 = width b s ∧
    readWidth c (perp (byCols P)) (s \ D) + 2 = readWidth c (perp (byCols P)) s := by
  have hh : X ∈ cut a S i := ⟨h.mem,not_not.mp (fun he => hi.2 (h.onD.le he))⟩
  have hx0 : X ≠ 0 := by intro h0;have := h.wt7;simp [wt,h0,seen] at this
  have hd : F₃ ∙ X = cut a S i := by
    refine Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hh) ?_
    rw [finrank_span_singleton hx0]
    have := dim_cut _ _ (h.scope.ge hi.1)
    have := h.dim
    unfold cut;omega
  have he : cell a S i = s \ D := by rw [cell,← hd,active_line,h.scope,h.onD]
  have hb := (h.seven h.mem h.wt7).1
  rw [h.onD] at hb
  have ht := (h.pieces hi.1).2
  rw [he,Set.sdiff_sdiff_cancel_left h.subD,h.rankD,hb] at ht
  exact ⟨he,ht.1.symm,ht.2.symm⟩

theorem gap (h : OnSeven a b c s P S X D) : (s \ D).ncard + 7 = s.ncard := by
  rw [← h.sevenD]
  exact Set.ncard_sdiff_add_ncard_of_subset h.subD

end OnSeven

theorem SmallRay.eleven (h : SmallRay a b c s P S) (hm : s.ncard = 11) : False := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)
  obtain ⟨X,hx,hw,_⟩ := h.at_seven hi
  have hs : OnSeven a b c s P S X (seen a X) := ⟨h.wide,hx,rfl,hw⟩
  have hh := hs.gap
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ seen a X).ncard ≠ 0 by omega)
  obtain ⟨he,hb,_⟩ := hs.missed hj
  obtain ⟨Y,hy,hw',hyj⟩ := h.at_seven hj.1
  have ht : OnSeven a b c s P S Y (seen a Y) := ⟨h.wide,hy,rfl,hw'⟩
  have hc := ht.four hyj (by rw [he];omega)
  rw [he] at hc
  have := h.data.2.1
  omega

theorem WideRay.shared (h : WideRay a b c s P S)
    (hx : X ∈ S) (hy : Y ∈ S) (hxy : Apart F₃ X Y) (hw : wt a X = 7)
    (hw' : wt a Y = 7) (hi : i ∈ seen a X) (hi' : i ∈ seen a Y)
    (hm : 3 ≤ (cell a S i).ncard) (hb : width b (cell a S i) = 2) :
    hull b (cell a S i) ≤ byRows (rightDirs S) := by
  have h₁ : OnSeven a b c s P S X (seen a X) := ⟨h,hx,rfl,hw⟩
  have h₂ : OnSeven a b c s P S Y (seen a Y) := ⟨h,hy,rfl,hw'⟩
  let H := hull b (cell a S i)
  let A := byRows (rPart X) ⊓ H
  let B := byRows (rPart Y) ⊓ H
  have ha : 1 ≤ finrank F₃ A := h₁.direction hi rfl hm hb
  have hc : 1 ≤ finrank F₃ B := h₂.direction hi' rfl hm hb
  have he : Disjoint A B := (rows_apart h.line h.sub hx hy hxy).mono inf_le_left inf_le_left
  have hf : A ⊔ B = H := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le inf_le_right inf_le_right) ?_
    have ht := finrank_sup_add_finrank_inf_eq A B
    rw [he.eq_bot,finrank_bot] at ht
    change finrank F₃ H = 2 at hb
    omega
  change H ≤ _
  rw [← hf]
  exact sup_le (inf_le_left.trans (rows_sub (rPart_le.mpr (right_min.mp le_rfl hx))))
    (inf_le_left.trans (rows_sub (rPart_le.mpr (right_min.mp le_rfl hy))))

theorem Decade.impossible (h : Decade a b c s P S) : False := by
  obtain ⟨o,ho,_,_,_,hh⟩ := h.singleton
  have he : hull b (s \ {o}) ≤ byRows (rightDirs S) := by
    refine hull_le.mpr ?_
    rintro i ⟨hi,hio⟩
    obtain ⟨hi3,hb,_⟩ := hh _ hi hio
    obtain ⟨X,hx,hw,hix⟩ := h.at_seven hi
    obtain ⟨j,hj,hj'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show (insert o (cell a S i)).ncard < (seen a X).ncard by
        have := Set.ncard_insert_le o (cell a S i)
        change (seen a X).ncard = 7 at hw
        omega)
    have hjs := h.scope.le (seen_active a hx hj)
    obtain ⟨Y,hy,hw',he⟩ := h.avoid_three hjs (hh _ hjs (fun he => hj' (.inl he))).1
    have hij : Disjoint (cell a S i) (cell a S j) := distinct_cells (fun hh => hj' (.inr hh))
    have hi' : i ∈ cell a S i := in_cell (h.scope.ge hi)
    have hiy : i ∈ seen a Y := he.ge ⟨hi,Set.disjoint_left.mp hij hi'⟩
    have hy0 : Y ≠ 0 := by intro h0;simp [wt,h0,seen] at hw'
    have hxy := apart_by_index hy0 hj (fun hv => (he.le hv).2 (in_cell (h.scope.ge hjs)))
    exact h.wide.shared hx hy hxy hw hw' hix hiy hi3.ge hb (mem_hull b hi')
  have := h.min.cap7 h.formula.cycle h.length h.data.2.2.2.1 he
  have := h.ten
  have := Set.ncard_sdiff_singleton_add_one ho
  omega

theorem SmallRay.impossible (h : SmallRay a b c s P S) : False := by
  have := h.data.1
  have := h.size
  rcases eq_or_ne s.ncard 11 with hm|hm
  · exact h.eleven hm
  exact Decade.impossible ⟨h,by omega⟩

theorem Uniform.pencil12_cols (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  by_contra! hsmall
  exact SmallRay.impossible (s := active a S)
    ⟨hu,h,hn,hp,hl,hd,rfl,(Set.ncard_mono ha).trans (by omega)⟩

theorem Uniform.pencil12_rows (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hl : S ≤ byRows P) (hd : finrank F₃ S = 2)
    (ha : active a S ⊆ s) : 12 ≤ s.ncard := by
  refine hu.pencil12_cols h.flip hn hp (S := turn S) ?_ ((turn_dim S).trans hd) (by rwa [flip_active])
  rw [← turn_rows]
  exact fun _ hx => turn_mem.mpr (hl (turn_mem.mp hx))

end

namespace OuterSeven

theorem pivot (h : OuterSeven a b c s P S) (ht : t ⊆ s) (ht' : 4 ≤ t.ncard) :
    ∃ i ∈ t, ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U) := by
  apply h.find_cut h.size.le
    (h.min.four_direction h.formula h.length h.plane h.block h.dim h.scope h.size.le) ht ht'
  intro Q hq _ ha
  have := h.min.pencil12_rows h.formula h.length hq inf_le_right
    (by rw [rect_dim h.plane,hq]) ha
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  omega

theorem at_pair (h : OuterSeven a b c s P S)
    (hi : i ∈ s) (hp : ∀ U ≤ cut a S i, finrank F₃ U ≤ finrank F₃ (rightDirs U))
    (hj : j ∈ s) (hij : i ≠ j) (hb : b j ∈ hull b (s \ {j}))
    (hsmall : width b (s \ {i,j}) ≤ 8) :
    ∃ Y ∈ byRows (rPart (c i)), i ∈ seen b Y ∧ j ∈ seen b Y ∧
      seen b Y ⊆ sᶜ ∪ {i,j} ∧ finrank F₃ (rPart (c i)) = 1 := by
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := perp (hull b (s \ {i,j})))
    (by have := dim_perp_hull b (s \ {i,j});omega)
  have he : seen b Y ⊆ sᶜ ∪ {i,j} := by
    intro k hk
    by_cases hks : k ∈ s
    · exact .inr (by_contra fun hn => hk (mem_perp_hull.mp hy _ ⟨hks,hn⟩))
    exact .inl hks
  have hyi : i ∈ seen b Y := by
    by_contra hn
    have hh : Y ∈ perp (hull b (s \ {j})) :=
      mem_perp_hull.mpr fun k hk => by_contra fun hh => hk.2
        (((he hh).resolve_left (not_not.mpr hk.1)).resolve_left (fun h => hn (h ▸ hh)))
    have hh' : Y ∈ perp (hull b s) := by
      refine mem_perp_hull.mpr fun k hk => ?_
      by_cases hkj : k = j
      · rw [hkj];exact mem_perp'.mp hh _ hb
      exact mem_perp_hull.mp hh _ ⟨hk,hkj⟩
    have ht := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh')
    rw [finrank_span_singleton hy0] at ht
    have := dim_perp_hull b s
    have := h.wide
    omega
  have hk (U) (hu : U ≤ cut a S i) (hs : active a U ⊆ s \ {i,j}) :
      finrank F₃ U + Y.rank ≤ 3 := by
    have := rank_le_cols (perp_hull_le_cols (h.formula.computes hs).right_dirs hy)
    have := hp U hu
    have : finrank F₃ (rightDirs U) + finrank F₃ (normal (rightDirs U)) = 3 := normal_dim _
    omega
  have hf := dim_cut _ _ (h.scope.ge hi)
  have := h.dim
  have := rank_nonzero hy0
  have hno : j ∉ cell a S i := by
    intro hh
    have he := hk _ le_rfl (by
      intro k hku
      exact ⟨h.scope.le (active_mono _ cut_le hku),by
        rintro (rfl|rfl)
        · exact (in_cell (h.scope.ge hi)).2 hku
        exact hh.2 hku⟩)
    unfold cut at he
    omega
  have hjy : j ∈ seen b Y := by
    by_contra hn
    have hY : Y ∈ perp (hull b (s \ {i})) := mem_perp_hull.mpr fun k hk =>
      by_contra fun hh => hn ((show k = j from ((he hh).resolve_left
        (not_not.mpr hk.1)).resolve_left hk.2) ▸ hh)
    have hd := rank_le_cols (perp_hull_le_cols (h.formula.computes
      (show active a (cut a S i) ⊆ s \ {i} from fun k hk =>
        ⟨h.scope.le (active_mono _ cut_le hk),fun h' =>
          (in_cell (h.scope.ge hi)).2 ((show k = i from h') ▸ hk)⟩)).right_dirs hY)
    have := hp _ le_rfl
    have : finrank F₃ (rightDirs (cut a S i)) + finrank F₃ (normal (rightDirs (cut a S i))) = 3 := normal_dim _
    unfold cut at *
    omega
  have hd := hk (cut a (cut a S i) j) cut_le (by
    rintro k ⟨X,hx,hkx⟩
    exact ⟨h.scope.le (seen_active a hx.1.1 hkx),by
      rintro (rfl|rfl)
      · exact hkx hx.1.2
      exact hkx hx.2⟩)
  have hd' := dim_cut _ _ (show j ∈ active a (cut a S i) from
    by_contra fun hn => hno ⟨h.scope.ge hj,hn⟩)
  have hr : finrank F₃ (rPart Y) = 1 := by rw [rPart_dim];unfold cut at *;omega
  obtain ⟨X,hx,hxi⟩ := (show i ∈ active a (cut a S j) from by_contra fun hn =>
    hno ((cell_eq (show i ∈ cell a S j from ⟨h.scope.ge hi,hn⟩)).le (in_cell (h.scope.ge hj))))
  have hc : c i ∈ byRows (rPart Y) := by
    refine single_row h.formula ?_ hxi hyi
    rintro k ⟨hk,hk'⟩
    have hks := h.scope.le (seen_active a hx.1 hk)
    exact ((he hk').resolve_left (not_not.mpr hks)).resolve_right
      (fun he => hk (by have : k = j := he;subst k;exact hx.2))
  have he' := Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hc)
    (by rw [hr,rPart_dim];exact rank_nonzero (h.least.last_nonzero h.formula (h.scope.ge hi)))
  rw [he']
  exact ⟨_,row_space _,hyi,hjy,he,hr⟩

end OuterSeven

theorem OuterSeven.drop4 (h : OuterSeven a b c s P S) (ht : t ⊆ s)
    (ht' : t.ncard ≤ 11) : t.ncard ≤ width b t + 4 := by
  by_contra! hsmall
  let v := {i ∈ s | b i ∉ hull b (s \ {i})}
  have hv : v.ncard ≤ 1 := by
    by_contra! hbig
    obtain ⟨w,hw,hw'⟩ := Set.exists_subset_card_eq hbig
    have he : w ⊆ s := fun i hi => (hw hi).1
    have := remove_independent b he (fun i hi => (hw hi).2)
    have := Set.ncard_sdiff_add_ncard_of_subset he
    have := h.size
    have := h.drop (show s \ w ⊆ s from Set.sdiff_subset) (by omega)
    have := h.wide
    omega

  have hu := Set.ncard_sdiff_add_ncard_of_subset ht
  have := h.size
  obtain ⟨i,hi,hp⟩ := h.pivot (show s \ t ⊆ s from Set.sdiff_subset) (by omega)
  let r := (s \ t) \ insert i v
  have hr : 2 ≤ r.ncard := by
    have := Set.ncard_insert_le i v
    have := Set.ncard_le_ncard_sdiff_add_ncard (s \ t) (insert i v)
    unfold r
    omega
  have hh (j) (hj : j ∈ r) :
      ∃ Y ∈ byRows (rPart (c i)), i ∈ seen b Y ∧ j ∈ seen b Y ∧
        seen b Y ⊆ sᶜ ∪ {i,j} ∧ finrank F₃ (rPart (c i)) = 1 := by
    have hij : i ≠ j := fun he => hj.2 (.inl he.symm)
    have hbj : b j ∈ hull b (s \ {j}) := by_contra fun hn => hj.2 (.inr ⟨hj.1.1,hn⟩)
    have hst : t ⊆ s \ {i,j} := by
      intro k hk
      refine ⟨ht hk,?_⟩
      rintro (rfl|rfl)
      · exact hi.2 hk
      exact hj.1.2 hk
    have := width_drop b hst
    have he := Set.ncard_sdiff_add_ncard_of_subset
      (Set.insert_subset hi.1 (Set.singleton_subset_iff.mpr hj.1.1))
    rw [Set.ncard_pair hij] at he
    exact h.at_pair hi.1 hp hj.1.1 hij hbj (by omega)
  obtain ⟨w,hw,hm⟩ := Set.exists_subset_card_eq hr
  obtain ⟨j,k,hjk,rfl⟩ := Set.ncard_eq_two.mp hm
  obtain ⟨Y,hy,_,hjy,hy',hq⟩ := hh _ (hw (Set.mem_insert j {k}))
  have hk := hw (show k ∈ ({j,k} : Set I) by simp)
  obtain ⟨Z,hz,_,hkz,hz',_⟩ := hh _ hk
  have hy0 : Y ≠ 0 := by intro h0;apply hjy;simp [h0]
  have hzy := apart_by_index hy0 hkz (fun h => ((hy' h).resolve_left (not_not.mpr hk.1.1)).elim
    (fun hki => hk.2 (.inl hki)) (Ne.symm hjk))
  have hs : seen b Z ∪ seen b Y ⊆ insert j (insert k (insert i sᶜ)) := by grind
  have hl := h.min.pencil12_rows h.formula.cycle h.length hq (sup_le
    ((span_singleton_le_iff_mem _ _).mpr hz) ((span_singleton_le_iff_mem _ _).mpr hy)) hzy.dim
    ((union_two_seen hzy hzy.dim (mem_sup_left (mem_span_singleton_self Z))
      (mem_sup_right (mem_span_singleton_self Y))).trans hs)
  have := Set.ncard_insert_le j (insert k (insert i sᶜ))
  have := Set.ncard_insert_le k (insert i sᶜ)
  have := Set.ncard_insert_le i sᶜ
  have := h.inner
  omega

theorem Uniform.union_dyads (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 1) (hy : Y.rank = 1) (hxy : Apart F₃ X Y) :
    10 ≤ (seen a X ∪ seen a Y).ncard := by
  let R := cPart X ⊔ cPart Y
  have hd : finrank F₃ R = 1 ∨ finrank F₃ R = 2 := by
    have := dim_join (cPart X) (cPart Y)
    have := finrank_mono (show cPart X ≤ R from le_sup_left)
    have hh : finrank F₃ (cPart X) = 1 := (cPart_dim _).trans hx
    have hh' : finrank F₃ (cPart Y) = 1 := (cPart_dim _).trans hy
    unfold R at *
    omega
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byCols R := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_sup_left))
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_sup_right))
  have hs := union_two_seen hxy hxy.dim (mem_sup_left (mem_span_singleton_self X))
    (mem_sup_right (mem_span_singleton_self Y)) (a := a)
  rcases hd with hd|hd
  · exact (show 10 ≤ 12 by decide).trans (hu.pencil12_cols h hn hd hl hxy.dim hs)
  exact hu.pencil10 h hn hd hl hxy.dim hs

theorem Uniform.varying8 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (hl : S ≤ byCols P)
    (hd : finrank F₃ S = 2) (ha : active a S ⊆ s) : 8 ≤ width b s := by
  have hs := hu.pencil12_cols h hn hp hl hd ha
  have hc := h.computes ha
  have := column_ruling_dim hp hl
  have := hc.right_dim
  by_contra! hsmall
  have hq : finrank F₃ (rightDirs S) = 2 := by omega
  have he : finrank F₃ (perp (hull b s)) = 2 := by
    have := (hu.varying7 h hn hp hl hd ha).2
    have := dim_perp_hull b s
    omega
  have := hu.pencil12_cols h.cycle hn (normal_line hq) (perp_hull_le_cols hc.right_dirs) he
    (perp_scope b s)
  have := ncard_parts s
  omega

theorem Uniform.point_bound (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1) (ha : active a (byCols P) = s)
    (hi : i ∈ s) :
    (cell a (byCols P) i).ncard + 12 ≤ s.ncard ∧ 8 ≤ width b (s \ cell a (byCols P) i) := by
  have hd : finrank F₃ (cut a (byCols P) i) = 2 := by
    have := dim_cut _ _ (ha.ge hi)
    rw [cols_dim,hp] at this
    unfold cut;omega
  have ht : active a (cut a (byCols P) i) ⊆ s \ cell a (byCols P) i := by
    refine fun k hk => ⟨ha.le (active_mono _ cut_le hk),fun h => h.2 hk⟩
  have := hu.pencil12_cols h hn hp cut_le hd ht
  have := Set.ncard_sdiff_add_ncard_of_subset (show cell a (byCols P) i ⊆ s from
    cell_sub_active.trans ha.le)
  exact ⟨by omega,hu.varying8 h hn hp cut_le hd ht⟩

namespace RaySeven

theorem private_dyad (h : RaySeven a b c s P) (hi : i ∈ s)
    (he : width b (cell a (byCols P) i) + width b (s \ cell a (byCols P) i) ≤ width b s) :
    ∃ Y : M F₃, Y.rank = 1 ∧ i ∈ seen b Y ∧ seen b Y ⊆ insert i sᶜ := by
  let G := cell a (byCols P) i
  have hw : width b G ≤ 1 := by
    have := (h.min.point_bound h.formula h.length h.line h.scope hi).2
    have := h.wide
    unfold G;omega
  have hit : i ∈ G := in_cell (h.scope.ge hi)
  have he' : G = {i} := by
    have hm : G.ncard ≤ 1 := by
      by_contra! hn
      have := h.least.cell_pair h.formula (Set.Subset.refl G) hn
      omega
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hit)
      (by rw [Set.ncard_singleton];exact hm)).symm
  have hh : width b (s \ {i}) < width b s := by
    have hv := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hit))
    rw [finrank_span_singleton (h.least.nonzero h.formula (h.scope.ge hi))] at hv
    change 1 ≤ width b G at hv
    rw [← he']
    unfold G at *
    omega
  obtain ⟨Y,hY,hY'⟩ := Five.unit_input b hh
  have hy : seen b Y ⊆ insert i sᶜ := by
    intro k hk
    by_cases hks : k ∈ s
    · exact .inl (hY' ⟨hk,hks⟩)
    exact .inr hks
  have hy0 : Y ≠ 0 := by intro h0;apply hY;simp [h0]
  have hyv : Y ∈ perp (hull b (s \ {i})) := mem_perp_hull.mpr fun k hk =>
    by_contra fun he => hk.2 (hY' ⟨he,hk.1⟩)
  have hd : finrank F₃ (cut a (byCols P) i) = 2 := by
    have := dim_cut _ _ (h.scope.ge hi)
    rw [cols_dim,h.line] at this
    unfold cut;omega
  have ht : active a (cut a (byCols P) i) ⊆ s \ {i} := by
    rintro k ⟨X,hx,hkx⟩
    exact ⟨h.scope.le (seen_active _ hx.1 hkx),fun h => hkx (by
      have : k = i := h;subst k;exact hx.2)⟩
  have hc := h.formula.computes ht
  have hq : finrank F₃ (rightDirs (cut a (byCols P) i)) = 2 := by
    have := column_ruling_dim h.line (S := cut a (byCols P) i) cut_le
    have := hc.right_dim
    have := h.wide
    omega
  exact ⟨Y,pure_cols (normal_line hq) (perp_hull_le_cols hc.right_dirs) _ hyv hy0,hY,hy⟩

theorem no_pair (h : RaySeven a b c s P) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (he : width b (cell a (byCols P) i) + width b (s \ cell a (byCols P) i) ≤ width b s)
    (he' : width b (cell a (byCols P) j) + width b (s \ cell a (byCols P) j) ≤ width b s) :
    False := by
  obtain ⟨X,hx,hix,hx'⟩ := h.private_dyad hi he
  obtain ⟨Y,hy,hjy,hy'⟩ := h.private_dyad hj he'
  have hy0 : Y ≠ 0 := by intro h0;rw [h0,rank_zero] at hy;contradiction
  have ha := apart_by_index hy0 hix (fun h => ((hy' h).resolve_left hij) hi)
  have hs : seen b X ∪ seen b Y ⊆ insert i (insert j sᶜ) := by grind
  have := h.min.union_dyads h.formula.cycle h.length hx hy ha
  have := Set.ncard_mono hs
  have := Set.ncard_insert_le i (insert j sᶜ)
  have := Set.ncard_insert_le j sᶜ
  have := h.inner
  omega

end RaySeven

theorem RaySeven.absurd (h : RaySeven a b c s P) : False := by
  let L := byCols P
  let t := {i ∈ s | ¬ (width b (cell a L i) + width b (s \ cell a L i) ≤ width b s)}
  have ht : t ⊆ s := fun _ hi => hi.1
  have hh : readWidth a L t = finrank F₃ L := by
    have hb : L ⊓ perp (hull a t) = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro X ⟨hx,htX⟩
      rw [mem_bot]
      by_contra hx0
      have hw : 7 ≤ (seen a X).ncard := (h.weight hx hx0).1
      have hpr (i) (hi : i ∈ seen a X) :
          width b (cell a L i) + width b (s \ cell a L i) ≤ width b s := by
        by_contra hn
        exact hi (mem_perp_hull.mp htX i ⟨h.scope.le (seen_active a hx hi),hn⟩)
      have hd : (seen a X).Subsingleton :=
        fun i hi j hj => by_contra fun hn => h.no_pair (h.scope.le (seen_active _ hx hi))
          (h.scope.le (seen_active _ hx hj)) hn (hpr i hi) (hpr j hj)
      have := Set.ncard_le_one_iff_subsingleton.mpr hd
      omega
    have := read_sum a L t
    rwa [hb,finrank_bot,add_zero] at this
  have he := Diag.cases h.formula h.scope le_rfl (by rw [cols_dim,h.line])
    ht hh (zero_mem _) (by rw [h.wide,h.projection,h.size])
  rcases he with he | ⟨he,_⟩ | ⟨i,hi,hb,_⟩
  · exact h.impossible (fun i hi => (he i hi).trans h.projection.le)
  · obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by rw [h.size];decide)
    obtain ⟨j,hj,hj'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show ({i} : Set I).ncard < s.ncard by rw [Set.ncard_singleton,h.size];decide)
    exact h.no_pair hj hi hj' (he _ hj) (he _ hi)
  exact hi.2 hb

theorem Uniform.ray16 (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 1)
    (ha : active a (byCols P) ⊆ s) : 16 ≤ s.ncard := by
  by_contra! hsmall
  let t := active a (byCols P)
  have he := hu.ray15 h hn hp (Set.Subset.refl t)
  have ht : t.ncard = 15 := by have : t.ncard ≤ s.ncard := Set.ncard_mono ha;omega
  have hn' := ncard_parts t
  have ht' : tᶜ.ncard = 7 := by have := Near.twenty_two h;omega
  have hl : LeastSupport a (byCols P) := by
    intro a' b' c' h'
    exact ht.le.trans (hu.ray15 h' hn hp (.refl _))
  obtain ⟨hc,hb,hw⟩ := (h.computes (Set.Subset.refl t)).ruling_width hp
  have hd : readWidth c (perp (byCols P)) t + 3 * finrank F₃ P = width c t :=
    exteriorTests_dim hc
  rw [hp] at hd
  have hi : width c t = 8 ∨ width c t = 9 := by
    have := dim_perp_hull c t
    have := (hu h.cycle.cycle).seven_pencil' (plane_normal hp) (perp_hull_le_rows hc)
      (ha := perp_scope c t)
    omega
  rcases hi with hi|hi
  · exact RaySeven.absurd ⟨hu,h,hn,hp,rfl,ht,ht',hi⟩
  have hh := cell_average a c (byCols P) (perp (byCols P)) (d := 3) (e := 1) (fun i hii => by
    have := hl.cell_bound h (cols_sends le_rfl) (show active a (byCols P) = t from rfl)
      (by omega) hii
    have := (hu.point_bound h hn hp (show active a (byCols P) = t from rfl) hii).1
    omega)
  change 3 * readWidth c (perp (byCols P)) t ≤ 1 * t.ncard at hh
  omega

theorem Uniform.cap6' (hu : Uniform I 7) (h : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) :
    s.ncard ≤ 6 := by
  have hh : active (flipList a) (byCols (normal P)) ⊆ sᶜ := by
    rw [← turn_rows,flip_active,← perp_cols]
    exact (active_mono _ (perp_anti ha)).trans (perp_scope a s)
  have := hu.ray16 h.flip hn (normal_line hp) hh
  have := ncard_parts s
  omega

section

variable {v w D : Set I} {k : I}

/-- In the exterior of a seven, t consists of the five extra positions of a
ruling pencil. The rest of the ruling uses v. -/
structure Window (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (t v : Set I) : Prop extends OuterSeven a b c s P S where
  extra : ∃ Z ∈ byRows (normal P), seen (maskList c s) Z = t
  card : t.ncard = 5
  rest : (s ∩ active c (byRows (normal P))) \ t = v

namespace Window

section

variable (h : Window a b c s P S t v)
include h

theorem sub : t ⊆ s := by
  obtain ⟨Z,hz,he⟩ := h.extra
  exact he.ge.trans ((seen_active _ hz).trans (mask_sub _ _ _))

theorem off : v ⊆ s := h.rest.ge.trans (Set.sdiff_subset.trans Set.inter_subset_left)

theorem disj : Disjoint t v := Set.disjoint_right.mpr fun _ hi => (h.rest.ge hi).2

theorem total : s ∩ active c (byRows (normal P)) = t ∪ v := by
  obtain ⟨Z,hz,he⟩ := h.extra
  rw [mask_seen] at he
  rw [← h.rest,Set.union_sdiff_cancel (he.ge.trans
    (Set.inter_subset_inter (Set.Subset.refl _) (seen_active _ hz)))]

theorem many : 4 ≤ v.ncard := by
  let R := byRows (normal P)
  have he : active c R ⊆ sᶜ ∪ (t ∪ v) := by rw [← h.total];unfold R;grind
  have hh := h.min.ray16 h.formula.cycle.cycle.flip h.length (normal_line h.plane)
    (s := sᶜ ∪ (t ∪ v)) (by rw [← turn_rows,flip_active];exact he)
  have := Set.ncard_union_le sᶜ (t ∪ v)
  have := Set.ncard_union_le t v
  have := h.inner
  have := h.card
  omega

theorem length5 (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w)
    (hw : w.Nonempty) : 5 ≤ w.ncard := by
  obtain ⟨Z,hz,hd⟩ := h.seven
  rw [mask_seen] at he
  obtain ⟨i,hi⟩ := hw
  have hzi : i ∉ seen c Z := fun he' => hd.le he' (he.ge hi).1
  have hz0 : Z ≠ 0 := by
    intro hn
    have := h.inner
    rw [← hd,hn] at this
    simp [seen] at this
  have ha := apart_by_index hz0 (he.ge hi).2 hzi
  have hs : seen c Y ∪ seen c Z ⊆ sᶜ ∪ w := by rw [hd,← he];grind
  have := h.min.pencil12_rows h.formula.cycle.cycle h.length (normal_line h.plane)
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hy) ((span_singleton_le_iff_mem _ _).mpr hz))
    ha.dim ((union_two_seen ha ha.dim (mem_sup_left (mem_span_singleton_self Y))
      (mem_sup_right (mem_span_singleton_self Z))).trans hs)
  have := Set.ncard_union_le sᶜ w
  have := h.inner
  omega

theorem cover (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w)
    (hi : i ∈ w) (hi' : i ∈ v) : v ⊆ w ∧ w ⊆ t ∪ v := by
  obtain ⟨W,hw,ht⟩ := h.extra
  obtain ⟨Z,hz,hd⟩ := h.seven
  rw [mask_seen] at he ht
  have hz0 : Z ≠ 0 := by
    intro hn
    have := h.inner
    rw [← hd,hn] at this
    simp [seen] at this
  obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by rw [h.card];decide)
  have ha := apart_by_index hz0 (ht.ge hj).2 (fun hn => hd.le hn (h.sub hj))
  let R := byRows (normal P)
  let L := F₃ ∙ W ⊔ F₃ ∙ Z
  have hl : L ≤ R := sup_le ((span_singleton_le_iff_mem _ _).mpr hw)
    ((span_singleton_le_iff_mem _ _).mpr hz)
  have hs : active c L ⊆ sᶜ ∪ t := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)),hd,← ht]
    grind
  have hyl : Y ∉ L := by
    intro hn
    exact (h.rest.ge hi').2 ((hs (seen_active _ hn (he.ge hi).2)).resolve_left
      (not_not.mpr (he.ge hi).1))
  have hr : L ⊔ F₃ ∙ Y = R := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hy))
    rw [dim_extend hyl,show finrank F₃ L = 2 from ha.dim,rows_dim,normal_line h.plane]
  refine ⟨?_,Set.Subset.trans ?_ h.total.le⟩
  · intro j hj
    obtain ⟨⟨hjs,hj'⟩,hjt⟩ := h.rest.ge hj
    rw [← show L ⊔ F₃ ∙ Y = byRows (normal P) from hr] at hj'
    have hh := active_join c L (F₃ ∙ Y) hj'
    rw [active_line] at hh
    exact he.le ⟨hjs,hh.resolve_left (fun hn => hjt ((hs hn).resolve_left (not_not.mpr hjs)))⟩
  exact he.ge.trans (Set.inter_subset_inter (Set.Subset.refl _) (seen_active _ hy))

end

theorem upper (h : Window a b c s P S t v) (hm : v.ncard ≤ 6)
    (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w) (hv : v ⊆ w)
    (hw : w ⊆ t ∪ v) :
    readWidth a S w + readWidth a S (t \ w) ≤ 4 := by
  obtain ⟨Z,hz,ht⟩ := h.extra
  have hh := h.on_pair hy hz he (show seen (maskList c s) Z ∪ w = t ∪ v by rw [ht];grind)
  rw [show (t ∪ v) \ w = t \ w by grind] at hh
  have := h.drop4 (Set.union_subset h.sub h.off) (by rw [Set.ncard_union_eq h.disj,h.card];omega)
  omega

theorem data (h : Window a b c s P S t v) (hm : v.ncard ≤ 6) :
    v.ncard ≤ 5 ∧ readWidth a S v = 2 ∧ readWidth a S t = 2 ∧
    width b (t ∪ v) = v.ncard + 1 := by
  obtain ⟨Z,hz,ht⟩ := h.extra
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by have := h.many;omega)
  obtain ⟨Y,hy,hyi⟩ := (h.rest.ge hi).1.2
  obtain ⟨hv,hw⟩ := h.cover hy rfl ((mask_seen c s Y).ge ⟨h.off hi,hyi⟩) hi
  have hh := h.on_pair hz hy ht (show seen (maskList c s) Y ∪ t = t ∪ v by grind)
  rw [show (t ∪ v) \ t = v by have := Set.disjoint_left.mp h.disj;grind,
    Set.ncard_union_eq h.disj,h.card] at hh
  have he := h.drop4 (Set.union_subset h.sub h.off) (by rw [Set.ncard_union_eq h.disj,h.card];omega)
  rw [Set.ncard_union_eq h.disj,h.card] at he
  have := (h.limits h.sub).2.1 (by rw [h.card];decide)
  have := (h.limits h.off).2.1 h.many
  have := (h.limits h.off).2.2.1
  omega

theorem pair (h : Window a b c s P S t v) (hw : w ⊆ t) (hw' : 2 ≤ w.ncard) : 2 ≤ width b w := by
  obtain ⟨Z,hz,hd⟩ := h.seven
  obtain ⟨Y,hy,ht⟩ := h.extra
  rw [mask_seen] at ht
  have hz0 : Z ≠ 0 := by
    intro hn
    have := h.inner
    rw [← hd,hn] at this
    simp [seen] at this
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by rw [h.card];decide)
  have ha := apart_by_index hz0 (ht.ge hi).2 (fun hn => hd.le hn (h.sub hi))
  let T := F₃ ∙ Y ⊔ F₃ ∙ Z
  have hl : T ≤ byRows (normal P) := sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
    ((span_singleton_le_iff_mem _ _).mpr hz)
  have he : active c T = t ∪ sᶜ := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)),hd,← ht]
    grind
  have hm' : (t ∪ sᶜ).ncard = 12 := by
    rw [Set.ncard_union_eq (show Disjoint t sᶜ from Set.disjoint_left.mpr fun _ hi hi' => hi' (h.sub hi)),h.card,h.inner]
  have hm : LeastSupport (flipList c) (turn T) := by
    intro c' b' a' h'
    rw [flip_active,he,hm']
    exact h.min.pencil12_cols h' h.length (normal_line h.plane) (flip_subset hl)
      ((turn_dim T).trans ha.dim) (.refl _)
  have hr : OnSeven (flipList c) (flipList b) (flipList a) (t ∪ sᶜ) (normal P) (turn T) Zᵀ sᶜ :=
    ⟨⟨h.min,h.formula.cycle.cycle.flip,h.length,normal_line h.plane,flip_subset hl,
       (turn_dim _).trans ha.dim,(flip_active _ _).trans he,hm'.le⟩,
       turn_mem.mpr (by rw [transpose_transpose];exact mem_sup_right (mem_span_singleton_self _)),
       (seen_transpose _ _).trans hd,h.inner⟩
  have hc := (hr.missed (i := i) ⟨.inl hi,not_not.mpr (h.sub hi)⟩).1
  rw [show (t ∪ sᶜ) \ sᶜ = t by have := h.sub;grind] at hc
  have hh := hm.cell_pair hr.formula (hw.trans hc.ge) hw'
  rwa [flip_width] at hh

end Window

theorem Window.three (h : Window a b c s P S t v) (hm : v.ncard ≤ 6)
    (hw : w ⊆ t) (hw' : 3 ≤ w.ncard) : 2 ≤ readWidth a S w := by
  obtain ⟨g,hg,hg'⟩ := Set.exists_subset_card_eq hw'
  have hg₀ := hg.trans hw
  obtain ⟨Z,hz,ht⟩ := h.extra
  let L := S ⊓ perp (hull a g)
  have he : active a L ⊆ s \ g :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope a g))
  rw [mask_seen] at ht
  have hh := h.formula.projected_relations (cols_sends (show L ≤ byCols P from inf_le_left.trans h.block))
    he (show Z ∈ perp (byCols P) by rwa [perp_cols])
    (u := t \ g) (t := ∅) (fun _ hi => (ht.ge hi.1).2)
    (fun _ hi => .inl ⟨ht.le ⟨hi.1.1,hi.2⟩,hi.1.2⟩) (fun _ hi => ⟨h.sub hi.1,hi.2⟩)
  rw [show perp (hull b ∅) = ⊤ by simp [hull,perp],read_top] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset hg₀
  have := h.card
  have := h.pair (show t \ g ⊆ t from Set.sdiff_subset) (by omega)
  have := read_drop a S t g
  have := (h.data hm).2.2.1
  have := read_mono a S hg
  unfold L at *
  omega

namespace Window

theorem sizes (h : Window a b c s P S t v) (hv : v ⊆ w) (hw : w ⊆ t ∪ v) :
    w.ncard = v.ncard + (w ∩ t).ncard ∧ (t \ w).ncard + (w ∩ t).ncard = 5 := by
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show w ∩ t ⊆ t from Set.inter_subset_right)
  rw [h.card,show t \ (w ∩ t) = t \ w by grind] at ht
  have hu := Set.ncard_sdiff_add_ncard_of_subset hv
  rw [show w \ v = w ∩ t by have := Set.disjoint_left.mp h.disj;grind] at hu
  omega

theorem complete (h : Window a b c s P S t v) (hm : v.ncard = 5)
    (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w)
    (hv : v ⊆ w) (hw : w ⊆ t ∪ v) (hn : (w ∩ t).Nonempty) : w = t ∪ v := by
  have hz : v.ncard ≤ 6 := by omega
  have hd := h.upper hz hy he hv hw
  obtain ⟨hl,hh⟩ := h.sizes hv hw
  have := (Set.ncard_pos (s := w ∩ t)).mpr hn
  have := (h.limits (hw.trans (Set.union_subset h.sub h.off))).2.2.1 (by omega)
  have := h.three hz (show t \ w ⊆ t from Set.sdiff_subset)
  have hr := h.three hz (show w ∩ t ⊆ t from Set.inter_subset_right) (by omega)
  have hg := read_submod a S w t
  rw [show w ∪ t = t ∪ v by grind] at hg
  have := (h.limits (Set.union_subset h.sub h.off)).2.2.2
    (by rw [Set.ncard_union_eq h.disj,hm,h.card])
  have := (h.data hz).2.2.1
  have := (h.limits (show t \ w ⊆ s from Set.sdiff_subset.trans h.sub)).1
  have hem : (t \ w).ncard = 0 := by omega
  exact Set.Subset.antisymm hw (Set.union_subset (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero (s := t \ w)).mp hem)) hv)

theorem part (h : Window a b c s P S t v) (hm : v.ncard = 4)
    (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w)
    (hv : v ⊆ w) (hw : w ⊆ t ∪ v) :
    (w ∩ t).ncard = 1 ∨ 3 ≤ (w ∩ t).ncard := by
  have hz : v.ncard ≤ 6 := by omega
  have hd := h.upper hz hy he hv hw
  obtain ⟨hl,hh⟩ := h.sizes hv hw
  have := (h.limits (hw.trans (Set.union_subset h.sub h.off))).2.2.1
  have := h.three hz (show t \ w ⊆ t from Set.sdiff_subset)
  have := h.length5 hy he ((Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by omega)).mono hv)
  omega

theorem add_width (h : Window a b c s P S t v) (hm : v.ncard = 4)
    (hy : Y ∈ byRows (normal P)) (he : seen (maskList c s) Y = w)
    (_hv : v ⊆ w) (hw : w ⊆ t ∪ v) (hh : 3 ≤ (w ∩ t).ncard) :
    width b w + 2 ≤ width b v + (w ∩ t).ncard := by
  rw [mask_seen] at he
  have hh' := h.formula.projected_relations (cols_sends h.block) h.scope.le
    (show Y ∈ perp (byCols P) by rwa [perp_cols])
    (u := w ∩ t) (t := v) (fun _ hi => (he.ge hi.1).2) (by rw [he];grind)
    (Set.inter_subset_right.trans h.sub)
  have hr : width b w ≤ readWidth b (perp (hull b v)) (w \ v) + width b v := dim_shortened _ _ _
  rw [show w \ v = w ∩ t by have := Set.disjoint_left.mp h.disj;grind] at hr
  have := h.three (by omega) (show w ∩ t ⊆ t from Set.inter_subset_right) hh
  omega

end Window

theorem Window.remain (h : Window a b c s P S t v) (hm : v.ncard = 4) : width b v ≤ 3 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by omega)
  obtain ⟨Y,hy,hyi⟩ := (h.rest.ge hi).1.2
  obtain ⟨hv,hw⟩ := h.cover hy rfl ((mask_seen c s Y).ge ⟨h.off hi,hyi⟩) hi
  rw [mask_seen] at hv hw
  let L := S ⊓ perp (hull a t)
  have he : active a L ⊆ s \ t :=
    Set.subset_inter ((active_mono _ inf_le_left).trans h.scope.le)
      ((active_mono _ inf_le_right).trans (perp_scope a t))
  have hh := h.formula.projected_relations
    (cols_sends (show L ≤ byCols P from inf_le_left.trans h.block)) he
    (show Y ∈ perp (byCols P) by rwa [perp_cols])
    (t := ∅) (u := v) (hv.trans Set.inter_subset_right)
    (fun _ hi => .inl ((hw ⟨hi.1.1,hi.2⟩).resolve_left hi.1.2)) (fun _ hi => ⟨h.off hi,(h.rest.ge hi).2⟩)
  rw [show perp (hull b ∅) = ⊤ by simp [hull,perp],read_top] at hh
  have hd := read_drop a S (t ∪ v) t
  rw [show (t ∪ v) \ t = v by have := Set.disjoint_left.mp h.disj;grind] at hd
  have := (h.limits (Set.union_subset h.sub h.off)).2.2.1
    (by rw [Set.ncard_union_eq h.disj,h.card,hm];decide)
  have := (h.data (by omega)).2.2.1
  unfold L at *
  omega

end

section

variable {D G H e v : Set I} {k l : I}

namespace OnSeven

theorem twelve (h : OnSeven a b c s P S X D) : s.ncard = 12 :=
  le_antisymm h.size (h.min.pencil12_cols h.formula h.length h.line h.sub h.dim h.scope.le)

theorem extras (h : OnSeven a b c s P S X D) : (s \ D).ncard = 5 := by
  have := h.twelve;have := h.gap;omega

theorem ranks (h : OnSeven a b c s P S X D) :
    width b s = 8 ∧ width c s = 7 ∧ width b (s \ D) = 3 ∧
    readWidth c (perp (byCols P)) (s \ D) = 2 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ D).ncard ≠ 0 by rw [h.extras];decide)
  obtain ⟨_,hb,hc⟩ := h.missed hi
  obtain ⟨_,_,hd,he,_,hh⟩ := h.data
  have := h.min.varying8 h.formula h.length h.line h.sub h.dim h.scope.le
  have := h.twelve
  omega

theorem outer (h : OnSeven a b c s P S X D) :
    OuterSeven (flipList c) (flipList b) (flipList a) Dᶜ
      (normal P) (perp (hull (flipList c) D)) := by
  have hx : Xᵀ ∈ byRows P := by
    rw [← turn_cols,turn_mem,transpose_transpose];exact h.sub h.mem
  have hr : Xᵀ.rank = 1 := by
    rw [rank_transpose];exact h.min.weight_seven_dyad h.formula h.length h.wt7
  have he := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx)
    ((rPart_dim _).trans (hr.trans h.line.symm))
  have hh := h.min.outerSeven h.formula.flip.cycle h.length hr ((wt_transpose a X).trans h.wt7)
  rwa [seen_transpose,h.onD,he] at hh

theorem window (h : OnSeven a b c s P S X D) (hv : active a (byCols P) \ s = v) :
    Window (flipList c) (flipList b) (flipList a) Dᶜ
      (normal P) (perp (hull (flipList c) D)) (s \ D) v := by
  refine ⟨h.outer,?_,h.extras,?_⟩
  · have hx0 : X ≠ 0 := by intro h0;have := h.wt7;simp [wt,h0,seen] at this
    obtain ⟨Y,hy,hxy⟩ := pair_inside h.dim.ge h.mem hx0
    refine ⟨Yᵀ,?_,?_⟩
    · rw [normal_normal,← turn_cols,turn_mem,transpose_transpose]
      exact h.sub hy
    rw [mask_seen,seen_transpose]
    have hh := hxy.seen_union h.dim h.mem hy a
    rw [h.onD,h.scope] at hh
    grind
  rw [normal_normal,← turn_cols,flip_active,← hv]
  have := h.subD
  grind

theorem outside (h : OnSeven a b c s P S X D) (hi : i ∉ D) :
    i ∈ active c (perp (byCols P)) := by
  obtain ⟨Z,hz,hiZ⟩ := h.outer.scope.ge hi
  rw [← flip_active,turn_perp,turn_cols,perp_rows]
  exact ⟨Z,h.outer.block hz,hiZ⟩

theorem deletion (h : OnSeven a b c s P S X D) (hi : i ∈ D)
    (hc : i ∈ active c (perp (byCols P))) : 5 ≤ width b (D \ {i}) := by
  by_contra! hsmall
  have hb := (h.seven h.mem h.wt7).1
  rw [h.onD] at hb
  obtain ⟨Y,hy,hy'⟩ := Five.unit_input b (lt_of_lt_of_eq hsmall hb.symm)
  obtain ⟨Z,hz,hiZ⟩ := hc
  have he := h.formula X Y Z
  rw [mem_perp'.mp hz _ (cols_sends h.sub h.mem Y),Finset.sum_eq_single i] at he
  · exact mul_ne_zero (mul_ne_zero (h.onD.ge hi) hy) hiZ he.symm
  · intro j _ hj
    by_contra hn
    simp only [mul_eq_zero,not_or] at hn
    exact hj (hy' ⟨hn.1.2,h.onD.le hn.1.1⟩)
  simp

theorem mono_group (h : OnSeven a b c s P S X D) (hg : G ⊆ D) (hm : G.ncard = 5)
    (hb : width b G = 3) (hc : G ⊆ active c (perp (byCols P))) (hi : i ∈ G) :
    G = cell a S i := by
  let U := cell a S i
  have hit : i ∈ G ∩ U := ⟨hi,in_cell (h.scope.ge (h.subD (hg hi)))⟩
  have hr : width b (G ∩ U) + width b (G \ U) ≤ width b G := by
    have := read_piece b ⊤ (show U ⊆ s from cell_sub_active.trans h.scope.le) (hg.trans h.subD)
      (by rw [read_top,read_top,read_top];exact (h.pieces (h.subD (hg hi))).2.1.ge)
    rwa [read_top,read_top,read_top] at this
  have hs : (G ∩ U).ncard + (G \ U).ncard = 5 := by
    have := Set.ncard_sdiff_add_ncard_of_subset (show G ∩ U ⊆ G from Set.inter_subset_left)
    rw [show G \ (G ∩ U) = G \ U by grind] at this
    omega
  have hl (g : Set I) (hgt : g ⊆ G) (hg' : g.ncard = 4) : 3 ≤ width b g := by
    obtain ⟨j,hj,hj'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show g.ncard < G.ncard by omega)
    have hgd := hgt.trans hg
    have ht : D \ {j} ⊆ g ∪ ((D \ {j}) \ g) := by grind
    have hw := (h.deletion (hg hj) (hc hj)).trans
      ((width_mono b ht).trans (width_union _ _ _))
    have := width_le b ((D \ {j}) \ g)
    have := Set.ncard_sdiff_add_ncard_of_subset
      (show g ⊆ D \ {j} from fun _ hk => ⟨hgd hk,fun he => hj' ((Set.mem_singleton_iff.mp he) ▸ hk)⟩)
    have := Set.ncard_sdiff_singleton_add_one (hg hj)
    have := h.sevenD
    omega
  have h₁ := (show G ∩ U ⊆ G from Set.inter_subset_left)
  have h₂ := (show G \ U ⊆ G from Set.sdiff_subset)
  have := h.pair (h₁.trans hg)
  have := h.pair (h₂.trans hg)
  have := hl _ h₁
  have := hl _ h₂
  have := h.single (h₁.trans hg) hit
  have := (Set.ncard_pos (s := G ∩ U)).mpr ⟨_,hit⟩
  have hgu : G ⊆ U := by
    intro k hk
    by_contra hn
    have := h.single (h₂.trans hg) (show k ∈ G \ U from ⟨hk,hn⟩)
    have := (Set.ncard_pos (s := G \ U)).mpr ⟨_,hk,hn⟩
    omega
  exact Set.eq_of_subset_of_ncard_le hgu ((h.group (hg hi) rfl).2.1.trans hm.ge)

end OnSeven

variable {E : Set I}

/-- Two distinct sevens on the same twelve-position ruling pencil. -/
structure TwinPencil (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (S : Family F₃)
    (X Y : M F₃) (D E v : Set I) : Prop where
  left : OnSeven a b c s P S X D
  right : OnSeven a b c s P S Y E
  span : Apart F₃ X Y
  extra : active a (byCols P) \ s = v

namespace TwinPencil

theorem swap (h : TwinPencil a b c s P S X Y D E v) :
    TwinPencil a b c s P S Y X E D v :=
  ⟨h.right,h.left,h.span.symm,h.extra⟩

theorem union (h : TwinPencil a b c s P S X Y D E v) : D ∪ E = s := by
  rw [← h.left.onD,← h.right.onD,h.span.seen_union h.left.dim h.left.mem h.right.mem,h.left.scope]

theorem overlap (h : TwinPencil a b c s P S X Y D E v) : (D ∩ E).ncard = 2 := by
  have hh := Set.ncard_union_add_ncard_inter D E
  rw [h.union,h.left.twelve,h.left.sevenD,h.right.sevenD] at hh
  omega

theorem forced (h : TwinPencil a b c s P S X Y D E v) (hz : Z ∈ byCols P)
    (hv : (v ∩ seen a Z).Nonempty) (hw : (Dᶜ ∩ seen a Z).ncard ≤ 5) :
    5 ≤ v.ncard := by
  obtain ⟨k,hk,hkz⟩ := hv
  have hks := (h.extra.ge hk).2
  have hz' : Z ∉ S := fun h' => hks (h.left.scope.le (seen_active a h' hkz))
  have ha : Apart F₃ X Z := ⟨h.span.1,fun h' =>
    hz' ((span_singleton_le_iff_mem _ _).mpr h.left.mem h')⟩
  let T := F₃ ∙ X ⊔ F₃ ∙ Z
  have ht : T ≤ byCols P := sup_le ((span_singleton_le_iff_mem _ _).mpr (h.left.sub h.left.mem))
    ((span_singleton_le_iff_mem _ _).mpr hz)
  have he : active a T ⊆ D ∪ Dᶜ ∩ seen a Z := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
        (mem_sup_right (mem_span_singleton_self _)),h.left.onD]
    grind
  have hs : (active a T).ncard ≤ 12 := by
    have := Set.ncard_mono he
    have := Set.ncard_union_le D (Dᶜ ∩ seen a Z)
    have := h.left.sevenD
    omega
  have r : OnSeven a b c (active a T) P T X D :=
    ⟨⟨h.left.min,h.left.formula,h.left.length,h.left.line,ht,ha.dim,rfl,hs⟩,
      mem_sup_left (mem_span_singleton_self _),h.left.onD,h.left.sevenD⟩
  let G := s \ E
  have hg : G ⊆ D := fun _ hi => (h.union.ge hi.1).resolve_right hi.2
  have hgc : G ⊆ active c (perp (byCols P)) := fun _ hi => h.right.outside hi.2
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by unfold G;rw [h.right.extras];decide)
  have h₁ := h.left.mono_group hg h.right.extras h.right.ranks.2.2.1 hgc hi
  have h₂ := r.mono_group hg h.right.extras h.right.ranks.2.2.1 hgc hi
  let R := byCols P
  have hs' : S ⊔ F₃ ∙ Z = R := by
    refine Submodule.eq_of_le_of_finrank_eq (sup_le h.left.sub
      ((span_singleton_le_iff_mem _ _).mpr hz)) ?_
    rw [dim_extend hz',h.left.dim,cols_dim,h.left.line]
  have hr : S ⊔ T = R := le_antisymm (sup_le h.left.sub ht)
    (hs'.ge.trans (sup_le_sup_left (show F₃ ∙ Z ≤ T from le_sup_right) S))
  have hc : G ⊆ cell a R i := by
    intro j hj
    refine ⟨active_mono _ h.left.sub (h.left.scope.ge hj.1),?_⟩
    rintro ⟨W,hw,hjw⟩
    obtain ⟨U,hu,V,hv,rfl⟩ := Submodule.mem_sup.mp (hr.ge hw.1)
    have hxi : i ∈ seen a X := h.left.onD.ge (hg hi)
    let d := trace (a i * U) / trace (a i * X)
    have hh : U - d • X ∈ cut a S i := by
      refine ⟨sub_mem hu (smul_mem _ _ h.left.mem),?_⟩
      change trace (a i * (U - d • X)) = 0
      unfold d
      rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hxi,sub_self]
    have hv' : V + d • X ∈ cut a T i := by
      refine ⟨add_mem hv (smul_mem _ _ r.mem),?_⟩
      change trace (a i * (V + d • X)) = 0
      have hh' : trace (a i * (U + V)) = 0 := hw.2
      unfold d
      rw [Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hxi,
        add_comm,← trace_add,← Matrix.mul_add]
      exact hh'
    have hU : trace (a j * (U - d • X)) = 0 := (cell_sub (h₁.le hj) hh).2
    have hV : trace (a j * (V + d • X)) = 0 := (cell_sub (h₂.le hj) hv').2
    apply hjw
    rw [show U + V = U - d • X + (V + d • X) by abel,
      Matrix.mul_add,trace_add,hU,hV,add_zero]
  have := Set.ncard_mono hc
  have hh := (h.left.min.point_bound h.left.formula h.left.length h.left.line rfl
    (active_mono _ h.left.sub (h.left.scope.ge hi.1))).1
  have hs0 : s ⊆ active a R := h.left.scope.ge.trans (active_mono _ h.left.sub)
  have he' := Set.ncard_sdiff_add_ncard_of_subset hs0
  rw [h.left.twelve,h.extra] at he'
  have hg' : G.ncard = 5 := h.right.extras
  unfold R at *
  omega

theorem piece (h : TwinPencil a b c s P S X Y D E v) (hm : v.ncard = 4) (hz : Z ∈ byCols P)
    (hv : (v ∩ seen a Z).Nonempty) :
    v ⊆ Dᶜ ∩ seen a Z ∧ width b v ≤ 3 ∧ 7 ≤ (Dᶜ ∩ seen a Z).ncard ∧
    width b (Dᶜ ∩ seen a Z) + 6 ≤ width b v + (Dᶜ ∩ seen a Z).ncard := by
  have r := h.left.window h.extra
  obtain ⟨i,hi,hiZ⟩ := hv
  have hz' : Zᵀ ∈ byRows (normal (normal P)) := by
    rw [normal_normal,← turn_cols,turn_mem,transpose_transpose]
    exact hz
  have he : seen (maskList (flipList a) Dᶜ) Zᵀ = Dᶜ ∩ seen a Z := by
    rw [mask_seen,seen_transpose]
  obtain ⟨hv',hw⟩ := r.cover hz' he ⟨r.off hi,hiZ⟩ hi
  have hh := r.part hm hz' he hv' hw
  have hs := (r.sizes hv' hw).1
  have := h.forced hz ⟨i,hi,hiZ⟩
  have hh' := r.add_width hm hz' he hv' hw (by omega)
  have := r.remain hm
  rw [flip_width,flip_width] at hh'
  rw [flip_width] at this
  exact ⟨hv',this,by omega,by omega⟩

theorem long (h : TwinPencil a b c s P S X Y D E v) (hm : v.ncard = 4) (hz : Z ∈ byCols P)
    (hv : (v ∩ seen a Z).Nonempty) : 12 ≤ wt a Z := by
  obtain ⟨h₁,hb,hm₁,hw₁⟩ := h.piece hm hz hv
  obtain ⟨h₂,_,hm₂,hw₂⟩ := h.swap.piece hm hz hv
  let U := Dᶜ ∩ seen a Z
  let V := Eᶜ ∩ seen a Z
  have he : U ∩ V = v := by
    have hu := h.union
    have hf := h.extra
    have ht := seen_active a hz
    unfold U V
    grind
  have hh := read_submod b ⊤ U V
  rw [read_top,read_top,read_top,read_top,he] at hh
  have hs := Set.ncard_union_add_ncard_inter U V
  rw [he] at hs
  have hu : U ∪ V ⊆ seen a Z := Set.union_subset Set.inter_subset_right Set.inter_subset_right
  have hw := width_drop b hu
  have hv' := Set.ncard_mono hu
  have hz0 : Z ≠ 0 := by
    obtain ⟨i,_,hi⟩ := hv
    intro h0;apply hi;simp [h0]
  have hr := pure_cols h.left.line le_rfl _ hz hz0
  have ha := (h.left.min h.left.formula).side22 h.left.length hr
  have hc := h.left.min.triple12 h.left.formula.cycle h.left.length
    (plane_normal ((rPart_dim Z).trans hr)) (perp_hull_le_cols
      (h.left.formula.gives (Set.Subset.refl (seen a Z))).right_space)
    (ha := perp_scope b (seen a Z))
  have := ncard_parts (seen a Z)
  have := dim_perp_hull b (seen a Z)
  have := h.left.length
  unfold U V wt at *
  omega

theorem at_overlap (h : TwinPencil a b c s P S X Y D E v) (ho : i ∈ D ∩ E) (hw : Z ∈ cut a S i)
    (hw0 : Z ≠ 0) : 10 ≤ wt a Z := by
  have hh (A : M F₃) (ha : A ∈ S) (hi : i ∈ seen a A) :
      seen a Z ∪ seen a A = s :=
    ((apart_by_index hw0 hi (fun hh => hh hw.2)).symm.seen_union h.left.dim hw.1 ha a).trans
      h.left.scope
  have h₁ := hh X h.left.mem (h.left.onD.ge ho.1)
  have h₂ := hh Y h.right.mem (h.right.onD.ge ho.2)
  rw [h.left.onD] at h₁
  rw [h.right.onD] at h₂
  have hm := Set.ncard_mono (show s \ (D ∩ E) ⊆ seen a Z by grind)
  have he := Set.ncard_sdiff_add_ncard_of_subset (show D ∩ E ⊆ s from
    Set.inter_subset_left.trans h.left.subD)
  rw [h.left.twelve,h.overlap] at he
  unfold wt;omega

theorem not_four (h : TwinPencil a b c s P S X Y D E v) : v.ncard ≠ 4 := by
  intro hm
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (D ∩ E).ncard ≠ 0 by rw [h.overlap];decide)
  have ha := h.left.scope.ge (h.left.subD hi.1)
  have hd : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut _ _ ha
    have := h.left.dim
    unfold cut;omega
  let R := byCols P
  have hr : finrank F₃ (cut a R i) = 2 := by
    have hh := dim_cut _ _ (active_mono _ h.left.sub ha)
    rw [cols_dim,h.left.line] at hh
    unfold cut R;omega
  obtain ⟨W,hw,hw0⟩ := nonzero_of_dim hd.ge
  have hw' : W ∈ cut a R i := ⟨h.left.sub hw.1,hw.2⟩
  obtain ⟨A,ha',hap⟩ := pair_inside hr.ge hw' hw0
  have hg (B) (hb : B ∈ cut a R i) (hwb : Apart F₃ W B) : 12 ≤ wt a B := by
    have hbs : B ∉ S := by
      intro h'
      have hl := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr hw)
        ((span_singleton_le_iff_mem _ _).mpr (show B ∈ cut a S i from ⟨h',hb.2⟩)))
      rw [hd,hwb.dim] at hl
      contradiction
    have he : S ⊔ F₃ ∙ B = R := by
      refine Submodule.eq_of_le_of_finrank_eq (sup_le h.left.sub
        ((span_singleton_le_iff_mem _ _).mpr hb.1)) ?_
      rw [dim_extend hbs,h.left.dim,cols_dim,h.left.line]
    obtain ⟨k,hk⟩ := Set.nonempty_of_ncard_ne_zero (show v.ncard ≠ 0 by omega)
    have hka : k ∈ active a R := (h.extra.ge hk).1
    rw [← he] at hka
    have hku := active_join _ _ _ hka
    rw [h.left.scope,active_line] at hku
    exact h.long hm hb.1 ⟨k,hk,hku.resolve_left (h.extra.ge hk).2⟩
  have ht := hg A ha' hap
  have hp := hg (A + W) (add_mem ha' hw') ⟨hw0,fun h => hap.2
    (by simpa using sub_mem h (mem_span_singleton_self W))⟩
  have hn := hg (A - W) (sub_mem ha' hw') ⟨hw0,fun h => hap.2
    (by simpa using add_mem h (mem_span_singleton_self W))⟩
  have hh := four_weights a A W
  rw [hap.symm.seen_union hr ha' hw'] at hh
  have hl : active a (cut a R i) ⊆ active a R \ {i} := by
    rintro k ⟨X,hx,hkx⟩
    exact ⟨seen_active _ hx.1 hkx,fun he => hkx (by have : k = i := he;subst k;exact hx.2)⟩
  have := Set.ncard_mono hl
  have := Set.ncard_sdiff_singleton_add_one (show i ∈ active a R from active_mono _ h.left.sub ha)
  have hv := Set.ncard_sdiff_add_ncard_of_subset (show s ⊆ active a R from
    h.left.scope.ge.trans (active_mono _ h.left.sub))
  rw [h.left.twelve,h.extra] at hv
  have := h.at_overlap hi hw hw0
  omega

end TwinPencil

namespace OnSeven

theorem avoids (h : OnSeven a b c s P S X D) (hi : i ∈ D) :
    ∃ Y ∈ S, Apart F₃ X Y ∧ seen a Y = s \ cell a S i := by
  have hi' := h.scope.ge (h.subD hi)
  have he : finrank F₃ (cut a S i) = 1 := by
    have := dim_cut a S hi'
    have := h.dim
    unfold cut;omega
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim he.ge
  have hc : cut a S i = F₃ ∙ Y := (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hy) ((finrank_span_singleton hy0).trans he.symm)).symm
  exact ⟨Y,hy.1,apart_by_index hy0 (h.onD.ge hi) (fun h => h hy.2),by
    rw [cell,h.scope,hc,active_line,Set.sdiff_sdiff_cancel_left ((seen_active a hy.1).trans h.scope.le)]⟩

theorem big (h : OnSeven a b c s P S X D) (hi : i ∈ D) (he : cell a S i = G)
    (hm : G.ncard = 5) : (∃ Y E, TwinPencil a b c s P S X Y D E (active a (byCols P) \ s)) ∧
    width b G = 3 ∧ readWidth c (perp (byCols P)) G = 2 ∧ G ⊆ active c (perp (byCols P)) := by
  obtain ⟨Y,hy,hxy,hy'⟩ := h.avoids hi
  rw [he] at hy'
  have hg := (h.group hi he).1.trans h.subD
  have hD : OnSeven a b c s P S Y (s \ G) :=
    ⟨h.toWideRay,hy,hy',by have := Set.ncard_sdiff_add_ncard_of_subset hg;have := h.twelve;omega⟩
  have hh := hD.ranks
  rw [Set.sdiff_sdiff_cancel_left hg] at hh
  exact ⟨⟨Y,_,h,hD,hxy,rfl⟩,hh.2.2.1,hh.2.2.2,fun _ hj =>
    hD.outside (fun hk => hk.2 hj)⟩

theorem types (h : OnSeven a b c s P S X D) (hi : i ∈ D) (he : cell a S i = G)
    (hh : 1 ≤ readWidth c (perp (byCols P)) G) :
    (G.ncard = 3 ∧ width b G = 2 ∧ readWidth c (perp (byCols P)) G = 1 ∧ width c G = 3) ∨
    G.ncard = 5 := by
  obtain ⟨hg,hm,hb,_⟩ := h.group hi he
  have hi' : i ∈ G := he.le (in_cell (h.scope.ge (h.subD hi)))
  have hh' : 3 ≤ G.ncard := by
    have := h.single hg hi'
    have := h.pair hg
    omega
  by_cases hn : G.ncard = 5
  · exact .inr hn
  have hne : G.ncard ≠ 4 := by
    intro he'
    obtain ⟨Y,hy,hxy,hy'⟩ := h.avoids hi
    apply h.min.no_eight h.formula h.length (pure_cols h.line h.sub _ hy hxy.symm.1)
    rw [wt,hy',he]
    have := Set.ncard_sdiff_add_ncard_of_subset (hg.trans h.subD)
    have := h.twelve
    omega
  have h₂ := h.pair hg (by omega)
  have hc : width c G = G.ncard := by
    rw [← he] at *
    exact h.independent h.mem h.wt7 (h.onD.ge hi) (by omega)
  left
  omega

theorem one (h : OnSeven a b c s P S X D) (_ht : t ⊆ D)
    (hne : readWidth c (perp (byCols P)) t ≤ 1) :
    ∃ i ∈ D, i ∉ t ∧ 1 ≤ readWidth c (perp (byCols P)) (cell a S i) := by
  have he : readWidth c (perp (byCols P)) (D \ t) ≠ 0 := by
    have := read_drop c (perp (byCols P)) D t
    have := read_subspace c (D \ t) (inf_le_left (a := perp (byCols P)) (b := perp (hull c t)))
    have := h.rankD
    omega
  rw [ne_eq,read_zero] at he
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp he
  exact ⟨i,hi.1,hi.2,Nat.pos_of_ne_zero fun hn => hi' ((read_zero _ _ _).mp hn
    (in_cell (h.scope.ge (h.subD hi.1))))⟩

theorem take_group (h : OnSeven a b c s P S X D) :
    ∃ i ∈ D, 1 ≤ readWidth c (perp (byCols P)) (cell a S i) := by
  obtain ⟨i,hi,_,hh⟩ := h.one (Set.empty_subset _) (by
    have := read_le c (perp (byCols P)) ∅;rw [Set.ncard_empty] at this;omega)
  exact ⟨i,hi,hh⟩

theorem small (h : OnSeven a b c s P S X D) (ht : t ⊆ D) : min t.ncard 2 ≤ width b t := by
  by_cases hn : t.Nonempty
  · obtain ⟨i,hi⟩ := hn
    have := h.single ht hi
    have := h.pair ht
    omega
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
  exact Nat.zero_le _

theorem divide (h : OnSeven a b c s P S X D) (hi : i ∈ D) (he : cell a S i = G)
    (ht : t ⊆ D) : width b (t ∩ G) + width b (t \ G) ≤ width b t := by
  have hh := read_piece b ⊤ ((h.group hi he).1.trans h.subD) (ht.trans h.subD)
    (by rw [read_top,read_top,read_top,← he];exact (h.pieces (h.subD hi)).2.1.ge)
  rwa [read_top,read_top,read_top] at hh

theorem four_width (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hm : t.ncard = 4) :
    3 ≤ width b t := by
  obtain ⟨i,hi,hpos⟩ := h.take_group
  generalize hg0 : cell a S i = G at hpos
  have hg : G ⊆ D := (h.group hi hg0).1
  have ha := h.divide hi hg0 ht
  have := h.small (show t ∩ G ⊆ D from Set.inter_subset_left.trans ht)
  have := h.small (show t \ G ⊆ D from Set.sdiff_subset.trans ht)
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show t ∩ G ⊆ t from Set.inter_subset_left)
  rw [show t \ (t ∩ G) = t \ G by grind] at hh
  have := Set.ncard_mono (show t ∩ G ⊆ G from Set.inter_subset_right)
  have := Set.ncard_mono (show t \ G ⊆ D \ G from Set.sdiff_subset_sdiff_left ht)
  have hd := Set.ncard_sdiff_add_ncard_of_subset hg
  rw [h.sevenD] at hd
  rcases h.types hi hg0 hpos with ⟨hm',hw,_,_⟩|hm'
  · by_cases h0 : (t ∩ G).ncard = 0
    · have hgt : t ⊆ D \ G := fun _ h => ⟨ht h,fun hh =>
        ((Set.ncard_pos (s := t ∩ G)).mpr ⟨_,h,hh⟩).ne' h0⟩
      have hh' := Set.eq_of_subset_of_ncard_le hgt (by omega)
      have := width_union b G t
      rw [show G ∪ t = D by grind] at this
      have hb := (h.seven h.mem h.wt7).1
      rw [h.onD] at hb
      omega
    omega
  have hc := (h.big hi hg0 hm').2.2.2
  obtain ⟨j,hj,hj'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show t.ncard < G.ncard by omega)
  have hl := h.deletion (hg hj) (hc hj)
  have := width_drop b (show t ⊆ D \ {j} from fun _ hi => ⟨ht hi,fun he =>
    hj' ((Set.mem_singleton_iff.mp he) ▸ hi)⟩)
  have := Set.ncard_sdiff_singleton_add_one (hg hj)
  have := h.sevenD
  omega

theorem portion (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hm : t.ncard = 4) (hb : width b t = 3)
    (hc : width c t = 3) (hr : readWidth c (perp (byCols P)) t = 2)
    (hi : i ∈ D) (he : cell a S i = G) (hg : G.ncard = 3) (hw : width c G = 3)
    (hp : readWidth c (perp (byCols P)) G = 1) : (t ∩ G).ncard ≤ 1 := by
  have hn : (t ∩ G).ncard < 3 := by
    by_contra! hbig
    have hu := (Set.eq_of_subset_of_ncard_le (show t ∩ G ⊆ G from Set.inter_subset_right)
      (hg.le.trans hbig)).ge.trans Set.inter_subset_left
    have := read_growth c (byCols P) hu
    omega
  have := h.divide hi he ht
  have := h.small (show t ∩ G ⊆ D from Set.inter_subset_left.trans ht)
  have := h.small (show t \ G ⊆ D from Set.sdiff_subset.trans ht)
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show t ∩ G ⊆ t from Set.inter_subset_left)
  rw [show t \ (t ∩ G) = t \ G by grind] at hh
  omega

theorem meets_both (h : OnSeven a b c s P S X D) (ht : t ⊆ D) (hm : t.ncard = 4) (hb : width b t = 3)
    (hc : width c t = 3) (hr : readWidth c (perp (byCols P)) t = 2) :
    ∃ i ∈ D, (cell a S i).ncard = 5 := by
  by_contra! hn
  obtain ⟨i,hi,hpos⟩ := h.take_group
  obtain ⟨hm₁,_,hp₁,hw₁⟩ := (h.types hi rfl hpos).resolve_right (hn _ hi)
  have hg := (h.group hi rfl).1
  obtain ⟨j,hj,hij,hpos'⟩ := h.one hg hp₁.le
  obtain ⟨hm₂,_,hp₂,hw₂⟩ := (h.types hj rfl hpos').resolve_right (hn _ hj)
  have hv := (h.group hj rfl).1
  have h₁ := h.portion ht hm hb hc hr hi rfl hm₁ hw₁ hp₁
  have h₂ := h.portion ht hm hb hc hr hj rfl hm₂ hw₂ hp₂
  have hd := distinct_cells hij
  have hh := Set.ncard_union_add_ncard_inter t (cell a S i ∪ cell a S j)
  have := Set.ncard_mono (Set.union_subset ht (Set.union_subset hg hv))
  have := Set.ncard_union_le (t ∩ cell a S i) (t ∩ cell a S j)
  rw [Set.inter_union_distrib_left,Set.ncard_union_eq hd] at hh
  have := h.sevenD
  omega

end OnSeven

def Triplet (b c : I → M F₃) (D : Set I) (P : Lines F₃) (G : Set I) :=
  G ⊆ D ∧ G.ncard = 3 ∧ width b G = 2 ∧ width c G = 3 ∧
    ∃ Z ∈ perp (byCols P), D ∩ seen c Z = G

namespace OnSeven

theorem triplet (h : OnSeven a b c s P S X D) (hi : i ∈ D) (he : cell a S i = G)
    (hp : 1 ≤ readWidth c (perp (byCols P)) G) (hm : G.ncard ≠ 5) :
    Triplet b c D P G := by
  obtain ⟨hg,_,_,hv⟩ := h.group hi he
  obtain ⟨hm,hb,hr,hc⟩ := (h.types hi he hp).resolve_right hm
  let C := perp (byCols P)
  have hn : readWidth c (C ⊓ perp (hull c (D \ G))) G ≠ 0 := by
    have hh := read_drop c C D (D \ G)
    rw [Set.sdiff_sdiff_cancel_left hg] at hh
    have := h.rankD
    unfold C at *
    omega
  rw [ne_eq,read_zero] at hn
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp hn
  obtain ⟨Z,hz,hiZ⟩ := not_not.mp hj'
  let t := D ∩ seen c Z
  have ht : t ⊆ G := fun _ h => by_contra fun he => h.2 (mem_perp_hull.mp hz.2 _ ⟨h.1,he⟩)
  have htd : t ⊆ D := Set.inter_subset_left
  have htj : j ∈ t := ⟨hg hj,hiZ⟩
  have ha := (active_line a X).trans h.onD
  have hw := h.formula.projected_relations (cols_sends
    ((span_singleton_le_iff_mem _ _).mpr (h.sub h.mem))) ha.le hz.1
    (u := t) (t := ∅) Set.inter_subset_right Set.subset_union_left htd
  rw [show perp (hull b ∅) = ⊤ by simp [hull,perp],read_top] at hw
  have hm' : readWidth a (F₃ ∙ X) t ≠ 0 := fun h' => (read_zero _ _ _).mp h' htj (ha.ge (hg hj))
  have := h.small htd
  have := h.single htd htj
  exact ⟨hg,hm,hb,hc,Z,hz.1,Set.eq_of_subset_of_ncard_le ht
    (show G.ncard ≤ t.ncard by omega)⟩

theorem alternative (h : OnSeven a b c s P S X D) :
    (∃ Y E, TwinPencil a b c s P S X Y D E (active a (byCols P) \ s)) ∨
    (∃ G H, Triplet b c D P G ∧ Triplet b c D P H ∧ Disjoint G H) := by
  by_cases hh : ∃ i ∈ D, (cell a S i).ncard = 5
  · obtain ⟨i,hi,he⟩ := hh
    exact .inl (h.big hi rfl he).1
  push Not at hh
  obtain ⟨i,hi,hpos⟩ := h.take_group
  obtain ⟨hm,_,hr,_⟩ := (h.types hi rfl hpos).resolve_right (hh i hi)
  obtain ⟨j,hj,hij,hpos'⟩ := h.one (h.group hi rfl).1 hr.le
  exact .inr ⟨_,_,h.triplet hi rfl hpos (hh _ hi),
    h.triplet hj rfl hpos' (hh _ hj),distinct_cells hij⟩

theorem contact (h : OnSeven a b c s P S X D) (hg : Triplet b c D P G)
    (ht : Triplet (flipList c) (flipList b) D (rPart X) t) :
    (G ∩ t).ncard = 0 ∨ (G ∩ t).ncard = 2 := by
  obtain ⟨hg',hm,hb,_,Z,hz,he⟩ := hg
  obtain ⟨ht',htm,_,htb,Y,hy,he'⟩ := ht
  rw [flip_width] at htb
  have hh : (G ∩ t).ncard < 3 := by
    by_contra! hbig
    have hu := (Set.eq_of_subset_of_ncard_le (show G ∩ t ⊆ t from Set.inter_subset_right)
      (htm.le.trans hbig)).ge.trans Set.inter_subset_left
    have := width_mono b hu
    omega
  by_contra! hn
  obtain ⟨i,hi⟩ := Set.ncard_eq_one.mp (show (G ∩ t).ncard = 1 by omega)
  have hy' : Yᵀ ∈ byCols (normal (rPart X)) := by
    rw [perp_cols] at hy
    rw [← turn_rows,turn_mem,transpose_transpose]
    exact hy
  have hxy : X * Yᵀ = 0 := normal_product hy' (by rw [normal_normal];exact row_space X)
  have hn := h.formula.noSolo hxy
  rw [h.onD,← seen_transpose b Yᵀ,transpose_transpose,he'] at hn
  have hv : t ∩ seen c Z = {i} := by rw [← hi,← he];grind
  exact hn Z i (hv.ge rfl) hv.le

theorem meeting (h : OnSeven a b c s P S X D) (hg : Triplet b c D P G)
    (ht : Triplet (flipList c) (flipList b) D (rPart X) t)
    (hu : Triplet (flipList c) (flipList b) D (rPart X) u) (hd : Disjoint t u) :
    (G ∩ (t ∪ u)).ncard ≤ 2 := by
  have he := Set.ncard_mono (show G ∩ (t ∪ u) ⊆ G from Set.inter_subset_left)
  rw [hg.2.1] at he
  rw [Set.inter_union_distrib_left,Set.ncard_union_eq (hd.mono Set.inter_subset_right Set.inter_subset_right)] at he ⊢
  have := h.contact hg ht
  have := h.contact hg hu
  omega

theorem choose (h : OnSeven a b c s P S X D) :
    (∃ Y E v, TwinPencil a b c s P S X Y D E v) ∨
    (∃ e T Y E v, TwinPencil (flipList a) (flipList c) (flipList b) e (rPart X) T Xᵀ Y D E v) := by
  rcases h.alternative with ⟨Y,E,hp⟩|⟨G,H,hg,hh,hd⟩
  · exact .inl ⟨_,_,_,hp⟩
  obtain ⟨e,T,r⟩ := h.switch
  rcases r.alternative with ⟨Y,E,hp⟩|⟨t,u,ht,hu,hdu⟩
  · exact .inr ⟨_,_,_,_,_,hp⟩
  have he := Set.ncard_union_add_ncard_inter (G ∪ H) (t ∪ u)
  rw [Set.ncard_union_eq hd,Set.ncard_union_eq hdu,hg.2.1,hh.2.1,ht.2.1,hu.2.1,
    Set.union_inter_distrib_right] at he
  have := Set.ncard_mono (Set.union_subset (Set.union_subset hg.1 hh.1) (Set.union_subset ht.1 hu.1))
  have := Set.ncard_union_le (G ∩ (t ∪ u)) (H ∩ (t ∪ u))
  have := h.sevenD
  have := h.meeting hg ht hu hdu
  have := h.meeting hh ht hu hdu
  omega

end OnSeven

theorem Uniform.on_seven (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hx : seen a X = D) (hw : D.ncard = 7) :
    ∃ s S, OnSeven a b c s (cPart X) S X D := by
  have hh : wt a X = 7 := by rw [wt,hx,hw]
  have hp := (cPart_dim X).trans (hu.weight_seven_dyad h hn hh)
  obtain ⟨S,hs,hd,hx',ha⟩ := hu.through_cols h hn hp (cPart_le.mp le_rfl) hh
  exact ⟨_,_,⟨⟨hu,h,hn,hp,hs,hd,rfl,ha⟩,hx',hx,hw⟩⟩

/-- Two independent sevens with ten positions in their union. -/
structure MeetTen (a b c : I → M F₃) (s : Set I) (X Y : M F₃) (D E : Set I) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  first : seen a X = D
  second : seen a Y = E
  span : Apart F₃ X Y
  cardD : D.ncard = 7
  cardE : E.ncard = 7
  union : D ∪ E = s
  ten : s.ncard = 10

namespace MeetTen

variable (h : MeetTen a b c s X Y D E)
include h

theorem swap : MeetTen a b c s Y X E D :=
  ⟨h.min,h.formula,h.length,h.second,h.first,h.span.symm,h.cardE,h.cardD,
    (Set.union_comm ..).trans h.union,h.ten⟩

theorem flip : MeetTen (flipList a) (flipList c) (flipList b) s Xᵀ Yᵀ D E := by
  refine ⟨h.min,h.formula.flip,h.length,(seen_transpose _ _).trans h.first,
    (seen_transpose _ _).trans h.second,?_,h.cardD,h.cardE,h.union,h.ten⟩
  refine ⟨by simpa using h.span.1,fun hn => h.span.2 ?_⟩
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hn
  exact mem_span_singleton.mpr ⟨d,by simpa using congrArg Matrix.transpose hd⟩

theorem shared : (D ∩ E).ncard = 4 := by
  have hh := Set.ncard_union_add_ncard_inter D E
  rw [h.union,h.ten,h.cardD,h.cardE] at hh
  omega

theorem onD : ∃ t S, OnSeven a b c t (cPart X) S X D :=
  h.min.on_seven h.formula h.length h.first h.cardD

theorem line : finrank F₃ (cPart X) = 1 :=
  (cPart_dim _).trans (h.min.weight_seven_dyad h.formula h.length (by rw [wt,h.first,h.cardD]))

theorem lives : byCols (cPart X) ≤ hull c D :=
  (h.formula.gives h.first.le).left_space

theorem plane : finrank F₃ (cPart X ⊔ cPart Y : Lines F₃) = 2 := by
  let P := cPart X ⊔ cPart Y
  have hs : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byCols P := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_sup_left))
    ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_sup_right))
  have hl := finrank_mono (show cPart X ≤ P from le_sup_left)
  rw [h.line] at hl
  have ht := dim_join (cPart X) (cPart Y)
  rw [h.line,h.swap.line] at ht
  change finrank F₃ P ≤ 1 + 1 at ht
  change finrank F₃ P = 2
  by_contra hn
  have he := h.min.pencil12_cols h.formula h.length (show finrank F₃ P = 1 by omega)
    hs h.span.dim (s := s) ((union_two_seen h.span h.span.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _))).trans (by rw [h.first,h.second,h.union]))
  rw [h.ten] at he
  contradiction

theorem left_to : D ⊆ s := Set.subset_union_left.trans h.union.le

theorem cover : byCols (cPart X ⊔ cPart Y) ≤ hull c s := by
  rw [cols_sup]
  exact sup_le (h.lives.trans (hull_mono c h.left_to))
    (h.swap.lives.trans (hull_mono c h.swap.left_to))

theorem five : width c D = 5 := by
  obtain ⟨_,_,r⟩ := h.onD
  have hh := (r.seven r.mem r.wt7).2.1
  rwa [h.first] at hh

theorem dims : width c s = 7 ∧ width c (D ∩ E) = 3 := by
  have ht : 7 ≤ width c s := by
    by_contra! hsmall
    have hh := Submodule.eq_of_le_of_finrank_le h.cover
      (by rw [cols_dim,h.plane];exact Nat.le_of_lt_succ hsmall)
    have := h.min.cap6' h.formula.cycle.cycle h.length h.plane hh.ge
    rw [h.ten] at this
    omega
  obtain ⟨_,_,hf⟩ := h.flip.onD
  have he := hf.four_width (show D ∩ E ⊆ D from Set.inter_subset_left) h.shared
  rw [flip_width] at he
  have hh := read_submod c ⊤ D E
  rw [h.union,read_top,read_top,read_top,read_top,h.five,h.swap.five] at hh
  omega

theorem disjoint : Disjoint (byCols (cPart X)) (byCols (cPart Y)) := by
  have he := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) (byCols (cPart Y))
  rw [← cols_sup,cols_dim,h.plane,cols_dim,cols_dim,h.line,h.swap.line] at he
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

theorem reaches (he : hull c (D ∩ E) ≤ byCols (cPart X ⊔ cPart Y)) :
    2 ≤ finrank F₃ (byCols (cPart X) ⊓ hull c (D ∩ E) : Family F₃) := by
  have hs : byCols (cPart X) ⊔ hull c (D ∩ E) ≤ hull c D :=
    sup_le h.lives (hull_mono _ Set.inter_subset_left)
  have hn : byCols (cPart X) ⊔ hull c (D ∩ E) < hull c D := by
    refine lt_of_le_not_ge hs fun hh => ?_
    have hl := hh.trans (sup_le (cols_sub le_sup_left) he)
    have := h.min.cap6' h.formula.cycle.cycle h.length h.plane hl
    have := h.cardD
    omega
  have hh := finrank_lt_finrank_of_lt hn
  have hf := finrank_sup_add_finrank_inf_eq (byCols (cPart X)) (hull c (D ∩ E))
  rw [cols_dim,h.line] at hf
  have := h.five
  have := h.dims.2
  unfold width at *
  omega

theorem protrudes : ¬ hull c (D ∩ E) ≤ byCols (cPart X ⊔ cPart Y) := by
  intro he
  have hh := h.swap.reaches (by rw [Set.inter_comm,sup_comm];exact he)
  rw [Set.inter_comm] at hh
  have hr := h.reaches he
  let A := byCols (cPart X) ⊓ hull c (D ∩ E)
  let B := byCols (cPart Y) ⊓ hull c (D ∩ E)
  have hm := finrank_mono (show A ⊔ B ≤ hull c (D ∩ E) from sup_le inf_le_right inf_le_right)
  have hf := finrank_sup_add_finrank_inf_eq A B
  rw [(show Disjoint A B from h.disjoint.mono inf_le_left inf_le_left).eq_bot,finrank_bot] at hf
  have := h.dims.2
  unfold A B width at *
  omega

theorem projects : readWidth c (perp (byCols (cPart X))) (D ∩ E) = 2 := by
  have hh := read_ext c (byCols (cPart X)) (D ∩ E)
  have ht := h.dims.2
  obtain ⟨_,_,r⟩ := h.onD
  have hv := (read_mono c (perp (byCols (cPart X)))
    (show D ∩ E ⊆ D from Set.inter_subset_left)).trans r.rankD.le
  have ha := read_ext c (byCols (cPart Y)) (D ∩ E)
  obtain ⟨_,_,r'⟩ := h.swap.onD
  have hv' := (read_mono c (perp (byCols (cPart Y)))
    (show D ∩ E ⊆ E from Set.inter_subset_right)).trans r'.rankD.le
  by_contra hn
  let A := byCols (cPart X) ⊓ hull c (D ∩ E)
  let B := byCols (cPart Y) ⊓ hull c (D ∩ E)
  have hf := finrank_sup_add_finrank_inf_eq A B
  rw [(show Disjoint A B from h.disjoint.mono inf_le_left inf_le_left).eq_bot,finrank_bot] at hf
  have he : A ⊔ B = hull c (D ∩ E) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le inf_le_right inf_le_right) ?_
    unfold A B at *
    unfold width at *
    omega
  apply h.protrudes
  rw [← he,cols_sup]
  exact sup_le_sup inf_le_left inf_le_left

theorem twin : ∃ t S Y' D' v, TwinPencil a b c t (cPart X) S X Y' D D' v := by
  obtain ⟨t,S,r⟩ := h.onD
  have hb := h.flip.dims.2
  rw [flip_width] at hb
  obtain ⟨i,hi,he⟩ := r.meets_both Set.inter_subset_left h.shared hb h.dims.2 h.projects
  obtain ⟨Y',D',hr⟩ := (r.big hi rfl he).1
  exact ⟨_,_,_,_,_,hr⟩

theorem two : (D \ active c (perp (byCols (cPart X)))).ncard = 2 := by
  obtain ⟨t,_,Y',D',_,r⟩ := h.twin
  have h₁ : D \ active c (perp (byCols (cPart X))) = D ∩ D' := by
    refine Set.Subset.antisymm (fun i hi => ⟨hi.1,by_contra fun he => hi.2 (r.right.outside he)⟩) ?_
    rintro i ⟨hi,hi'⟩
    refine ⟨hi,?_⟩
    have hu := r.union
    obtain ⟨j,hj⟩ := Set.nonempty_of_ncard_ne_zero
      (show (t \ D').ncard ≠ 0 from ne_of_eq_of_ne r.right.extras (by decide))
    have hjd : j ∈ D := (hu.ge hj.1).resolve_right hj.2
    have he := (r.right.missed hj).1
    have ht := (r.left.group hjd he).2.2.2
    rw [r.right.ranks.2.2.2] at ht
    exact (read_zero c (perp (byCols (cPart X))) (D \ (t \ D'))).mp (by omega) ⟨hi,fun h => h.2 hi'⟩
  rw [h₁,r.overlap]

theorem inactive_four :
    4 ≤ (s \ active c (perp (byCols (cPart X ⊔ cPart Y)))).ncard := by
  let T (A : M F₃) (t : Set I) := t \ active c (perp (byCols (cPart A)))
  have he : Disjoint (T X D) (T Y E) := by
    refine Set.disjoint_left.mpr ?_
    rintro i ⟨hi,hi'⟩ ⟨hj,hj'⟩
    rw [inactive,perp_perp] at hi' hj'
    exact (h.min.least_seven h.formula h.length (X := X) (by rw [wt,h.first,h.cardD])).last_nonzero
      h.formula ((active_line a X).ge (h.first.ge hi)) (Submodule.disjoint_def.mp h.disjoint _ hi' hj')
  have hl : T X D ∪ T Y E ⊆ s \ active c (perp (byCols (cPart X ⊔ cPart Y))) := by
    rintro i (hi|hi)
    · exact ⟨h.left_to hi.1,fun hn => hi.2 (active_mono _ (perp_anti (cols_sub le_sup_left)) hn)⟩
    exact ⟨h.swap.left_to hi.1,fun hn => hi.2 (active_mono _ (perp_anti (cols_sub le_sup_right)) hn)⟩
  have hh := Set.ncard_mono hl
  rw [Set.ncard_union_eq he,show (T X D).ncard = 2 from h.two,show (T Y E).ncard = 2 from h.swap.two] at hh
  exact hh

end MeetTen

theorem Uniform.find_meet (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : finrank F₃ S = 2)
    (hs : active a S ⊆ s) (hm : s.ncard = 10) (hv : 5 ≤ (s ∩ active c (perp (byCols P))).ncard) :
    ∃ X Y D E, MeetTen a b c s X Y D E ∧ cPart X ⊔ cPart Y = P := by
  have he := Set.eq_of_subset_of_ncard_le hs
    (hm.le.trans (hu.pencil10 h hn hp hl hd (Set.Subset.refl _)))
  have hw (Z) (hz : Z ∈ S) (hz0 : Z ≠ 0) : 7 ≤ wt a Z := by
    by_contra! hsmall
    have hh := hu.six_true h hz0 (Nat.le_of_lt_succ hsmall)
    have ht : seen a Z ⊆ s \ (s ∩ active c (perp (byCols P))) := by
      intro i hi
      refine ⟨hs (seen_active a hz hi),fun hk => ?_⟩
      obtain ⟨U,hu,hUi⟩ := hk.2
      have hh' := cols_sub (cPart_le.mpr (hl hz)) (hh.2.1.le (mem_hull c hi))
      exact hUi (mem_perp'.mp hu _ hh')
    have := (hu h).distance_seven hz0
    have := Set.ncard_mono ht
    have := Set.ncard_sdiff_add_ncard_of_subset (show s ∩ active c (perp (byCols P)) ⊆ s from
      Set.inter_subset_left)
    unfold wt at *
    omega
  have h₁ : ∃ X ∈ S, X ≠ 0 ∧ wt a X = 7 := by
    by_contra! hh
    obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
    have hh' (Z) (hz : Z ∈ S) (hz0 : Z ≠ 0) : 8 ≤ wt a Z := by
      have := hw Z hz hz0
      have := hh Z hz hz0
      omega
    have ht := four_weights a X Y
    rw [hxy.seen_union hd hx hy,he,hm] at ht
    have := hh' X hx hxy.1
    have := hh' Y hy hxy.symm.1
    have := hh' _ (add_mem hx hy) hxy.add_nonzero
    have := hh' _ (sub_mem hx hy) hxy.sub_nonzero
    omega
  obtain ⟨X,hx,hx0,hxw⟩ := h₁
  obtain ⟨Y,hy,hxy,hyw⟩ : ∃ Y ∈ S, Apart F₃ X Y ∧ wt a Y = 7 := by
    by_contra! hh
    obtain ⟨Y,hy,hxy⟩ := pair_inside hd.ge hx hx0
    have hh' (Z) (hz : Z ∈ S) (ha : Apart F₃ X Z) : 8 ≤ wt a Z := by
      have := hw Z hz ha.symm.1
      have := hh Z hz ha
      omega
    have ht := four_weights a X Y
    rw [hxy.seen_union hd hx hy,he,hm] at ht
    have := hh' Y hy hxy
    have := hh' _ (add_mem hx hy) hxy.plus
    have := hh' _ (sub_mem hx hy) hxy.minus
    omega
  have r : MeetTen a b c s X Y (seen a X) (seen a Y) :=
    ⟨hu,h,hn,rfl,rfl,hxy,hxw,hyw,(hxy.seen_union hd hx hy a).trans he,hm⟩
  exact ⟨_,_,_,_,r,Submodule.eq_of_le_of_finrank_eq (sup_le (cPart_le.mpr (hl hx))
    (cPart_le.mpr (hl hy))) (r.plane.trans hp.symm)⟩

theorem TwinPencil.opposite (h : TwinPencil a b c s P S X Y D E v) :
    ∃ A B G H, MeetTen (flipList c) (flipList b) (flipList a) sᶜ A B G H ∧
      cPart A ⊔ cPart B = normal P := by
  have hf := h.left.formula.flip.cycle
  let L := perp (hull (flipList c) s)
  have he : byRows P ≤ hull (flipList c) s := by
    have hc := (hf.cycle.cycle.gives (s := s)
      ((seen_transpose a X).le.trans (h.left.onD.le.trans h.left.subD))).right_space
    have hx : Xᵀ ∈ byRows P := by
      rw [← turn_cols,turn_mem,transpose_transpose];exact h.left.sub h.left.mem
    have hr : rPart Xᵀ = P := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx) (by
      rw [rPart_dim,rank_transpose,h.left.line]
      exact h.left.min.weight_seven_dyad h.left.formula h.left.length h.left.wt7)
    rwa [hr] at hc
  have hd : finrank F₃ L = 2 := by
    have hm := dim_perp_hull (flipList c) s
    rw [flip_width,h.left.ranks.2.1] at hm
    unfold L;omega
  have hm : sᶜ.ncard = 10 := by
    have := ncard_parts s
    have := h.left.length
    have := Near.twenty_two h.left.formula
    have := h.left.twelve
    omega
  refine h.left.min.find_meet hf h.left.length (plane_normal h.left.line)
    (perp_hull_le_cols he) hd (perp_scope _ _) hm ?_
  rw [perp_cols,normal_normal,← turn_cols,flip_active,Set.inter_comm,← Set.sdiff_eq,
    h.extra]
  have := (h.left.window h.extra).many
  have := h.not_four
  omega

theorem TwinPencil.five_extra (h : TwinPencil a b c s P S X Y D E v) : v.ncard = 5 := by
  obtain ⟨A,B,G,H,r,he⟩ := h.opposite
  have hh := r.inactive_four
  rw [he,perp_cols,normal_normal,← turn_cols,flip_active] at hh
  have hv : v ⊆ sᶜ := fun _ hi => (h.extra.ge hi).2
  have hv' : sᶜ \ active a (byCols P) = sᶜ \ v := by rw [← h.extra];grind
  rw [hv'] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset hv
  have := r.ten
  have := ((h.left.window h.extra).data (by omega)).1
  have := (h.left.window h.extra).many
  have := h.not_four
  omega

omit [Fintype I] in
theorem read_contained {K : Type} [Field K] {c : I → M K} {L : Family K} (ht : t ⊆ s)
    (hw : readWidth c (perp L) s ≤ readWidth c (perp L) t) :
    hull c s ≤ L ⊔ hull c t := by
  have hh := finrank_sup_add_finrank_inf_eq L (hull c s)
  have he := finrank_sup_add_finrank_inf_eq L (hull c t)
  have hr := read_ext c L s
  have hr' := read_ext c L t
  unfold width at *
  have hl := Submodule.eq_of_le_of_finrank_le (sup_le_sup (le_refl L) (hull_mono c ht)) (by omega)
  rw [hl];exact le_sup_right

namespace MeetTen

variable (h : MeetTen a b c s X Y D E)
include h

theorem projected :
    let G := D ∩ active c (perp (byCols (cPart X)))
    G.ncard = 5 ∧ width b G = 3 ∧ 4 ≤ width c G := by
  obtain ⟨t,S,Y',D',_,r⟩ := h.twin
  let G := D ∩ active c (perp (byCols (cPart X)))
  have hh : t \ D' = G := by
    have hg : t \ D' ⊆ G := by
      exact fun _ hi => ⟨(r.union.ge hi.1).resolve_right hi.2,r.right.outside hi.2⟩
    refine Set.eq_of_subset_of_ncard_le hg ?_
    have he := Set.ncard_sdiff_add_ncard_of_subset (show G ⊆ D from Set.inter_subset_left)
    rw [show D \ G = D \ active c (perp (byCols (cPart X))) by unfold G;grind,
      h.two,h.cardD] at he
    rw [r.right.extras]
    omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (t \ D').ncard ≠ 0 by rw [r.right.extras];decide)
  have he := (r.right.missed hi).1
  have hs := (r.left.pieces hi.1).2.1
  rw [he] at hs
  have ht := (h.min.least_seven h.formula h.length r.left.wt7).cell_width h.formula
    r.left.mem (cols_sends r.left.sub) r.left.scope (hh.le.trans
      (Set.inter_subset_left.trans h.first.ge)) (by rw [r.right.extras];decide) hs.ge
  rw [r.right.ranks.2.2.2] at ht
  change G.ncard = 5 ∧ width b G = 3 ∧ 4 ≤ width c G
  rw [← hh]
  exact ⟨r.right.extras,r.right.ranks.2.2.1,ht⟩

theorem coloop (hi : i ∈ D) (hc : i ∉ active c (perp (byCols (cPart X)))) :
    width b (D \ {i}) < width b D := by
  have hd := h.flip.five
  rw [flip_width] at hd
  let G := D ∩ active c (perp (byCols (cPart X)))
  have hg : G ⊆ D \ {i} := fun _ h => ⟨h.1,fun he => hc ((Set.mem_singleton_iff.mp he) ▸ h.2)⟩
  have := width_drop b hg
  have := h.cardD
  have := Set.ncard_sdiff_singleton_add_one hi
  obtain ⟨hg',hb,_⟩ := h.projected
  unfold G at *
  omega

theorem shorten (_ht : t ⊆ D) :
    readWidth c (perp (byCols (cPart X))) (D \ t) + width b D ≤
      (D \ t).ncard + width b t := by
  obtain ⟨_,_,r⟩ := h.onD
  have he := h.formula.read_orth r.mem (cols_sends r.sub) h.first.le
    (t := t) (Set.sdiff_subset.trans h.first.ge) (le_refl _)
    (B := perp (hull b t)) (fun _ hy _ _ j hj => by rw [mem_perp_hull.mp hy j hj,zero_mul])
  have hd : width b D ≤ readWidth b (perp (hull b t)) (D \ t) + width b t :=
    dim_shortened _ _ _
  omega

theorem private_in_plane (hi : i ∈ D ∩ E) (hc : i ∉ active c (perp (byCols (cPart X)))) :
    hull c (E \ D) ≤ byCols (cPart X ⊔ cPart Y) := by
  let t := (D ∩ E) \ {i}
  have htD : t ⊆ D := Set.sdiff_subset.trans Set.inter_subset_left
  have htE : t ⊆ E := Set.sdiff_subset.trans Set.inter_subset_right
  have ht : t.ncard = 3 := by
    have := Set.ncard_sdiff_singleton_add_one hi
    have := h.shared
    unfold t;omega
  have hb : width b t ≤ 2 := by
    have he := ThreeCovers.submod b (D \ {i}) (D ∩ E)
    rw [show D \ {i} ∪ (D ∩ E) = D by grind] at he
    have hl := finrank_mono (show hull b t ≤ hull b (D \ {i}) ⊓ hull b (D ∩ E) from
      le_inf (hull_mono b (by unfold t;grind)) (hull_mono b Set.sdiff_subset))
    have := h.coloop hi.1 hc
    have hh := h.flip.dims.2
    rw [flip_width] at hh
    change width b t ≤ _ at hl
    omega
  have hui : i ∈ E \ t := ⟨hi.2,fun hh => hh.2 rfl⟩
  have hz : c i ≠ 0 :=
    (h.min.least_seven h.formula h.length (X := X) (by rw [wt,h.first,h.cardD])).last_nonzero
      h.formula ((active_line a X).ge (h.first.ge hi.1))
  rw [inactive,perp_perp] at hc
  have hv : 1 ≤ readWidth c (perp (byCols (cPart Y))) {i} := by
    by_contra! hsmall
    have hmiss := (read_zero _ _ _).mp (Nat.lt_one_iff.mp hsmall) (Set.mem_singleton i)
    rw [Set.mem_compl_iff,inactive,perp_perp] at hmiss
    exact hz (Submodule.disjoint_def.mp h.disjoint _ hc hmiss)
  have he := h.swap.shorten htE
  have hf := h.swap.flip.five
  rw [flip_width] at hf
  have := Set.ncard_sdiff_add_ncard_of_subset htE
  have := h.cardE
  have hh := read_contained (Set.singleton_subset_iff.mpr hui)
    (show readWidth c (perp (byCols (cPart Y))) (E \ t) ≤
      readWidth c (perp (byCols (cPart Y))) {i} by omega)
  rw [cols_sup]
  apply le_trans (hull_mono c (show E \ D ⊆ E \ t from Set.sdiff_subset_sdiff_right htD))
  exact hh.trans (sup_le le_sup_right ((hull_le.mpr (by rintro _ rfl;exact hc) :
    hull c {i} ≤ byCols (cPart X)).trans le_sup_left))

theorem true_used (hm : 5 ≤ (s ∩ active c (perp (byCols (cPart X ⊔ cPart Y)))).ncard)
    (hj : j ∈ s) (hc : c j ∈ byCols (cPart X)) : j ∈ D := by
  by_contra hn
  have hjE := (h.union.ge hj).resolve_left hn
  have hj' : j ∈ active c (perp (byCols (cPart Y))) := by
    by_contra hmiss
    rw [inactive,perp_perp] at hmiss
    have hz := Submodule.disjoint_def.mp h.disjoint _ hc hmiss
    exact (h.min.least_seven h.formula h.length (X := Y) (by rw [wt,h.second,h.cardE])).last_nonzero
      h.formula ((active_line a Y).ge (h.second.ge hjE)) hz
  have hs : hull c (D ∩ E) = hull c D ⊓ hull c E := by
    have hd := ThreeCovers.submod c D E
    rw [h.union,h.five,h.swap.five,h.dims.1] at hd
    exact Submodule.eq_of_le_of_finrank_le
      (le_inf (hull_mono c Set.inter_subset_left) (hull_mono c Set.inter_subset_right))
      (show finrank F₃ (hull c D ⊓ hull c E : Family F₃) ≤ width c (D ∩ E) by rw [h.dims.2];omega)
  have hc' : c j ∈ hull c (D ∩ E) := hs.ge ⟨h.lives hc,mem_hull c hjE⟩
  let G := E ∩ active c (perp (byCols (cPart Y)))
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ E ∩ D, i ∉ active c (perp (byCols (cPart Y))) := by
    by_contra! hno
    have he : insert j (D ∩ E) = G := by
      refine Set.eq_of_subset_of_ncard_le (Set.insert_subset (show j ∈ G from ⟨hjE,hj'⟩)
        (fun k hk => ⟨hk.2,hno k ⟨hk.2,hk.1⟩⟩)) ?_
      rw [Set.ncard_insert_of_notMem (fun he => hn he.1),h.shared]
      exact h.swap.projected.1.le
    have hh : hull c G ≤ hull c (D ∩ E) := by
      rw [← he]
      refine hull_le.mpr ?_
      rintro k (rfl|hk)
      · exact hc'
      exact mem_hull c hk
    have h₁ : width c G ≤ width c (D ∩ E) := finrank_mono hh
    have h₂ : 4 ≤ width c G := h.swap.projected.2.2
    rw [h.dims.2] at h₁
    omega
  have ht := h.swap.private_in_plane hi hi'
  rw [sup_comm] at ht
  let F := byCols (cPart X ⊔ cPart Y)
  have hu : insert j (s ∩ active c (perp F)) ⊆ G := by
    refine Set.insert_subset ⟨hjE,hj'⟩ ?_
    rintro k ⟨hk,hk'⟩
    refine ⟨?_,active_mono _ (perp_anti (cols_sub le_sup_right)) hk'⟩
    by_contra he
    have hh := ht (mem_hull c (show k ∈ D \ E from ⟨(h.union.ge hk).resolve_right he,he⟩))
    exact (inactive.mpr (by rw [perp_perp];exact hh)) hk'
  have hv : j ∉ s ∩ active c (perp F) := by
    rintro ⟨_,hj⟩
    exact (inactive.mpr (by rw [perp_perp];exact cols_sub le_sup_left hc)) hj
  have hh := Set.ncard_mono hu
  rw [Set.ncard_insert_of_notMem hv,show G.ncard = 5 from h.swap.projected.1] at hh
  unfold F at *
  omega

end MeetTen

end

variable {D E G H v w : Set I}

def marks (c : I → M F₃) (w : Set I) (P : Lines F₃) :=
  w \ active c (perp (byCols P))

structure MarkedSeven (a b c : I → M F₃) (v w : Set I) (X : M F₃) : Prop where
  min : Uniform I 7
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  seven : wt a X = 7
  scope : seen a X ⊆ v ∪ w
  marked : (marks c w (cPart X)).ncard = 2
  used : marks c w (cPart X) ⊆ seen a X

theorem MeetTen.marked (h : MeetTen a b c s X Y D E)
    (hu : s ∩ active c (perp (byCols (cPart X ⊔ cPart Y))) = v)
    (hw : w = s \ v) (hv : v.ncard = 5) : MarkedSeven a b c v w X := by
  have he : marks c w (cPart X) = D \ active c (perp (byCols (cPart X))) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro i ⟨hi,hi'⟩
      have hi'' := (hw.le hi).1
      rw [inactive,perp_perp] at hi'
      exact ⟨h.true_used (by rw [hu,hv]) hi'' hi',by rwa [inactive,perp_perp]⟩
    rintro i ⟨hi,hi'⟩
    refine ⟨hw.ge ⟨h.left_to hi,fun hn => hi' ?_⟩,hi'⟩
    exact active_mono _ (perp_anti (cols_sub le_sup_left)) (hu.ge hn).2
  refine ⟨h.min,h.formula,h.length,by rw [wt,h.first,h.cardD],?_,by rw [he,h.two],?_⟩
  · rw [h.first,hw];exact h.left_to.trans (by grind)
  rw [h.first,he]
  exact Set.sdiff_subset

namespace MarkedSeven

theorem line (h : MarkedSeven a b c v w X) : finrank F₃ (cPart X) = 1 :=
  (cPart_dim _).trans (h.min.weight_seven_dyad h.formula h.length h.seven)

theorem disjoint (h : MarkedSeven a b c v w X) (r : MarkedSeven a b c t w Y)
    (hne : cPart X ≠ cPart Y) :
    Disjoint (marks c w (cPart X)) (marks c w (cPart Y)) := by
  refine Set.disjoint_left.mpr ?_
  intro i hi hj
  have hn := (h.min.least_seven h.formula h.length h.seven).last_nonzero h.formula
    ((active_line _ _).ge (h.used hi))
  have he (P : Lines F₃) (hp : finrank F₃ P = 1) (hi : i ∈ marks c w P) : cPart (c i) = P := by
    have hh := hi.2
    rw [inactive,perp_perp] at hh
    exact Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hh)
      (by rw [hp,cPart_dim];exact rank_nonzero hn)
  exact hne ((he _ h.line hi).symm.trans (he _ r.line hj))

theorem different (h : MarkedSeven a b c v w X) (r : MarkedSeven a b c t w Y)
    (hw : w.ncard = 5) (hd : Disjoint v t)
    (hi : i ∈ seen a X) (hj : i ∈ seen a Y) (hi' : i ∉ marks c w (cPart X)) :
    cPart X ≠ cPart Y := by
  have hv : seen a X ∩ seen a Y ⊆ w := by
    rintro k ⟨hk,hk'⟩
    exact by_contra fun hn => Set.disjoint_left.mp hd ((h.scope hk).resolve_right hn)
      ((r.scope hk').resolve_right hn)
  have hX : (seen a X).ncard = 7 := h.seven
  have hY : (seen a Y).ncard = 7 := r.seven
  obtain ⟨k,hk,hk'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (seen a X ∩ seen a Y).ncard < (seen a X).ncard from (Set.ncard_mono hv).trans_lt (by omega))
  have hy0 : Y ≠ 0 := by intro h0;simp [seen,h0] at hY
  have ha := apart_by_index hy0 hk (fun hh => hk' ⟨hk,hh⟩)
  intro he
  have hh : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byCols (cPart X) := by
    refine sup_le ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl)) ?_
    rw [he]
    exact (span_singleton_le_iff_mem _ _).mpr (cPart_le.mp le_rfl)
  have hl := h.min.pencil12_cols h.formula h.length h.line hh ha.dim
    (union_two_seen ha ha.dim (mem_sup_left (mem_span_singleton_self X))
      (mem_sup_right (mem_span_singleton_self Y)))
  have ht := Set.ncard_mono (Set.insert_subset (show i ∈ seen a X ∩ seen a Y from ⟨hi,hj⟩)
    (Set.subset_inter h.used (by rw [he];exact r.used)))
  rw [Set.ncard_insert_of_notMem hi',h.marked] at ht
  have := Set.ncard_union_add_ncard_inter (seen a X) (seen a Y)
  omega

end MarkedSeven

def MarkPair (a b c : I → M F₃) (v w : Set I) :=
  ∃ X Y, MarkedSeven a b c v w X ∧ MarkedSeven a b c v w Y ∧
    cPart X ≠ cPart Y ∧ w ⊆ seen a X ∪ seen a Y

theorem MeetTen.mark_pair (h : MeetTen a b c s X Y D E)
    (hu : s ∩ active c (perp (byCols (cPart X ⊔ cPart Y))) = v)
    (hw : w = s \ v) (hv : v.ncard = 5) : MarkPair a b c v w := by
  refine ⟨X,Y,h.marked hu hw hv,h.swap.marked (by rw [sup_comm,hu]) hw hv,?_,?_⟩
  · intro hn
    have := h.plane
    rw [← hn,sup_idem,h.line] at this
    contradiction
  rw [h.first,h.second,h.union,hw]
  exact Set.sdiff_subset

theorem MarkPair.at_point (h : MarkPair a b c v w) (hi : i ∈ w) :
    ∃ X, MarkedSeven a b c v w X ∧ i ∈ seen a X := by
  obtain ⟨X,Y,hx,hy,_,he⟩ := h
  exact (he hi).elim (fun h => ⟨_,hx,h⟩) (fun h => ⟨_,hy,h⟩)

theorem MarkedSeven.two_lines (h : MarkedSeven a b c v w X) (r : MarkedSeven a b c t w Y)
    (u' : MarkedSeven a b c u w Z) (hw : w.ncard = 5) (hne : cPart X ≠ cPart Y) :
    cPart Z = cPart X ∨ cPart Z = cPart Y := by
  by_contra! hh
  have he : (marks c w (cPart X) ∪ marks c w (cPart Y)) ∪ marks c w (cPart Z) ⊆ w :=
    Set.union_subset (Set.union_subset Set.sdiff_subset Set.sdiff_subset) Set.sdiff_subset
  have := Set.ncard_mono he
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
    ⟨(u'.disjoint h hh.1).symm,(u'.disjoint r hh.2).symm⟩),
    Set.ncard_union_eq (h.disjoint r hne),h.marked,r.marked,u'.marked,hw] at this
  omega

theorem MarkPair.no_three (h : MarkPair a b c v w) (r : MarkPair a b c t w)
    (p : MarkPair a b c u w) (hw : w.ncard = 5) (hvt : Disjoint v t)
    (hvu : Disjoint v u) (htu : Disjoint t u) : False := by
  obtain ⟨A,B,hA,hB,hab,_⟩ := (show MarkPair a b c v w from h)
  obtain ⟨i,hi,hi'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show (marks c w (cPart A) ∪ marks c w (cPart B)).ncard < w.ncard by
      rw [Set.ncard_union_eq (hA.disjoint hB hab),hA.marked,hB.marked,hw];decide)
  have he {g W} (hW : MarkedSeven a b c g w W) : i ∉ marks c w (cPart W) := by
    rcases hA.two_lines hB hW hw hab with hn|hn
    · rw [hn];exact fun h => hi' (.inl h)
    rw [hn];exact fun h => hi' (.inr h)
  obtain ⟨X,hx,hxi⟩ := h.at_point hi
  obtain ⟨Y,hy,hyi⟩ := r.at_point hi
  obtain ⟨Z,hz,hzi⟩ := p.at_point hi
  have hxy := hx.different hy hw hvt hxi hyi (he hx)
  rcases hx.two_lines hy hz hw hxy with hh|hh
  · exact hx.different hz hw hvu hxi hzi (he hx) hh.symm
  exact hy.different hz hw htu hyi hzi (he hy) hh.symm

theorem Uniform.pair_point (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hs : active a (byCols P) = s) (hm : s.ncard = 17)
    (hv : v ⊆ s) (hv' : v.ncard = 5)
    (hl : T ≤ byCols P) (hd : finrank F₃ T = 2)
    (ha : active a T ⊆ s \ v) : MarkPair (flipList c) (flipList b) (flipList a) v sᶜ := by
  let t := s \ v
  have ht : t.ncard = 12 := by
    have := Set.ncard_sdiff_add_ncard_of_subset hv
    unfold t;omega
  have hh : active a T = t := Set.eq_of_subset_of_ncard_le ha
    (ht.le.trans (hu.pencil12_cols h hn hp hl hd (.refl _)))
  have r : WideRay a b c t P T := ⟨hu,h,hn,hp,hl,hd,hh,ht.le⟩
  have hw : width c t = 7 := by
    have := hu.varying8 h hn hp hl hd ha
    obtain ⟨_,_,he,hf,_,hg⟩ := r.data
    change 8 ≤ width b t at this
    omega
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := T) (by omega)
  have he : byRows P ≤ hull (flipList c) t := by
    have hc := (h.flip.gives (s := t) ((seen_transpose a X).le.trans
      ((seen_active _ hx).trans hh.le))).right_space
    have hx' : Xᵀ ∈ byRows P := by
      rw [← turn_cols,turn_mem,transpose_transpose];exact hl hx
    have hr : rPart Xᵀ = P := Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr hx') (by
      rw [rPart_dim,rank_transpose,hp];exact pure_cols hp hl _ hx hx0)
    rwa [hr] at hc
  have hd' : finrank F₃ (perp (hull (flipList c) t)) = 2 := by
    have hc := dim_perp_hull (flipList c) t
    rw [flip_width,hw] at hc
    omega
  have hm' : tᶜ.ncard = 10 := by
    have := ncard_parts t
    have := Near.twenty_two h
    omega
  have hf : tᶜ ∩ active (flipList a) (perp (byCols (normal P))) = v := by
    rw [perp_cols,normal_normal,← turn_cols,flip_active,hs]
    unfold t;grind
  obtain ⟨A,B,G,H,p,he⟩ := hu.find_meet h.flip.cycle hn (plane_normal hp)
    (perp_hull_le_cols he) hd' (perp_scope _ _) hm' (by rw [hf,hv'])
  exact p.mark_pair (by rw [he,hf]) (by unfold t;grind) hv'

namespace TwinPencil

theorem point (h : TwinPencil a b c s P S X Y D E v) (hz : Z ∈ byCols P)
    (hi : i ∈ s \ D) (hzi : i ∈ seen a Z) : s \ D ⊆ seen a Z := by
  have r := h.left.window h.extra
  let w := Dᶜ ∩ seen a Z
  have he : seen (maskList (flipList a) Dᶜ) Zᵀ = w := by rw [mask_seen,seen_transpose]
  have hz' : Zᵀ ∈ byRows (normal (normal P)) := by
    rw [normal_normal,← turn_cols,turn_mem,transpose_transpose];exact hz
  have hiw : i ∈ w := ⟨hi.2,hzi⟩
  suffices hh : s \ D ⊆ w from hh.trans Set.inter_subset_right
  by_cases hv : (w ∩ v).Nonempty
  · obtain ⟨k,hk,hk'⟩ := hv
    obtain ⟨hv',hw⟩ := r.cover hz' he hk hk'
    exact Set.subset_union_left.trans (r.complete h.five_extra hz' he hv' hw ⟨i,hiw,hi⟩).ge
  have ht : w ⊆ s \ D := by
    rintro k ⟨hk,hk'⟩
    exact ⟨by_contra fun hn => hv ⟨k,⟨hk,hk'⟩,h.extra.le ⟨seen_active a hz hk',hn⟩⟩,hk⟩
  exact (Set.eq_of_subset_of_ncard_le ht
    (h.left.extras.le.trans (r.length5 hz' he ⟨i,hiw⟩))).ge

theorem size (h : TwinPencil a b c s P S X Y D E v) : (active a (byCols P)).ncard = 17 := by
  have ha := Set.ncard_sdiff_add_ncard_of_subset (show s ⊆ active a (byCols P) from
    h.left.scope.ge.trans (active_mono _ h.left.sub))
  rw [h.left.twelve,h.extra,h.five_extra] at ha
  exact ha.symm

theorem pair (h : TwinPencil a b c s P S X Y D E v) :
    MarkPair (flipList c) (flipList b) (flipList a) (s \ D) (active a (byCols P))ᶜ := by
  have hs := h.left.scope.ge.trans (active_mono _ h.left.sub)
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (s \ D).ncard ≠ 0 by rw [h.left.extras];decide)
  refine h.left.min.pair_point h.left.formula h.left.length h.left.line rfl h.size
    (Set.sdiff_subset.trans hs) h.left.extras (cut_le (a := a) (i := i)) ?_ ?_
  · have hh := dim_cut a _ (hs hi.1)
    rw [cols_dim,h.left.line] at hh
    unfold cut;omega
  rintro k ⟨Z,hz,hk⟩
  exact ⟨seen_active _ hz.1 hk, fun hk' => h.point hz.1 hk' hk hi hz.2⟩

theorem impossible (h : TwinPencil a b c s P S X Y D E v) : False := by
  have he := h.extra
  have hU := h.union
  have hv := h.left.min.pair_point h.left.formula h.left.length h.left.line rfl h.size
    (h.extra.ge.trans Set.sdiff_subset) h.five_extra h.left.sub h.left.dim
    (by rw [h.left.scope];have := h.left.scope.ge.trans (active_mono _ h.left.sub);grind)
  apply hv.no_three h.pair h.swap.pair
  · have := ncard_parts (active a (byCols P))
    have := h.size
    have := h.left.length
    have := Near.twenty_two h.left.formula
    omega
  all_goals rw [Set.disjoint_left]; grind

end TwinPencil

theorem Uniform.exclude_seven (hu : Uniform I 7) (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (X : M F₃) : wt a X ≠ 7 := by
  intro he
  obtain ⟨_,_,r⟩ := hu.on_seven h hn (X := X) rfl he
  rcases r.choose with ⟨_,_,_,p⟩ | ⟨_,_,_,_,_,p⟩
  · exact p.impossible
  exact p.impossible

end

end Lemmata.MatmulRank23.Ternary
