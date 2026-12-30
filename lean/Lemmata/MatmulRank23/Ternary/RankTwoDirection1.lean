module

public import Lemmata.MatmulRank23.Ternary.PrivatePencil2

/-!
# Producing a direction of rank two (1 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {X Y Z : M F₃}
    {S T H : Family F₃} {P Q L : Lines F₃} {p x z q y r : V F₃}
    {s t w u v D E F G : Set I} {i j k l e : I}

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyEdge

variable (h : FyEdge a b c s P p q t)
include h

theorem basis_row : ∃ m ∈ normal P, Apart F₃ q m := by
  obtain ⟨m,hm,ho⟩ := outside (A := normal P) (B := F₃ ∙ q) (by
    rw [plane_normal h.line,finrank_span_singleton h.q0];decide)
  exact ⟨m,hm,h.q0,ho⟩

theorem storage : byRows (F₃ ∙ q) ≤ hull a sᶜ := h.true_a.trans (hull_mono _ h.confines)

theorem physical_width : width a sᶜ + 1 = sᶜ.ncard := by
  rcases h.lengths with h16 | h17
  · rw [(h.full_six h16.1).1,h16.2]
  rw [h.five_only h17.1,h.widths.1,h.five]

theorem carrier :
    ∃ R : Lines F₃, finrank F₃ R + 4 ≤ sᶜ.ncard ∧
      ∀ Q : Lines F₃, finrank F₃ Q = 1 → ¬ Q ≤ R →
        finrank F₃ ↥(byCols Q ⊓ hull a sᶜ) ≤ 1 := by
  obtain ⟨m,hm,ha⟩ := h.basis_row
  let R := (hull a sᶜ).comap (rowFan m)
  have he : byRows (F₃ ∙ q) ⊓ R.map (rowFan m) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨hv,x,_,rfl⟩
    by_cases h0 : x = 0
    · simp [h0]
    rw [rowFan_apply] at hv;exact (ha.2 ((dy_rows_iff h0).mp hv)).elim
  have hi : Function.Injective (rowFan m) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    exact fun x hx => by_contra (fun hn => dy_ne hn ha.ne ((rowFan_apply _ _).symm.trans hx))
  refine ⟨R,?_,?_⟩
  · have hh := finrank_sup_add_finrank_inf_eq (byRows (F₃ ∙ q)) (R.map (rowFan m))
    rw [he,finrank_bot,dim_inj _ _ hi,rows_dim,finrank_span_singleton h.q0] at hh
    have := finrank_mono (sup_le h.storage (map_comap_le (rowFan m) (hull a sᶜ)))
    rw [← width] at this
    have := h.physical_width;unfold R at *;omega
  intro Q hQ ho
  obtain ⟨x,hx,rfl⟩ := axis hQ
  have hl : byCols (fyPt x) ⊓ hull a sᶜ ≤ rectangle (F₃ ∙ x) (F₃ ∙ q) := by
    refine le_inf inf_le_left ?_
    rintro Z ⟨hz,hZ⟩
    have hh : Z ∈ byCols (F₃ ∙ x) := hz
    rw [← fan_image] at hh
    obtain ⟨y,rfl⟩ := hh
    refine dy_rows ?_ x
    by_contra hn
    have hp : Apart F₃ q y := ⟨h.q0,hn⟩
    have hu := hp.basis (plane_normal h.line) h.row ((dy_rows_iff hx).mp (h.physical hZ))
    have ht : normal P ≤ (hull a sᶜ).comap (fan x) := by
      rw [← hu]
      exact sup_le ((span_singleton_le_iff_mem _ _).mpr (rows_ray.mp h.storage x))
        ((span_singleton_le_iff_mem _ _).mpr hZ)
    exact ho ((span_singleton_le_iff_mem _ _).mpr (show x ∈ R by rw [show R = (hull a sᶜ).comap (rowFan m) from rfl, mem_comap,rowFan_apply];exact ht hm))
  exact (finrank_mono hl).trans (by
    rw [ray_rectangle _ hx,dim_inj _ _ (dy_inj hx),finrank_span_singleton h.q0])

theorem short (hQ : finrank F₃ Q = 1) (hq : finrank F₃ ↥(byCols Q ⊓ hull a sᶜ) ≤ 1)
    (hy : Y ∈ byCols Q) (hy0 : Y ≠ 0) (hn : (seen b Y ∩ s).ncard ≤ 2) :
    Y.rank = 1 ∧ wt b Y = 5 ∧ (seen b Y ∩ sᶜ).ncard = 3 ∧ width a (seen b Y ∩ sᶜ) ≤ 2 := by
  have hr : Y.rank = 1 := by
    have := rank_nonzero hy0;have := rank_le_cols hy;omega
  have he : FiveRay b c a (active b (byCols Q)) Q :=
    ⟨⟨h.formula.cycle,hQ,rfl⟩,h.caps,h.min,h.length⟩
  have hv := (he.data hy hy0).2.2.2
  have ha := h.formula.cycle.factor_rank Y
  have hl := (h.formula.cycle.gives (Set.Subset.refl (seen b Y))).left_space
  rw [Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hy) ((cPart_dim _).trans (hr.trans hQ.symm))] at hl
  have hu := hull_mono a (Set.inter_subset_left (s := seen b Y) (t := sᶜ))
  have hd := hull_mono a (Set.inter_subset_right (s := seen b Y) (t := sᶜ))
  have hm := finrank_sup_add_finrank_inf_eq (byCols Q) (hull a (seen b Y ∩ sᶜ))
  rw [cols_dim,hQ,←width] at hm
  have := finrank_mono (sup_le hl hu)
  have := (finrank_mono (inf_le_inf_left (byCols Q) hd)).trans hq
  have hh := Set.ncard_union_le (seen b Y ∩ s) (seen b Y ∩ sᶜ)
  rw [Set.inter_union_compl] at hh
  have := width_drop a (Set.inter_subset_right (s := seen b Y) (t := sᶜ))
  have := h.lengths;have := h.physical_width
  have := Set.ncard_mono (Set.inter_subset_right (s := seen b Y) (t := sᶜ))
  unfold wt width at *;omega

theorem clash (hy : Y.rank = 1) (hz : Z.rank = 1) (ha : Apart F₃ Y Z)
    (hw : wt b Y = 5) (hv : wt b Z = 5)
    (hu : (seen b Y ∩ sᶜ).ncard = 3) (hu' : width a (seen b Y ∩ sᶜ) ≤ 2)
    (ht : (seen b Z ∩ sᶜ).ncard = 3) (ht' : width a (seen b Z ∩ sᶜ) ≤ 2) : False := by
  let D := seen b Y ∩ sᶜ
  let E := seen b Z ∩ sᶜ
  have hl : D ∪ E ⊆ sᶜ := Set.union_subset Set.inter_subset_right Set.inter_subset_right
  have := width_drop a hl
  have := h.physical_width
  have hh := finrank_sup_add_finrank_inf_eq (hull a D) (hull a E)
  rw [← hull_union_eq,←width,←width,←width] at hh
  have := Set.ncard_union_add_ncard_inter D E
  have hm := Set.ncard_mono (show D ∩ E ⊆ seen b Y ∩ seen b Z from fun _ hi => ⟨hi.1.1,hi.2.1⟩)
  have hn := Set.ncard_union_add_ncard_inter (seen b Y) (seen b Z)
  have hh' := h.caps.union_five h.formula.cycle h.length ha hy hz hw hv
  have hi : 1 ≤ finrank F₃ ↥(hull a D ⊓ hull a E) := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (D ∩ E).ncard ≠ 0 by
      unfold D E at *;unfold wt at *;omega)
    have h1 := finrank_mono (show F₃ ∙ (a i) ≤ hull a D ⊓ hull a E from
      (span_singleton_le_iff_mem _ _).mpr ⟨mem_hull a hi.1,mem_hull a hi.2⟩)
    rwa [finrank_span_singleton (h.formula.live22 h.length _)] at h1
  unfold D E at *;unfold wt at *;omega

end FyEdge

namespace FyChart

variable (h : FyChart a b c s P p q t γ)

def brief (Q : Lines F₃) : Prop :=
  finrank F₃ Q = 1 ∧ ∃ Y ∈ byCols Q, Y ≠ 0 ∧ (seen b Y ∩ h.grid.s).ncard ≤ 2

theorem brief_of (hg : G ⊆ h.grid.g Q) (hh : G.ncard ≤ 2) (hd : 1 ≤ fyDim b s G) :
    h.brief Q := by
  obtain ⟨Y,hy,h0⟩ := nonzero_of_dim hd
  have he : finrank F₃ Q = 1 := by
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show G.ncard ≠ 0 by
      intro hz
      have := (h.costs (hg.trans (h.grid.g_in Q))).1
      omega)
    exact h.grid.g_one (hg hi)
  have ht := h.band_scope (L := Q) (G := G) (by rwa [← h.grid.g_band he])
  refine ⟨he,Y,ht hy,h0,(Set.ncard_mono ?_).trans hh⟩
  intro i hi
  exact (focus_scope _ _ _ (seen_active b hy hi.1)).resolve_left (by exact fun hn => hn hi.2)

theorem sparse (hr : ∀ Q ∈ ρ, h.brief Q) :
    ∃ R : Lines F₃, finrank F₃ R + 4 ≤ sᶜ.ncard ∧ (ρ \ lanes R).ncard ≤ 1 := by
  obtain ⟨R,hd,he⟩ := h.carrier
  refine ⟨R,hd,Set.ncard_le_one_iff_subsingleton.mpr ?_⟩
  intro Q hQ L hL
  obtain ⟨hq,Y,hy,hy0,hy'⟩ := hr Q hQ.1
  obtain ⟨hl,Z,hz,hz0,hz'⟩ := hr L hL.1
  obtain ⟨hry,hw,hu,hu'⟩ := h.short hq (he _ hq (fun hn => hQ.2 ⟨hq,hn⟩)) hy hy0 hy'
  obtain ⟨hrz,hv,ht,ht'⟩ := h.short hl (he _ hl (fun hn => hL.2 ⟨hl,hn⟩)) hz hz0 hz'
  by_contra hn
  refine h.clash hry hrz ⟨hy0,?_⟩ hw hv hu hu' ht ht'
  intro ha
  have hh : Z ∈ byCols Q := (span_singleton_le_iff_mem _ _).mpr hy ha
  exact hn ((Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hh)
    ((cPart_dim _).trans (hrz.trans hq.symm))).symm.trans
      (Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hz) ((cPart_dim _).trans (hrz.trans hl.symm))))

theorem few_short (h17 : s.ncard = 17) (hr : ∀ Q ∈ ρ, h.brief Q) : ρ.ncard ≤ 2 := by
  obtain ⟨R,hd,he⟩ := h.sparse hr
  have hL : finrank F₃ R ≤ 1 := by have := h.lengths;omega
  have hl := count_lanes R
  interval_cases finrank F₃ R <;>
    have h1 := Set.ncard_sdiff_add_ncard ρ (lanes R) <;>
    have h2 := Set.ncard_mono (Set.subset_union_left (s := ρ) (t := lanes R)) <;> omega

theorem few_pairs (h16 : s.ncard = 16) (hr : ∀ Q ∈ ρ, h.brief Q ∧ h.grid.m Q = 2) :
    ρ.ncard ≤ 4 := by
  obtain ⟨R,hd,he⟩ := h.sparse (ρ := ρ) (fun _ hi => (hr _ hi).1)
  obtain ⟨L,hl,hrl⟩ := AtCaps.in_plane (P := R) (by have := h.lengths;omega)
  have ht : (ρ \ lanes L).ncard ≤ 1 := le_trans (Set.ncard_mono
    (Set.sdiff_subset_sdiff_right (show lanes R ⊆ lanes L from
      fun _ hi => ⟨hi.1,hi.2.trans hrl⟩))) he
  have h4 := four hl
  have := Set.ncard_sdiff_add_ncard ρ (lanes L)
  have := Set.ncard_mono (Set.subset_union_left (s := ρ) (t := lanes L))
  have := Set.ncard_union_add_ncard_inter ρ (lanes L)
  by_contra! h5
  have hh : ρ ∩ lanes L = lanes L := Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
  have hy : (h.grid.band L).ncard = 8 := by
    rw [← h.grid.marks_here,h.grid.tally]
    rw [total_eq (g' := fun _ => 2) (fun _ hi => (hr _ (hh.ge hi).1).2),total_const,h4]
  have hu := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band L ⊆ s from h.grid.band_in _)
  have := h.band_values hl
  omega

end FyChart

end

namespace FyArray

def fee (ρ : Set (Lines F₃)) (Q : Lines F₃) : ℕ := if Q ∈ ρ then 1 else 0

theorem fee_total {ρ σ : Set (Lines F₃)} (hs : ρ ⊆ σ) :
    total σ (fee ρ) = ρ.ncard := by
  have hh : σ.toFinset.filter (fun Q => Q ∈ ρ) = ρ.toFinset := by
    ext Q;simp only [Finset.mem_filter,Set.mem_toFinset]
    exact ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
  unfold total fee;rw [sum_boole,hh,Nat.cast_id,Set.toFinset_card,Set.fintypeCard_eq_ncard]

end FyArray

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyChart

variable (h : FyChart a b c s P p q t γ)

def partners : Set (Lines F₃) :=
  {Q ∈ h.grid.points | 0 < h.grid.p Q ∧ sᶜ.ncard + h.grid.m Q = 9}

def doubles : Set (Lines F₃) :=
  {Q ∈ h.grid.points | h.grid.p Q = 2}

theorem one_partner (h16 : s.ncard = 16) : h.partners.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  rintro Q ⟨hq,hp,hm⟩ R ⟨hr,hp',hm'⟩
  by_contra hn
  have := h.lengths
  unfold FyArray.m at *
  exact (h.spot hq).single_nine (h.spot hr) h16 (h.grid.g_disj hn)
    (by omega) (by omega) (by rw [h.c_dim hq];omega) (by rw [h.c_dim hr];omega)

theorem upper_pair (hQ : Q ∈ h.grid.points) (hR : R ∈ h.grid.points) (hne : Q ≠ R) :
    h.grid.m Q + h.grid.m R + 5 ≤ s.ncard := by
  have hl := join_dim (h.grid.point_dim hQ) (h.grid.point_dim hR) hne
  have hh : h.grid.g Q ∪ h.grid.g R ⊆ h.grid.band (Q ⊔ R) := Set.union_subset
    (fun _ hi => ⟨hi.1,mem_sup_left (h.grid.g_le hi)⟩)
    (fun _ hi => ⟨hi.1,mem_sup_right (h.grid.g_le hi)⟩)
  have := Set.ncard_mono hh
  rw [Set.ncard_union_eq (h.grid.g_disj hne)] at this
  have := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band (Q ⊔ R) ⊆ s from h.grid.band_in _)
  have := h.band_values hl
  unfold FyArray.m;omega

theorem one_double : h.doubles.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  rintro Q ⟨hq,hp⟩ R ⟨hr,hp'⟩
  by_contra hn
  have := h.upper_pair hq hr hn
  have := h.spot_c hq;have := h.spot_c hr;have := h.lengths;omega

theorem not_five (hu : h.partners.ncard ≤ 1) : 6 ≤ h.grid.k := by
  by_contra! h5
  have hh := h.grid.minimal (by rw [h.five_r];omega)
  have ht := h.grid.r_exact (fun Q _ => (hh Q).1)
  have he (Q) (hq : Q ∈ h.grid.points) :
      4 * h.grid.a Q ≤ h.grid.m Q + fee h.partners Q + (sᶜ.ncard - 4) * fee h.doubles Q := by
    have := (hh Q).1;have := h.spot_c hq;have := h.lengths;have := h.local_stats hq
    unfold fee partners doubles
    simp only [Set.mem_ofPred, hq,true_and]
    split_ifs <;> omega
  have hd := total_le he
  rw [total_mul,total_add,total_add,total_mul,
    fee_total (show h.partners ⊆ h.grid.points from fun _ hi => hi.1),
    fee_total (show h.doubles ⊆ h.grid.points from fun _ hi => hi.1),← ht,h.five_r] at hd
  have hp := h.grid.population
  change _ + _ = s.ncard at hp
  have := h.one_double;rcases h.lengths with h16 | h17
  · rw [h16.2] at hd;omega
  rw [h17.2] at hd;omega

include h in
theorem triple_short (hd : 3 ≤ fyDim b s G) : 12 ≤ sᶜ.ncard + G.ncard :=
  (h.caps.any_twelve h.formula.cycle h.min h.length hd (focus_scope _ _ _)).trans
    (Set.ncard_union_le _ _)

theorem slice_bound {n : ℕ} (hg : G ⊆ s) (hn : n ≤ G.ncard) :
    (n + h.grid.k + 8 ≤ s.ncard + h.grid.d G ∨ 9 ≤ sᶜ.ncard + n) ∧
    (n + h.grid.k + 7 ≤ s.ncard + h.grid.d G ∨ 12 ≤ sᶜ.ncard + n) := by
  obtain ⟨D,hd,hm⟩ := Set.exists_subset_card_eq hn
  have := h.two_short (G := D);have := h.triple_short (G := D)
  have := (h.costs (hd.trans hg)).2.1;have := h.grid.dmono hd
  omega

theorem off_bound :
    (s.ncard = 16 → h.grid.k = 7 → h.grid.off.ncard ≤ 1) ∧
    (s.ncard = 16 → h.grid.k = 6 → h.grid.off.ncard ≤ 3) ∧
    (s.ncard = 17 → h.grid.k = 8 → h.grid.off.ncard ≤ 1) ∧
    (s.ncard = 17 → h.grid.k = 7 → h.grid.off.ncard ≤ 2) := by
  have hh (n : ℕ) := h.slice_bound (n := n) (G := h.grid.off) Set.sdiff_subset
  have h2 := hh (n := 2);have h3 := hh (n := 3);have h4 := hh (n := 4)
  rw [h.grid.d_off] at h2 h3 h4
  have := h.lengths;omega

theorem mark_off (hr : ρ ⊆ h.grid.points) :
    h.grid.marks ρ ∪ h.grid.off ⊆ s ∧
    (h.grid.marks ρ ∪ h.grid.off).ncard = total ρ h.grid.m + h.grid.off.ncard ∧
    h.grid.d (h.grid.marks ρ ∪ h.grid.off) ≤ total ρ h.grid.a := by
  have hd : Disjoint (h.grid.marks ρ) h.grid.off :=
    Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.grid.marks_le hr hi)
  have he := h.grid.dadd (h.grid.marks ρ) h.grid.off
  rw [h.grid.d_off,Nat.add_zero] at he
  exact ⟨Set.union_subset (h.grid.marks_in _) Set.sdiff_subset,
    by rw [Set.ncard_union_eq hd,h.grid.tally],he.trans (h.grid.d_total _)⟩

theorem mark_slice {n : ℕ} (hr : ρ ⊆ h.grid.points)
    (hn : n ≤ total ρ h.grid.m + h.grid.off.ncard) :
    (n + h.grid.k + 8 ≤ s.ncard + total ρ h.grid.a ∨ 9 ≤ sᶜ.ncard + n) ∧
    (n + h.grid.k + 7 ≤ s.ncard + total ρ h.grid.a ∨ 12 ≤ sᶜ.ncard + n) := by
  obtain ⟨ht,hh,hd⟩ := h.mark_off hr
  have := h.slice_bound ht (n := n) (by rwa [hh])
  omega

theorem single_slice {n : ℕ} (hQ : Q ∈ h.grid.points)
    (hn : n ≤ h.grid.m Q + h.grid.off.ncard) :
    (n + h.grid.k + 8 ≤ s.ncard + h.grid.a Q ∨ 9 ≤ sᶜ.ncard + n) ∧
    (n + h.grid.k + 7 ≤ s.ncard + h.grid.a Q ∨ 12 ≤ sᶜ.ncard + n) := by
  have ht := h.mark_slice (Set.singleton_subset_iff.mpr hQ) (n := n) (by simpa [total] using hn)
  simpa [total] using ht

theorem pair_slice {n : ℕ} (hQ : Q ∈ h.grid.points) (hR : R ∈ h.grid.points) (hne : Q ≠ R)
    (hn : n ≤ h.grid.m Q + h.grid.m R + h.grid.off.ncard) :
    (n + h.grid.k + 8 ≤ s.ncard + (h.grid.a Q + h.grid.a R) ∨ 9 ≤ sᶜ.ncard + n) ∧
    (n + h.grid.k + 7 ≤ s.ncard + (h.grid.a Q + h.grid.a R) ∨ 12 ≤ sᶜ.ncard + n) := by
  have ht := h.mark_slice (Set.insert_subset hQ (Set.singleton_subset_iff.mpr hR))
    (n := n) (by simpa [total,hne] using hn)
  simpa [total,hne] using ht

end FyChart

end

section

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

abbrev prune (P : Lines F₃) := h.sectionAt (h.s \ h.g P) Set.sdiff_subset

theorem prune_g (hn : P ≠ Q) : (h.prune P).g Q = h.g Q := by
  rw [prune,h.section_g,Set.inter_eq_self_of_subset_right]
  exact fun _ hi => ⟨hi.1,Set.disjoint_left.mp (h.g_disj hn.symm) hi⟩

theorem prune_a (hn : P ≠ Q) : (h.prune P).a Q = h.a Q := by
  rw [a,h.prune_g hn]

theorem prune_points (P : Lines F₃) : (h.prune P).points = h.points \ {P} := by
  ext Q
  by_cases hn : P = Q
  · subst Q
    have hh : (h.prune P).g P = ∅ := by
      rw [prune,h.section_g]
      exact Set.disjoint_iff_inter_eq_empty.mp Set.disjoint_sdiff_left
    have he : (h.prune P).a P = 0 := by rw [a,hh];exact FyProd.zero _
    exact iff_of_false (((h.prune P).inactive _).mpr he) (fun h => h.2 rfl)
  simp only [points,Set.mem_ofPred,h.prune_a hn,Set.mem_sdiff,Set.mem_singleton_iff,Ne.symm hn,
    not_false_eq_true,and_true]

theorem prune_t (hp : h.t P = h.a P) (hn : P ≠ Q) : (h.prune P).t Q = h.t Q := by
  have he := (h.prune P).t_eq Q
  rw [h.prune_g hn] at he
  change _ + h.d ((h.s \ h.g P) \ h.g Q) = h.d (h.s \ h.g P) at he
  have hh : h.g P ∪ ((h.s \ h.g P) \ h.g Q) = h.s \ h.g Q := by
    refine le_antisymm (Set.union_subset
      (fun _ hi => ⟨hi.1,Set.disjoint_left.mp (h.g_disj hn) hi⟩)
      (fun _ hi => ⟨hi.1.1,hi.2⟩)) (fun _ hi => ?_)
    exact or_iff_not_imp_left.mpr fun hj => ⟨⟨hi.1,hj⟩,hi.2⟩
  have hv := h.dadd (h.g P) ((h.s \ h.g P) \ h.g Q)
  rw [hh,h.g_rank] at hv
  have := h.t_eq P;have := h.t_eq Q
  have : h.t Q ≤ (h.prune P).t Q :=
    h.section_t _ (fun _ hi => ⟨hi.1,Set.disjoint_left.mp (h.g_disj hn.symm) hi⟩)
  omega

theorem prune_r (P : Lines F₃) : h.p P + (h.prune P).r = h.r := h.p_eq P

theorem prune_k (P : Lines F₃) : h.t P + (h.prune P).k = h.k := h.t_eq P

theorem loose (hp : h.t P = h.a P) (hq : h.t Q < h.a Q) :
    h.o P + h.r < h.k := by
  have hn : P ≠ Q := by intro he;rw [he] at hp;omega
  have hh : (h.prune P).r < (h.prune P).k := by
    by_contra! hsmall
    have := ((h.prune P).minimal hsmall Q).2
    rw [h.prune_t hp hn,h.prune_a hn] at this;omega
  have := h.prune_r P;have := h.prune_k P;have := h.overlap P
  omega

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyChart

variable (h : FyChart a b c s P p q t γ)

theorem top_local (hk : h.grid.k + 9 = s.ncard) (hQ : Q ∈ h.grid.points)
    (ht : h.grid.t Q = h.grid.a Q) :
    h.grid.m Q = h.grid.a Q + 2 ∧ 2 ≤ h.grid.a Q ∧
    h.grid.o Q + h.grid.r = h.grid.k := by
  have := h.local_stats hQ
  have := h.spot_c hQ
  have := h.grid.o_bound Q
  have := h.grid.overlap Q
  have := h.five_r
  have := h.lengths
  omega

theorem top_active (hk : h.grid.k + 9 = s.ncard) :
    ∀ Q ∈ h.grid.points, h.grid.t Q < h.grid.a Q := by
  by_cases hh : ∃ R ∈ h.grid.points, h.grid.t R < h.grid.a R
  · obtain ⟨R,_,hr⟩ := hh
    intro Q hQ
    by_contra! hsmall
    have ht := le_antisymm (h.grid.t_a Q) hsmall
    exact (h.grid.loose ht hr).ne (h.top_local hk hQ ht).2.2
  push Not at hh
  have ht (Q) (hQ : Q ∈ h.grid.points) := le_antisymm (h.grid.t_a Q) (hh Q hQ)
  have he := h.grid.k_exact ht
  have hm := total_eq (fun Q hQ => (h.top_local hk hQ (ht Q hQ)).1)
  rw [total_add,total_const,← he] at hm
  have hh' := le_each (fun Q hQ => (h.top_local hk hQ (ht Q hQ)).2.1)
  have hp := h.grid.population
  change _ + _ = s.ncard at hp
  have hf := h.off_bound
  have := h.lengths
  have ha' (h17 : s.ncard = 17) : h.grid.points.ncard * 3 ≤ h.grid.k := by
    rw [he];refine le_each (fun Q hQ => ?_)
    have := h.top_local hk hQ (ht Q hQ);have := h.local_stats hQ
    have := h.lengths;omega
  omega

theorem top_pairs (hk : h.grid.k + 9 = s.ncard) :
    let pairs := {Q ∈ h.grid.points | h.grid.m Q = 2 ∧ h.grid.a Q = 1}
    (s.ncard = 16 → pairs.ncard ≤ 4) ∧ (s.ncard = 17 → pairs.ncard ≤ 2) := by
  intro pairs
  have ht (Q) (hq : Q ∈ pairs) : h.brief Q := by
    have := (h.g_costs hq.1).2.1
    have := hq.2
    exact h.brief_of Set.Subset.rfl hq.2.1.le (by omega)
  exact ⟨fun h16 => h.few_pairs h16 (fun Q hq => ⟨ht Q hq,hq.2.1⟩),
    fun h17 => h.few_short h17 ht⟩

theorem peak_pair (hQ : Q ∈ h.grid.points) (hp : h.grid.Peak Q)
    (hu : (h.grid.arms Q).ncard = 2) :
    h.grid.points.ncard ≤ 7 ∧ ∃ L R : Lines F₃, L ≠ R ∧ L ∈ FyArray.fan Q ∧ R ∈ FyArray.fan Q ∧
      h.grid.points ⊆ lanes L ∪ lanes R ∧
      h.grid.b (s \ h.grid.band L) + h.grid.b (s \ h.grid.band R) + h.grid.p Q = 5 ∧
      s.ncard ≤ (s \ h.grid.band L).ncard + (s \ h.grid.band R).ncard + h.grid.m Q ∧
      (s \ h.grid.band L).ncard + (s \ h.grid.band R).ncard + h.grid.m Q ≤
        s.ncard + h.grid.off.ncard := by
  have hq := h.grid.point_dim hQ
  obtain ⟨L,R,hn,_,hl,hr,he⟩ := h.grid.pair_arms hq hu
  exact ⟨(Set.ncard_mono he).trans (two_lines hl.1 hr.1),L,R,hn,hl,hr,he,
    (h.grid.two_ranks hp hq hl hr hn he).trans h.five_r,h.grid.two_sizes hq hl hr hn he⟩

theorem peak_card (hQ : Q ∈ h.grid.points) (hp : h.grid.Peak Q)
    (hu : (h.grid.arms Q).ncard = 2) :
    (h.grid.p Q = 2 → h.grid.m Q + 12 ≤ s.ncard + h.grid.off.ncard) ∧
    (h.grid.p Q = 1 → h.grid.m Q + 14 ≤ s.ncard + h.grid.off.ncard) ∧
    (h.grid.p Q = 0 → h.grid.m Q + 15 ≤ s.ncard + h.grid.off.ncard) := by
  obtain ⟨_,L,R,_,hl,hr,_,he,_,hh⟩ := h.peak_pair hQ hp hu
  have := h.band_values hl.1;have := h.band_values hr.1
  omega

theorem center (hk : h.grid.k = 7) (ha : ∀ Q ∈ h.grid.points, h.grid.t Q < h.grid.a Q)
    (hQ : Q ∈ h.grid.points) (ho : 2 ≤ h.grid.o Q) :
    h.grid.Peak Q ∧ (h.grid.arms Q).ncard = 2 ∧
      (∀ R ∈ h.grid.points, Q ≠ R → h.grid.o R = 1) := by
  have := h.grid.o_bound Q
  have := h.five_r
  have hp := (h.grid.peak_iff Q).mpr (by omega)
  have := h.grid.peak_count hp (h.grid.point_dim hQ) ha
  have := h.grid.two_arms (h.grid.point_dim hQ) h.spread
  refine ⟨hp,by omega,fun R hR hn => ?_⟩
  have := h.grid.peak_other hp (h.grid.point_dim hQ) ha hR hn
  have := h.grid.ptam R;have := h.grid.overlap R;have := ha R hR;omega

theorem margin (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points)
    (ho : h.grid.o Q = 1) (ha : h.grid.t Q < h.grid.a Q) :
    (h.grid.a Q = 1 ∧ h.grid.m Q + 14 ≤ s.ncard ∧ h.grid.p Q = 0) ∨
      (Q ∈ h.partners ∧ h.grid.a Q = 2 ∧ h.grid.p Q = 1) := by
  have := h.grid.ptam Q;have := h.grid.overlap Q
  have := h.spot_c hQ;have := h.local_stats hQ;have := h.lengths
  unfold partners
  simp only [Set.mem_ofPred,hQ,true_and]
  omega

theorem no_center (hk : h.grid.k = 7) (ha : ∀ Q ∈ h.grid.points, h.grid.t Q < h.grid.a Q)
    (hp : h.partners.ncard ≤ 1) (ho : ∀ Q ∈ h.grid.points, h.grid.o Q = 1) :
    h.grid.points.ncard + h.partners.ncard ≤ 8 := by
  have he (Q) (hQ : Q ∈ h.grid.points) : h.grid.p Q = fee h.partners Q := by
    have := h.margin hk hQ (ho Q hQ) (ha Q hQ)
    unfold fee partners at *
    simp only [Set.mem_ofPred,hQ,true_and] at *
    split_ifs <;> omega
  have ht := total_eq he
  rw [fee_total (show h.partners ⊆ h.grid.points from fun _ hi => hi.1)] at ht
  have := h.five_r
  by_contra hn
  have := h.grid.codim_two (by omega) ha ho (by omega) (by omega)
  omega

theorem top_sixteen (h16 : s.ncard = 16) (hk : h.grid.k = 7) : False := by
  have ht := h.top_active (by omega)
  let pairs := {Q ∈ h.grid.points | h.grid.m Q = 2 ∧ h.grid.a Q = 1}
  have hw : pairs.ncard ≤ 4 := (h.top_pairs (by omega)).1 h16
  have hu := h.one_partner h16
  have hf := h.off_bound.1 h16 hk
  let centers := {Q ∈ h.grid.points | 2 ≤ h.grid.o Q}
  have hd : h.grid.points.ncard + centers.ncard ≤ 8 := by
    by_cases hn : centers = ∅
    · have ho (Q) (hQ : Q ∈ h.grid.points) : h.grid.o Q = 1 := by
        have hno : ¬ 2 ≤ h.grid.o Q := fun he => Set.notMem_empty Q (hn.le ⟨hQ,he⟩)
        have := h.grid.overlap Q;have := h.grid.ptam Q;have := ht Q hQ;omega
      rw [hn,Set.ncard_empty,add_zero]
      exact (Nat.le_add_right _ _).trans (h.no_center hk ht hu ho)
    obtain ⟨Q,hq⟩ := Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hp,he,hr⟩ := h.center hk ht hq.1 hq.2
    have := (h.peak_pair hq.1 hp he).1
    have hs : centers ⊆ {Q} := by
      intro R hR
      change R = Q
      by_contra hn
      have := hr R hR.1 (Ne.symm hn);have := hR.2;omega
    have := Set.ncard_mono hs
    rw [Set.ncard_singleton] at this;omega
  have hm (Q) (hQ : Q ∈ h.grid.points) :
      h.grid.m Q ≤ 1 + fee pairs Q + 2 * fee h.partners Q + fee centers Q := by
    by_cases ho : 2 ≤ h.grid.o Q
    · obtain ⟨hp,he,_⟩ := h.center hk ht hQ ho
      have := h.peak_card hQ hp he
      have := h.spot_c hQ;have := h.lengths
      unfold fee partners centers
      simp only [Set.mem_ofPred,hQ,ho,true_and,ite_true]
      split_ifs <;> omega
    have ho' : h.grid.o Q = 1 := by
      have := h.grid.overlap Q;have := h.grid.ptam Q;have := ht Q hQ;omega
    have := h.margin hk hQ ho' (ht Q hQ)
    have := h.lengths
    unfold fee pairs
    unfold partners at *
    simp only [Set.mem_ofPred,hQ,true_and] at *
    split_ifs <;> omega
  have he := total_le hm
  rw [total_add,total_add,total_add,total_const,total_mul,
    fee_total (show pairs ⊆ h.grid.points from fun _ hi => hi.1),
    fee_total (show centers ⊆ h.grid.points from fun _ hi => hi.1),
    fee_total (show h.partners ⊆ h.grid.points from fun _ hi => hi.1)] at he
  have hp := h.grid.population
  change _ + _ = s.ncard at hp
  omega

theorem band_pair (_hQ : Q ∈ h.grid.points) (_hR : R ∈ h.grid.points) (hn : Q ≠ R)
    (hq : Q ≤ L) (hr : R ≤ L) :
    h.grid.m Q + h.grid.m R + (s \ h.grid.band L).ncard ≤ s.ncard := by
  have hh : h.grid.g Q ∪ h.grid.g R ⊆ h.grid.band L :=
    Set.union_subset (h.grid.in_band hq) (h.grid.in_band hr)
  have := Set.ncard_mono hh
  rw [Set.ncard_union_eq (h.grid.g_disj hn)] at this
  have := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band L ⊆ s from h.grid.band_in _)
  unfold FyArray.m;omega

theorem private_six (hk : h.grid.k = 6) (hQ : Q ∈ h.grid.points) (he : h.grid.p Q = h.grid.a Q) :
    h.grid.a Q = 1 ∧ Q ∈ h.partners := by
  have := h.local_stats hQ
  have := h.spot_c hQ
  have := h.lengths
  unfold partners;simp only [Set.mem_ofPred,hQ,true_and]
  omega

theorem alone (hk : h.grid.k = 6) (hu : h.partners.ncard ≤ 1) (hl : finrank F₃ L = 2)
    (he : ∀ Q : Lines F₃, ¬ Q ≤ L → h.grid.p Q = h.grid.a Q) :
    ∃ Q ∈ h.grid.points, Q ∈ h.partners ∧ h.grid.a Q = 1 ∧ ¬ Q ≤ L ∧
      ∀ R ∈ h.grid.points, R ≠ Q → R ≤ L := by
  have hh : ¬ h.grid.points ⊆ lanes L := fun hn => h.spread ⟨L,hl,hn⟩
  obtain ⟨Q,hq,hn⟩ := Set.not_subset.mp hh
  have hno : ¬ Q ≤ L := fun hv => hn ⟨h.grid.point_dim hq,hv⟩
  obtain ⟨ha,hp⟩ := h.private_six hk hq (he _ hno)
  exact ⟨Q,hq,hp,ha,hno,fun R hr hne => by_contra (fun he' =>
    hne (Set.ncard_le_one_iff_subsingleton.mp hu
      (h.private_six hk hr (he _ he')).2 hp))⟩

theorem fork (hl : finrank F₃ L = 2) (hq : Q ∈ h.grid.points) (ho : ¬ Q ≤ L)
    (hr : ∀ R ∈ h.grid.points, R ≠ Q → R ≤ L)
    (hR : R ∈ h.grid.points) (hne : R ≠ Q) :
    5 ≤ h.grid.a Q + h.grid.p R + h.grid.b (s \ h.grid.band (Q ⊔ R)) := by
  have hu := join_dim (h.grid.point_dim hq) (h.grid.point_dim hR) hne.symm
  have hl' : L ≠ Q ⊔ R := fun hh => ho (by rw [hh];exact le_sup_left)
  have hx : h.grid.marks h.grid.points ∩ (h.grid.s \ h.grid.g R) ⊆
      h.grid.g Q ∪ (s \ h.grid.band (Q ⊔ R)) := by
    intro i hi
    refine or_iff_not_imp_left.mpr fun hn => ⟨hi.1.1,fun hb => hi.2.2 ⟨hi.1.1,?_⟩⟩
    exact at_most_one hl hu hl'
      ⟨h.grid.pt_dim hi.1.1,hr _ hi.1.2 (fun h => hn ⟨hi.1.1,h⟩)⟩
      ((h.grid.band_pt hi.1.1).mpr hb) ⟨h.grid.point_dim hR,hr _ hR hne⟩ le_sup_right
  have hh := (h.grid.b_complete Set.sdiff_subset hx).trans (h.grid.badd _ _)
  have := h.grid.p_eq R
  rw [h.five_r] at this
  unfold FyArray.a;omega

theorem free_six (hk : h.grid.k = 6) (hu : h.partners.ncard ≤ 1) :
    ∀ A ∈ h.grid.points, h.grid.t A = h.grid.a A := by
  intro A hA
  by_contra hn
  have he : h.grid.k ≤ h.grid.r + 1 := by rw [hk,h.five_r]
  have ha := lt_of_le_of_ne (h.grid.t_a A) hn
  obtain ⟨L,hl,_,_,hp⟩ := h.grid.codim_one he ha
  obtain ⟨Q,hq,hpar,h1,ho,hr⟩ := h.alone hk hu hl hp
  have h9 := hpar.2.2
  have h17 : s.ncard = 17 := by
    have hh := h.grid.d_complete (u := h.grid.g Q) (t := s \ h.grid.band L) Set.sdiff_subset
      (fun i hi => ⟨hi.1.1,by_contra (fun he =>
        hi.2.2 ((h.grid.band_pt hi.1.1).mp (hr _ hi.1.2 he)))⟩)
    rw [h.grid.g_rank,h1] at hh
    have ht : 5 ≤ (s \ h.grid.band L).ncard := by have := h.band_values hl;omega
    have := (h.slice_bound Set.sdiff_subset ht).2
    have := h.lengths;omega
  have hh : total h.grid.points (fee {Q}) < total h.grid.points h.grid.p := by
    rw [fee_total (Set.singleton_subset_iff.mpr hq),Set.ncard_singleton]
    have := h.grid.one_core he ha;rw [h.five_r] at this;omega
  obtain ⟨R,hR,hm⟩ := FyArray.some_lt hh
  have hne : R ≠ Q := by
    intro he;rw [he] at hm
    simp [fee] at hm
    have := h.grid.ptam Q;omega
  have hf := h.fork hl hq ho hr hR hne
  have hb := h.band_values (join_dim (h.grid.point_dim hq) (h.grid.point_dim hR) hne.symm)
  have hc := h.band_pair hq hR hne.symm (L := Q ⊔ R) le_sup_left le_sup_right
  have := h.spot_c hR;have := h.lengths
  apply hne
  refine Set.ncard_le_one_iff_subsingleton.mp hu ⟨hR,by omega,?_⟩ hpar
  omega

end FyChart

end

structure FySixteen (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) : Prop extends FyChart a b c s P p q t γ where
  size16 : s.ncard = 16

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FySixteen

variable (h : FySixteen a b c s P p q t γ)

include h in
theorem six : sᶜ.ncard = 6 := by have := h.lengths;have := h.size16;omega

theorem dim6 : h.grid.k = 6 := by
  have := h.not_five (h.one_partner h.size16)
  have := h.range
  have := h.size16
  have hn : h.grid.k ≠ 7 := h.top_sixteen h.size16
  omega

theorem direct : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q :=
  h.free_six h.dim6 (h.one_partner h.size16)

def large : Set (Lines F₃) := {Q ∈ h.grid.points | h.grid.m Q = h.grid.a Q + 3}

theorem local_size (hq : Q ∈ h.grid.points) :
    h.grid.m Q = h.grid.a Q + 2 + fee h.large Q ∧
    3 ≤ h.grid.m Q ∧ 1 ≤ h.grid.a Q ∧ h.grid.a Q ≤ 3 ∧
    (h.grid.a Q = 1 → h.grid.off.ncard ≤ 1) := by
  have := h.local_stats hq
  have := h.direct Q hq
  have := h.spot_c hq
  have := h.grid.o_bound Q
  have := h.grid.overlap Q
  have := h.five_r
  have := h.size16
  have := h.six
  have := h.dim6
  have := h.single_slice (n := 5) hq
  unfold fee large;simp only [Set.mem_ofPred,hq,true_and]
  split_ifs <;> omega

theorem tally (hr : ρ ⊆ h.grid.points) :
    total ρ h.grid.m = total ρ h.grid.a + ρ.ncard * 2 + (ρ ∩ h.large).ncard := by
  have he (Q) (hq : Q ∈ ρ) :
      h.grid.m Q = h.grid.a Q + 2 + fee (ρ ∩ h.large) Q := by
    rw [(h.local_size (hr hq)).1]
    simp [fee,hq]
  rw [total_eq he,total_add,total_add,total_const,fee_total Set.inter_subset_left]

theorem seven (hl : finrank F₃ L = 2) : 7 ≤ (s \ h.grid.band L).ncard := by
  by_contra! hsmall
  have hw : (s \ h.grid.band L).ncard = 5 ∧ h.grid.b (s \ h.grid.band L) = 1 := by
    have := h.band_values hl;omega
  let ρ := h.grid.points \ lanes L
  have hm := (h.grid.n_out L).1
  change total ρ h.grid.m ≤ (s \ h.grid.band L).ncard at hm
  have := le_each (ρ := ρ) (fun Q hQ => (h.local_size hQ.1).2.1)
  have h1 : ρ.ncard ≤ 1 := by omega
  have ht : h.grid.d (s \ h.grid.band L) ≤ 1 := by
    have hb (Q) (hQ : Q ∈ ρ) : h.grid.a Q ≤ 1 := by
      have hh := h.grid.bmono (h.grid.marks_g hQ)
      unfold ρ at hh
      rw [h.grid.b_away,h.grid.marks_here] at hh
      exact hh.trans hw.2.le
    have hd := h.grid.d_total ρ
    unfold ρ at hd
    rw [h.grid.d_away,h.grid.marks_here] at hd
    exact (hd.trans (each_le hb)).trans (by rw [Nat.mul_one];exact h1)
  have := (h.slice_bound Set.sdiff_subset hw.1.ge).2
  have := h.six;have := h.size16;have := h.dim6;omega

theorem band_value (hl : finrank F₃ L = 2) :
    (h.grid.band L).ncard ≤ h.grid.d (h.grid.band L) + 5 ∧
    ((h.grid.band L).ncard = h.grid.d (h.grid.band L) + 5 → (h.grid.band L).ncard = 9) := by
  have hh := (h.costs (G := s \ h.grid.band L) Set.sdiff_subset).2.2
  rw [Set.sdiff_sdiff_cancel_left (show h.grid.band L ⊆ s from h.grid.band_in _)] at hh
  have ht := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band L ⊆ s from h.grid.band_in _)
  have := h.band_values hl;have := h.seven hl;have := h.size16;have := h.dim6
  omega

theorem band_tally (hl : finrank F₃ L = 2) :
    total (h.grid.points ∩ lanes L) h.grid.m = h.grid.d (h.grid.band L) +
      (h.grid.points ∩ lanes L).ncard * 2 + ((h.grid.points ∩ lanes L) ∩ h.large).ncard ∧
    (h.grid.points ∩ lanes L).ncard * 2 + ((h.grid.points ∩ lanes L) ∩ h.large).ncard ≤ 5 := by
  have he := h.grid.d_exact (ρ := h.grid.points ∩ lanes L) (fun Q hQ => h.direct Q hQ.1)
  rw [h.grid.d_on,h.grid.marks_here] at he
  rw [h.tally Set.inter_subset_left,←he]
  have hh := (h.grid.n_line L).1
  rw [h.tally Set.inter_subset_left,←he] at hh
  have := h.band_value hl
  omega

theorem arc_line (hl : finrank F₃ L = 2) :
    (h.grid.points ∩ lanes L).ncard ≤ 2 := by
  have := (h.band_tally hl).2;omega

theorem at_most_one : h.large.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  intro Q hQ R hR
  by_contra hn
  let L := Q ⊔ R
  have hl : finrank F₃ L = 2 := join_dim (h.grid.point_dim hQ.1) (h.grid.point_dim hR.1) hn
  have ht : {Q,R} ⊆ (h.grid.points ∩ lanes L) ∩ h.large := Set.insert_subset
    ⟨⟨hQ.1,h.grid.point_dim hQ.1,le_sup_left⟩,hQ⟩ (Set.singleton_subset_iff.mpr
      ⟨⟨hR.1,h.grid.point_dim hR.1,le_sup_right⟩,hR⟩)
  have := Set.ncard_mono ht
  rw [Set.ncard_pair hn] at this
  have := Set.ncard_mono (Set.inter_subset_left (s := h.grid.points ∩ lanes L) (t := h.large))
  have := (h.band_tally hl).2
  omega

theorem possibilities :
    h.large.ncard = 1 ∧ ((h.grid.points.ncard = 3 ∧ h.grid.off.ncard = 3) ∨
      (h.grid.points.ncard = 4 ∧ h.grid.off.ncard = 1)) := by
  have he := h.grid.population
  have hl : h.large ⊆ h.grid.points := fun _ hi => hi.1
  rw [h.tally Set.Subset.rfl,Set.inter_eq_self_of_subset_right hl,← h.grid.k_exact h.direct,h.dim6] at he
  change _ + _ = s.ncard at he
  have := h.size16
  have := h.at_most_one
  have := FyArray.arc h.grid.valid (fun _ hl => h.arc_line hl)
  have := h.off_bound.2.1 h.size16 h.dim6
  have ht (h2 : 2 ≤ h.grid.off.ncard) : h.grid.points.ncard * 2 ≤ 6 := by
    rw [← h.dim6,h.grid.k_exact h.direct]
    refine le_each (fun Q hQ => ?_)
    have := h.local_size hQ;omega
  omega

theorem pair_size (hl : finrank F₃ L = 2)
    (hq : Q ∈ h.grid.points ∩ lanes L) (hr : R ∈ h.grid.points ∩ lanes L) (hn : Q ≠ R) :
    h.grid.m Q + h.grid.m R ≤ (h.grid.band L).ncard ∧
    (h.grid.band L).ncard ≤ h.grid.m Q + h.grid.m R + h.grid.off.ncard ∧
    h.grid.d (h.grid.band L) = h.grid.a Q + h.grid.a R := by
  have he : h.grid.points ∩ lanes L = {Q,R} :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset hq (Set.singleton_subset_iff.mpr hr))
      (by rw [Set.ncard_pair hn];exact h.arc_line hl)).symm
  have hd := h.grid.d_exact (ρ := h.grid.points ∩ lanes L) (fun Q hQ => h.direct Q hQ.1)
  rw [h.grid.d_on,h.grid.marks_here,he] at hd
  have hh := h.grid.n_line L
  rw [he] at hh
  simp [total,hn] at hd hh
  exact ⟨hh.1,hh.2,hd⟩

theorem sizes_sum (hq : Q ∈ h.large) (hr : R ∈ h.grid.points) (hn : Q ≠ R) :
    h.grid.m Q + h.grid.m R = 9 := by
  have hl := join_dim (h.grid.point_dim hq.1) (h.grid.point_dim hr) hn
  obtain ⟨h1,_,h2⟩ := h.pair_size hl
    ⟨hq.1,h.grid.point_dim hq.1,le_sup_left⟩ ⟨hr,h.grid.point_dim hr,le_sup_right⟩ hn
  have := hq.2;have := (h.local_size hr).1;have := h.band_value hl
  omega

theorem big (hq : Q ∈ h.large) :
    (h.grid.points.ncard = 3 ∧ h.grid.off.ncard = 3 ∧ h.grid.m Q = 5) ∨
    (h.grid.points.ncard = 4 ∧ h.grid.off.ncard = 1 ∧ h.grid.m Q = 6) := by
  have he : h.grid.points = insert Q (h.grid.points \ {Q}) := by rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hq.1]
  have hm := total_eq (ρ := h.grid.points \ {Q}) (g' := fun _ => 9) (f := fun R => h.grid.m Q + h.grid.m R)
    (fun R hR => h.sizes_sum hq hR.1 (fun hn => hR.2 hn.symm))
  rw [total_add,total_const,total_const,Set.ncard_sdiff_singleton_of_mem hq.1] at hm
  have hh := h.grid.population
  rw [he,FyArray.plus (show Q ∉ h.grid.points \ {Q} from fun hh => hh.2 rfl)] at hh
  change _ + _ = s.ncard at hh
  have := h.size16
  rcases h.possibilities.2 with hh'|hh' <;> rw [hh'.1] at hm <;> omega

theorem avoid (h4 : h.grid.points.ncard = 4) (hi : i ∈ h.grid.off) (hl : finrank F₃ L = 2)
    (ht : i ∈ h.grid.band L) :
    (h.grid.points ∩ lanes L).ncard ≤ 1 := by
  by_contra! hsmall
  obtain ⟨Q,hq,R,hr,hn⟩ := (Set.one_lt_ncard (s := h.grid.points ∩ lanes L)).mp hsmall
  have hh : insert i (h.grid.g Q ∪ h.grid.g R) ⊆ h.grid.band L :=
    Set.insert_subset ht (Set.union_subset (h.grid.in_band hq.2.2) (h.grid.in_band hr.2.2))
  have he := Set.ncard_mono hh
  have ho : i ∉ (h.grid.g Q ∪ h.grid.g R) := fun hv => hi.2 (hv.elim
    (fun h => ⟨h.1,h.2.symm ▸ hq.1⟩) (fun h => ⟨h.1,h.2.symm ▸ hr.1⟩))
  rw [Set.ncard_insert_of_notMem ho,Set.ncard_union_eq (h.grid.g_disj hn)] at he
  change h.grid.m Q + h.grid.m R + 1 ≤ _ at he
  obtain ⟨A,hA⟩ := Set.nonempty_of_ncard_ne_zero (show h.large.ncard ≠ 0 from
    ne_of_eq_of_ne h.possibilities.1 one_ne_zero)
  have hc := (h.big hA).resolve_left (by omega)
  have hs (B) (hb : B ∈ h.grid.points) : h.grid.m B = 3 ∨ h.grid.m B = 6 := by
    by_cases hne : A = B
    · rw [← hne];omega
    have := h.sizes_sum hA hb hne;omega
  have := h.pair_size hl hq hr hn
  have := h.band_value hl
  have := hs Q hq.1;have := hs R hr.1
  have := (h.local_size hq.1).1;have := (h.local_size hr.1).1
  omega

theorem three : h.grid.points.ncard = 3 := by
  rcases h.possibilities.2 with hh|⟨h4,h1⟩
  · exact hh.1
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show h.grid.off.ncard ≠ 0 from
    ne_of_eq_of_ne h1 one_ne_zero)
  let A := h.grid.atPt i
  have hn : A ∉ h.grid.points := fun h => hi.2 ⟨hi.1,h⟩
  have hv : flat (insert A h.grid.points) := by
    rintro Q (rfl|hq)
    · exact h.grid.pt_dim hi.1
    exact h.grid.point_dim hq
  have ht := FyArray.arc hv
  rw [Set.ncard_insert_of_notMem hn,h4] at ht
  apply False.elim
  refine (by decide : ¬ 4 + 1 ≤ 4) (ht (fun L hl => ?_))
  by_cases ha : A ∈ lanes L
  · rw [Set.insert_inter_of_mem ha,Set.ncard_insert_of_notMem (show A ∉ h.grid.points ∩ lanes L from
      fun ha => hn ha.1)]
    have := h.avoid h4 hi hl ((h.grid.band_pt hi.1).mp ha.2)
    omega
  rw [Set.insert_inter_of_notMem ha];exact h.arc_line hl

theorem side (hq : Q ∈ h.large) (hl : L ∈ FyArray.fan Q) :
    (h.grid.segment L Q).ncard ≤
      1 + 3 * total ((h.grid.points \ {Q}) ∩ lanes L) (fun _ => 1) := by
  have hc := (h.big hq).resolve_right (by have := h.three;omega)
  have he := Set.ncard_sdiff_add_ncard_of_subset (h.grid.in_band hl.2)
  change (h.grid.segment L Q).ncard + h.grid.m Q = _ at he
  rw [total_const]
  by_cases hn : (h.grid.points \ {Q}) ∩ lanes L = ∅
  · have hh : h.grid.points ∩ lanes L = {Q} := by
      refine Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨hq.1,h.grid.point_dim hq.1,hl.2⟩,fun R hr => ?_⟩
      by_contra ht
      exact Set.notMem_empty R (hn.le ⟨⟨hr.1,ht⟩,hr.2⟩)
    have hd := h.grid.d_line L
    rw [hh] at hd
    simp [total] at hd
    have := hq.2
    have ht := (h.costs (G := h.grid.band L) (h.grid.band_in _)).2.1
    have := h.size16;have := h.six;have := h.dim6
    have := (h.band_short hl.1 (G := h.grid.band L) Set.Subset.rfl).2.1
    have := h.band_value hl.1
    omega
  have := (Set.ncard_pos (s := (h.grid.points \ {Q}) ∩ lanes L)).mpr (Set.nonempty_iff_ne_empty.mpr hn)
  have := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band L ⊆ s from h.grid.band_in _)
  have := h.size16;have := h.seven hl.1
  omega

include h in
theorem absurd : False := by
  obtain ⟨Q,hq⟩ := Set.nonempty_of_ncard_ne_zero (show h.large.ncard ≠ 0 from
    ne_of_eq_of_ne h.possibilities.1 one_ne_zero)
  have hc := (h.big hq).resolve_right (by have := h.three;omega)
  have hQ := h.grid.point_dim hq.1
  let ρ := lanes ⊤ \ {Q}
  have hh : h.grid.marks ρ = s \ h.grid.g Q := by
    rw [h.grid.marks_diff,h.grid.marks_one,h.grid.marks_here]
    ext i
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Submodule.mem_top⟩,h.2⟩⟩
  have he (L) (_hl : L ∈ FyArray.fan Q) :
      total (ρ ∩ lanes L) h.grid.m = (h.grid.segment L Q).ncard := by
    rw [← h.grid.tally,show ρ ∩ lanes L = lanes L \ {Q} from
      Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨h.1.1,le_top⟩,h.2⟩,h.1⟩⟩,
      h.grid.marks_diff,h.grid.marks_one,h.grid.marks_here]
  have hw := total_le (fun L hl => (he L hl).le.trans (h.side hq hl))
  rw [fan_sum hQ (show flat ρ from fun _ hi => hi.1.1) (fun hi => hi.2 rfl),
    total_add,total_mul,total_const,fan_count hQ,
    fan_sum hQ (show flat (h.grid.points \ {Q}) from fun _ hi => h.grid.point_dim hi.1)
      (fun hi => hi.2 rfl),total_const,Set.ncard_sdiff_singleton_of_mem hq.1,h.three,
    ← h.grid.tally,hh,Set.ncard_sdiff (show h.grid.g Q ⊆ s from h.grid.g_in _),h.size16] at hw
  unfold FyArray.m at hc;omega

end FySixteen

theorem FyEdge.exact (h : FyEdge a b c s P p q t) : s.ncard = 17 ∧ sᶜ = t := by
  rcases h.lengths with h16 | h17
  · obtain ⟨γ,hg,hg0⟩ := nonzero_of_dim h.line.ge
    exact (show FySixteen a b c s P p q t γ from
      ⟨⟨FyRim.of_six h h16.1,hg,hg0⟩,h16.1⟩).absurd.elim
  exact ⟨h17.1,h.five_only h17.1⟩

end

structure FyGate (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t G : Set I) (r x z : V F₃) : Prop extends FySpur a b c s P p q t G where
  row_two : r ∈ normal P
  qx : q ⬝ᵥ x = 0
  rx : r ⬝ᵥ x = 1
  z0 : z ≠ 0
  line_z : (hull a t).map (evalColumn x) = F₃ ∙ z
  stats : (G.ncard = 5 ∧ width b G ≤ 3 ∧ fyDim c s G = 2) ∨
    (G.ncard = 7 ∧ width b G ≤ 4 ∧ fyDim c s G = 3)

theorem FySpur.gate (h : FySpur a b c s P p q t G)
    (hs : (G.ncard = 5 ∧ width b G ≤ 3 ∧ fyDim c s G = 2) ∨
      (G.ncard = 7 ∧ width b G ≤ 4 ∧ fyDim c s G = 3)) :
    ∃ r x z, FyGate a b c s P p q t G r x z := by
  obtain ⟨r,hr,hqr⟩ := h.basis_row
  obtain ⟨x,hr',hq'⟩ := hqr.symm.dual_first
  have he : hull a t ⊓ (evalColumn x).ker = byRows (F₃ ∙ q) := by
    refine le_antisymm ?_ (le_inf h.true_a (fun _ hy => FyOrient.ray_kills hy hq'))
    intro Y hy
    exact FyOrient.ray_shape (plane_normal h.line) h.row hr hqr hq' hr'
      (h.physical (hull_mono _ h.confines hy.1)) hy.2
  have hh := dim_map (evalColumn x) (hull a t)
  rw [he,rows_dim,finrank_span_singleton h.q0,← width,h.widths.1] at hh
  obtain ⟨z,hz,hl⟩ := FyArray.axis
    (show finrank F₃ ((hull a t).map (evalColumn x)) = 1 by omega)
  exact ⟨r,x,z,h,hr,hq',hr',hz,hl,hs⟩

section

open TightRay FiveOuter FyArray

section

variable {γ η ξ m n f g u' v' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyGate

variable (h : FyGate a b c s P p q t G r x z)
include h

theorem size : t.ncard = 5 ∧ sᶜ = t := ⟨h.five,h.exact.2⟩

theorem axes : Apart F₃ q r := by
  refine ⟨h.q0,fun hr => ?_⟩
  obtain ⟨e,he⟩ := mem_span_singleton.mp hr
  have hx := h.rx
  rw [← he,smul_dotProduct,h.qx,smul_zero] at hx
  exact zero_ne_one hx

theorem scope_t : active c (focus c s G) ⊆ t ∪ G := by
  rw [←h.size.2];exact focus_scope _ _ _

theorem cover : width b (t ∪ G) ≥ 6 := by
  have he := h.caps.third h.formula.cycle h.length (finrank_span_singleton h.p0)
    (h.true_b.trans (hull_mono _ (Set.subset_union_left (t := G))))
  have hh := h.sizes.1
  rw [h.size.2] at hh
  have := h.size.1;have := h.stats;omega

theorem limits : width b (t ∪ G) + finrank F₃ ↥(hull b t ⊓ hull b G) ≤ 4 + width b G := by
  have hh := finrank_sup_add_finrank_inf_eq (hull b t) (hull b G)
  rw [← hull_union_eq,←width,←width,←width,h.widths.2] at hh
  exact hh.le

theorem product (hz : Z ∈ focus c s G) (hy : y ∈ normal (F₃ ∙ z)) :
    dy (Z *ᵥ x) y ∈ hull b G := by
  rw [dy,← mul_vecMulVec]
  refine h.formula.pair_image (fun i hi => (h.scope_t (seen_active _ hz hi.1)).resolve_left ?_)
  intro ht
  have hl : a i *ᵥ x ∈ F₃ ∙ z := h.line_z.le ⟨_,mem_hull _ ht,rfl⟩
  apply hi.2
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact normal_mem.mp hy _ hl

theorem product_dim (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    2 ≤ finrank F₃ ↥(byCols (F₃ ∙ (Z *ᵥ x)) ⊓ hull b G) := by
  have hl : (normal (F₃ ∙ z)).map (fan (Z *ᵥ x)) ≤ byCols (F₃ ∙ (Z *ᵥ x)) ⊓ hull b G := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨dy_cols (mem_span_singleton_self _) _,h.product hz hy⟩
  have := finrank_mono hl
  rwa [dim_inj _ _ (dy_inj hx),plane_normal (finrank_span_singleton h.z0)] at this

theorem none : p ∉ (focus c s G).map (evalColumn x) := by
  rintro ⟨Z,hz,he⟩
  change Z *ᵥ x = p at he
  have hh := h.product_dim hz (he.trans_ne h.p0)
  rw [he] at hh
  have := finrank_mono (inf_le_inf_left (hull b G) h.true_b)
  rw [inf_comm (hull b G),inf_comm (hull b G)] at this
  have hv := h.caps.third h.formula.cycle h.length (finrank_span_singleton h.p0)
    (h.true_b.trans (hull_mono _ (Set.subset_union_left (t := G))))
  have he' := h.sizes.1
  rw [h.size.2] at he'
  have := h.size.1;have := h.limits;have := h.stats;have := h.cover;omega

theorem dirs : finrank F₃ (leftDirs (focus c s G)) ≤ 2 ∧ p ∈ leftDirs (focus c s G) := by
  have he := finrank_mono (h.formula.cycle.cycle.computes h.scope_t).left_dirs
  rw [cols_dim,← width] at he
  change 3 * finrank F₃ (leftDirs (focus c s G)) ≤ width b (t ∪ G) at he
  have hh : cPart (dy p q) ≤ leftDirs (focus c s G) :=
    cPart_le.mpr ((left_min.mp le_rfl) (h.in_focus G))
  rw [cPart_dy h.q0] at hh
  have := h.limits;have := h.stats
  exact ⟨by omega,hh (mem_span_singleton_self _)⟩

theorem plane_of (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    Apart F₃ p (Z *ᵥ x) ∧ leftDirs (focus c s G) = F₃ ∙ p ⊔ F₃ ∙ (Z *ᵥ x) := by
  have hh : Z *ᵥ x ∈ (focus c s G).map (evalColumn x) := ⟨_,hz,rfl⟩
  have ha := Apart.symm (show Apart F₃ (Z *ᵥ x) p from
    ⟨hx,fun hn => h.none ((span_singleton_le_iff_mem _ _).mpr hh hn)⟩)
  have he : Z *ᵥ x ∈ leftDirs (focus c s G) := cPart_le.mpr ((left_min.mp le_rfl) hz) ⟨x,rfl⟩
  exact ⟨ha,(Submodule.eq_of_le_of_finrank_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr h.dirs.2) ((span_singleton_le_iff_mem _ _).mpr he))
    (h.dirs.1.trans ha.dim.ge)).symm⟩

theorem axis (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) (hw : W ∈ focus c s G) :
    W *ᵥ x ∈ F₃ ∙ (Z *ᵥ x) := by
  have hm : (focus c s G).map (evalColumn x) ≤ leftDirs (focus c s G) := by
    rintro _ ⟨A,hA,rfl⟩
    exact cPart_le.mpr ((left_min.mp le_rfl) hA) ⟨x,rfl⟩
  have hh : (focus c s G).map (evalColumn x) < leftDirs (focus c s G) :=
    lt_of_le_not_ge hm (fun hn => h.none (hn h.dirs.2))
  have hl := finrank_lt_finrank_of_lt hh
  change finrank F₃ ((focus c s G).map (evalColumn x)) < finrank F₃ (leftDirs (focus c s G)) at hl
  have he : Z *ᵥ x ∈ (focus c s G).map (evalColumn x) := ⟨_,hz,rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr he)
    (by rw [finrank_span_singleton hx];exact Nat.le_of_lt_succ (hl.trans_le h.dirs.1))).ge ⟨W,hw,rfl⟩

theorem expanded (hz : Z ∈ focus c s G) :
    ∃ w ∈ leftDirs (focus c s G), Z = dy w q + dy (Z *ᵥ x) r := by
  have he : Z - dy (Z *ᵥ x) r ∈ byRows (F₃ ∙ q) :=
    FyOrient.ray_shape h.plane h.row h.row_two h.axes h.qx h.rx
      (sub_mem (h.right hz) (dy_rows h.row_two _))
      (by rw [sub_mulVec,dy_project,h.rx,one_smul,sub_self])
  obtain ⟨w,hw⟩ := FyOrient.write_row he
  have hu : Z ∈ byCols (leftDirs (focus c s G)) := left_min.mp le_rfl hz
  have hv : Z *ᵥ x ∈ leftDirs (focus c s G) := cPart_le.mpr hu ⟨x,rfl⟩
  exact ⟨w,(dy_cols_iff h.q0).mp (by rw [hw];exact sub_mem hu (dy_cols hv _)),
    (eq_sub_iff_add_eq.mp hw).symm⟩

theorem split (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    ∃ y ∈ normal P, Apart F₃ q y ∧ dy (Z *ᵥ x) y ∈ focus c s G := by
  obtain ⟨w,hw,he⟩ := h.expanded hz
  obtain ⟨ha,hc⟩ := h.plane_of hz hx
  rw [hc] at hw
  obtain ⟨d,e,hd⟩ := ha.expand ha.dim (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _)) hw
  let y := e • q + r
  have hy : y ∈ normal P := add_mem (smul_mem _ _ h.row) h.row_two
  have ha' : y ∉ F₃ ∙ q := fun hh => h.axes.2 (by
    simpa [y] using sub_mem hh (smul_mem _ e (mem_span_singleton_self q)))
  have hh : dy w q = d • dy p q + e • dy (Z *ᵥ x) q := by
    rw [← rowFan_apply,hd,map_add,map_smul,map_smul,rowFan_apply,rowFan_apply]
  have hv : dy (Z *ᵥ x) y = Z - d • dy p q := by
    have ht : dy (Z *ᵥ x) y = e • dy (Z *ᵥ x) q + dy (Z *ᵥ x) r := by
      unfold y;rw [←fan_apply,map_add,map_smul,fan_apply,fan_apply]
    rw [ht]
    exact eq_sub_iff_add_eq.mpr (by rw [add_comm,←add_assoc,←hh];exact he.symm)
  exact ⟨y,hy,⟨h.q0,ha'⟩,(by rw [hv];exact sub_mem hz (smul_mem _ _ (h.in_focus G)))⟩

theorem wide_of (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    7 ≤ width b (t ∪ G) := by
  by_contra! hsmall
  have hh := hsmall
  rw [←h.size.2] at hh
  have hl := (h.seven_or_line (by have := h.stats;omega) (Nat.le_of_lt_succ hh)).2
  exact (h.plane_of hz hx).1.2 (cPart_le.mpr (hl hz) ⟨x,rfl⟩)

theorem sparse (hy : Apart F₃ q y)
    (ht : ∀ i ∈ t ∩ D, a i ∈ byRows (F₃ ∙ y)) : (t ∩ D).ncard ≤ 1 := by
  have hl : hull a t ⊓ byRows (F₃ ∙ y) ≤ hull a t := inf_le_left
  have hd := finrank_sup_add_finrank_inf_eq (hull a t ⊓ byRows (F₃ ∙ y)) (byRows (F₃ ∙ q))
  have he : (hull a t ⊓ byRows (F₃ ∙ y)) ⊓ byRows (F₃ ∙ q) = ⊥ := by
    refine eq_bot_iff.mpr fun M hM => ?_
    change M = 0
    ext i j;exact congrFun (hy.both (mem_rows.mp hM.2 i) (mem_rows.mp hM.1.2 i)) j
  rw [he,finrank_bot,rows_dim,finrank_span_singleton h.q0] at hd
  have hh := finrank_mono (sup_le hl h.true_a)
  rw [←width,h.widths.1] at hh
  refine Set.ncard_le_one_iff_subsingleton.mpr fun i hi j hj => by_contra fun hn => ?_
  have hw := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr
    (show a i ∈ hull a t ⊓ byRows (F₃ ∙ y) from ⟨mem_hull _ hi.1,ht _ hi⟩))
    ((span_singleton_le_iff_mem _ _).mpr ⟨mem_hull _ hj.1,ht _ hj⟩))
  rw [(h.distinct_a hi.1 hj.1 hn).dim] at hw;omega

end FyGate

end

section

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyEdge

variable (h : FyEdge a b c s P p q t)
include h

theorem circuit_pair (hi : i ∈ circuit b t)
    (hj : j ∈ circuit b t) (hij : i ≠ j) :
    ∃ Y, i ∈ seen b Y ∧ t ∩ seen b Y ⊆ {i,j} := by
  obtain ⟨Y,hy,hY⟩ := one_circuit (by rw [h.five,h.widths.2]) hj hi.1 hij
  refine ⟨Y,hy,fun k hk => by_contra fun he => ?_⟩
  obtain ⟨hki,hkj⟩ := not_or.mp he
  exact hY k hk.1 hki hkj hk.2

theorem projecting (hc : FySight a b c t Z y)
    (hi : i ∈ t) (hz : i ∈ seen c Z) (ha : a i ∉ byRows (F₃ ∙ y)) :
    circuit b t ⊆ seen c Z := by
  have he : i ∈ circuit b t := by
    refine ⟨hi,?_⟩
    by_contra hn
    obtain ⟨Y,hY,hy⟩ := separator hn
    exact ha (hc.single hi hy hz (fun _ hk => by_contra (fun hh =>
      hk.2 (mem_perp_hull.mp hY _ ⟨hk.1,hh⟩))))
  intro j hj
  by_cases hij : i = j
  · rwa [← hij]
  obtain ⟨Y,hy,hs⟩ := h.circuit_pair he hj hij
  have hh := hc.pair hi hj.1 hij hs
  intro hn
  rw [hn,mul_zero,zero_smul,add_zero] at hh
  exact ha ((Submodule.smul_mem_iff _ (mul_ne_zero hy hz)).mp hh)

theorem selected (hc : FySight a b c t Z y)
    (hy : Apart F₃ q y) (hi : i ∈ t ∩ seen c Z) :
    a i ∈ byRows (F₃ ∙ y) := by
  by_contra hn
  have he := h.projecting hc hi.1 hi.2 hn
  obtain ⟨j,hj,k,hk,hjk,d,hd,hj',hk'⟩ :=
    FyOrient.ratio (fun l => trace (c l * dy p q)) (fun l => trace (c l * Z))
      h.count_circuit (fun _ hl => h.word.ge hl.1) (fun _ hl => he hl)
  obtain ⟨Y,hyj,ht⟩ := h.circuit_pair hj hk hjk
  have hqq := FySight.isolated h.formula h.word.le (dy_rows (mem_span_singleton_self q) p)
  have hv := hqq.pair hj.1 hk.1 hjk ht
  have hw := hc.pair hj.1 hk.1 hjk ht
  rw [← hj',← hk',mul_left_comm _ d,mul_left_comm (trace (b k * Y)) d,
    ← smul_smul d,← smul_smul d,← smul_add,Submodule.smul_mem_iff _ hd] at hw
  have hh : trace (b j * Y) * trace (c j * dy p q) = 0 := by
    refine ((h.distinct_a hj.1 hk.1 hjk).cancel _ (trace (b k * Y) * trace (c k * dy p q)) ?_).1
    ext l m
    exact congrFun (hy.both (mem_rows.mp hv l) (mem_rows.mp hw l)) m
  exact mul_ne_zero hyj (h.word.ge hj.1) hh

end FyEdge

end

variable {γ η ξ m n f g u' v' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyGate

variable (h : FyGate a b c s P p q t G r x z)
include h

omit h in
theorem add_width (D : Set I) :
    width b (G ∪ D) ≤ width b G + D.ncard := by
  have hh := finrank_sup_add_finrank_inf_eq (hull b G) (hull b D)
  rw [←hull_union_eq,←width,←width,←width] at hh
  have := width_le b D;omega

theorem private_five (hg : G.ncard = 5) : focus c s G ≤ byRows (F₃ ∙ q) := by
  intro Z hz
  refine FyOrient.ray_shape h.plane h.row h.row_two h.axes h.qx h.rx (h.right hz) ?_
  by_contra hn
  obtain ⟨y,_,ha,hm⟩ := h.split hz hn
  let W := dy (Z *ᵥ x) y
  have hr : W.rank = 1 := dy_rank hn ha.ne
  have hW : seen c W ⊆ t ∪ G := (seen_active _ hm).trans h.scope_t
  have hu := h.wide_of hz hn
  have hw : width b (t ∪ G) = width b t + width b G := by
    have := h.limits;have := h.widths.2;have := h.stats;omega
  have he := FySight.of_full h.formula (dy_rows (mem_span_singleton_self y) _) hW hw
  let D := t ∩ seen c W
  have hd : D.ncard ≤ 1 := h.sparse ha (fun _ hi => h.selected he ha hi)
  have hc : seen c W ⊆ G ∪ D := fun _ hi => or_iff_not_imp_left.mpr
    (fun hn => ⟨(hW hi).resolve_right hn,hi⟩)
  have ht := h.caps.third h.formula.cycle h.length ((cPart_dim _).trans hr)
    (h.formula.cycle.cycle.gives hc).left_space
  have hh : Disjoint G D := Set.disjoint_left.mpr fun _ hi hj => h.confines hj.1 (h.part hi)
  have hs := Set.ncard_union_eq hh
  have := add_width (b := b) (G := G) D
  have := h.stats
  have := Set.ncard_mono hc
  have := h.caps.dyad h.formula.cycle.cycle h.length hr
  have := (h.min.any_five h.formula.cycle.cycle (show W ≠ 0 from dy_ne hn ha.ne)).1
  have h5 : wt c W = 5 := by unfold wt at *;omega
  have := (h.formula.cycle.cycle.five_width h.length hr h5).2.ge.trans (width_mono _ hc)
  omega

end FyGate

theorem FySpur.five_private (h : FySpur a b c s P p q t G) (hg : G.ncard = 5)
    (hc : 2 ≤ fyDim c s G) (hw : width b G ≤ 3) : focus c s G ≤ byRows (F₃ ∙ q) := by
  have he : fyDim c s G = 2 := by
    have := h.stats_c;have := h.lengths;have := h.exact.1;omega
  obtain ⟨r,x,z,H⟩ := h.gate (Or.inl ⟨hg,hw,he⟩)
  exact H.private_five hg

namespace FyGate

variable (h : FyGate a b c s P p q t G r x z)
include h

theorem varies (hg : G.ncard = 7) : ∃ Z ∈ focus c s G, Z *ᵥ x ≠ 0 := by
  by_contra! hz
  have he : focus c s G ≤ byRows (F₃ ∙ q) := fun _ hZ =>
    FyOrient.ray_shape h.plane h.row h.row_two h.axes h.qx h.rx (h.right hZ) (hz _ hZ)
  have hd : finrank F₃ (focus c s G) = 3 := h.stats.resolve_left (by omega) |>.2.2
  have hh := Submodule.eq_of_le_of_finrank_eq he
    (by rw [rows_dim,finrank_span_singleton h.q0,hd])
  have := h.caps.ruling16' h.min h.formula.cycle.cycle h.length (finrank_span_singleton h.q0)
    (s := t ∪ G) (by rw [←hh];exact h.scope_t)
  have := Set.ncard_union_le t G;have := h.five;omega

theorem included (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    focus c s G ≤ rectangle (F₃ ∙ (Z *ᵥ x)) (normal P) ⊔ F₃ ∙ dy p q := by
  intro W hw
  obtain ⟨w,hw',he⟩ := h.expanded hw
  obtain ⟨ha,hc⟩ := h.plane_of hz hx
  rw [hc] at hw'
  obtain ⟨d,e,hd⟩ := ha.expand ha.dim (mem_sup_left (mem_span_singleton_self _))
    (mem_sup_right (mem_span_singleton_self _)) hw'
  have hh : dy w q = d • dy p q + e • dy (Z *ᵥ x) q := by
    rw [← rowFan_apply,hd,map_add,map_smul,map_smul,rowFan_apply,rowFan_apply]
  rw [he,hh]
  exact add_mem (add_mem (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))
    (mem_sup_left (smul_mem _ _ (dy_rect (mem_span_singleton_self _) h.row))))
      (mem_sup_left (dy_rect (h.axis hz hx hw) h.row_two))

theorem rect_in (hg : G.ncard = 7) (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    rectangle (F₃ ∙ (Z *ᵥ x)) (normal P) ≤ focus c s G := by
  have hl := h.included hz hx
  refine le_sup_left.trans (Submodule.eq_of_le_of_finrank_le hl ?_).ge
  have hd : finrank F₃ (focus c s G) = 3 := h.stats.resolve_left (by omega) |>.2.2
  have hh := finrank_sup_add_finrank_inf_eq (rectangle (F₃ ∙ (Z *ᵥ x)) (normal P)) (F₃ ∙ dy p q)
  rw [finrank_span_singleton (dy_ne h.p0 h.q0),ray_rectangle _ hx,dim_inj _ _ (dy_inj hx),
    h.plane] at hh
  rw [hd,ray_rectangle _ hx];omega

theorem common_cap (hz : Z ∈ focus c s G) (hx : Z *ᵥ x ≠ 0) :
    finrank F₃ ↥(hull b G ⊔ byCols (F₃ ∙ (Z *ᵥ x))) ≤ 5 := by
  have hh := finrank_sup_add_finrank_inf_eq (hull b G) (byCols (F₃ ∙ (Z *ᵥ x)))
  rw [cols_dim,finrank_span_singleton hx,← width,inf_comm] at hh
  have := h.product_dim hz hx;have := h.stats;omega

theorem pivot : ∃ i ∈ t, ∀ {w : Set I}, w ⊆ t → width a w < w.ncard → i ∈ w := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ t, a i ∈ hull a (t \ {i}) := by
    by_contra! hn
    have := remove_independent a (Set.Subset.refl t) hn
    have := h.widths.1;have := h.five;omega
  have hh : hull a t ≤ hull a (t \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hn : j = i
    · rwa [hn]
    exact mem_hull _ ⟨hj,hn⟩
  have hv : 4 ≤ width a (t \ {i}) := h.widths.1.ge.trans (finrank_mono hh)
  refine ⟨i,hi,fun {w} hw hr => by_contra (fun he => ?_)⟩
  have ht := width_drop a (show w ⊆ t \ {i} from fun j hj =>
    ⟨hw hj,fun hn => he (by rw [← show j = i from hn];exact hj)⟩)
  rw [Set.ncard_sdiff_singleton_of_mem hi,h.five] at ht
  omega

theorem limit_label (hs : S ≤ focus c s G) (hb : hull b G ≤ H)
    (hy : ∀ Y ∈ perp H, ∀ Z ∈ S, Y * Z = 0)
    (hd : D ⊆ G ∪ active c S) : width b D ≤ finrank F₃ H + 1 := by
  obtain ⟨i,hi,he⟩ := h.pivot
  let V := H ⊔ F₃ ∙ (b i)
  have hl : hull b D ≤ V := by
    refine hull_le.mpr fun j hj => ?_
    rcases hd hj with hg | ⟨Z,hz,hj'⟩
    · exact mem_sup_left (hb (mem_hull b hg))
    by_contra hn
    obtain ⟨Y,hY,hy'⟩ := separator hn
    have hY' := perp_anti (show H ≤ V from le_sup_left) hY
    have hscope : seen b Y ∩ seen c Z ⊆ t := by
      intro k hk
      refine (h.scope_t (seen_active c (hs hz) hk.2)).resolve_right fun hg => ?_
      exact hk.1 (mem_perp'.mp hY' _ (hb (mem_hull _ hg)))
    have hh := he hscope (h.formula.cycle.inter_relation Set.Subset.rfl ⟨hy',hj'⟩ (hy _ hY' _ hz))
    exact hh.1 (mem_perp'.mp hY _ (mem_sup_right (mem_span_singleton_self _)))
  refine (finrank_mono hl).trans ?_
  have hh := finrank_sup_add_finrank_inf_eq H (F₃ ∙ (b i))
  rw [finrank_span_singleton (h.formula.cycle.live22 h.length _)] at hh
  unfold V;omega

theorem three_labels (hs : S ≤ focus c s G)
    (hy : Y ∈ perp (hull b G)) (hz : Z ∈ S) (he : Y * Z = 0)
    (hi : i ∈ seen b Y ∩ seen c Z) :
    3 ≤ (seen b Y ∩ seen c Z).ncard ∧ seen b Y ∩ seen c Z ⊆ t ∩ active c S := by
  have hl : seen b Y ∩ seen c Z ⊆ t := by
    intro k hk
    refine (h.scope_t (seen_active c (hs hz) hk.2)).resolve_right fun hg => ?_
    exact hk.1 (mem_perp_hull.mp hy _ hg)
  refine ⟨?_,fun _ hk => ⟨hl hk,seen_active _ hz hk.2⟩⟩
  by_contra! hn
  have hh := h.formula.cycle.cycle.five_independence h.length h.rank h.weight
    (hl.trans h.word.ge) (Nat.le_of_lt_succ hn)
  exact (h.formula.cycle.inter_relation Set.Subset.rfl hi he).not_ge hh

theorem last_label (hs : S ≤ focus c s G) (hp : S ≤ byCols Q) (hQ : finrank F₃ Q = 1)
    (hd : finrank F₃ S = 2) (hu : (t ∩ active c S).ncard ≤ 3) (hz : Z ∈ S)
    (hi : i ∈ seen b Y ∩ seen c Z) (hy : Y ∈ perp (hull b G ⊔ byCols Q)) :
    byCols Q ≤ hull b G := by
  have hy' := perp_anti (show hull b G ≤ hull b G ⊔ byCols Q from le_sup_left) hy
  have hkill (W) (hw : W ∈ S) : Y * W = 0 :=
    perp_cols_mul (perp_anti (show byCols Q ≤ hull b G ⊔ byCols Q from le_sup_right) hy) (hp hw)
  have he (W) (hw : W ∈ S) (hn : (seen b Y ∩ seen c W).Nonempty) :
      seen b Y ∩ seen c W = t ∩ active c S := by
    obtain ⟨j,hj⟩ := hn
    obtain ⟨ht,hl⟩ := h.three_labels hs hy' hw (hkill W hw) hj
    exact Set.eq_of_subset_of_ncard_le hl (hu.trans ht)
  have hh := he Z hz ⟨i,hi⟩
  have hl : 1 ≤ finrank F₃ (cut c S i) := by
    have := dim_cut c S (seen_active _ hz hi.2)
    unfold cut;omega
  obtain ⟨W,hw,hw0⟩ := nonzero_of_dim hl
  have ht : seen c W ⊆ G := by
    intro j hj
    refine (h.scope_t (seen_active _ (hs hw.1) hj)).resolve_left fun ht => ?_
    have hj' := (hh.ge ⟨ht,seen_active _ hw.1 hj⟩).1
    have hu := he W hw.1 ⟨j,hj',hj⟩
    exact (hu.ge (hh.le hi)).2 hw.2
  have hW := (h.formula.cycle.cycle.gives ht).left_space
  rwa [Submodule.eq_of_le_of_finrank_le (cPart_le.mpr (hp hw.1))
    (by rw [hQ,cPart_dim];exact rank_nonzero hw0)] at hW

theorem private_seven (hg : G.ncard = 7) : False := by
  obtain ⟨Z,hz,hx⟩ := h.varies hg
  let Q : Lines F₃ := F₃ ∙ (Z *ᵥ x)
  let S := rectangle Q (normal P)
  let D := t ∩ active c S
  have hs : S ≤ focus c s G := h.rect_in hg hz hx
  have hp : S ≤ byCols Q := inf_le_left
  have hQ : finrank F₃ Q = 1 := finrank_span_singleton hx
  have hd : finrank F₃ S = 2 := by
    unfold S Q;rw [ray_rectangle _ hx,dim_inj _ _ (dy_inj hx),h.plane]
  have hw : width b (G ∪ D) ≤ 6 := by
    have hh := h.limit_label (D := G ∪ D) hs (H := hull b G ⊔ byCols Q) le_sup_left
      (fun _ hy _ hz => perp_cols_mul (perp_anti le_sup_right hy) (hp hz))
      (Set.union_subset_union Set.Subset.rfl Set.inter_subset_right)
    have hc : finrank F₃ ↥(hull b G ⊔ byCols Q) ≤ 5 := h.common_cap hz hx
    omega
  have hl : byCols Q ≤ hull b (G ∪ D) := by
    obtain ⟨W,hw,hw0⟩ := nonzero_of_dim (A := S) (by omega)
    have ht : seen c W ⊆ G ∪ D := fun _ hi => or_iff_not_imp_left.mpr fun hn =>
      ⟨(h.scope_t (seen_active _ (hs hw) hi)).resolve_right hn,seen_active _ hw hi⟩
    have hW := (h.formula.cycle.cycle.gives ht).left_space
    rwa [Submodule.eq_of_le_of_finrank_le (cPart_le.mpr (hp hw))
      (by rw [hQ,cPart_dim];exact rank_nonzero hw0)] at hW
  have he : (G ∪ D).ncard = 7 + D.ncard := by
    rw [Set.ncard_union_eq (show Disjoint G D from
      Set.disjoint_left.mpr fun _ hi hj => h.confines hj.1 (h.part hi)),hg]
  have hh := h.caps.third_cap h.formula.cycle h.min h.length hQ hl
  have hu : D.ncard ≤ 3 := by omega
  have ht : active c S ⊆ G ∪ D := fun _ hi => or_iff_not_imp_left.mpr fun hn =>
    ⟨(h.scope_t (active_mono _ hs hi)).resolve_right hn,hi⟩
  have hv := (h.caps.pencil h.formula.cycle.cycle hQ hp hd.ge rfl).1.trans (Set.ncard_mono ht)
  have hw' := (h.caps.third h.formula.cycle h.length hQ hl).2.1 (by omega)
  have hb : ¬ hull b (G ∪ D) ≤ hull b G ⊔ byCols Q := by
    intro hn
    have := hw'.trans ((finrank_mono hn).trans (h.common_cap hz hx));omega
  obtain ⟨i,hi,hb'⟩ : ∃ i ∈ G ∪ D, b i ∉ hull b G ⊔ byCols Q := by
    by_contra! hno;exact hb (hull_le.mpr hno)
  obtain ⟨Y,hy,hi'⟩ := separator hb'
  obtain ⟨W,hW,hwi⟩ := (show i ∈ D from hi.resolve_left (fun hn => hb' (mem_sup_left (mem_hull _ hn)))).2
  have hc := h.last_label hs hp hQ hd hu hW ⟨hi',hwi⟩ hy
  have hwidth := h.limit_label (D := G ∪ D) hs (H := hull b G) le_rfl
    (fun _ hy _ hz => perp_cols_mul (perp_anti hc hy) (hp hz))
    (Set.union_subset_union Set.Subset.rfl Set.inter_subset_right)
  rw [← width] at hwidth
  have := h.stats;omega

end FyGate

theorem FySpur.seven_private (h : FySpur a b c s P p q t G) (hg : G.ncard = 7)
    (hc : 3 ≤ fyDim c s G) : 5 ≤ width b G := by
  by_contra! hn
  have he : fyDim c s G = 3 := by have := h.stats_c;omega
  obtain ⟨r,x,z,H⟩ := h.gate (Or.inr ⟨hg,Nat.le_of_lt_succ hn,he⟩)
  exact H.private_seven hg

end

structure FyPlain (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) : Prop extends FyChart a b c s P p q t γ where
  few : toFyChart.partners.ncard ≤ 1

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

include h in
theorem sizes : s.ncard = 17 ∧ sᶜ.ncard = 5 := ⟨h.exact.1,h.exact.2.symm ▸ h.five⟩

theorem dims : 6 ≤ h.grid.k ∧ h.grid.k ≤ 8 :=
  ⟨h.not_five h.few,by have := h.range;have := h.sizes;omega⟩

theorem amounts : total h.grid.points h.grid.m + h.grid.off.ncard = 17 :=
  h.grid.population.trans h.sizes.1

theorem passive : (h.grid.k = 7 → h.grid.off.ncard ≤ 2) ∧ (h.grid.k = 8 → h.grid.off.ncard ≤ 1) :=
  ⟨h.off_bound.2.2.2 h.sizes.1,h.off_bound.2.2.1 h.sizes.1⟩

theorem local_c (hQ : Q ∈ h.grid.points) :
    h.grid.m Q ≤ 7 ∧ h.grid.p Q ≤ 2 ∧
    (1 ≤ h.grid.p Q → 4 ≤ h.grid.m Q) ∧ (h.grid.p Q = 2 → h.grid.m Q = 7 ∧ h.grid.t Q = 2) ∧
    (1 ≤ h.grid.p Q → h.grid.m Q = 4 → h.grid.t Q = 1) := by
  have hh := h.spot_c hQ
  have := h.sizes
  have := h.grid.ptam Q
  have hw := (h.g_costs hQ).2.2
  refine ⟨by omega,by omega,by omega,fun he => ?_,fun hp h4 => ?_⟩
  · have hg : h.grid.m Q = 7 := by omega
    have := (h.spot hQ).seven_private hg (by rw [h.c_dim hQ];omega)
    omega
  have h9 := (h.spot hQ).nine_bound (by rw [h.c_dim hQ];omega)
    (by change _ + h.grid.m Q = 9;omega)
  have he := finrank_sup_add_finrank_inf_eq (hull b sᶜ) (hull b (h.grid.g Q))
  rw [←hull_union_eq,←width,←width,←width,h.exact.2,h.widths.2] at he
  rw [h.exact.2] at h9
  omega

theorem local_b (hQ : Q ∈ h.grid.points) :
    1 ≤ h.grid.a Q ∧ h.grid.m Q + h.grid.k ≤ h.grid.a Q + 10 ∧
    (1 ≤ h.grid.t Q → h.grid.t Q + 2 ≤ h.grid.m Q) ∧
    (h.grid.m Q + h.grid.k = h.grid.a Q + 10 → 5 ≤ h.grid.m Q ∧
      (1 ≤ h.grid.p Q → 6 ≤ h.grid.m Q)) := by
  have := h.local_stats hQ
  have := h.sizes
  omega

def fixed : Set (Lines F₃) :=
  {Q ∈ h.grid.points | h.grid.m Q = 5 ∧ 1 ≤ h.grid.p Q ∧ 2 ≤ h.grid.t Q}

theorem fix_row (hq : Q ∈ h.fixed) :
    focus c s (h.grid.g Q) ≤ byRows (F₃ ∙ q) ∧ 2 ≤ fyDim c s (h.grid.g Q) := by
  have := (h.g_costs hq.1).2.2
  have := hq.2
  have hc : 2 ≤ fyDim c s (h.grid.g Q) := by rw [h.c_dim hq.1];omega
  exact ⟨(h.spot hq.1).five_private hq.2.1 hc (by omega),hc⟩

theorem one_fixed : h.fixed.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  intro Q hQ R hR
  by_contra hn
  obtain ⟨hq,hq'⟩ := h.fix_row hQ
  obtain ⟨hr,hr'⟩ := h.fix_row hR
  let T := focus c s (h.grid.g Q)
  let U := focus c s (h.grid.g R)
  have he : T ⊓ U ≤ perp (hull c s) := by
    refine fun Z hz => mem_perp_hull.mpr (fun i hi => ?_)
    by_cases hit : i ∈ h.grid.g Q
    · exact mem_perp_hull.mp hz.2 _ ⟨hi,Set.disjoint_left.mp (h.grid.g_disj hn) hit⟩
    exact mem_perp_hull.mp hz.1 _ ⟨hi,hit⟩
  have hh := finrank_mono he
  rw [h.anchor,finrank_span_singleton (dy_ne h.p0 h.q0)] at hh
  have hd : T ⊔ U = byRows (F₃ ∙ q) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hq hr) ?_
    have := finrank_sup_add_finrank_inf_eq T U
    change 2 ≤ finrank F₃ T at hq';change 2 ≤ finrank F₃ U at hr'
    rw [rows_dim,finrank_span_singleton h.q0];omega
  have hm := h.caps.ruling16' h.min h.formula.cycle.cycle h.length (finrank_span_singleton h.q0)
    (s := sᶜ ∪ (h.grid.g Q ∪ h.grid.g R)) (by
      rw [←hd]
      refine (active_mono _ (show T ⊔ U ≤ focus c s (h.grid.g Q ∪ h.grid.g R) from
        sup_le (perp_anti (hull_mono c (Set.sdiff_subset_sdiff_right Set.subset_union_left)))
          (perp_anti (hull_mono c (Set.sdiff_subset_sdiff_right Set.subset_union_right))))).trans
            (focus_scope _ _ _))
  have := hm.trans (Set.ncard_union_le _ _)
  have hh := Set.ncard_union_le (h.grid.g Q) (h.grid.g R)
  have := hQ.2.1;have := hR.2.1;have := h.sizes;unfold FyArray.m at *;omega

end FyPlain

end

theorem FyArray.equal {ρ : Set (Lines F₃)} {f g : Lines F₃ → ℕ}
    (h : ∀ Q ∈ ρ, f Q ≤ g Q) (he : FyArray.total ρ g ≤ FyArray.total ρ f) :
    ∀ Q ∈ ρ, f Q = g Q := by
  intro Q hQ
  exact (Finset.sum_eq_sum_iff_of_le (s := ρ.toFinset)
    (fun Q hQ => h Q (Set.mem_toFinset.mp hQ))).mp
      (le_antisymm (FyArray.total_le h) he) Q (Set.mem_toFinset.mpr hQ)

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem free_local (hk : h.grid.k = 6) (hq : Q ∈ h.grid.points) :
    3 * h.grid.a Q ≤ h.grid.m Q + fee h.fixed Q ∧
      3 ≤ h.grid.m Q ∧ h.grid.a Q ≤ 2 := by
  have := h.free_six hk h.few Q hq
  have := h.grid.o_bound Q
  have := h.grid.overlap Q
  have := h.five_r
  have := h.local_b hq
  have := h.local_c hq
  unfold fee fixed;simp only [Set.mem_ofPred,hq,true_and]
  split_ifs <;> omega

theorem free_tally (hk : h.grid.k = 6) :
    h.fixed.ncard = 1 ∧ h.grid.off.ncard = 0 ∧
      ∀ Q ∈ h.grid.points, 3 * h.grid.a Q = h.grid.m Q + fee h.fixed Q := by
  have hh (Q) (hQ : Q ∈ h.grid.points) := (h.free_local hk hQ).1
  have he := total_le hh
  have hi : h.fixed ⊆ h.grid.points := fun _ h => h.1
  have hf := h.grid.k_exact (h.free_six hk h.few)
  rw [total_add,total_mul,fee_total hi,←hf,hk] at he
  have := h.one_fixed;have := h.amounts
  refine ⟨by omega,by omega,FyArray.equal hh ?_⟩
  rw [total_add,total_mul,fee_total hi,←hf,hk]
  omega

theorem free_line (hk : h.grid.k = 6) (hl : finrank F₃ L = 2) :
    9 ≤ (s \ h.grid.band L).ncard := by
  by_contra! hsmall
  obtain ⟨_,ho,he⟩ := h.free_tally hk
  let ρ := h.grid.points \ lanes L
  have hv := total_eq (ρ := ρ) (fun Q hQ => he Q hQ.1)
  rw [total_add,total_mul] at hv
  have hf := h.grid.n_out L
  change total ρ h.grid.m ≤ (s \ h.grid.band L).ncard ∧
    (s \ h.grid.band L).ncard ≤ total ρ h.grid.m + h.grid.off.ncard at hf
  have hm := total_mono (show ρ ⊆ h.grid.points from Set.sdiff_subset) (fee h.fixed)
  rw [fee_total (show h.fixed ⊆ h.grid.points from fun _ hi => hi.1)] at hm
  have := h.one_fixed
  have := h.band_values hl
  have hw : h.grid.b (s \ h.grid.band L) = 1 ∧ total ρ (fee h.fixed) = 1 := by omega
  obtain ⟨Q,hQ,hf⟩ := FyArray.some_lt (f := fun _ => 0) (g' := fee h.fixed) (ρ := ρ)
    (by rw [total_const,hw.2];omega)
  have hq : Q ∈ h.fixed := by by_contra hn;simp [fee,hn] at hf
  have hh := h.grid.bmono (h.grid.marks_g hQ)
  unfold ρ at hh
  rw [h.grid.b_away,h.grid.marks_here] at hh
  have ha : h.grid.a Q ≤ 1 := hh.trans hw.1.le
  have := hq.2.2.2;have := h.grid.t_a Q;omega

theorem free_arc (hk : h.grid.k = 6) : h.grid.points.ncard ≤ 4 := by
  refine FyArray.arc h.grid.valid (fun L hl => ?_)
  have := h.free_line hk hl
  have := h.sizes
  have := Set.ncard_sdiff_add_ncard_of_subset (show h.grid.band L ⊆ s from h.grid.band_in _)
  have := (le_each (ρ := h.grid.points ∩ lanes L) (fun Q hQ => (h.free_local hk hQ.1).2.1)).trans
    (h.grid.n_line _).1
  omega

theorem not_six : 7 ≤ h.grid.k := by
  by_contra! hsmall
  have hk : h.grid.k = 6 := by have := h.dims;omega
  obtain ⟨h1,_,he⟩ := h.free_tally hk
  obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show h.fixed.ncard ≠ 0 from
    ne_of_eq_of_ne h1 one_ne_zero)
  have hv (R) (hr : R ∈ h.grid.points) : h.grid.a R ≤ 1 + fee h.fixed R := by
    by_cases hn : Q = R
    · have hR : R ∈ h.fixed := hn ▸ hQ
      simp only [fee,hR,ite_true]
      exact (h.free_local hk hr).2.2
    have hl := join_dim (h.grid.point_dim hQ.1) (h.grid.point_dim hr) hn
    have := h.free_line hk hl
    have := h.band_pair hQ.1 hr hn (L := Q ⊔ R) le_sup_left le_sup_right
    have := h.sizes;have := hQ.2.1;have := he R hr
    omega
  have hh := total_le hv
  rw [total_add,total_const,fee_total (show h.fixed ⊆ h.grid.points from fun _ hi => hi.1),
    ←h.grid.k_exact (h.free_six hk h.few)] at hh
  have := h.free_arc hk;omega

theorem pair_bounds (hq : Q ∈ h.grid.points) (hr : R ∈ h.grid.points) (hn : Q ≠ R) :
    let m := h.grid.m Q + h.grid.m R
    let d := h.grid.a Q + h.grid.a R
    (m + h.grid.k ≤ d + 10 ∨ 7 ≤ m) ∧
    (m + h.grid.k ≤ d + 11 ∨ 10 ≤ m) ∧
    (m + h.grid.k ≤ d + 12 ∨ 12 ≤ m) := by
  have hh := join_dim (h.grid.point_dim hq) (h.grid.point_dim hr) hn
  have he := h.band_short hh (Set.union_subset
    (h.grid.in_band (show Q ≤ Q ⊔ R from le_sup_left))
    (h.grid.in_band (show R ≤ Q ⊔ R from le_sup_right)))
  have ht := (h.costs (G := h.grid.g Q ∪ h.grid.g R)
    (Set.union_subset (h.grid.g_in Q) (h.grid.g_in R))).2.1
  rw [h.grid.pair_add (h.grid.point_dim hq) (h.grid.point_dim hr) hn] at ht
  rw [Set.ncard_union_eq (h.grid.g_disj hn)] at ht he
  have := h.sizes
  dsimp only [FyArray.m];omega

theorem private_width (hQ : Q ∈ h.grid.points) (hp : 1 ≤ h.grid.p Q) (h5 : h.grid.m Q = 5) :
    h.grid.t Q ≤ 2 := by
  by_contra! hsmall
  have hG := h.spot hQ
  have hc : 2 ≤ fyDim c s (h.grid.g Q) := by rw [h.c_dim hQ];omega
  have hb : width b (sᶜ ∪ h.grid.g Q) ≤ 6 := by
    have hh := finrank_sup_add_finrank_inf_eq (hull b sᶜ) (hull b (h.grid.g Q))
    rw [←hull_union_eq,←width,←width,←width,h.exact.2,h.widths.2] at hh
    rw [h.exact.2];have := (h.g_costs hQ).2.2;omega
  have hl := (hG.seven_or_line hc hb).2
  have hr := hG.five_private h5 hc (by have := (h.g_costs hQ).2.2;omega)
  have he : focus c s (h.grid.g Q) ≤ F₃ ∙ dy p q :=
    fun _ hi => FyOrient.both_rays h.q0 (hr hi) (hl hi)
  have := finrank_mono he
  rw [finrank_span_singleton (dy_ne h.p0 h.q0)] at this
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (hc.trans this)

def triples := {Q ∈ h.grid.points | h.grid.m Q = 3 ∧ h.grid.a Q = 1}

def wide := {Q ∈ h.grid.points | h.grid.m Q = h.grid.a Q + 3}

theorem triple_shortening (hk : h.grid.k = 7) (hQ : Q ∈ h.triples) :
    h.grid.off.ncard ≤ 1 := by
  have := h.single_slice (n := 5) hQ.1
  have := hQ.2;have := h.sizes;omega

theorem one_triple (hk : h.grid.k = 7) : h.triples.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr fun Q hQ R hR => by_contra fun hn => ?_
  have := h.pair_slice (n := 6) hQ.1 hR.1 hn
  have := hQ.2;have := hR.2;have := h.sizes;omega

theorem indep_seven (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points)
    (he : h.grid.t Q = h.grid.a Q) :
    1 ≤ h.grid.o Q ∧
      (Q ∈ h.triples ∨ (h.grid.o Q = 2 ∧
        ((h.grid.a Q = 2 ∧ (h.grid.m Q = 4 ∨ h.grid.m Q = 5)) ∨
          (h.grid.a Q = 3 ∧ h.grid.m Q = 6)))) := by
  have := h.grid.o_bound Q
  have := h.grid.overlap Q
  have := h.local_b hQ
  have := h.local_c hQ
  have := h.five_r
  have := h.private_width hQ
  unfold triples;simp only [Set.mem_ofPred,hQ,true_and]
  omega

theorem band_out (hl : finrank F₃ L = 2) :
    5 ≤ total (h.grid.points \ lanes L) h.grid.m + h.grid.off.ncard := by
  refine le_trans ?_ (h.grid.n_out L).2
  change 5 ≤ (s \ h.grid.band L).ncard
  have := h.band_values hl;omega

theorem no_mixed (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points)
    (ht : h.grid.t Q = h.grid.a Q) (hr : h.grid.t R < h.grid.a R) : False := by
  have hn : Q ≠ R := by intro he;rw [he] at ht;omega
  have he : (h.grid.prune Q).k ≤ (h.grid.prune Q).r + 1 := by
    have := (h.indep_seven hk hQ ht).1
    have := h.grid.prune_k Q;have := h.grid.prune_r Q
    have := h.grid.overlap Q;have := h.five_r;omega
  have hh : (h.grid.prune Q).t R < (h.grid.prune Q).a R := by
    rw [h.grid.prune_t ht hn,h.grid.prune_a hn];exact hr
  obtain ⟨L,hl,_,_,hp⟩ := (h.grid.prune Q).codim_one he hh
  have hu : h.grid.points \ lanes L ⊆ h.triples := by
    intro A hA
    have hf : h.grid.t A = h.grid.a A := by
      by_cases ha : Q = A
      · rwa [←ha]
      have hv := hp A (fun he => hA.2 ⟨h.grid.point_dim hA.1,he⟩)
      have := (h.grid.prune Q).ptam A
      rw [h.grid.prune_t ht ha,h.grid.prune_a ha] at this
      rw [h.grid.prune_a ha] at hv;omega
    have := h.grid.loose hf hr
    have := h.five_r
    exact (h.indep_seven hk hA.1 hf).2.resolve_right (by omega)
  have he := (h.band_out hl).trans (Nat.add_le_add_right (total_mono hu _) _)
  rw [total_eq (g' := fun _ => 3) (fun _ hi => hi.2.1),total_const] at he
  have := h.one_triple hk;have := h.passive.1 hk
  obtain ⟨A,hA⟩ := Set.nonempty_of_ncard_ne_zero (show h.triples.ncard ≠ 0 by omega)
  have := h.triple_shortening hk hA
  omega

theorem no_large_pair (hk : h.grid.k = 7) (hq : Q ∈ h.wide) (hr : R ∈ h.wide)
    (ht : h.grid.t Q = h.grid.a Q) (hu : h.grid.t R = h.grid.a R) (hn : Q ≠ R) : False := by
  obtain ⟨_,hh⟩ := h.indep_seven hk hq.1 ht
  obtain ⟨_,hi⟩ := h.indep_seven hk hr.1 hu
  have := h.pair_bounds hq.1 hr.1 hn
  have := hq.2;have := hr.2
  unfold triples at hh hi
  simp only [Set.mem_ofPred,hq.1,hr.1,true_and] at hh hi
  have hm := h.grid.t_total (ρ := {Q,R}) Set.Subset.rfl (h.grid.marks_in _)
  have hv := Set.ncard_sdiff_add_ncard_of_subset (h.grid.marks_in {Q,R})
  rw [h.grid.tally] at hv
  change _ ≤ h.grid.k at hm
  change (s \ h.grid.marks {Q,R}).ncard + _ = s.ncard at hv
  simp only [total,Set.toFinset_insert,Set.toFinset_singleton,sum_insert (show Q ∉ ({R} : Finset _) by
    simpa),sum_singleton] at hv hm
  have := h.sizes
  have he := h.slice_bound (n := 5) (G := s \ h.grid.marks {Q,R}) Set.sdiff_subset
  omega

theorem no_large_with_triple (hk : h.grid.k = 7) (hq : Q ∈ h.wide) (hr : R ∈ h.triples)
    (ht : h.grid.t Q = h.grid.a Q) : False := by
  obtain ⟨_,hh⟩ := h.indep_seven hk hq.1 ht
  have hn : Q ≠ R := by
    intro he
    have := hq.2;rw [he] at this;have := hr.2;omega
  have := h.pair_bounds hq.1 hr.1 hn
  have := hq.2;have := hr.2
  unfold triples at hh
  simp only [Set.mem_ofPred,hq.1,true_and] at hh
  omega

theorem no_free (hk : h.grid.k = 7) (he : ∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q) :
    False := by
  have ht := h.grid.k_exact he
  have hw : h.wide.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun Q hQ R hR => by_contra (h.no_large_pair hk hQ hR (he _ hQ.1) (he _ hR.1)))
  have ha (Q) (hQ : Q ∈ h.grid.points) : 2 ≤ h.grid.a Q + fee h.triples Q := by
    unfold fee
    by_cases hr : Q ∈ h.triples
    · rw [ite_eq_left hr];exact Nat.add_le_add_right (h.local_b hQ).1 1
    rcases (h.indep_seven hk hQ (he _ hQ)).2.resolve_left hr with ⟨_,hh⟩
    omega
  have hv := le_each ha
  rw [total_add,fee_total (show h.triples ⊆ h.grid.points from fun _ hi => hi.1),←ht,hk] at hv
  have hm (Q) (hQ : Q ∈ h.grid.points) :
      h.grid.m Q ≤ h.grid.a Q + 2 + fee h.wide Q := by
    have := h.local_b hQ
    unfold fee wide
    simp only [Set.mem_ofPred,hQ,true_and]
    split_ifs <;> omega
  have hh := total_le hm
  rw [total_add,total_add,total_const,fee_total (show h.wide ⊆ h.grid.points from fun _ hi => hi.1),
    ←ht,hk] at hh
  have := h.passive.1 hk;have := h.one_triple hk;have := h.amounts
  obtain ⟨R,hR⟩ := Set.nonempty_of_ncard_ne_zero (show h.triples.ncard ≠ 0 by omega)
  have := h.triple_shortening hk hR
  obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show h.wide.ncard ≠ 0 by omega)
  exact h.no_large_with_triple hk hQ hR (he _ hQ.1)

theorem full : ∀ Q ∈ h.grid.points, h.grid.t Q < h.grid.a Q := by
  by_cases hk : h.grid.k = 7
  · intro Q hQ
    by_contra! hsmall
    have hh : ¬ (∀ Q ∈ h.grid.points, h.grid.t Q = h.grid.a Q) := h.no_free hk
    push Not at hh
    obtain ⟨R,_,hr⟩ := hh
    exact h.no_mixed hk hQ (le_antisymm (h.grid.t_a _) hsmall)
      (lt_of_le_of_ne (h.grid.t_a _) hr)
  exact h.top_active (by have := h.sizes;have := h.dims;have := h.not_six;omega)

end FyPlain

end

structure FySlope (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) (E₀ : Lines F₃) (x n : V F₃) : Prop
    extends FyPlain a b c s P p q t γ where
  seven : toFyPlain.grid.k = 7
  qx : q ⬝ᵥ x = 0
  xout : x ∉ P
  unit : n ⬝ᵥ γ = 1
  axis : finrank F₃ E₀ = 1
  values : (hull a t).map (evalColumn x) = E₀
  physical_eq : hull a t ⊓ (evalColumn x).ker = byRows (F₃ ∙ q)

theorem FyPlain.slope {γ : V F₃} (h : FyPlain a b c s P p q t γ)
    (hk : h.grid.k = 7) : ∃ E₀ x n, FySlope a b c s P p q t γ E₀ x n := by
  obtain ⟨r,hr,hqr⟩ := h.basis_row
  obtain ⟨x,hr',hq'⟩ := hqr.symm.dual_first
  have he : hull a t ⊓ (evalColumn x).ker = byRows (F₃ ∙ q) := by
    refine le_antisymm ?_ (le_inf h.true_a (fun _ hy => FyOrient.ray_kills hy hq'))
    intro Y hy
    exact FyOrient.ray_shape (plane_normal h.line) h.row hr hqr hq' hr'
      (h.physical (hull_mono _ h.confines hy.1)) hy.2
  have hh := dim_map (evalColumn x) (hull a t)
  rw [he,rows_dim,finrank_span_singleton h.q0,← width,h.widths.1] at hh
  have ho : x ∉ P := fun hy => one_ne_zero (hr'.symm.trans (normal_mem.mp hr _ hy))
  obtain ⟨n,hn,_⟩ := (show Apart F₃ γ x from
    ⟨h.basis0,by rw [←show fyPt γ = F₃ ∙ γ from rfl,h.regular];exact ho⟩).dual_first
  exact ⟨_,x,n,h,hk,hq',ho,(dotProduct_comm _ _).trans hn,by omega,rfl,he⟩

section

open TightRay FiveOuter FyArray FyProd

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' E₀ : Lines F₃}
    {d d' d₀ : s → F₃} {α β : F₃}

namespace FySlope

variable (h : FySlope a b c s P p q t γ E₀ x n)

abbrev Vspace (_h : FySlope a b c s P p q t γ E₀ x n) := (byCols (normal (F₃ ∙ q))).map (byCols P).mkQ

def good (Q : Lines F₃) := Disjoint (h.grid.W (h.grid.g Q)) h.Vspace

section

include h

theorem sub_plane : P ≤ normal (F₃ ∙ q) := by
  rw [← normal_normal P]
  exact FyArray.reverse ((span_singleton_le_iff_mem _ _).mpr h.row)

theorem x_plane : x ∈ normal (F₃ ∙ q) := by
  refine normal_mem.mpr fun y hy => ?_
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hy
  rw [dotProduct_smul,dotProduct_comm,h.qx,smul_zero]

theorem at_t (hi : i ∈ t) : a i *ᵥ x ∈ E₀ :=
  h.values.le ⟨_,mem_hull _ hi,rfl⟩

theorem internal (hi : h.grid.w i ∈ h.Vspace) :
    c i ∈ byCols (normal (F₃ ∙ q)) := by
  obtain ⟨X,hx,he⟩ := hi
  have hh : c i - X ∈ byCols P := by
    rw [← Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_sub]
    exact sub_eq_zero.mpr he.symm
  simpa using add_mem ((cols_sub h.sub_plane) hh) hx

theorem physical_bound (hh : ∀ i ∈ G, h.grid.w i ∈ h.Vspace) : G.ncard ≤ 6 :=
  h.caps.six_cols h.min h.formula.cycle.cycle h.length (plane_normal (finrank_span_singleton h.q0))
    (hull_le.mpr (fun _ hi => h.internal (hh _ hi)))

theorem quotient_bound (ha : h.grid.b G ≤ 2) : G.ncard ≤ 7 := by
  rw [h.Wrank] at ha
  have hb : finrank F₃ ↥(perp (byCols P) ⊓ perp (hull c G)) ≥ 4 := by
    have := read_sum c (perp (byCols P)) G
    have := perp_dim (byCols P)
    rw [cols_dim,h.line] at this
    unfold fyRead at ha;omega
  have hh := h.caps.block h.formula.cycle.cycle.flip (plane_normal h.line)
    (flip_subset (T := byRows (normal P)) (S := perp (byCols P) ⊓ perp (hull c G))
      (by rw [←perp_cols];exact inf_le_left))
    (s := Gᶜ) (by rw [flip_active];exact (active_mono _ inf_le_right).trans (perp_scope _ _))
  rw [turn_dim] at hh;have := hh.2.1 hb;have := ncard_parts G;have := h.length;omega

theorem narrow (hq : finrank F₃ Q = 1) (hne : Q ≠ E₀) :
    finrank F₃ ↥(byCols Q ⊓ hull a sᶜ) ≤ 1 := by
  obtain ⟨v,hv,rfl⟩ := FyArray.axis hq
  have hh : byCols (fyPt v) ⊓ hull a t ≤ rectangle (fyPt v) (F₃ ∙ q) := by
    refine le_inf inf_le_left (fun X hX => h.physical_eq.le ⟨hX.2,?_⟩)
    have h1 : X *ᵥ x ∈ fyPt v := cPart_le.mpr hX.1 ⟨x,rfl⟩
    have h2 : X *ᵥ x ∈ E₀ := h.values.le ⟨X,hX.2,rfl⟩
    change X *ᵥ x = 0
    by_contra hn
    have he := finrank_span_singleton (K := F₃) hn
    exact hne ((Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr h1)
      (he.trans hq.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr h2)
        (he.trans h.axis.symm)))
  rw [h.exact.2]
  exact (finrank_mono hh).trans (by
    rw [ray_rectangle _ hv,dim_inj _ _ (dy_inj hv),finrank_span_singleton h.q0])

theorem one_brief (hr : ∀ Q ∈ ρ, h.brief Q ∧ Q ≠ E₀) : ρ.ncard ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.mpr ?_
  intro Q hQ L hL
  obtain ⟨⟨hq,Y,hy,hy0,hy'⟩,hne⟩ := hr Q hQ
  obtain ⟨⟨hl,Z,hz,hz0,hz'⟩,hl'⟩ := hr L hL
  obtain ⟨hry,hw,hu,hu'⟩ := h.short hq (h.narrow hq hne) hy hy0 hy'
  obtain ⟨hrz,hv,ht,ht'⟩ := h.short hl (h.narrow hl hl') hz hz0 hz'
  by_contra hn
  refine h.clash hry hrz ⟨hy0,?_⟩ hw hv hu hu' ht ht'
  intro ha
  have hh : Z ∈ byCols Q := (span_singleton_le_iff_mem _ _).mpr hy ha
  exact hn ((Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hh)
    ((cPart_dim _).trans (hrz.trans hq.symm))).symm.trans
      (Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr hz) ((cPart_dim _).trans (hrz.trans hl.symm))))

theorem single (hq : finrank F₃ Q = 1) (hy : Y ∈ byCols Q) (h0 : Y ≠ 0)
    (ht : (seen b Y ∩ s).ncard ≤ 1) : Q = E₀ := by
  by_contra hn
  obtain ⟨_,hw,hu,_⟩ := h.short hq (h.narrow hq hn) hy h0 (by omega)
  have := Set.ncard_union_le (seen b Y ∩ s) (seen b Y ∩ sᶜ)
  rw [Set.inter_union_compl,←wt] at this;omega

end

abbrev Kspace (_h : FySlope a b c s P p q t γ E₀ x n) := FyAngle.saved a c γ P s

abbrev action (_h : FySlope a b c s P p q t γ E₀ x n) (u : V F₃) :=
  FyProd.synth (FyProd.line (FyAngle.lift a u) c) s

abbrev bottom := FyProd.synth (fun i => dy (h.grid.l i) (n ᵥ* c i)) s

theorem computed (m y : V F₃) (Y : M F₃) (ho : ∀ i ∈ t, trace (a i * dy m y) = 0) :
    h.action m (words b s Y) y = dy m y * Y := by
  rw [h.formula.output,synthesis,LinearMap.sum_apply]
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have hh : i ∉ s := fun hs => hi ⟨⟨i,hs⟩,rfl⟩
    rw [ho i (h.exact.2.le hh),zero_mul,zero_smul]
  intro i
  rw [LinearMap.smul_apply,FyProd.line,eval_term,smul_smul,dy,mul_vecMulVec,trace_vecMulVec,
    mul_comm (words b s Y i)]
  rfl

theorem at_gamma (y : V F₃) (Y : M F₃) :
    h.action γ (words b s Y) y = dy γ y * Y :=
  h.computed _ _ _ (fun _ hi => by_contra (fun he =>
    h.confines hi (h.scope.le ⟨_,dy_cols h.basis y,he⟩)))

theorem at_x (hy : y ∈ normal E₀) (Y : M F₃) :
    h.action x (words b s Y) y = dy x y * Y := by
  refine h.computed _ _ _ (fun i hi => ?_)
  rw [dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact normal_mem.mp hy _ (h.at_t hi)

theorem bottom_action (y : V F₃) (d : s → F₃) :
    y ᵥ* h.bottom d = n ᵥ* h.action γ d y := by
  rw [synthesis,synthesis,LinearMap.sum_apply,vecMul_sum,vecMul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [vecMul_smul,dy,vecMul_vecMulVec,dotProduct_comm,
    LinearMap.smul_apply,FyProd.line,eval_term,vecMul_smul,vecMul_smul]

theorem bottom_read (Y : M F₃) : h.bottom (words b s Y) = Y := by
  have hh (y : V F₃) : y ᵥ* h.bottom (words b s Y) = y ᵥ* Y := by
    rw [h.bottom_action,h.at_gamma,dy,vecMulVec_mul,vecMul_vecMulVec,h.unit,one_smul]
  ext i j
  have he := hh (Pi.single i 1)
  rw [single_one_vecMul,single_one_vecMul] at he
  exact congrFun he j

theorem gamma_col (hd : d ∈ h.Kspace) (y : V F₃) : h.action γ d y ∈ byCols P := by
  have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp hd) y
  rw [synthesis,LinearMap.sum_apply,LinearMap.zero_apply] at hh
  refine (Submodule.Quotient.mk_eq_zero _).mp ?_
  change (byCols P).mkQ (h.action γ d y) = 0
  rw [synthesis,LinearMap.sum_apply,map_sum]
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) hh
  rw [LinearMap.smul_apply,FyProd.line,eval_term,map_smul,map_smul,LinearMap.smul_apply,FyProd.line,eval_term]

abbrev liftable (_h : FySlope a b c s P p q t γ E₀ x n) (d : s → F₃) :=
  d ∈ (words b s).range

theorem included : (words b s).range ≤ h.Kspace :=
  FyAngle.included h.toRulingFrame h.basis

theorem split (hd₀ : d₀ ∈ h.Kspace) (hn : ¬ h.liftable d₀) (hd : d ∈ h.Kspace) :
    ∃ α : F₃, h.liftable (d - α • d₀) := by
  let T := (words b s).range
  have ht : finrank F₃ T = 9 := (read_rank b s).trans h.toFiveRay.full
  have hk : finrank F₃ h.Kspace = 10 := by
    have hh := dim_kernel (FyProd.line h.grid.l h.grid.w) s
    change h.grid.k + finrank F₃ h.Kspace = s.ncard at hh
    rw [h.seven,h.sizes.1] at hh
    omega
  have he : T ⊔ F₃ ∙ d₀ = h.Kspace := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le h.included ((span_singleton_le_iff_mem _ _).mpr hd₀)) ?_
    have hl := finrank_lt_finrank_of_lt (show T < T ⊔ F₃ ∙ d₀ from
      lt_of_le_not_ge le_sup_left (fun hu => hn (hu (mem_sup_right (mem_span_singleton_self _)))))
    omega
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp (he.ge hd)
  obtain ⟨α,rfl⟩ := mem_span_singleton.mp hw
  exact ⟨α,by rw [←he,add_sub_cancel_right];exact hv⟩

abbrev residual (d : s → F₃) :=
  (byCols P).mkQ.comp (h.action x d - (Lemmata.MatmulRank23.Ternary.fan x).comp (h.bottom d).vecMulLinear)

theorem residual_eq (d : s → F₃) (y : V F₃) :
    h.residual d y = (byCols P).mkQ (h.action x d y) -
      (byCols P).mkQ (dy x (y ᵥ* h.bottom d)) := by
  rw [← map_sub];rfl

theorem residual_lift (hd : h.liftable d) (hy : y ∈ normal E₀) :
    h.residual d y = 0 := by
  obtain ⟨Y,rfl⟩ := hd
  rw [h.residual_eq,h.bottom_read,h.at_x hy,dy,vecMulVec_mul,sub_self]

theorem residual_pair (hd : h.liftable (d - α • d₀)) (hy : y ∈ normal E₀) :
    h.residual d y = α • h.residual d₀ y := by
  have hh := h.residual_lift hd hy
  rw [h.residual_eq,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    map_sub,map_smul,map_sub,map_smul,vecMul_sub,vecMul_smul,← fan_apply,map_sub,map_smul,
    map_sub,map_smul,sub_sub_sub_comm] at hh
  rw [h.residual_eq,h.residual_eq,smul_sub]
  exact sub_eq_zero.mp hh

abbrev limited (G : Set I) (d : s → F₃) := ∀ i : s, i.val ∉ G → d i = 0

def pulse (Q : Lines F₃) (d : s → F₃) :=
  d ∈ h.Kspace ∧ d ≠ 0 ∧ ∃ G ⊆ h.grid.g Q, G.ncard ≤ 2 ∧ limited G d

theorem pulse_in (hd : h.pulse Q d) : limited (h.grid.g Q) d := by
  obtain ⟨_,_,G,hg,_,hz⟩ := hd
  exact fun i hi => hz i (fun hn => hi (hg hn))

theorem slot (hd : d ≠ 0) : ∃ i : s, d i ≠ 0 := by
  by_contra! hz
  exact hd (funext hz)

theorem pulse_apply (hd : h.pulse Q d) : ∃ i : s, i.val ∈ h.grid.g Q ∧ d i ≠ 0 := by
  obtain ⟨i,hi⟩ := slot hd.2.1
  exact ⟨i,by_contra (fun he => hi (h.pulse_in hd i he)),hi⟩

theorem pulse_dim (hd : h.pulse Q d) : finrank F₃ Q = 1 := by
  obtain ⟨i,hi,_⟩ := h.pulse_apply hd
  exact h.grid.g_one hi

theorem shorten (hg : G ⊆ h.grid.g Q) (hh : G.ncard ≤ 2)
    (hn : h.grid.d G < G.ncard) : ∃ d, h.pulse Q d ∧ limited G d := by
  let w := FyProd.line h.grid.l h.grid.w
  have he := dim_kernel w G
  change h.grid.d G + _ = G.ncard at he
  obtain ⟨v,hv,hv0⟩ := nonzero_of_dim (A := kernel w G) (by omega)
  obtain ⟨d,hd,hl,he⟩ := FyProd.extend (show G ⊆ s from hg.trans (h.grid.g_in _)) hv
  have h0 : d ≠ 0 := fun h0 => hv0 (by rw [←he,h0,map_zero])
  exact ⟨d,⟨hd,h0,G,hg,hh,hl⟩,hl⟩

theorem find_pulse (ha : h.grid.a Q ≤ 1) (hm : h.grid.a Q < h.grid.m Q) :
    ∃ d, h.pulse Q d := by
  obtain ⟨G,hg,he⟩ := Set.exists_subset_card_eq (show h.grid.a Q + 1 ≤ (h.grid.g Q).ncard from hm)
  have hh := h.grid.dmono hg
  rw [h.grid.g_rank] at hh
  obtain ⟨d,hd,_⟩ := h.shorten hg (by omega) (by omega)
  exact ⟨d,hd⟩

theorem bottom_in (hd : limited (h.grid.g Q) d) : h.bottom d ∈ byCols Q := by
  rw [synthesis]
  refine sum_mem fun i _ => ?_
  by_cases hi : i.val ∈ h.grid.g Q
  · exact smul_mem _ _ (dy_cols (h.grid.g_le hi) _)
  rw [hd i hi,zero_smul];exact zero_mem _

omit [Fintype I] in
theorem read_sub (hd : limited G (words b s Y)) : seen b Y ∩ s ⊆ G :=
  fun i hi => by_contra (fun he => hi.1 (hd ⟨i,hi.2⟩ he))

theorem lift_brief (hd : h.pulse Q d) (hw : h.liftable d) : h.brief Q := by
  obtain ⟨Y,rfl⟩ := hw
  have hb := h.bottom_in (h.pulse_in hd)
  rw [h.bottom_read] at hb
  obtain ⟨G,_,hg,he⟩ := hd.2.2
  exact ⟨h.pulse_dim hd,Y,hb,fun h0 => hd.2.1 (by rw [h0,map_zero]),
    (Set.ncard_mono (read_sub he)).trans hg⟩

theorem c_small (hg : G ⊆ h.grid.g Q) (hh : G.ncard ≤ 2) : G.ncard ≤ mass c G := by
  by_cases hn : 1 < G.ncard
  · obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := G)).mp hn
    have hu := hg hi
    have ht : h.grid.g Q = group a P i := by rw [← hu.2,h.g_eq hu.1]
    have he := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (FyProd.mem c hi))
      ((span_singleton_le_iff_mem _ _).mpr (FyProd.mem c hj)))
    rw [(h.third i (ht.le hu) (ht.le (hg hj)) hij).dim] at he
    exact hh.trans he
  by_cases h0 : G.ncard = 0
  · omega
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero h0
  have he := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (FyProd.mem c hi))
  rw [finrank_span_singleton (h.formula.cycle.cycle.live22 h.length _)] at he
  exact (le_of_not_gt hn).trans he

include h in
theorem col_zero (hX : X ∈ byCols P) (hn : n ᵥ* X = 0) : X = 0 := by
  rw [←h.regular,fyPt,←fan_image] at hX
  obtain ⟨y,rfl⟩ := hX
  rw [fan_apply,dy,vecMul_vecMulVec,h.unit,one_smul] at hn
  rw [hn,map_zero]

theorem pulse_bottom (hd : h.pulse Q d) : h.bottom d ≠ 0 := by
  obtain ⟨i,hi,hi'⟩ := h.pulse_apply hd
  obtain ⟨hk,_,G,hg,hh,hl⟩ := hd
  have hiG : i.val ∈ G := by_contra (fun he => hi' (hl _ he))
  intro hn
  obtain ⟨z,_,hz⟩ := pair_inside (K := F₃) (A := ⊤) (x := h.grid.l i.val)
    (by rw [finrank_top,dimV];decide) mem_top (h.grid.live _ hi.1)
  obtain ⟨y,hy,_⟩ := hz.dual_first
  have hh' := h.bottom_action y d
  rw [hn,vecMul_zero] at hh'
  have he := h.col_zero (h.gamma_col hk y) hh'.symm
  let v : s → F₃ := fun j => d j * (h.grid.l j.val ⬝ᵥ y)
  have hc : v ∈ kernel c s := by
    refine LinearMap.mem_ker.mpr ?_
    rw [synthesis]
    rw [synthesis,LinearMap.sum_apply] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [LinearMap.smul_apply,FyProd.line,eval_term,smul_smul]
  have hs : G ⊆ s := hg.trans (h.grid.g_in _)
  have ht := FyProd.restrict hc hs (fun j hj => by simp [v,hl _ hj])
  have := h.c_small hg hh;have := dim_kernel c G
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (kernel c G) = 0 by omega)] at ht
  change pull hs v = 0 at ht
  have hu : v i = 0 := congrFun ht ⟨_,hiG⟩
  apply hi'
  simpa [v,hy] using hu

omit [Fintype I] in
theorem vanish (hY : Y ∈ byCols Q) (hy : y ∈ normal Q) : y ᵥ* Y = 0 := by
  ext j
  exact normal_mem.mp hy _ (mem_cols.mp hY j)

omit [Fintype I] in
theorem return_cols (hv : ∀ y ∈ normal Q, y ᵥ* Y = 0) : Y ∈ byCols Q := by
  refine mem_cols.mpr (fun j => ?_)
  rw [←normal_normal Q]
  exact normal_mem.mpr fun y hy => (dotProduct_comm _ _).trans (congrFun (hv _ hy) j)

theorem part_one (hd : limited (h.grid.g Q) d) (y : V F₃) :
    (byCols P).mkQ (h.action x d y) ∈ h.grid.W (h.grid.g Q) := by
  rw [synthesis,LinearMap.sum_apply,map_sum]
  refine sum_mem fun i _ => ?_
  rw [LinearMap.smul_apply,FyProd.line,eval_term,map_smul,map_smul]
  by_cases hi : i.val ∈ h.grid.g Q
  · exact smul_mem _ _ (smul_mem _ _ (FyProd.mem h.grid.w hi))
  rw [hd i hi,zero_smul];exact zero_mem _

theorem part_two (d : s → F₃) (y : V F₃) :
    (byCols P).mkQ (dy x (y ᵥ* h.bottom d)) ∈ h.Vspace := ⟨_,dy_cols h.x_plane _,rfl⟩

theorem killed (hd : h.pulse Q d) (hy : y ∈ normal Q) :
    h.residual d y ∈ h.grid.W (h.grid.g Q) := by
  rw [h.residual_eq,vanish (h.bottom_in (h.pulse_in hd)) hy,←fan_apply,map_zero,map_zero,sub_zero]
  exact h.part_one (h.pulse_in hd) _

theorem internal_residual (hd : h.pulse Q d) (he : h.grid.W (h.grid.g Q) ≤ h.Vspace) (y : V F₃) :
    h.residual d y ∈ h.Vspace := by
  rw [h.residual_eq]
  exact sub_mem (he (h.part_one (h.pulse_in hd) _)) (h.part_two _ _)

include h in
theorem project_zero (he : (byCols P).mkQ (dy x y) = 0) : y = 0 := by
  by_contra hn
  exact h.xout ((dy_cols_iff hn).mp ((Submodule.Quotient.mk_eq_zero _).mp he))

theorem cancel (hd : h.pulse Q d) (hg : h.good Q) (he : h.residual d y = 0) :
    y ∈ normal Q := by
  have hh := sub_eq_zero.mp ((h.residual_eq d y).symm.trans he)
  have hz : y ᵥ* h.bottom d = 0 := by
    refine h.project_zero ?_
    have ht : (byCols P).mkQ (dy x (y ᵥ* h.bottom d)) ∈ h.grid.W (h.grid.g Q) := by
      rw [←hh];exact h.part_one (h.pulse_in hd) _
    exact Submodule.disjoint_def.mp hg _ ht (h.part_two _ _)
  have hl := cPart_le.mpr (h.bottom_in (h.pulse_in hd))
  have hk := Submodule.eq_of_le_of_finrank_le hl (by
    rw [h.pulse_dim hd,cPart_dim];exact rank_nonzero (h.pulse_bottom hd))
  rw [← hk]
  refine normal_mem.mpr ?_
  rintro _ ⟨v,rfl⟩
  change y ⬝ᵥ h.bottom d *ᵥ v = 0
  rw [dotProduct_mulVec,hz,zero_dotProduct]

end FySlope

end

section

open FyArray

structure FyCrowd (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) (E₀ : Lines F₃) (x n : V F₃)
    (ρ : Set (Lines F₃)) : Prop extends FySlope a b c s P p q t γ E₀ x n where
  groups : ∀ Q ∈ ρ, toFySlope.grid.a Q = 1 ∧ 2 ≤ toFySlope.grid.m Q ∧ toFySlope.grid.m Q ≤ 3
  demand : (6 ≤ ρ.ncard ∧ 13 ≤ total ρ toFySlope.grid.m + toFySlope.grid.off.ncard) ∨
    (5 ≤ ρ.ncard ∧ toFySlope.grid.off.ncard = 1)

open TightRay FiveOuter FyArray FyProd

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' E₀ : Lines F₃}
    {d d' d₀ : s → F₃} {α β : F₃}

namespace FyCrowd

variable (h : FyCrowd a b c s P p q t γ E₀ x n ρ)

theorem selected : ρ ⊆ h.grid.points := fun Q hQ => by
  change 0 < h.grid.a Q;rw [(h.groups Q hQ).1];decide

theorem pulse_at (hq : Q ∈ ρ) : ∃ d, h.pulse Q d := by
  have := h.groups Q hq
  exact h.find_pulse (by omega) (by omega)

theorem passive_at (hi : i ∈ h.grid.off) :
    h.grid.atPt i ∉ h.grid.points ∧ h.good (h.grid.atPt i) ∧
      ∃ d, h.pulse (h.grid.atPt i) d ∧ FySlope.limited {i} d := by
  have hn : h.grid.atPt i ∉ h.grid.points := fun hP => hi.2 ⟨hi.1,hP⟩
  have he := (h.grid.inactive _).mp hn
  have ht := Set.singleton_subset_iff.mpr (h.grid.in_g hi.1)
  have hh := h.grid.dmono ht
  rw [h.grid.g_rank,he] at hh
  refine ⟨hn,?_,h.shorten ht (by rw [Set.ncard_singleton];decide) (by rw [Set.ncard_singleton];omega)⟩
  have hw : h.grid.W (h.grid.g (h.grid.atPt i)) = ⊥ := Submodule.finrank_eq_zero.mp he
  rw [FySlope.good,hw];exact disjoint_bot_left

theorem passive_lift (hi : i ∈ h.grid.off) (hd : h.pulse (h.grid.atPt i) d)
    (ht : FySlope.limited {i} d) (hw : h.liftable d) : h.grid.atPt i = E₀ := by
  obtain ⟨Y,rfl⟩ := hw
  have hb := h.bottom_in (h.pulse_in hd)
  rw [h.bottom_read] at hb
  exact h.single (h.grid.pt_dim hi.1) hb (fun h0 => hd.2.1 (by rw [h0,map_zero]))
    ((Set.ncard_mono (FySlope.read_sub ht)).trans (Set.ncard_singleton _).le)

theorem good_or (hq : Q ∈ ρ) : h.good Q ∨ h.grid.W (h.grid.g Q) ≤ h.Vspace := by
  by_cases hn : h.good Q
  · exact Or.inl hn
  unfold FySlope.good at hn
  rw [Submodule.disjoint_def] at hn
  push Not at hn
  obtain ⟨w,hw,hv,h0⟩ := hn
  have he : finrank F₃ (h.grid.W (h.grid.g Q)) = 1 := (h.groups Q hq).1
  have hu := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hw)
    ((finrank_span_singleton h0).trans he.symm)
  exact Or.inr (hu.ge.trans ((span_singleton_le_iff_mem _ _).mpr hv))

def exterior := {Q ∈ ρ | h.good Q}

theorem covered : total ρ h.grid.m + h.grid.off.ncard ≤ total h.exterior h.grid.m + 6 := by
  let τ := ρ \ h.exterior
  have ht : τ ⊆ h.grid.points := Set.sdiff_subset.trans h.selected
  obtain ⟨_,he,_⟩ := h.mark_off ht
  have hh := h.physical_bound (G := h.grid.marks τ ∪ h.grid.off) (by
    rintro i (hi|hi)
    · have hq : h.grid.atPt i ∈ ρ := hi.2.1
      have hn : ¬ h.good (h.grid.atPt i) := fun h => hi.2.2 ⟨hq,h⟩
      exact (h.good_or hq).resolve_left hn (FyProd.mem _ (h.grid.in_g hi.1))
    have hz := (h.grid.inactive _).mp (h.passive_at hi).1
    rw [show h.grid.w i = 0 from (FyProd.null.mp hz _ (h.grid.in_g hi.1))]
    exact zero_mem _)
  rw [he] at hh
  rw [← FyArray.diff (show h.exterior ⊆ ρ from fun _ hi => hi.1) h.grid.m]
  unfold τ at hh;omega

end FyCrowd

end

section

open TightRay FiveOuter FyArray FyProd

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' E₀ : Lines F₃}
    {d d' d₀ : s → F₃} {α β : F₃}

namespace FyCrowd

variable (h : FyCrowd a b c s P p q t γ E₀ x n ρ)

def distant := {Q ∈ ρ | Q ≠ E₀ ∧ ¬ h.brief Q}

theorem far_count (ho : 6 ≤ ρ.ncard ∨ E₀ ∉ ρ) : 4 ≤ h.distant.ncard := by
  let τ := {Q ∈ ρ | Q ≠ E₀ ∧ h.brief Q}
  have hh : τ.ncard ≤ 1 := h.one_brief (ρ := τ) (fun _ hi => ⟨hi.2.2,hi.2.1⟩)
  have he : ρ \ {E₀} ⊆ h.distant ∪ τ := by
    intro Q hQ
    by_cases hn : h.brief Q
    · exact Or.inr ⟨hQ.1,hQ.2,hn⟩
    exact Or.inl ⟨hQ.1,hQ.2,hn⟩
  have hh' := (Set.ncard_mono he).trans (Set.ncard_union_le _ _)
  have := h.demand
  by_cases hn : E₀ ∈ ρ
  · rw [Set.ncard_sdiff_singleton_of_mem hn] at hh';have := ho.resolve_right (not_not.mpr hn);omega
  rw [Set.sdiff_singleton_eq_self hn] at hh';omega

theorem scaled (hd₀ : d₀ ∈ h.Kspace) (hn : ¬ h.liftable d₀)
    (hq : Q ∈ h.distant) :
    ∃ d, h.pulse Q d ∧ ∃ α : F₃, α ≠ 0 ∧
      ∀ y ∈ normal E₀, h.residual d y = α • h.residual d₀ y := by
  obtain ⟨d,hd⟩ := h.pulse_at hq.1
  obtain ⟨α,he⟩ := h.split hd₀ hn hd.1
  refine ⟨d,hd,α,fun h0 => ?_,fun _ hy => h.residual_pair he hy⟩
  rw [h0,zero_smul,sub_zero] at he
  exact hq.2.2 (h.lift_brief hd he)

theorem null_at (hd₀ : d₀ ∈ h.Kspace) (hn : ¬ h.liftable d₀) (h4 : 4 ≤ h.distant.ncard) :
    ∃ m ∈ normal E₀, m ≠ 0 ∧ h.residual d₀ m = 0 := by
  by_contra! hno
  let B := (normal E₀).map (h.residual d₀)
  have hb : finrank F₃ B ≤ 2 :=
    (finrank_map_le _ _).trans (plane_normal h.axis).le
  have he (Q) (hq : Q ∈ h.distant) : h.grid.W (h.grid.g Q) ≤ B := by
    obtain ⟨d,hd,α,ha,hs⟩ := h.scaled hd₀ hn hq
    have hl := join_dim (h.pulse_dim hd) h.axis hq.2.1
    have hm : 1 ≤ finrank F₃ (normal (Q ⊔ E₀)) := by
      have := normal_dim (Q ⊔ E₀);omega
    obtain ⟨m,hm,hm0⟩ := nonzero_of_dim hm
    have hy := FyArray.reverse (show E₀ ≤ Q ⊔ E₀ from le_sup_right) hm
    have hy' := FyArray.reverse (show Q ≤ Q ⊔ E₀ from le_sup_left) hm
    have hu := h.killed hd hy'
    rw [hs _ hy,Submodule.smul_mem_iff _ ha] at hu
    have hw : finrank F₃ (h.grid.W (h.grid.g Q)) = 1 := (h.groups Q hq.1).1
    have hh := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hu)
      ((finrank_span_singleton (hno _ hy hm0)).trans hw.symm)
    exact hh.ge.trans ((span_singleton_le_iff_mem _ _).mpr ⟨_,hy,rfl⟩)
  have hl : h.grid.W (h.grid.marks h.distant) ≤ B :=
    FyProd.within.mpr (fun _ hi => he _ hi.2 (FyProd.mem _ (h.grid.in_g hi.1)))
  have ht := h.quotient_bound ((finrank_mono hl).trans hb)
  rw [h.grid.tally] at ht
  have := le_each (ρ := h.distant) (fun Q hQ => (h.groups Q hQ.1).2.1)
  omega

theorem flat_residual (hd₀ : d₀ ∈ h.Kspace) (hy : y ∈ normal E₀) :
    h.residual d₀ y ∈ h.Vspace := by
  by_contra hn
  have hh : ¬ h.liftable d₀ := fun he => hn (by rw [h.residual_lift he hy];exact zero_mem _)
  have he (Q) (d) (hd : h.pulse Q d) (hg : h.grid.W (h.grid.g Q) ≤ h.Vspace) :
      h.liftable d := by
    obtain ⟨α,ha⟩ := h.split hd₀ hh hd.1
    have hu := h.internal_residual hd hg y
    rw [h.residual_pair ha hy] at hu
    by_cases h0 : α = 0
    · rwa [h0,zero_smul,sub_zero] at ha
    exact (hn ((Submodule.smul_mem_iff _ h0).mp hu)).elim
  have h4 : 4 ≤ h.distant.ncard := by
    refine h.far_count ?_
    rcases h.demand with h6|h5
    · exact Or.inl h6.1
    obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show h.grid.off.ncard ≠ 0 from
      ne_of_eq_of_ne h5.2 one_ne_zero)
    obtain ⟨ho,_,d,hd,ht⟩ := h.passive_at hi
    have hu := (h.grid.inactive _).mp ho
    have hv : h.grid.W (h.grid.g (h.grid.atPt i)) = ⊥ := Submodule.finrank_eq_zero.mp hu
    have hw := h.passive_lift hi hd ht (he _ _ hd (by rw [hv];exact bot_le))
    exact Or.inr fun ht => ho (hw.symm ▸ h.selected ht)
  obtain ⟨m,hm,hm0,hv⟩ := h.null_at hd₀ hh h4
  have hl : insert E₀ h.distant ⊆ lanes (normal (F₃ ∙ m)) := by
    refine Set.insert_subset ⟨h.axis,?_⟩ (fun Q hQ => ?_)
    · have h' := FyArray.reverse ((span_singleton_le_iff_mem _ _).mpr hm)
      rwa [normal_normal] at h'
    obtain ⟨d,hd,α,_,hs⟩ := h.scaled hd₀ hh hQ
    have hg : h.good Q := (h.good_or hQ.1).resolve_right (fun hg =>
      hQ.2.2 (h.lift_brief hd (he Q d hd hg)))
    have hh := h.cancel hd hg (y := m) (by rw [hs _ hm,hv,smul_zero])
    have h' := FyArray.reverse ((span_singleton_le_iff_mem _ _).mpr hh)
    rw [normal_normal] at h'
    exact ⟨h.pulse_dim hd,h'⟩
  have ht := Set.ncard_mono hl
  rw [Set.ncard_insert_of_notMem (show E₀ ∉ h.distant from fun hi => hi.2.1 rfl),
    four (plane_normal (finrank_span_singleton hm0))] at ht
  omega

theorem coefficients (hd : d ∈ h.Kspace) (ht : FySlope.limited (h.grid.g Q) d) (hg : h.good Q)
    (hy : y ∈ normal E₀) : (byCols P).mkQ (h.action x d y) = 0 := by
  have hh := h.flat_residual hd hy
  rw [h.residual_eq] at hh
  have hb := add_mem hh (h.part_two d y)
  rw [sub_add_cancel] at hb
  exact Submodule.disjoint_def.mp hg _ (h.part_one ht y) hb

theorem away (hd : h.pulse Q d) (hg : h.good Q) (hn : Q ≠ E₀) :
    ∃ y ∈ normal E₀, h.residual d y ≠ 0 := by
  by_contra! hno
  have hl : normal E₀ ≤ normal Q := fun _ hy => h.cancel hd hg (hno _ hy)
  have he := FyArray.reverse hl
  rw [normal_normal,normal_normal] at he
  exact hn (Submodule.eq_of_le_of_finrank_eq he ((h.pulse_dim hd).trans h.axis.symm))

theorem center_lift (hd₀ : h.pulse Q d₀) (hg : h.good Q) (hn : Q ≠ E₀)
    (he : h.good E₀) (hd : h.pulse E₀ d) : h.liftable d := by
  obtain ⟨y,hy,hv⟩ := h.away hd₀ hg hn
  have hl : ¬ h.liftable d₀ := fun hl => hv (h.residual_lift hl hy)
  obtain ⟨α,ha⟩ := h.split hd₀.1 hl hd.1
  have hh : h.residual d y = 0 :=
    Submodule.disjoint_def.mp he _ (h.killed hd hy) (h.flat_residual hd.1 hy)
  rw [h.residual_pair ha hy] at hh
  have h0 := (smul_eq_zero.mp hh).resolve_right hv
  rwa [h0,zero_smul,sub_zero] at ha

theorem comparison (hd₀ : h.pulse Q d₀) (hg : h.good Q)
    (hd : h.pulse R d) (hg' : h.good R) (ha : h.liftable (d - α • d₀)) :
    h.bottom d - α • h.bottom d₀ ∈ byCols E₀ := by
  refine FySlope.return_cols fun y hy => ?_
  have hh := h.residual_pair ha hy
  rw [h.residual_eq,h.residual_eq,h.coefficients hd.1 (h.pulse_in hd) hg' hy,
    h.coefficients hd₀.1 (h.pulse_in hd₀) hg hy,zero_sub,zero_sub,smul_neg,neg_inj] at hh
  refine h.project_zero ?_
  rw [vecMul_sub,vecMul_smul,← fan_apply,map_sub,map_smul,fan_apply,fan_apply,
    map_sub,map_smul,hh,sub_self]

theorem off_small (hQ : Q ∈ h.exterior) (hn : Q ≠ E₀) : h.grid.m Q ≤ 2 := by
  by_contra! h3
  have hp := h.selected hQ.1
  have hh := (h.g_costs hp).2.1
  have hm := h.groups Q hQ.1
  have := h.seven;have := h.sizes
  obtain ⟨Y,hy,h0⟩ := nonzero_of_dim (A := focus b s (h.grid.g Q))
    (show 0 < fyDim b s (h.grid.g Q) by omega)
  have ht : FySlope.limited (h.grid.g Q) (words b s Y) :=
    fun i hi => mem_perp_hull.mp hy _ ⟨i.property,hi⟩
  have he (y) (hy : y ∈ normal E₀) : y ᵥ* Y = 0 := by
    have hu := h.coefficients (h.included (LinearMap.mem_range_self _ Y)) ht hQ.2 hy
    rw [h.at_x hy,dy,vecMulVec_mul] at hu
    exact h.project_zero hu
  have hb := h.bottom_in ht
  rw [h.bottom_read] at hb
  have hc : cPart Y ≤ E₀ := cPart_le.mpr (FySlope.return_cols he)
  have hv := rank_nonzero h0
  exact hn ((Submodule.eq_of_le_of_finrank_le (cPart_le.mpr hb)
    (by rw [h.grid.point_dim hp,cPart_dim];exact hv)).symm.trans
      (Submodule.eq_of_le_of_finrank_le hc (by rw [h.axis,cPart_dim];exact hv)))

theorem target : 5 ≤ total h.exterior h.grid.m ∧
    (7 ≤ total h.exterior h.grid.m ∨ h.grid.off.ncard = 1) := by
  have := h.covered
  have := h.demand
  have := le_each (ρ := ρ) (fun Q hQ => (h.groups Q hQ).2.1)
  omega

theorem exists_away : ∃ Q ∈ h.exterior, Q ≠ E₀ := by
  by_contra! hno
  have hl : h.exterior ⊆ {E₀} := fun Q hQ => hno Q hQ
  have := Set.ncard_mono hl
  rw [Set.ncard_singleton] at this
  have := each_le (ρ := h.exterior) (fun Q hQ => (h.groups Q hQ.1).2.2)
  have := h.target;omega

theorem into_focus (hd : h.pulse Q (words b s Y)) : Y ∈ focus b s (h.grid.g Q) :=
  mem_perp_hull.mpr (fun _ hi => h.pulse_in hd ⟨_,hi.1⟩ hi.2)

theorem all_small (hQ : Q ∈ h.exterior) : h.grid.m Q ≤ 2 := by
  by_cases hn : Q = E₀
  swap
  · exact h.off_small hQ hn
  subst Q
  by_contra! h3
  obtain ⟨R,hR,ho⟩ := h.exists_away
  obtain ⟨d₀,hd₀⟩ := h.pulse_at hR.1
  have hh (d) (hd : h.pulse E₀ d) := h.center_lift hd₀ hR.2 ho hQ.2 hd
  obtain ⟨d,hd⟩ := h.pulse_at hQ.1
  obtain ⟨Y,rfl⟩ := hh _ hd
  obtain ⟨i,hi,hi'⟩ := h.pulse_apply hd
  let G := h.grid.g E₀ \ {i.val}
  have hw : G.ncard = 2 := by
    have := (h.groups E₀ hQ.1).2.2
    unfold G;rw [Set.ncard_sdiff_singleton_of_mem hi]
    unfold FyArray.m at *;omega
  have hv : h.grid.d G < G.ncard := by
    have hh := h.grid.dmono (show G ⊆ h.grid.g E₀ from Set.sdiff_subset)
    rw [h.grid.g_rank,(h.groups E₀ hQ.1).1] at hh
    omega
  obtain ⟨f,hf,hl⟩ := h.shorten Set.sdiff_subset hw.le hv
  obtain ⟨Z,rfl⟩ := hh _ hf
  have ha : Apart F₃ Z Y := by
    refine ⟨fun h0 => hf.2.1 (by rw [h0,map_zero]),fun h => hi' ?_⟩
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp h
    rw [map_smul,Pi.smul_apply,hl i (fun hn => hn.2 rfl),smul_zero]
  have hd' := finrank_mono (FyAny.pair_in (h.into_focus hf) (h.into_focus hd))
  rw [ha.dim] at hd'
  have := (h.spot_b (h.selected hQ.1)).2.1 hd'
  have := h.sizes;have := (h.groups E₀ hQ.1).2.2;omega

include h in
theorem shared (hr : finrank F₃ R = 1) (hn : R ≠ E₀) (hx : X ∈ byCols R)
    (hy : Y ∈ byCols E₀) (he : Y = X - α • W) : Y ∈ byRows (rPart W) := by
  obtain ⟨m,hm,hm'⟩ := FyArray.axis hr
  obtain ⟨f,hf,hf'⟩ := FyArray.axis h.axis
  have ha : Apart F₃ f m := by
    refine ⟨hf,fun hv => hn ?_⟩
    rw [hm',hf']
    exact Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hv)
      ((finrank_span_singleton hm).trans (finrank_span_singleton hf).symm)
  obtain ⟨u,hu,hu'⟩ := ha.dual_first
  have hv : u ∈ normal R := by
    rw [hm'];refine normal_mem.mpr fun y hy => ?_
    obtain ⟨β,rfl⟩ := mem_span_singleton.mp hy
    rw [dotProduct_smul,dotProduct_comm,hu',smul_zero]
  have hw : u ᵥ* Y ∈ rPart W := by
    rw [he,vecMul_sub,FySlope.vanish hx hv,vecMul_smul,zero_sub]
    exact neg_mem (smul_mem _ _ (show u ᵥ* W ∈ rPart W from ⟨u,rfl⟩))
  rw [hf',fyPt,←fan_image] at hy
  obtain ⟨v,rfl⟩ := hy
  rw [fan_apply,dy,vecMul_vecMulVec,dotProduct_comm,hu,one_smul] at hw
  exact dy_rows hw _

abbrev slice (_h : FyCrowd a b c s P p q t γ E₀ x n ρ) (W : M F₃) :=
  rectangle E₀ (rPart W)

abbrev net (d₀ : s → F₃) := F₃ ∙ d₀ ⊔ (h.slice (h.bottom d₀)).map (words b s)

theorem net_dim (hd₀ : h.pulse Q d₀) : finrank F₃ (h.net d₀) ≤ 2 := by
  have hv := finrank_mono (cPart_le.mpr (h.bottom_in (h.pulse_in hd₀)))
  rw [cPart_dim,h.pulse_dim hd₀] at hv
  have ht : finrank F₃ (h.slice (h.bottom d₀)) ≤ 1 := by
    obtain ⟨f,hf,he⟩ := FyArray.axis h.axis
    unfold slice;subst E₀;rw [ray_rectangle _ hf,dim_inj _ _ (dy_inj hf),rPart_dim]
    exact hv
  have hh := finrank_sup_add_finrank_inf_eq (F₃ ∙ d₀)
    ((h.slice (h.bottom d₀)).map (words b s))
  rw [finrank_span_singleton hd₀.2.1] at hh
  have := (finrank_map_le (words b s) _).trans ht
  unfold net;omega

theorem in_net (hd₀ : h.pulse Q d₀) (hg : h.good Q) (hn : Q ≠ E₀)
    (hd : h.pulse R d) (hg' : h.good R) (hn' : R ≠ E₀) : d ∈ h.net d₀ := by
  obtain ⟨y,hy,hv⟩ := h.away hd₀ hg hn
  obtain ⟨α,ha⟩ := h.split hd₀.1 (fun hl => hv (h.residual_lift hl hy)) hd.1
  have he := h.comparison hd₀ hg hd hg' ha
  have hh := h.shared (h.pulse_dim hd) hn' (h.bottom_in (h.pulse_in hd)) he rfl
  obtain ⟨Y,hY⟩ := ha
  have hz : Y = h.bottom d - α • h.bottom d₀ := by
    rw [← map_smul,← map_sub,← hY,h.bottom_read]
  exact Submodule.mem_sup.mpr ⟨α • d₀,smul_mem _ _ (mem_span_singleton_self _),_,⟨Y,by
    rw [hz];exact ⟨he,hh⟩,hY⟩,add_sub_cancel _ _⟩

theorem no_three (hd : h.pulse Q d) (he : h.pulse R d') (hf : h.pulse A d₀)
    (hq : Q ≠ R) (hr : A ≠ Q) (ha : A ≠ R)
    {T : Submodule F₃ (s → F₃)} (ht : finrank F₃ T ≤ 2) (hx : d ∈ T) (hy : d' ∈ T)
    (hz : d₀ ∈ T) : False := by
  have hh : Apart F₃ d d' := by
    refine ⟨hd.2.1,fun hn => ?_⟩
    obtain ⟨i,hi,hu⟩ := h.pulse_apply he
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp hn
    rw [Pi.smul_apply,h.pulse_in hd i (Set.disjoint_left.mp (h.grid.g_disj hq.symm) hi),smul_zero] at hu
    exact hu rfl
  have hu := Submodule.eq_of_le_of_finrank_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr hx) ((span_singleton_le_iff_mem _ _).mpr hy))
    (ht.trans hh.dim.ge)
  have he' : finrank F₃ T = 2 := by rw [← hu,hh.dim]
  obtain ⟨α,β,hv⟩ := hh.expand he' hx hy hz
  obtain ⟨i,hi,hi'⟩ := h.pulse_apply hf
  apply hi'
  rw [hv,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    h.pulse_in hd i (Set.disjoint_left.mp (h.grid.g_disj hr) hi),
    h.pulse_in he i (Set.disjoint_left.mp (h.grid.g_disj ha) hi),smul_zero,smul_zero,add_zero]

include h in
theorem outside_count (hc : ∀ Q ∈ σ, h.good Q ∧ Q ≠ E₀ ∧ ∃ d, h.pulse Q d) :
    σ.ncard ≤ 2 := by
  by_contra! hsmall
  obtain ⟨τ,ht,he⟩ := Set.exists_subset_card_eq (show 3 ≤ σ.ncard by omega)
  obtain ⟨Q,R,A,hq,hr,ha,rfl⟩ := Set.ncard_eq_three.mp he
  obtain ⟨hg,ho,d,hd⟩ := hc Q (ht (by simp))
  obtain ⟨hg',ho',e,he⟩ := hc R (ht (by simp))
  obtain ⟨hg₀,ho₀,d₀,hf⟩ := hc A (ht (by simp))
  exact h.no_three hd he hf hq hr.symm ha.symm (h.net_dim hf)
    (h.in_net hf hg₀ ho₀ hd hg ho) (h.in_net hf hg₀ ho₀ he hg' ho')
    (mem_sup_left (mem_span_singleton_self _))

include h in
theorem absurd : False := by
  have hm := each_le (ρ := h.exterior) (fun _ hi => h.all_small hi)
  change total h.exterior h.grid.m ≤ _ at hm
  have he (Q) (hQ : Q ∈ h.exterior \ {E₀}) :
      h.good Q ∧ Q ≠ E₀ ∧ ∃ d, h.pulse Q d := ⟨hQ.1.2,hQ.2,h.pulse_at hQ.1.1⟩
  have hh := h.outside_count he
  have ht := Set.ncard_sdiff_add_ncard h.exterior {E₀}
  rw [Set.ncard_singleton] at ht
  have := Set.ncard_mono (Set.subset_union_left (s := h.exterior) (t := {E₀}))
  have := h.target
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show h.grid.off.ncard ≠ 0 by omega)
  obtain ⟨ho,hg,d,hd,_⟩ := h.passive_at hi
  let Q := h.grid.atPt i
  have hn : Q ∉ h.exterior := fun hQ => ho (h.selected hQ.1)
  have hno : Q ≠ E₀ := by
    intro hq
    have hh := Set.sdiff_singleton_eq_self (show E₀ ∉ h.exterior from fun hQ => hn ((congrArg (· ∈ h.exterior) hq).mpr hQ))
    have := h.outside_count he
    rw [hh] at this;omega
  have hu := h.outside_count (σ := insert Q (h.exterior \ {E₀})) (by
    rintro R (rfl|hr)
    · exact ⟨hg,hno,d,hd⟩
    exact he R hr)
  rw [Set.ncard_insert_of_notMem (show Q ∉ h.exterior \ {E₀} from fun h => hn h.1)] at hu
  omega

end FyCrowd

theorem FyPlain.no_crowd (h : FyPlain a b c s P p q t γ) (hk : h.grid.k = 7)
    (hr : ∀ Q ∈ ρ, h.grid.a Q = 1 ∧ 2 ≤ h.grid.m Q ∧ h.grid.m Q ≤ 3) :
    (6 ≤ ρ.ncard → total ρ h.grid.m + h.grid.off.ncard ≤ 12) ∧
    (5 ≤ ρ.ncard → h.grid.off.ncard ≠ 1) := by
  obtain ⟨E₀,x,n,H⟩ := h.slope hk
  exact ⟨fun h6 => le_of_not_gt fun h13 =>
    (show FyCrowd a b c s P p q t γ E₀ x n ρ from ⟨H,hr,.inl ⟨h6,h13⟩⟩).absurd,
    fun h5 h1 => (show FyCrowd a b c s P p q t γ E₀ x n ρ from ⟨H,hr,.inr ⟨h5,h1⟩⟩).absurd⟩

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem singles (hk : h.grid.k = 7) (hs : ρ ⊆ h.grid.points)
    (hu : ∀ Q ∈ ρ, h.grid.a Q = 1) :
    let z := total ρ h.grid.m + h.grid.off.ncard
    (ρ.ncard ≤ 8 → z ≤ 16) ∧ (ρ.ncard ≤ 6 → z ≤ 12) ∧
    (ρ.ncard ≤ 5 → z ≤ 11 ∧ (h.grid.off.ncard = 1 → z ≤ 10)) ∧
    (h.grid.off.ncard = 2 → z ≤ ρ.ncard + 3) := by
  let σ := {Q ∈ ρ | 2 ≤ h.grid.m Q}
  let τ := ρ ∩ h.triples
  have ht : τ ⊆ ρ := Set.inter_subset_left
  have hr : σ ⊆ ρ := fun Q hQ => hQ.1
  have h3 (Q) (hQ : Q ∈ ρ) : h.grid.m Q ≤ 3 := by
    have := h.local_b (hs hQ)
    have := hu Q hQ
    omega
  have hc := h.no_crowd hk (ρ := σ) (fun Q hQ => ⟨hu Q hQ.1,hQ.2,h3 Q hQ.1⟩)
  have hc' : 6 ≤ σ.ncard → ρ.ncard ≤ σ.ncard →
      total ρ h.grid.m + h.grid.off.ncard ≤ 12 := by
    intro h6 he
    rw [← Set.eq_of_subset_of_ncard_le hr he];exact hc.1 h6
  have hn := Set.ncard_mono hr
  have ho : τ.ncard ≤ 1 := (Set.ncard_mono Set.inter_subset_right).trans (h.one_triple hk)
  have ha := h.passive.1 hk
  have hv : 1 ≤ τ.ncard → h.grid.off.ncard ≤ 1 ∧
      (h.grid.off.ncard = 1 → σ.ncard ≤ 1) := by
    intro ht
    obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show τ.ncard ≠ 0 by omega)
    refine ⟨h.triple_shortening hk hQ.2,fun hf => Set.ncard_le_one_iff_subsingleton.mpr ?_⟩
    have hh (R) (hr : R ∈ σ) : Q = R := by
      by_contra he
      have := hQ.2.2;have := h.sizes
      have := hu R hr.1;have := hr.2
      have := h.pair_slice (n := 6) hQ.2.1 (hs hr.1) he (by omega)
      omega
    exact fun R hr A ha => (hh R hr).symm.trans (hh A ha)
  have hv' : 2 ≤ σ.ncard → h.grid.off.ncard ≤ 1 := by
    intro h2
    obtain ⟨ω,hw,he⟩ := Set.exists_subset_card_eq h2
    obtain ⟨Q,R,hneq,rfl⟩ := Set.ncard_eq_two.mp he
    have hQ := hw (show Q ∈ ({Q,R} : Set _) by simp)
    have hR := hw (show R ∈ ({Q,R} : Set _) by simp)
    have := h.sizes;have := hu Q hQ.1;have := hu R hR.1
    have := hQ.2;have := hR.2
    have := h.pair_slice (n := 6) (hs hQ.1) (hs hR.1) hneq
    omega
  have hm : total ρ h.grid.m ≤ total ρ (fun Q => 1 + fee σ Q + fee τ Q) := by
    refine total_le (fun Q hQ => ?_)
    have := h3 Q hQ
    simp only [fee,σ,τ,triples,Set.mem_ofPred_eq,Set.mem_inter_iff,true_and,and_true,eq_self,hQ,hs hQ,hu Q hQ]
    split_ifs <;> omega
  rw [total_add,total_add,total_const,fee_total hr,fee_total ht] at hm
  omega

end FyPlain

end

section

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

theorem take_one (hq : Q ∈ ρ) (f : Lines F₃ → ℕ) :
    total ρ f = f Q + total (ρ \ {Q}) f := by
  have hh := plus (show Q ∉ ρ \ {Q} from fun hh => hh.2 rfl) f
  rwa [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hq] at hh

theorem segment_cost (hp : h.Peak P) (h1 : finrank F₃ P = 1) (hl : L ∈ fan P)
    (hu : ∀ Q ∈ h.points, h.t Q < h.a Q) :
    h.b (h.segment L P) = 0 ∨ h.b (h.segment L P) < total (lanes L \ {P}) h.a := by
  let ρ := lanes L \ {P}
  have he : h.marks ρ = h.segment L P := by
    rw [show ρ = lanes L \ {P} from rfl,h.marks_diff,h.marks_here,h.marks_one]
  by_cases hh : ∃ Q ∈ ρ, Q ∈ h.points
  · obtain ⟨Q,hQ,hq⟩ := hh
    have := h.peak_mark hp h1 hl.1 hl.2 hQ.1.2 (Ne.symm (show Q ≠ P from hQ.2))
    have ht := h.b_total (ρ \ {Q})
    rw [h.marks_diff,he,h.marks_one] at ht
    right;rw [take_one hQ]
    have := hu Q hq;omega
  left
  have hh' : total ρ h.a = 0 := by
    have hc : total ρ h.a ≤ ρ.ncard * 0 :=
      each_le (fun Q hQ => le_of_not_gt (fun hq => hh ⟨Q,hQ,hq⟩))
    omega
  have := h.b_total ρ
  rw [he,hh'] at this
  omega

end FyArray

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem wings (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points) (ho : 2 ≤ h.grid.o Q)
    (hl : L ∈ FyArray.fan Q) : h.grid.b (h.grid.segment L Q) ≤ 3 := by
  obtain ⟨hp,_,hh⟩ := h.center hk h.full hQ ho
  have hc : total (lanes L \ {Q}) h.grid.a ≤
      total (lanes L \ {Q}) (fun R => 1 + fee h.partners R) := by
    refine total_le (fun R hR => ?_)
    by_cases hr : R ∈ h.grid.points
    · rcases h.margin hk hr (hh R hr (Ne.symm (show R ≠ Q from hR.2))) (h.full R hr)
        with h1|h2
      · omega
      simp [fee,h2.1,h2.2.1]
    have : ¬ 0 < h.grid.a R := hr
    omega
  have he := h.grid.point_dim hQ
  rw [total_add,total_const] at hc
  have hn := Set.ncard_sdiff_singleton_add_one (show Q ∈ lanes L from ⟨he,hl.2⟩)
  rw [four hl.1] at hn
  have ht := total_mono (Set.subset_union_left (s := lanes L \ {Q}) (t := h.partners)) (fee h.partners)
  rw [fee_total Set.subset_union_right] at ht
  have := h.few
  have := h.grid.segment_cost hp he hl h.full
  omega

theorem middle_mass (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points) (ho : 2 ≤ h.grid.o Q)
    (hz : h.grid.p Q = 0) : h.grid.m Q ≤ 1 + h.grid.off.ncard := by
  obtain ⟨hp,hu,_⟩ := h.center hk h.full hQ ho
  obtain ⟨_,L,R,hn,hl,hr,he,h5,_,hc⟩ := h.peak_pair hQ hp hu
  have hu := h.wings hk hQ ho hl
  have hv := h.wings hk hQ ho hr
  rw [(h.grid.band_segment (h.grid.point_dim hQ) hl hr hn he).1] at hu
  rw [Set.union_comm] at he
  rw [(h.grid.band_segment (h.grid.point_dim hQ) hr hl hn.symm he).1] at hv
  change h.grid.b (s \ h.grid.band R) ≤ 3 at hu
  change h.grid.b (s \ h.grid.band L) ≤ 3 at hv
  have := h.band_values hl.1
  have := h.band_values hr.1
  have := h.sizes
  omega

end FyPlain

end

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem no_middle (hk : h.grid.k = 7) (hQ : Q ∈ h.grid.points) (ho : 2 ≤ h.grid.o Q) :
    False := by
  obtain ⟨hp,hu,hh⟩ := h.center hk h.full hQ ho
  have hn := (h.peak_pair hQ hp hu).1
  have ht := h.amounts
  rw [take_one hQ] at ht
  have h6 := Set.ncard_sdiff_singleton_add_one hQ
  have := h.peak_card hQ hp hu
  have := h.local_c hQ
  have := h.passive.1 hk
  have := h.sizes
  by_cases hs : ∀ R ∈ h.grid.points \ {Q}, h.grid.a R = 1
  · have := h.singles hk Set.sdiff_subset hs
    omega
  push Not at hs
  obtain ⟨R,hR,hr⟩ := hs
  have he : R ≠ Q := hR.2
  obtain ⟨hpR,ha,_⟩ := (h.margin hk hR.1 (hh R hR.1 he.symm)
    (h.full _ hR.1)).resolve_left fun h => hr h.1
  have := hpR.2
  have h4 : h.grid.m R = 4 := by omega
  have hf : h.grid.off.ncard ≤ 1 := by
    have := h.single_slice (n := 6) hR.1
    omega
  have hz : h.grid.p Q = 0 := by
    by_contra hn
    have hQ' : Q ∈ h.partners := ⟨hQ,by omega,by omega⟩
    exact he (Set.ncard_le_one_iff_subsingleton.mp h.few hpR hQ')
  have := h.middle_mass hk hQ ho hz
  have h5 := Set.ncard_sdiff_singleton_add_one hR
  rw [take_one hR] at ht
  have := h.singles hk (Set.sdiff_subset.trans Set.sdiff_subset :
    (h.grid.points \ {Q}) \ {R} ⊆ h.grid.points) (by
      intro A hA
      have ha := hA.1.1
      have he := hh A ha (Ne.symm (show A ≠ Q from hA.1.2))
      exact ((h.margin hk ha he (h.full _ ha)).resolve_right
        (fun hB => hA.2 (Set.ncard_le_one_iff_subsingleton.mp h.few hB.1 hpR))).1)
  omega

theorem not_seven (hk : h.grid.k = 7) : False := by
  have hh (Q) (hQ : Q ∈ h.grid.points) : h.grid.o Q = 1 := by
    have := h.grid.overlap Q
    have := h.grid.ptam Q
    have := h.full Q hQ
    have : ¬2 ≤ h.grid.o Q := h.no_middle hk hQ
    omega
  have hn := h.no_center hk h.full h.few hh
  have ht := h.amounts
  by_cases hs : ∀ Q ∈ h.grid.points, h.grid.a Q = 1
  · have := h.singles hk Set.Subset.rfl hs
    omega
  push Not at hs
  obtain ⟨Q,hQ,hq⟩ := hs
  obtain ⟨hpQ,_,_⟩ := (h.margin hk hQ (hh Q hQ)
    (h.full _ hQ)).resolve_left fun h => hq h.1
  have := hpQ.2
  have := (Set.ncard_pos (s := h.partners)).mpr ⟨Q,hpQ⟩
  have := h.sizes
  rw [take_one hQ] at ht
  have := Set.ncard_sdiff_singleton_add_one hQ
  have := h.singles hk (Set.sdiff_subset : h.grid.points \ {Q} ⊆ h.grid.points) (by
    intro A hA
    exact ((h.margin hk hA.1 (hh _ hA.1) (h.full _ hA.1)).resolve_right
      (fun hB => hA.2 (Set.ncard_le_one_iff_subsingleton.mp h.few hB.1 hpQ))).1)
  omega

theorem eight : h.grid.k = 8 := by
  have := h.not_six;have := h.dims;have : h.grid.k ≠ 7 := h.not_seven;omega

end FyPlain

end

end Lemmata.MatmulRank23.Ternary
