module

public import Lemmata.MatmulRank23.Ternary.RankTwoDirection1

/-!
# Producing a direction of rank two (2 of 2)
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

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem top (hQ : Q ∈ h.grid.points) :
    1 ≤ h.grid.a Q ∧
    h.grid.m Q ≤ h.grid.a Q + 2 ∧
    (h.grid.a Q ≤ 2 → h.grid.m Q ≤ h.grid.a Q + 1 ∧ h.grid.p Q = 0) ∧
    (1 ≤ h.grid.p Q → 3 ≤ h.grid.a Q) ∧
    (h.grid.a Q = 3 → 1 ≤ h.grid.p Q → h.grid.m Q = 4 ∧ h.grid.t Q = 1) ∧
    (h.grid.p Q = 2 → h.grid.a Q = 5 ∧ h.grid.m Q = 7) ∧
    (1 ≤ h.grid.t Q → h.grid.t Q + 2 ≤ h.grid.m Q) := by
  have := h.local_b hQ;have := h.local_c hQ
  have := h.grid.o_bound Q;have := h.grid.overlap Q
  have := h.eight;have := h.five_r
  omega

theorem no_pair_passive (hQ : Q ∈ h.grid.points)
    (ha : h.grid.a Q = 1) (hm : h.grid.m Q = 2) : h.grid.off.ncard = 0 := by
  have := h.single_slice (n := 3) hQ;have := h.eight;have := h.sizes
  omega

theorem single_mass (hs : ρ ⊆ h.grid.points) (ha : ∀ Q ∈ ρ, h.grid.a Q = 1) :
    total ρ h.grid.m + 2*h.grid.off.ncard ≤ ρ.ncard + 2 := by
  let σ := {Q ∈ ρ | h.grid.m Q = 2}
  have hh : σ ⊆ {Q ∈ h.grid.points | h.grid.m Q = 2 ∧ h.grid.a Q = 1} :=
    fun Q hQ => ⟨hs hQ.1,hQ.2,ha Q hQ.1⟩
  have h8 := h.eight
  have h17 := h.sizes.1
  have hc := (Set.ncard_mono hh).trans ((h.top_pairs (by omega)).2 h17)
  have he : total ρ h.grid.m ≤ total ρ (fun Q => 1 + fee σ Q) := by
    refine total_le (fun Q hQ => ?_)
    have := h.top (hs hQ);have := ha Q hQ
    simp only [fee,σ,Set.mem_ofPred_eq,hQ,true_and]
    split_ifs <;> omega
  rw [total_add,total_const,fee_total (show σ ⊆ ρ from fun Q hQ => hQ.1)] at he
  have := h.passive.2 h8
  rcases σ.eq_empty_or_nonempty with h0|⟨Q,hQ⟩
  · rw [h0,Set.ncard_empty] at he;omega
  have := h.no_pair_passive (hs hQ.1) (ha Q hQ.1) hQ.2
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

theorem out_in (hp : P ∈ h.points) (hn : P ∉ lanes L) :
    h.g P ⊆ h.s \ h.band L := by
  intro i hi
  refine ⟨hi.1,fun hl => hn ⟨h.point_dim hp,?_⟩⟩
  have hh := (h.band_pt hi.1).mpr hl
  rwa [hi.2] at hh

theorem one_simple (he : h.k ≤ h.r + 1) (hs : 5 ≤ h.points.ncard)
    (hu : ∀ Q ∈ h.points, h.o Q = 1) (hQ : Q ∈ h.points) (hR : R ∈ h.points) (hne : Q ≠ R) :
    h.a Q + h.a R ≤ h.b (h.g Q ∪ h.g R) := by
  let L := Q ⊔ R
  have hq := h.point_dim hQ
  have hr := h.point_dim hR
  have hl := join_dim hq hr hne
  obtain ⟨A,ha,hA⟩ := Set.not_subset.mp (show ¬h.points ⊆ lanes L from
    fun ht => by have := Set.ncard_mono ht;rw [four hl] at this;omega)
  have := h.transverse hl (show ¬A ≤ Q ⊔ R from fun ht => hA ⟨h.point_dim ha,ht⟩)
  have := hu A ha
  have hh := h.excess_mono (Set.union_subset
    (h.in_band (show Q ≤ L from le_sup_left)) (h.in_band (show R ≤ L from le_sup_right))) (h.band_in L)
  rw [h.pair_add hq hr hne] at hh
  unfold L at hh;omega

end FyArray

end

structure FyCut {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    (a b c : I → M F₃) (s : Set I) (P : Lines F₃) (p q : V F₃) (t : Set I) (γ : V F₃)
    (φ : ((M F₃) ⧸ (byCols P)) →ₗ[F₃] B) : Prop extends FyPlain a b c s P p q t γ where
  cut_b : (toFyPlain.grid.transform φ).r = 4
  cut_d : (toFyPlain.grid.transform φ).k ≤ 5

section

open TightRay FiveOuter FyArray

section

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}
    {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {φ : ((M F₃) ⧸ (byCols P)) →ₗ[F₃] B}

namespace FyCut

variable (h : FyCut a b c s P p q t γ φ)

abbrev prj := h.grid.transform φ

theorem excess_one : h.prj.k ≤ h.prj.r + 1 := by rw [h.cut_b];exact h.cut_d

theorem drop (Q : Lines F₃) : h.grid.a Q ≤ h.prj.a Q + 1 := by
  have hh := h.grid.b_comp φ (h.grid.g_in Q)
  change h.prj.r + h.grid.a Q ≤ h.grid.r + h.prj.a Q at hh
  rw [h.cut_b,h.five_r] at hh
  omega

theorem present (hQ : Q ∈ h.prj.points) : Q ∈ h.grid.points :=
  Nat.lt_of_lt_of_le hQ (h.grid.a_comp φ _)

theorem one (hQ : Q ∈ h.prj.points) :
    h.prj.o Q = 1 ∧ h.prj.p Q = h.grid.p Q ∧
    ((h.grid.p Q = 1 ∧ Q ∈ h.partners) ∨ h.grid.p Q = 0) := by
  have hd := h.drop Q
  have ho := h.prj.o_bound Q
  have hp : h.prj.p Q ≤ h.grid.p Q := h.grid.p_comp φ Q
  have ht := h.top (h.present hQ)
  have := h.prj.overlap Q
  have := h.excess_one
  have := h.local_c (h.present hQ)
  have ha : 1 ≤ h.prj.a Q := hQ
  refine ⟨by omega,by omega,?_⟩
  have := h.sizes
  by_cases hh : h.grid.p Q = 0
  · exact Or.inr hh
  exact Or.inl ⟨by omega,h.present hQ,by omega,by omega⟩

theorem triple (hQ : Q ∈ h.prj.points) (ht : h.prj.t Q = h.prj.a Q) :
    h.prj.a Q = 1 ∧ h.grid.a Q = 2 ∧ h.grid.m Q = 3 := by
  have hc : h.prj.t Q ≤ h.grid.t Q := h.grid.t_comp φ _
  have := h.one hQ;have := h.prj.overlap Q;have := h.top (h.present hQ)
  have := h.drop Q;have := h.full _ (h.present hQ)
  omega

theorem free (Q : Lines F₃) : h.prj.t Q = h.prj.a Q := by
  refine le_antisymm (h.prj.t_a _) (le_of_not_gt fun hh => ?_)
  have ht := h.prj.one_core h.excess_one hh
  have he : total h.prj.points h.prj.p ≤ total h.prj.points (fee h.partners) := by
    refine total_le (fun R hR => ?_)
    obtain ⟨_,hp,hq⟩ := h.one hR
    rw [hp]
    rcases hq with ⟨he,hp⟩|he
    · simp [fee,he,hp]
    omega
  have hm := total_mono (Set.subset_union_left (s := h.prj.points) (t := h.partners)) (fee h.partners)
  rw [fee_total Set.subset_union_right] at hm
  rw [h.cut_b] at ht
  have := h.few
  omega

theorem count : h.prj.points.ncard = 5 := by
  have he := h.prj.k_exact (fun Q _ => h.free Q)
  rw [total_eq (fun Q hQ => (h.triple hQ (h.free Q)).1),total_const,mul_one] at he
  have hh : h.prj.r = 4 := h.cut_b
  have hh' : h.prj.k ≤ 5 := h.cut_d
  have := h.prj.minRank
  obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show h.prj.points.ncard ≠ 0 by omega)
  have := h.prj.o_bound Q
  have := (h.one hQ).1
  omega

theorem off_cost (hl : finrank F₃ L = 2) (hn : 3 ≤ (h.prj.points ∩ lanes L).ncard) :
    (s \ h.grid.band L).ncard = 7 ∧ h.grid.b (s \ h.grid.band L) = 2 ∧
      2 ≤ (h.prj.points \ lanes L).ncard := by
  have ht := (h.prj.n_line L).1
  rw [total_eq (ρ := h.prj.points ∩ lanes L) (f := h.prj.m) (g' := fun _ => 3) (fun Q hQ => (h.triple hQ.1 (h.free Q)).2.2),total_const] at ht
  change _ ≤ (h.grid.band L).ncard at ht
  have hh := Set.ncard_sdiff_add_ncard_of_subset (h.grid.band_in L)
  change (s \ h.grid.band L).ncard + _ = s.ncard at hh
  have hv := h.band_values hl
  have := h.sizes
  have hn' := (Set.ncard_mono (show h.prj.points ∩ lanes L ⊆ lanes L from
    Set.inter_subset_right)).trans (four hl).le
  have hc := Set.ncard_sdiff_add_ncard_of_subset (show h.prj.points ∩ lanes L ⊆ h.prj.points from
    Set.inter_subset_left)
  rw [show h.prj.points \ (h.prj.points ∩ lanes L) = h.prj.points \ lanes L by ext;simp,h.count] at hc
  obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show (h.prj.points \ lanes L).ncard ≠ 0 by omega)
  have ho : h.grid.a Q ≤ h.grid.b (s \ h.grid.band L) :=
    h.grid.bmono (h.grid.out_in (h.present hQ.1) hQ.2)
  have := h.triple hQ.1 (h.free Q)
  omega

include h in
theorem absurd : False := by
  refine Nat.not_le_of_lt (by rw [h.count];decide : 4 < h.prj.points.ncard)
    (arc (fun Q hQ => h.prj.point_dim hQ) ?_)
  intro L hl
  by_contra! hsmall
  obtain ⟨_,hb,hc⟩ := h.off_cost hl hsmall
  obtain ⟨Q,R,hQ,hR,he⟩ := (Set.one_lt_ncard_iff (s := _)).mp hc
  have hh := h.prj.one_simple h.excess_one h.count.ge
    (fun Q hQ => (h.one hQ).1) hQ.1 hR.1 he
  have hh' := h.prj.bmono (Set.union_subset
    (h.prj.out_in hQ.1 hQ.2) (h.prj.out_in hR.1 hR.2))
  have hv := h.grid.b_comp φ (h.grid.out_in (h.present hQ.1) hQ.2)
  change h.prj.b (s \ h.grid.band L) + h.grid.a Q ≤ h.grid.b (s \ h.grid.band L) + h.prj.a Q at hv
  change _ ≤ h.prj.b (s \ h.grid.band L) at hh'
  have := h.triple hQ.1 (h.free Q)
  have := h.triple hR.1 (h.free R)
  omega

end FyCut

end

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem no_cut {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    (φ : ((M F₃) ⧸ (byCols P)) →ₗ[F₃] B) (hr : (h.grid.transform φ).r = 4) :
    6 ≤ (h.grid.transform φ).k :=
  le_of_not_gt (fun hk => (show FyCut a b c s P p q t γ φ from ⟨h,hr,by omega⟩).absurd)

theorem no_one_mass (hs : G ⊆ s) (hn : 5 ≤ G.ncard) (hb : 1 ≤ h.grid.b G) :
    2 ≤ h.grid.b G := by
  by_contra! hsmall
  have hh := h.grid.reduced_r hs
  have := h.five_r
  have he := h.no_cut (h.grid.W G).mkQ (show (h.grid.reduce G).r = 4 by omega)
  change 6 ≤ (h.grid.reduce G).k at he
  have := h.eight
  have := h.grid.reduced_k hs
  have := h.slice_bound hs hn
  have := h.sizes
  omega

theorem on_line (hl : finrank F₃ L = 2) :
    let V := h.grid.band L
    let H := s \ V
    let j := h.grid.b H
    let d := h.grid.d V
    V.ncard + H.ncard = 17 ∧ d+j ≤ 8 ∧ 2 ≤ j ∧
    ((V.ncard = 10 ∧ H.ncard = 7 ∧ j = 2 ∧ d = 6) ∨
    (V.ncard ≤ 8 ∧ 9 ≤ H.ncard ∧ 3 ≤ j ∧ 6 ≤ width b H ∧ V.ncard ≤ d+3 ∧
      (V.ncard ≤ 6 → 4 ≤ j ∧ 7 ≤ width b H))) := by
  have hv := h.band_values hl
  have ha := h.grid.band_in L
  have hn := Set.ncard_sdiff_add_ncard_of_subset ha
  change (s \ _).ncard + _ = s.ncard at hn
  have he := h.grid.band_project hl
  change _ + h.grid.b (s \ _) ≤ _ at he
  have := h.no_one_mass (G := s \ h.grid.band L) Set.sdiff_subset (by omega) hv.1
  have ht := (h.costs (G := s \ h.grid.band L) Set.sdiff_subset).2.2
  rw [Set.sdiff_sdiff_cancel_left ha] at ht
  have := h.eight
  have := h.sizes
  omega

theorem low_line (hl : finrank F₃ L = 2) :
    h.grid.d (h.grid.band L) ≤ h.grid.b (h.grid.band L) + 1 := by
  by_contra! hsmall
  have h8 := h.eight
  have h5 := h.five_r
  have hv := h.on_line hl
  have ha (Q) (hQ : Q ∈ h.grid.points \ lanes L) : h.grid.a Q = 1 ∧ h.grid.p Q = 0 := by
    have := h.grid.transverse hl (show ¬Q ≤ L from fun he => hQ.2 ⟨h.grid.point_dim hQ.1,he⟩)
    have := h.grid.overlap Q
    have := h.top hQ.1;have := h.local_c hQ.1
    omega
  have hp : total (h.grid.points \ lanes L) h.grid.p = 0 := by
    rw [total_eq (fun Q hQ => (ha Q hQ).2),total_const,mul_zero]
  let j := h.grid.reduce (h.grid.band L)
  have he : j.r + h.grid.b (h.grid.band L) = h.grid.r := h.grid.reduced_r (h.grid.band_in _)
  have hd : j.k + h.grid.d (h.grid.band L) ≤ h.grid.k := h.grid.reduced_k (h.grid.band_in _)
  have hc : j.r < j.k := by
    apply lt_of_not_ge
    intro hn
    have := h.grid.reduced_silent (h.grid.band_in L) (ρ := h.grid.points \ lanes L) (by
      rw [h.grid.marks_diff,h.grid.marks_here]
      exact fun _ hi => by_contra (fun he => hi.2 ⟨hi.1,he⟩)) hn
    omega
  obtain ⟨hh,ht⟩ := h.grid.all_lift hl
    (show j.k + h.grid.d (h.grid.band L) = h.grid.k by omega) h.full
  obtain ⟨R,hr,hR⟩ := j.collinear (by omega) ht
  have hn := (Set.ncard_mono (hh.le.trans hR)).trans (four hr).le
  have hm := h.single_mass Set.sdiff_subset (fun Q hQ => (ha Q hQ).1)
  have ho := (h.grid.n_out L).2
  change (s \ _).ncard ≤ _ at ho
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

theorem side_count (hp : finrank F₃ P = 1) :
    (h.points \ {P}).ncard ≤ (h.arms P).ncard * 3 := by
  let σ := h.points \ {P}
  have hh : total (fan P) (fun L => total (σ ∩ lanes L) (fun _ => 1)) ≤
      total (fan P) (fun L => 3 * fee (h.arms P) L) := by
    refine total_le (fun L hL => ?_)
    rw [total_const,mul_one,fee]
    by_cases hl : L ∈ h.arms P
    · have he : σ ∩ lanes L ⊆ lanes L \ {P} := fun R hR => ⟨hR.2,hR.1.2⟩
      have := Set.ncard_mono he
      rw [Set.ncard_sdiff_singleton_of_mem (show P ∈ lanes L from ⟨hp,hL.2⟩),four hL.1] at this
      simpa [hl] using this
    have hu : σ ∩ lanes L = ∅ := Set.eq_empty_of_forall_notMem
      fun R hR => hl ⟨hL,R,hR.1.1,Ne.symm (show R ≠ P from hR.1.2),hR.2.2⟩
    rw [hu,Set.ncard_empty];omega
  rw [fan_sum hp (show flat σ from fun R hR => h.point_dim hR.1) (fun h => h.2 rfl),
    total_const,mul_one,total_mul,fee_total (h.arms_in P),mul_comm] at hh
  exact hh

theorem spread_sum (hp : finrank F₃ P = 1) (hs : ρ ⊆ fan P) :
    (h.spread P ρ).ncard = h.m P + total ρ (fun L => (h.segment L P).ncard) := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [h.spread_empty,nil,add_zero]
  | @insert L ρ hn _ ih =>
    obtain ⟨hl,hh⟩ := Set.insert_subset_iff.mp hs
    have hu := Set.ncard_inter_add_ncard_union (h.band L) (h.spread P ρ)
    rw [h.spread_inter hp hl hn,ih hh] at hu
    have := Set.ncard_sdiff_add_ncard_of_subset (h.in_band hl.2)
    rw [h.spread_add hp hl,plus hn]
    unfold m at *;unfold segment at *;omega

theorem peak_spread (hp : finrank F₃ P = 1) (he : h.Peak P)
    (hs : ρ ⊆ fan P) :
    h.b (h.spread P ρ \ h.g P) = total ρ (fun L => h.b (h.segment L P)) := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [h.spread_empty,nil,Set.sdiff_self];exact FyProd.zero _
  | @insert L ρ hn _ ih =>
    obtain ⟨hl,hh⟩ := Set.insert_subset_iff.mp hs
    have hu := h.peak_accumulate he hp hl hn
    rw [h.peak_set he hp (h.band_in _) (h.in_band hl.2),
      h.peak_set he hp (h.spread_in _ _) (h.spread_pt _ _),
      h.peak_set he hp (Set.union_subset (h.band_in _) (h.spread_in _ _))
        ((h.in_band hl.2).trans Set.subset_union_left)] at hu
    rw [h.spread_add hp hl,plus hn,←ih hh,Set.union_sdiff_distrib]
    rw [Set.union_sdiff_distrib] at hu
    exact le_antisymm (h.badd _ _) (by unfold segment;omega)

theorem spread_cost (hp : finrank F₃ P = 1) (hs : ρ ⊆ fan P) :
    h.d (h.spread P ρ \ h.g P) ≤ total ρ (fun L => h.d (h.segment L P)) := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [h.spread_empty,nil,Set.sdiff_self];exact (FyProd.zero _).le
  | @insert L ρ hn _ ih =>
    obtain ⟨hl,hh⟩ := Set.insert_subset_iff.mp hs
    rw [h.spread_add hp hl,plus hn,Set.union_sdiff_distrib]
    exact (h.dadd _ _).trans (Nat.add_le_add_left (ih hh) _)

theorem spread_all (hp : finrank F₃ P = 1) :
    h.d (h.s \ h.g P) ≤ total (h.arms P) (fun L => h.d (h.segment L P)) ∧
    h.s.ncard ≤ h.m P + total (h.arms P) (fun L => (h.segment L P).ncard) + h.off.ncard := by
  rw [← h.spread_sum hp (h.arms_in _)]
  exact ⟨(h.d_complete (u := h.spread P (h.arms P) \ h.g P) Set.sdiff_subset (fun _ hi =>
    ⟨h.spread_points hp hi.1,hi.2.2⟩)).trans (h.spread_cost hp (h.arms_in _)),
    h.n_complete Set.Subset.rfl (fun _ hi => h.spread_points hp hi.1)⟩

theorem peak_sum (hp : finrank F₃ P = 1) (he : h.Peak P) :
    total (h.arms P) (fun L => h.b (h.segment L P)) ≤ h.b (h.s \ h.g P) := by
  rw [←h.peak_spread hp he (h.arms_in _)]
  exact h.bmono (Set.sdiff_subset_sdiff_left (h.spread_in _ _))

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem band_cost (hl : finrank F₃ L = 2) (ht : G ⊆ h.grid.band L) :
    h.grid.d G ≤ h.grid.b G + 1 := by
  have := h.low_line hl
  have := h.grid.excess_mono ht (h.grid.band_in _)
  omega

theorem peak_arms (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) :
    (h.grid.arms Q).ncard = 3 := by
  have hh := h.grid.point_dim hQ
  have h8 := h.eight;have h5 := h.five_r
  have := h.grid.two_arms hh h.spread
  have := h.grid.peak_count he hh h.full
  by_contra hn
  have hab : (h.grid.arms Q).ncard = 2 := by omega
  obtain ⟨_,L,R,_,hl,hr,_,h5',_,hc⟩ := h.peak_pair hQ he hab
  have ht := (h.grid.spread_all hh).1
  have hu : total (h.grid.arms Q) (fun L => h.grid.d (h.grid.segment L Q)) ≤
      total (h.grid.arms Q) (fun L => h.grid.b (h.grid.segment L Q) + 1) :=
    total_le (fun L hL => h.band_cost hL.1.1 Set.sdiff_subset)
  rw [total_add,total_const] at hu
  have := h.grid.peak_sum hh he
  have := h.grid.t_eq Q
  have := h.grid.p_eq Q
  have := h.grid.ptam Q
  have := (h.grid.peak_iff _).mp he
  have := h.grid.overlap Q
  have := h.on_line hl.1
  have := h.on_line hr.1
  have := h.passive.2 h8
  have := h.sizes
  have := h.local_c hQ
  omega

theorem peak_six (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) :
    6 ≤ h.grid.m Q := by
  have hh := h.grid.point_dim hQ
  have hv := h.peak_arms hQ he
  have h8 := h.eight;have h5 := h.five_r
  have ha (R) (hR : R ∈ h.grid.points \ {Q}) : h.grid.a R = 1 := by
    have := h.grid.peak_other he hh h.full hR.1 (Ne.symm (show R ≠ Q from hR.2))
    have := h.local_c hR.1
    have := h.top hR.1
    have := h.grid.overlap R
    omega
  have hm := h.single_mass Set.sdiff_subset ha
  have hh' := h.grid.side_count hh
  have ht := h.amounts
  rw [take_one hQ] at ht
  omega

theorem peak_seven (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) :
    h.grid.m Q = 7 ∧ h.grid.a Q = 5 ∧ h.grid.p Q = 2 := by
  have h8 := h.eight;have h5 := h.five_r
  have ht := h.local_c hQ
  have hv := h.top hQ
  have hp := h.grid.p_eq Q
  have ho := h.grid.overlap Q
  have hm := h.peak_six hQ he
  have := (h.grid.peak_iff _).mp he
  suffices hh : h.grid.m Q ≠ 6 by omega
  intro h6
  have hh := h.grid.point_dim hQ
  have hl (L) (hL : L ∈ h.grid.arms Q) :
      (h.grid.segment L Q).ncard ≤ 2 * h.grid.b (h.grid.segment L Q) := by
    obtain ⟨hl,R,hR,hn,hr⟩ := hL
    have ha : h.grid.a R ≤ h.grid.b (h.grid.segment L Q) :=
      h.grid.bmono (show h.grid.g R ⊆ h.grid.segment L Q from fun _ hi =>
        ⟨h.grid.in_band hr hi,fun hj => Set.disjoint_left.mp (h.grid.g_disj hn) hj hi⟩)
    have := h.top hR
    have hs := h.grid.peak_split he hh hl.1 hl.2
    change _ + h.grid.b (s \ _) = _ at hs
    have hn' := Set.ncard_sdiff_add_ncard_of_subset (h.grid.in_band hl.2)
    change (h.grid.segment L Q).ncard + h.grid.m Q = _ at hn'
    have := h.on_line hl.1
    omega
  have hs := total_le hl
  rw [total_mul] at hs
  have hv := (h.grid.spread_all hh).2
  change s.ncard ≤ _ at hv
  have := h.grid.peak_sum hh he
  have := h.passive.2 h8
  have := h.sizes
  omega

theorem target_col (hQ : finrank F₃ Q = 1) (hx : x ∉ P) (hq : q ⬝ᵥ x = 0)
    (ht : ∀ i ∈ t, a i *ᵥ x ∈ Q) (hl : ¬Q ≤ L)
    (hg : G ⊆ h.grid.band L) (hd : h.grid.d G < G.ncard) (hb : h.grid.b G ≤ 1) :
    h.grid.b G = 1 ∧ hull c G ≤ byCols (normal (F₃ ∙ q)) := by
  have hh := (h.costs (G := G) (hg.trans (h.grid.band_in _))).2.1
  have := h.sizes
  have := h.eight
  obtain ⟨Y,hy,hY⟩ := nonzero_of_dim (A := focus b s G) (show 0 < fyDim b s G by omega)
  obtain ⟨y,hy',hne⟩ : ∃ y ∈ normal Q, y ᵥ* Y ≠ 0 := by
    by_contra! hno
    have hc := cPart_le.mpr (FySlope.return_cols hno)
    have he := Submodule.eq_of_le_of_finrank_le hc
      (by rw [hQ,cPart_dim];exact rank_nonzero hY)
    exact hl (he.ge.trans (cPart_le.mpr (h.band_scope hg hy)))
  have hp : dy x (y ᵥ* Y) ∈ hull c G := by
    rw [dy,← vecMulVec_mul]
    refine h.formula.cycle.pair_image (fun i hi =>
      (focus_scope _ _ _ (seen_active _ hy hi.2)).resolve_left ?_)
    intro ht'
    apply hi.1
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact normal_mem.mp hy' _ (ht _ (h.exact.2.le ht'))
  let W := (byCols P).mkQ (dy x (y ᵥ* Y))
  have hw : W ≠ 0 :=
    fun he => hx ((dy_cols_iff hne).mp ((Submodule.Quotient.mk_eq_zero _).mp he))
  have hs : h.grid.W G = (hull c G).map (byCols P).mkQ :=
    (FyProd.mapped (u := c) (s := G) (f := (byCols P).mkQ) (v := h.grid.w) (fun _ _ => rfl)).symm
  have hm : W ∈ h.grid.W G := by rw [hs];exact ⟨_,hp,rfl⟩
  have he : F₃ ∙ W = h.grid.W G :=
    Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hm)
      (by rw [finrank_span_singleton hw];exact hb)
  refine ⟨by change finrank F₃ (h.grid.W G) = 1;rw [←he,finrank_span_singleton hw],?_⟩
  have hu : P ≤ normal (F₃ ∙ q) := by
    rw [←normal_normal P]
    exact FyArray.reverse ((span_singleton_le_iff_mem _ _).mpr h.row)
  have hv : x ∈ normal (F₃ ∙ q) := by
    refine normal_mem.mpr fun y hy => ?_
    obtain ⟨α,rfl⟩ := mem_span_singleton.mp hy
    rw [dotProduct_smul,dotProduct_comm,hq,smul_zero]
  intro Z hz
  obtain ⟨α,hα⟩ := mem_span_singleton.mp
    (show (byCols P).mkQ Z ∈ F₃ ∙ W by rw [he,hs];exact ⟨_,hz,rfl⟩)
  have hz' : Z - α • dy x (y ᵥ* Y) ∈ byCols P := by
    rw [←Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_sub,Submodule.Quotient.mk_smul]
    exact sub_eq_zero.mpr hα.symm
  simpa using add_mem ((cols_sub hu) hz') (smul_mem _ α (dy_cols hv (y ᵥ* Y)))

theorem target :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧
      ∀ L G, ¬Q ≤ L → G ⊆ h.grid.band L → h.grid.d G < G.ncard → h.grid.b G ≤ 1 →
        h.grid.b G = 1 ∧ hull c G ≤ byCols (normal (F₃ ∙ q)) := by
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
  have ha : finrank F₃ ((hull a t).map (evalColumn x)) = 1 := by omega
  exact ⟨_,ha,fun _ _ => h.target_col ha ho hq' (fun i hi => ⟨_,mem_hull _ hi,rfl⟩)⟩

theorem peak_segment (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) (hl : L ∈ h.grid.arms Q) :
    h.grid.b (h.grid.segment L Q) ≤ 1 ∧ (h.grid.segment L Q).ncard ≤ 3 := by
  have hh := h.grid.peak_split he (h.grid.point_dim hQ) hl.1.1 hl.1.2
  change _ + h.grid.b (s \ _) = _ at hh
  have ht := Set.ncard_sdiff_add_ncard_of_subset (h.grid.in_band hl.1.2)
  change (h.grid.segment L Q).ncard + h.grid.m Q = _ at ht
  have := h.peak_seven hQ he
  have := h.grid.p_eq Q
  have := h.on_line hl.1.1
  have := h.five_r
  omega

theorem peak_shape (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) :
    (h.grid.spread Q (h.grid.arms Q)).ncard = 16 ∧
    ∀ L ∈ h.grid.arms Q, (h.grid.segment L Q).ncard = 3 := by
  have hh := h.grid.point_dim hQ
  let f := fun L => (h.grid.segment L Q).ncard
  have hn := h.grid.spread_sum hh (h.grid.arms_in _)
  have hc := (h.grid.spread_all hh).2
  change s.ncard ≤ _ at hc
  change _ = _ + total _ f at hn
  change _ ≤ _ + total _ f + _ at hc
  have h3 := h.peak_arms hQ he
  have := h.sizes
  have := h.passive.2 h.eight
  have := h.peak_seven hQ he
  have hu (L) (hl : L ∈ h.grid.arms Q) : f L ≤ 3 := (h.peak_segment hQ he hl).2
  have := each_le hu
  refine ⟨by omega,fun L hl => ?_⟩
  have ht := each_le (ρ := h.grid.arms Q \ {L}) (fun R hR => hu R hR.1)
  change total _ f ≤ _ at ht
  have := hu L hl
  have := Set.ncard_sdiff_singleton_add_one hl
  have := take_one hl f
  change f L = _
  omega

theorem no_peak (hQ : Q ∈ h.grid.points) (he : h.grid.Peak Q) : False := by
  obtain ⟨R,hr,hR⟩ := h.target
  obtain ⟨hs,hm⟩ := h.peak_shape hQ he
  let D := h.grid.spread Q (h.grid.arms Q)
  have h1 := h.grid.point_dim hQ
  obtain ⟨i,hi,hD⟩ := Set.not_subset.mp (show ¬s ⊆ D from fun hn =>
    Nat.not_le_of_lt (by rw [h.sizes.1];exact hs.trans_lt (by decide)) (Set.ncard_mono hn))
  have hi' : i ∈ h.grid.off := ⟨hi,fun hh => hD (h.grid.spread_points h1 hh)⟩
  have hr' : R = h.grid.atPt i := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (hr.trans (h.grid.pt_dim hi).symm)
    by_contra hn
    have hu : ({i} : Set I) ⊆ h.grid.band (h.grid.atPt i) :=
      Set.singleton_subset_iff.mpr ⟨hi,mem_span_singleton_self _⟩
    have hv := Set.singleton_subset_iff.mpr hi'
    have hh := h.grid.bmono hv
    have ha := h.grid.dmono hv
    rw [h.grid.b_off] at hh
    rw [h.grid.d_off] at ha
    have := (hR _ _ hn hu (by rw [Set.ncard_singleton];omega) (by omega)).1
    omega
  have ht (L) (hl : L ∈ h.grid.arms Q) : ¬R ≤ L := by
    rw [hr']
    intro hn
    apply hD
    have hs := h.grid.spread_add (ρ := h.grid.arms Q) h1 hl.1
    rw [Set.insert_eq_of_mem hl] at hs
    exact hs.ge (Or.inl ((h.grid.band_pt hi).mp hn))
  have hu : hull c (D \ h.grid.g Q) ≤ byCols (normal (F₃ ∙ q)) := by
    refine hull_le.mpr (fun j hj => ?_)
    let L := Q ⊔ h.grid.atPt j
    have hL : L ∈ h.grid.arms Q := hj.1.2.resolve_left (fun hn => hj.2 ⟨hj.1.1,hn⟩)
    have hv := (h.peak_segment hQ he hL).1
    have hx : h.grid.segment L Q ⊆ h.grid.band L := Set.sdiff_subset
    have hd := h.band_cost hL.1.1 hx
    have hy := (hR _ _ (ht L hL) hx (by rw [hm L hL];omega) hv).2
    exact hy (mem_hull c (show j ∈ h.grid.segment L Q from
      ⟨(h.grid.band_pt hj.1.1).mp le_sup_right,hj.2⟩))
  have := h.caps.six_cols h.min h.formula.cycle.cycle h.length (plane_normal (finrank_span_singleton h.q0)) hu
  have hz := Set.ncard_sdiff_add_ncard_of_subset (h.grid.spread_pt Q (h.grid.arms Q))
  change (D \ _).ncard + h.grid.m Q = _ at hz
  have := h.peak_seven hQ he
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

abbrev away (L : Lines F₃) := h.sectionAt (h.s \ h.band L) Set.sdiff_subset

theorem away_g (hn : ¬P ≤ L) : (h.away L).g P = h.g P := by
  rw [away,h.section_g,Set.inter_eq_self_of_subset_right (h.out_band hn)]

theorem away_a (hn : ¬P ≤ L) : (h.away L).a P = h.a P :=
  h.section_a _ (h.out_band hn)

theorem away_points (L : Lines F₃) : (h.away L).points = h.points \ lanes L := by
  ext P
  by_cases hn : P ≤ L
  · have hh : (h.away L).g P = ∅ := by
      rw [away,h.section_g]
      exact Set.eq_empty_of_forall_notMem fun _ hi => hi.1.2 (h.in_band hn hi.2)
    have hu : P ∉ (h.away L).points :=
      ((h.away L).inactive _).mpr (by rw [a,hh];exact FyProd.zero _)
    exact iff_of_false hu fun hp => hp.2 ⟨h.point_dim hp.1,hn⟩
  rw [points,Set.mem_ofPred,h.away_a hn]
  exact ⟨fun hp => ⟨hp,fun hu => hn hu.2⟩,fun hp => hp.1⟩

theorem band_image (hx : ∀ y, y ∈ L ↔ y ⬝ᵥ x = 0) (ht : t ⊆ h.s) :
    (h.S t).map (LinearMap.applyₗ x) = h.W (t \ h.band L) := by
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) (survives (fun _ hi he =>
    hi.2 ⟨ht hi.1,(hx _).mpr he⟩) Set.sdiff_subset)
  refine within.mpr fun i hi => ?_
  change (h.l i ⬝ᵥ x) • h.w i ∈ h.W (t \ h.band L)
  by_cases hn : i ∈ h.band L
  · rw [(hx _).mp hn.2,zero_smul];exact zero_mem _
  exact Submodule.smul_mem _ _ (FyProd.mem _ ⟨hi,hn⟩)

theorem away_p (hl : finrank F₃ L = 2) (hn : ¬P ≤ L) :
    (h.away L).p P ≤ h.t P := by
  obtain ⟨x,_,hx⟩ := form hl
  let f : Mat U →ₗ[F₃] U := LinearMap.applyₗ x
  have hh (t) (ht : t ⊆ h.s) :
      h.b (t \ h.band L) + finrank F₃ (h.S t ⊓ f.ker : Plane U) = h.d t := by
    have := dim_map f (h.S t)
    unfold f at this
    rwa [h.band_image hx ht] at this
  have he := hh h.s Set.Subset.rfl
  have hd := hh _ (show h.s \ h.g P ⊆ h.s from Set.sdiff_subset)
  rw [sdiff_right_comm] at hd
  have hu : finrank F₃ (h.S (h.s \ h.g P) ⊓ f.ker : Plane U) ≤
      finrank F₃ (h.S h.s ⊓ f.ker : Plane U) :=
    finrank_mono (inf_le_inf_right _ (mono _ Set.sdiff_subset))
  rw [p,h.away_g hn,t]
  change h.b (h.s \ h.band L) - h.b ((h.s \ h.band L) \ h.g P) ≤ h.d h.s - _
  omega

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

def planes : Set (Lines F₃) := {Q | 2 ≤ h.grid.a Q}

theorem plane_active (hq : Q ∈ h.planes) : Q ∈ h.grid.points :=
  lt_of_lt_of_le (by decide : 0 < 2) hq

theorem plane_dim (hq : Q ∈ h.planes) : finrank F₃ Q = 1 :=
  h.grid.point_dim (h.plane_active hq)

theorem table (hq : Q ∈ h.grid.points) :
    (h.grid.a Q = 1 ∧ h.grid.m Q ≤ 2 ∧ h.grid.p Q = 0 ∧ h.grid.t Q = 0) ∨
    (h.grid.a Q = 2 ∧ h.grid.m Q ≤ 3 ∧ h.grid.p Q = 0 ∧
      (h.grid.t Q = 0 ∨ (h.grid.t Q = 1 ∧ h.grid.m Q = 3))) ∨
    (h.grid.a Q = 3 ∧ h.grid.m Q = 4 ∧ h.grid.p Q = 1 ∧ h.grid.t Q = 1) := by
  have hn : ¬ h.grid.Peak Q := h.no_peak hq
  rw [h.grid.peak_iff] at hn
  have := h.grid.o_bound Q
  have := h.grid.overlap Q
  have := h.eight;have := h.five_r
  have hh : h.grid.a Q ≤ h.grid.p Q + 2 := by omega
  have hp := (h.local_c hq).2.1
  obtain ⟨hl,_,h1,h2,h3,h4,h5⟩ := h.top hq
  have hv := h.full Q hq
  by_cases hn : h.grid.a Q ≤ 2
  · have := h1 hn
    by_cases hq1 : h.grid.a Q = 1
    · exact Or.inl (by omega)
    exact Or.inr (Or.inl (by omega))
  exact Or.inr (Or.inr (by omega))

theorem plane_values (hq : Q ∈ h.planes) :
    h.grid.a Q = 2 + h.grid.p Q ∧
    h.grid.a Q ≤ h.grid.m Q ∧ h.grid.m Q ≤ 3 + h.grid.p Q ∧
    h.grid.p Q ≤ h.grid.t Q ∧ h.grid.t Q ≤ 1 ∧
    (h.grid.t Q = 1 → h.grid.m Q = 3 + h.grid.p Q) := by
  have := h.table (h.plane_active hq);have := h.grid.ptam Q
  change 2 ≤ h.grid.a Q at hq;omega

theorem not_plane (hq : Q ∈ h.grid.points) (hn : Q ∉ h.planes) :
    h.grid.a Q = 1 ∧ h.grid.m Q ≤ 2 ∧ h.grid.p Q = 0 ∧ h.grid.t Q = 0 := by
  have := h.table hq
  change ¬2 ≤ h.grid.a Q at hn;omega

theorem half_mass (hs : ρ ⊆ h.grid.points) :
    2 * (total ρ h.grid.m + h.grid.off.ncard) ≤ 3 * total ρ h.grid.a + 4 := by
  have hh : ρ ∩ h.planes ⊆ ρ := Set.inter_subset_left
  have hm := total_le (ρ := ρ ∩ h.planes) (f := fun Q => 2 * h.grid.m Q)
    (g' := fun Q => 3 * h.grid.a Q) (fun Q hQ => by
      have := h.plane_values hQ.2;omega)
  rw [total_mul,total_mul] at hm
  have ha (Q) (hq : Q ∈ ρ \ (ρ ∩ h.planes)) : h.grid.a Q = 1 :=
    (h.not_plane (hs hq.1) (fun hn => hq.2 ⟨hq.1,hn⟩)).1
  have hu := h.single_mass (Set.sdiff_subset.trans hs) ha
  have ht := diff hh h.grid.a
  rw [total_eq ha,total_const,mul_one] at ht
  have := diff hh h.grid.m;omega

theorem many_away (hl : finrank F₃ L = 2) :
    h.grid.b (s \ h.grid.band L) + 1 < total (h.grid.points \ lanes L) h.grid.a ∨
    5 ≤ h.grid.b (s \ h.grid.band L) := by
  have hh := h.half_mass (show h.grid.points \ lanes L ⊆ h.grid.points from Set.sdiff_subset)
  have he := (h.grid.n_out L).2
  change (s \ _).ncard ≤ _ at he
  have := h.on_line hl;omega

theorem covered (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2)
    (hs : h.grid.points \ lanes L ⊆ lanes R) :
    (h.grid.away L).k ≤ (h.grid.away L).r + 1 ∧ (h.grid.band L).ncard ≤ 8 := by
  let H := s \ h.grid.band L
  have hh : h.grid.d H ≤ h.grid.d (H ∩ h.grid.band R) :=
    h.grid.d_complete Set.sdiff_subset (fun i hi =>
      ⟨hi.2,(h.grid.band_pt hi.1.1).mp (hs ⟨hi.1.2,fun hu => hi.2.2
        ((h.grid.band_pt hi.1.1).mp hu.2)⟩).2⟩)
  have := h.grid.excess_mono (show H ∩ h.grid.band R ⊆ h.grid.band R from Set.inter_subset_right)
    (h.grid.band_in R)
  have := h.grid.bmono (show H ∩ h.grid.band R ⊆ H from Set.inter_subset_left)
  have := h.low_line hr
  have he : h.grid.d H ≤ h.grid.b H + 1 := by omega
  have := h.slice_bound (n := 6) (G := H) Set.sdiff_subset
  have := h.eight;have := h.sizes
  have := h.on_line hl
  refine ⟨he,?_⟩
  unfold H at *;omega

theorem beyond (hl : finrank F₃ L = 2) :
    ¬onLine (h.grid.points \ lanes L) := by
  rintro ⟨R,hr,hs⟩
  have ht := h.covered hr hl (fun Q hQ => by_contra (fun hn => hQ.2 (hs ⟨hQ.1,hn⟩)))
  obtain ⟨he,hu⟩ := h.covered hl hr hs
  have hn := Set.ncard_sdiff_add_ncard (lanes R) (lanes L)
  rw [Set.union_comm,four hl] at hn
  let ρ := h.grid.points \ lanes L
  have h3 : ρ.ncard ≤ 3 := by
    have := Set.ncard_mono (show ρ ⊆ lanes R \ lanes L from fun Q hQ => ⟨hs hQ,hQ.2⟩)
    have := two_lines hl hr;omega
  have ha : total ρ h.grid.m = 8 ∧ h.grid.off.ncard = 1 := by
    have := h.passive.2 h.eight
    have := h.on_line hl
    have hb := (h.grid.n_out L).2
    change (s \ _).ncard ≤ total ρ h.grid.m + _ at hb
    have hv := (total_mono (show ρ ⊆ h.grid.points ∩ lanes R from
      fun _ hi => ⟨hi.1,hs hi⟩) h.grid.m).trans (h.grid.n_line R).1
    omega
  have hv (Q) (hQ : Q ∈ ρ) : h.grid.m Q = 3 ∨ h.grid.m Q ≤ 1 := by
    have hq : ¬Q ≤ L := fun hn => hQ.2 ⟨h.grid.point_dim hQ.1,hn⟩
    have := h.grid.away_p hl hq
    have hh := (h.grid.away L).overlap Q;rw [h.grid.away_a hq] at hh
    have := (h.grid.away L).o_bound Q
    have := h.table hQ.1
    have := h.no_pair_passive hQ.1;omega
  have hw (Q) (hQ : Q ∈ ρ) : h.grid.m Q = 3 := by
    have := each_le (ρ := ρ \ {Q}) (n := 3)
      (f := h.grid.m) (fun A hA => by have := hv A hA.1;omega)
    have := Set.ncard_sdiff_singleton_add_one hQ
    have := take_one hQ h.grid.m
    have := hv Q hQ;omega
  have := total_eq hw
  rw [total_const] at this;omega

end FyPlain

end

section

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

abbrev sink (t : Set I) (D : Submodule F₃ U) : Plane U :=
  h.S t ⊓ (applySecond D.mkQ).ker

theorem sink_eq (t : Set I) (D : Submodule F₃ U) :
    (h.transform D.mkQ).d t + finrank F₃ (h.sink t D) = h.d t :=
  h.d_transform _ _

theorem sink_mem {Y : Mat U} {D : Submodule F₃ U} :
    Y ∈ h.sink t D ↔ Y ∈ h.S t ∧ ∀ x, Y x ∈ D := by
  refine ⟨fun hy => ⟨hy.1,fun x => (Submodule.Quotient.mk_eq_zero _).mp ?_⟩,fun hy =>
    ⟨hy.1,LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)⟩⟩
  · have hh : applySecond D.mkQ Y = 0 := hy.2
    exact LinearMap.congr_fun hh x
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hy.2 x)

theorem sink_mono {D E : Submodule F₃ U} (ht : t ⊆ s) (hd : D ≤ E) :
    h.sink t D ≤ h.sink s E := by
  intro Y hy
  rw [h.sink_mem] at hy ⊢
  exact ⟨mono _ ht hy.1,fun x => hd (hy.2 x)⟩

theorem locked (ht : t ⊆ h.s) (he : (h.reduce t).k + h.d t = h.k) :
    h.sink h.s (h.W t) = h.S t := by
  symm
  have hh := h.sink_eq h.s (h.W t)
  change (h.reduce t).k + _ = h.k at hh
  refine Submodule.eq_of_le_of_finrank_eq ?_ (show h.d t = _ by omega)
  intro Y hy
  exact h.sink_mem.mpr ⟨mono _ ht hy,evaluate hy⟩

theorem locked_drop {D : Submodule F₃ U} (ht : t ⊆ h.s) (he : (h.reduce t).k + h.d t = h.k)
    (hu : u ⊆ h.s) (hd : D ≤ h.W t) :
    (h.transform D.mkQ).d t + h.d u ≤ h.d t + (h.transform D.mkQ).d u := by
  have hh := h.sink_mono hu hd
  rw [h.locked ht he] at hh
  have hx : h.sink u D ≤ h.sink t D := le_inf hh inf_le_right
  have := finrank_mono hx
  have := h.sink_eq t D;have := h.sink_eq u D;omega

theorem locked_t (ht : t ⊆ h.s) (he : (h.reduce t).k + h.d t = h.k)
    (hd : Disjoint (h.g P) t) :
    (h.reduce t).t P = h.t P := by
  have hu : t ⊆ h.s \ h.g P := fun i hi => ⟨ht hi,fun hn => Set.disjoint_left.mp hd hn hi⟩
  have hv : h.S t ≤ h.sink (h.s \ h.g P) (h.W t) :=
    fun Y hy => h.sink_mem.mpr ⟨mono _ hu hy,evaluate hy⟩
  have hh : h.d t ≤ finrank F₃ (h.sink (h.s \ h.g P) (h.W t)) := finrank_mono hv
  have hm := h.sink_eq (h.s \ h.g P) (h.W t)
  change (h.reduce t).d (h.s \ h.g P) + _ = _ at hm
  have hn := (h.reduce t).t_eq P
  change _ + (h.reduce t).d (h.s \ h.g P) = _ at hn
  have := h.t_comp (h.W t).mkQ P
  change (h.reduce t).t P ≤ _ at this
  have := h.t_eq P;omega

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem fees (hs : ρ ⊆ h.grid.points) : total ρ h.grid.p ≤ 1 := by
  have hh : total ρ h.grid.p ≤ total ρ (fee h.partners) := by
    refine total_le (fun Q hQ => ?_)
    by_cases hn : h.grid.p Q = 0
    · rw [hn];omega
    have := h.table (hs hQ)
    have ht : Q ∈ h.partners := ⟨hs hQ,by omega,by have := h.sizes;omega⟩
    rw [fee,ite_eq_left ht];omega
  have ht := total_mono (Set.subset_union_left (s := ρ) (t := h.partners)) (fee h.partners)
  rw [fee_total Set.subset_union_right] at ht
  exact hh.trans (ht.trans h.few)

abbrev pay (L : Lines F₃) := total (h.grid.points ∩ lanes L) h.grid.p
abbrev extRank (L : Lines F₃) := h.grid.b (s \ h.grid.band L)
abbrev balance (L : Lines F₃) := 5 - (h.extRank L + h.pay L)

theorem contract_cost (hq : Q ∈ h.planes) (hr : R ∈ h.planes) (hne : Q ≠ R)
    (hu : Q ≤ L) (hv : R ≤ L) :
    4 + h.pay L ≤ h.grid.d (h.grid.band L) := by
  let ρ := h.grid.points ∩ lanes L
  let σ : Set (Lines F₃) := {Q,R}
  have hh : σ ⊆ ρ := Set.insert_subset ⟨h.plane_active hq,h.plane_dim hq,hu⟩
    (Set.singleton_subset_iff.mpr ⟨h.plane_active hr,h.plane_dim hr,hv⟩)
  have he := diff hh h.grid.p
  have hc : total σ h.grid.p = h.grid.p Q + h.grid.p R := by
    rw [show σ = insert Q {R} from rfl,plus (show Q ∉ ({R} : Set _) from hne),single]
  rw [hc] at he
  have hs : h.grid.marks (ρ \ σ) ⊆ h.grid.band L := by
    rw [← h.grid.marks_here]
    exact h.grid.marks_le (fun _ hi => hi.1.2)
  have ht := h.grid.t_total (h.grid.band_in L) hs
  have hx : h.grid.g Q ∪ h.grid.g R ⊆ h.grid.band L \ h.grid.marks (ρ \ σ) :=
    Set.union_subset (fun _ hi => ⟨h.grid.in_band hu hi,
      Set.disjoint_left.mp (h.grid.marks_omit (show Q ∉ ρ \ σ from fun hn => hn.2 (Or.inl rfl))) hi⟩)
      (fun _ hi => ⟨h.grid.in_band hv hi,
      Set.disjoint_left.mp (h.grid.marks_omit (show R ∉ ρ \ σ from fun hn => hn.2 (Or.inr rfl))) hi⟩)
  have ha := h.grid.dmono hx
  rw [h.grid.pair_add (h.plane_dim hq) (h.plane_dim hr) hne] at ha
  have := h.plane_values hq;have := h.plane_values hr
  have := total_le (ρ := ρ \ σ) (fun Q _ => h.grid.p_t Q)
  change 4 + total ρ h.grid.p ≤ _
  omega

theorem away_big {B : Type} [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {j : FyArray I B} (hl : finrank F₃ L = 2) (hb : h.extRank L ≤ 4)
    (hr : j.r ≤ h.extRank L) (hs : j.points = h.grid.points \ lanes L)
    (ha : ∀ Q ∈ j.points, j.a Q = h.grid.a Q)
    (hp : ∀ Q ∈ j.points, j.p Q ≤ h.grid.t Q) :
    j.r + 2 ≤ j.k := by
  by_contra! hsmall
  have hh : ¬(∀ Q ∈ j.points, j.t Q = j.a Q) := by
    intro ht
    have he := j.k_exact ht
    rw [total_eq ha,hs] at he
    have := h.many_away hl;unfold extRank at *;omega
  push Not at hh
  obtain ⟨Q,_,hQ⟩ := hh
  obtain ⟨R,hR,_,_,hs'⟩ := j.codim_one (by omega) (lt_of_le_of_ne (j.t_a Q) hQ)
  refine h.beyond hl ⟨R,hR,?_⟩
  rw [← hs]
  refine fun A hA => ⟨j.point_dim hA,by_contra (fun hn => ?_)⟩
  have hv := h.full A (hs.le hA).1
  have he := hs' A hn;rw [ha A hA] at he
  have := hp A hA;omega

end FyPlain

end

structure FySecant (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) (L : Lines F₃) : Prop
    extends FyPlain a b c s P p q t γ where
  dim : finrank F₃ L = 2
  cost : 4 + toFyPlain.pay L ≤ toFyPlain.grid.d (toFyPlain.grid.band L)

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FySecant

variable (h : FySecant a b c s P p q t γ L)

abbrev V₀ := h.grid.band L
abbrev H₀ := s \ h.V₀
abbrev after := h.grid.reduce h.H₀
abbrev depth := h.balance L
abbrev outside := h.grid.away L

theorem num : 2 ≤ h.extRank L ∧ h.extRank L + h.pay L ≤ 4 ∧
    0 < h.depth ∧ h.depth + h.pay L + h.extRank L = 5 ∧ h.pay L ≤ 1 := by
  have := h.on_line h.dim;have := h.cost
  have := h.fees (show h.grid.points ∩ lanes L ⊆ h.grid.points from Set.inter_subset_left)
  unfold depth FyPlain.balance FyPlain.extRank FyPlain.pay at *
  omega

theorem ranks : h.outside.k = h.extRank L + 2 ∧ h.after.k + h.extRank L = 6 ∧
    h.after.r + h.extRank L = 5 ∧ h.after.k = h.after.r + 1 := by
  have hh : h.outside.k = h.extRank L + 2 := by
    refine le_antisymm ?_ (h.away_big (j := h.outside) h.dim (by have := h.num;omega) le_rfl
      (h.grid.away_points L) ?_ ?_)
    · have h5 := h.five_r
      have ht := h.num
      have he := h.grid.band_cost L (by change h.pay L + h.extRank L < _;omega)
      change h.outside.k + _ < _ + h.extRank L at he
      have := h.eight;omega
    · intro Q hQ
      have hs := (h.grid.away_points L).le hQ
      exact h.grid.away_a (fun hn => hs.2 ⟨h.grid.point_dim hs.1,hn⟩)
    intro Q hQ
    have hs := (h.grid.away_points L).le hQ
    exact h.grid.away_p h.dim (fun hn => hs.2 ⟨h.grid.point_dim hs.1,hn⟩)
  have he : h.after.r < h.after.k := by
    refine lt_of_not_ge (fun hn => ?_)
    have hx := h.grid.reduced_silent (t := h.H₀) (ρ := h.grid.points ∩ lanes L)
      Set.sdiff_subset (by
        rw [h.grid.marks_meet,h.grid.marks_here]
        exact fun _ hi => ⟨hi.1.1,fun hl => hi.2 ⟨hi.1,hl⟩⟩) hn
    change _ ≤ h.pay L + h.extRank L at hx
    have := h.five_r;have := h.num;omega
  have hr : h.after.r + h.extRank L = h.grid.r := h.grid.reduced_r Set.sdiff_subset
  have hk : h.after.k + h.outside.k ≤ h.grid.k := h.grid.reduced_k Set.sdiff_subset
  have := h.five_r;have := h.eight;omega

theorem lock : h.after.k + h.grid.d h.H₀ = h.grid.k := by
  change _ + h.outside.k = _
  have := h.ranks;have := h.eight;omega

theorem on_disjoint (hu : Q ≤ L) : Disjoint (h.grid.g Q) h.H₀ :=
  Set.disjoint_left.mpr fun _ hi hj => hj.2 (h.grid.in_band hu hi)

theorem keep_p (hu : Q ≤ L) : h.after.p Q = h.grid.p Q :=
  h.grid.reduce_keeps Set.sdiff_subset (h.on_disjoint hu)

theorem keep_t (hu : Q ≤ L) : h.after.t Q = h.grid.t Q :=
  h.grid.locked_t Set.sdiff_subset h.lock (h.on_disjoint hu)

theorem after_bound (hu : Q ≤ L) :
    h.grid.t Q ≤ h.after.a Q ∧ h.after.a Q ≤ h.grid.p Q + 1 := by
  have := h.after.o_bound Q
  have := h.ranks
  have := h.after.overlap Q
  have := h.keep_p hu;have := h.keep_t hu
  have := h.after.t_a Q;omega

theorem simple_loss {D : Submodule F₃ ((M F₃) ⧸ (byCols P))}
    (hd : finrank F₃ D = 1) (hm : D ≤ h.grid.W h.H₀) :
    h.grid.d h.V₀ ≤ (h.grid.transform D.mkQ).d h.V₀ + 1 := by
  let f := D.mkQ
  let j := h.grid.transform f
  have hr : j.r = 4 := by
    have hh := h.grid.b_transform D.mkQ h.grid.s
    rw [ker_mkQ,inf_eq_right.mpr (hm.trans (FyProd.mono _ Set.sdiff_subset)),hd] at hh
    change j.r + 1 = h.grid.r at hh
    have := h.five_r;omega
  have hk : 6 ≤ j.k := h.no_cut f hr
  by_contra! hsmall
  change j.d h.V₀ + 1 < _ at hsmall
  have hfree (Q) (hn : ¬Q ≤ L) : j.a Q = h.grid.a Q := by
    have hh := h.grid.d_comp f (Set.union_subset (h.grid.band_in L) (h.grid.g_in Q))
    change j.k + h.grid.d (h.grid.band L ∪ h.grid.g Q) ≤ h.grid.k +
      j.d (j.band L ∪ j.g Q) at hh
    rw [h.grid.band_add h.dim Set.Subset.rfl hn,j.band_add h.dim Set.Subset.rfl hn] at hh
    change j.k + (h.grid.d h.V₀ + _) ≤ _ + (j.d h.V₀ + _) at hh
    have hu : j.a Q ≤ h.grid.a Q := h.grid.a_comp f Q
    have := h.eight;omega
  have hs : (j.away L).points = h.grid.points \ lanes L := by
    rw [j.away_points]
    refine le_antisymm (fun Q hQ => ⟨Nat.lt_of_lt_of_le hQ.1 (h.grid.a_comp f _),hQ.2⟩) ?_
    intro Q hQ
    refine ⟨show 0 < j.a Q from ?_,hQ.2⟩
    rw [hfree Q (fun hn => hQ.2 ⟨h.grid.point_dim hQ.1,hn⟩)];exact hQ.1
  have he : (j.away L).r + 1 = h.extRank L := by
    have hh := h.grid.b_transform D.mkQ h.H₀
    rw [ker_mkQ,inf_eq_right.mpr hm,hd] at hh
    exact hh
  have hu := h.grid.locked_drop Set.sdiff_subset h.lock (h.grid.band_in L) hm
  change (j.away L).k + h.grid.d h.V₀ ≤ h.outside.k + j.d h.V₀ at hu
  have hx : (j.away L).r + 2 ≤ (j.away L).k := by
    refine h.away_big (j := j.away L) h.dim (by have := h.num;omega) (by omega) hs ?_ ?_
    · intro Q hQ
      have hh := hs.le hQ
      have hn : ¬Q ≤ L := fun ht => hh.2 ⟨h.grid.point_dim hh.1,ht⟩
      exact (j.away_a hn).trans (hfree Q hn)
    intro Q hQ
    have hh := hs.le hQ
    have hn : ¬Q ≤ L := fun ht => hh.2 ⟨h.grid.point_dim hh.1,ht⟩
    exact (j.away_p h.dim hn).trans (h.grid.t_comp f Q)
  have := h.ranks;omega

end FySecant

end

section

open FyProd

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

theorem sink_point (hQ : Q ∈ lanes L) (D : Submodule F₃ U) {x : V F₃}
    (hx : x ∉ normal Q) :
    h.W (h.g Q) ⊓ D ≤ (h.sink (h.band L) D).map (LinearMap.applyₗ x) := by
  obtain ⟨q,hq,rfl⟩ := axis hQ.1
  have hn : q ⬝ᵥ x ≠ 0 := by
    intro he;apply hx
    refine normal_mem.mpr fun p hp => ?_
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hp
    rw [dotProduct_smul,dotProduct_comm,he,smul_zero]
  intro d hd
  apply (smul_mem_iff _ hn).mp
  have ht : term q d ∈ h.S (h.g (fyPt q)) := by
    unfold S
    rw [FyProd.flat (fun i hi => h.live i hi.1) (fun i hi => h.g_le hi : ∀ i ∈ h.g (fyPt q), h.l i ∈ F₃ ∙ q)]
    exact ⟨d,hd.1,rfl⟩
  refine ⟨term q d, h.sink_mem.mpr ⟨mono _ (h.in_band hQ.2) ht,fun y => ?_⟩,rfl⟩
  exact D.smul_mem _ hd.2

theorem sink_point_rank (Q : Lines F₃) (D : Submodule F₃ U) :
    (h.transform D.mkQ).a Q + finrank F₃ (h.sink (h.g Q) D) = h.a Q := by
  have hh := h.sink_eq (h.g Q) D
  change (h.transform D.mkQ).d ((h.transform D.mkQ).g Q) + _ = _ at hh
  rwa [g_rank,g_rank] at hh

theorem line_test (hl : finrank F₃ L = 2) (hq : Q ∈ lanes L) :
    ∃ x ∈ normal Q, ∀ R ∈ lanes L, Q ≠ R → x ∉ normal R := by
  have hh : ¬ normal Q ≤ normal L := by
    intro hh
    have := finrank_mono hh;have := normal_dim Q;have := normal_dim L;have := hq.1;omega
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (normal Q : Set (V F₃)) ⊆ ↑(normal L) from hh)
  refine ⟨x,hx,fun R hr hn hR => hx' (normal_mem.mpr ?_)⟩
  intro p hp
  rw [← join_eq hq.1 hr.1 hn hl hq.2 hr.2] at hp
  obtain ⟨q,hq',r,hr',rfl⟩ := mem_sup.mp hp
  rw [dotProduct_add,normal_mem.mp hx _ hq',normal_mem.mp hR _ hr',zero_add]

theorem sink_penalty (hl : finrank F₃ L = 2) (hq : Q ∈ lanes L) (D : Submodule F₃ U) :
    ∃ E : Submodule F₃ U, finrank F₃ E + h.a Q ≤
      finrank F₃ (h.sink (h.band L) D) + (h.transform D.mkQ).a Q ∧
      ∀ R ∈ lanes L, Q ≠ R → h.W (h.g R) ⊓ D ≤ E := by
  obtain ⟨x,hx,hr⟩ := line_test hl hq
  let f : Mat U →ₗ[F₃] U := LinearMap.applyₗ x
  let S := h.sink (h.band L) D
  refine ⟨S.map f,?_,fun R hR hn => h.sink_point hR D (hr R hR hn)⟩
  have hh : h.sink (h.g Q) D ≤ S ⊓ f.ker :=
    le_inf (h.sink_mono (h.in_band hq.2) le_rfl) (inf_le_left.trans
      (killed (fun i hi => by rw [dotProduct_comm,normal_mem.mp hx _ (h.g_le hi)])))
  have := finrank_mono hh
  have := dim_map f S
  have := h.sink_point_rank Q D
  change _ ≤ finrank F₃ S + _
  omega

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FySecant

variable (h : FySecant a b c s P p q t γ L)

theorem present (hQ : Q ∈ h.after.points) : Q ∈ h.grid.points ∩ lanes L :=
  ⟨Nat.lt_of_lt_of_le hQ (h.grid.a_comp _ _),
    h.grid.captured (by rw [h.grid.marks_here]) hQ⟩

theorem stays : h.after.d h.V₀ = h.after.k := by
  refine le_antisymm (h.after.dmono (h.grid.band_in _)) (h.after.d_complete Set.Subset.rfl ?_)
  intro i hi
  exact (h.grid.band_pt hi.2).mp (h.present hi.1.2).2.2

abbrev lost (Q : Lines F₃) := h.grid.W (h.grid.g Q) ⊓ h.grid.W h.H₀
abbrev lostDim (Q : Lines F₃) := finrank F₃ (h.lost Q)
abbrev K₀ := h.grid.sink h.V₀ (h.grid.W h.H₀)

theorem lost_eq (Q : Lines F₃) :
    h.after.a Q + h.lostDim Q = h.grid.a Q := h.grid.reduced_b h.H₀ (h.grid.g Q)

theorem falls (hq : Q ∈ h.planes) (hu : Q ≤ L) : 1 ≤ h.lostDim Q := by
  have := h.after_bound hu;have := h.lost_eq Q;have := h.plane_values hq
  omega

theorem loss_sum : h.after.k + finrank F₃ h.K₀ = h.grid.d h.V₀ ∧ finrank F₃ h.K₀ ≤ 2 := by
  have hh : h.after.d h.V₀ + finrank F₃ h.K₀ = h.grid.d h.V₀ :=
    h.grid.sink_eq h.V₀ (h.grid.W h.H₀)
  rw [h.stays] at hh
  have ht := h.grid.band_project h.dim
  change h.grid.d h.V₀ + h.extRank L ≤ h.grid.k at ht
  have := h.ranks;have := h.eight;omega

theorem loss_pair (hq : Q ∈ lanes L) (hr : R ∈ lanes L) (hn : Q ≠ R) :
    h.lostDim Q + h.lostDim R ≤ finrank F₃ h.K₀ := by
  have hh := h.grid.d_comp (h.grid.W h.H₀).mkQ (Set.union_subset
    (h.grid.in_band hq.2) (h.grid.in_band hr.2))
  change h.after.d h.V₀ + _ ≤ h.grid.d h.V₀ + h.after.d (h.after.g Q ∪ h.after.g R) at hh
  rw [h.grid.pair_add hq.1 hr.1 hn,h.after.pair_add hq.1 hr.1 hn,h.stays] at hh
  have := h.lost_eq Q;have := h.lost_eq R;have := h.loss_sum;omega

theorem loss_distinct (hq : Q ∈ lanes L) (hr : R ∈ lanes L) (hn : Q ≠ R)
    (hh : h.lostDim Q = 1) (he : h.lost Q ≤ h.lost R) : False := by
  let D := h.lost Q
  let j := h.grid.transform D.mkQ
  have ha := h.simple_loss hh inf_le_right
  have hc := h.grid.d_comp D.mkQ (Set.union_subset
    (h.grid.in_band hq.2) (h.grid.in_band hr.2))
  change j.d h.V₀ + _ ≤ h.grid.d h.V₀ + j.d (j.g Q ∪ j.g R) at hc
  change _ ≤ j.d h.V₀ + 1 at ha
  rw [h.grid.pair_add hq.1 hr.1 hn,j.pair_add hq.1 hr.1 hn] at hc
  have hv (A) (hle : D ≤ h.grid.W (h.grid.g A)) : j.a A + 1 = h.grid.a A := by
    have := h.grid.b_transform D.mkQ (h.grid.g A)
    rw [ker_mkQ,inf_eq_right.mpr hle] at this
    change finrank F₃ D = 1 at hh
    rwa [hh] at this
  have := hv Q inf_le_left;have := hv R (he.trans inf_le_left);omega

end FySecant

end

structure FySide (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) (L Q R : Lines F₃) : Prop
    extends FySecant a b c s P p q t γ L where
  left : Q ∈ toFySecant.planes
  right : R ∈ toFySecant.planes
  ne : Q ≠ R
  l_le : Q ≤ L
  r_le : R ≤ L

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem side (hq : Q ∈ h.planes) (hr : R ∈ h.planes) (hn : Q ≠ R) :
    FySide a b c s P p q t γ (Q ⊔ R) Q R :=
  ⟨⟨h,join_dim (h.plane_dim hq) (h.plane_dim hr) hn,
    h.contract_cost hq hr hn le_sup_left le_sup_right⟩,hq,hr,hn,le_sup_left,le_sup_right⟩

end FyPlain

namespace FySide

variable (h : FySide a b c s P p q t γ L Q R)
include h

theorem swap : FySide a b c s P p q t γ L R Q :=
  ⟨h.toFySecant,h.right,h.left,h.ne.symm,h.r_le,h.l_le⟩

theorem qin : Q ∈ lanes L := ⟨h.plane_dim h.left,h.l_le⟩
theorem rin : R ∈ lanes L := ⟨h.plane_dim h.right,h.r_le⟩

theorem losses : h.lostDim Q = 1 ∧ h.lostDim R = 1 ∧ finrank F₃ h.K₀ = 2 := by
  have := h.falls h.left h.l_le;have := h.falls h.right h.r_le
  have := h.loss_pair h.qin h.rin h.ne
  have := h.loss_sum;omega

theorem reduced : h.after.a Q = h.grid.p Q + 1 := by
  have := h.losses;have := h.lost_eq Q;have := h.plane_values h.left;omega

theorem extra_kept (ha : A ∈ lanes L) (hq : Q ≠ A) (hr : R ≠ A) :
    h.after.a A = h.grid.a A := by
  obtain ⟨E,he,hu⟩ := h.grid.sink_penalty h.dim h.qin (h.grid.W h.H₀)
  change finrank F₃ E + h.grid.a Q ≤ finrank F₃ h.K₀ + h.after.a Q at he
  have hv : h.lost R ≤ E := hu R h.rin h.ne
  have hw : h.lost A ≤ E := hu A ha hq
  have := h.losses;have := h.lost_eq Q;have := h.lost_eq A
  by_contra hn
  have hh : h.lost A = E := Submodule.eq_of_le_of_finrank_le hw
    (show finrank F₃ E ≤ h.lostDim A by omega)
  exact h.loss_distinct h.rin ha hr h.losses.2.1 (hv.trans hh.ge)

theorem third (ha : A ∈ h.planes) (hu : A ≤ L) : Q = A ∨ R = A := by
  by_contra! hh
  have := h.extra_kept ⟨h.plane_dim ha,hu⟩ hh.1 hh.2
  have := h.falls ha hu;have := h.lost_eq A;omega

theorem rank : h.grid.d h.V₀ = 3 + h.depth + h.pay L := by
  have := h.losses;have := h.loss_sum;have := h.ranks;have := h.num;omega

theorem pay_eq : h.pay L = h.grid.p Q + h.grid.p R := by
  let ρ := h.grid.points ∩ lanes L
  have hh : ({Q,R} : Set _) ⊆ ρ := Set.insert_subset ⟨h.plane_active h.left,h.qin⟩
    (Set.singleton_subset_iff.mpr ⟨h.plane_active h.right,h.rin⟩)
  have he := diff hh h.grid.p
  have hv : total (ρ \ {Q,R}) h.grid.p = 0 := by
    refine (total_eq (g' := fun _ => 0) ?_).trans (by rw [total_const,mul_zero])
    intro A hA
    exact (h.not_plane hA.1.1 (fun ha => hA.2
      ((h.third ha hA.1.2.2).imp Eq.symm Eq.symm))).2.2.1
  rw [plus (show Q ∉ ({R} : Set _) from h.ne),FyArray.single,hv,add_zero] at he
  exact he.symm

theorem private_transfer (hd : h.grid.p Q < h.grid.t Q) :
    h.grid.p R < h.grid.t R ∧ h.grid.points ∩ lanes L ⊆ {Q,R} := by
  have hu (A : Lines F₃) (ha : A ∈ h.after.points) : h.after.t A = h.after.a A := by
    refine le_antisymm (h.after.t_a _) (le_of_not_gt (fun hn => ?_))
    have hh := h.after.one_drops h.ranks.2.2.2.le hn Q
    rw [h.keep_p h.l_le,h.keep_t h.l_le] at hh
    omega
  have hr := h.swap.reduced
  change h.after.a R = _ at hr
  have hv : R ∈ h.after.points := show 0 < h.after.a R by omega
  have ht := hu R hv;rw [h.keep_t h.r_le] at ht
  refine ⟨by omega,fun A hA => ?_⟩
  by_contra hn
  have ha := h.extra_kept hA.2 (fun he => hn (Or.inl he.symm)) (fun he => hn (Or.inr he.symm))
  have hi := hu A (show 0 < h.after.a A by rw [ha];exact hA.1)
  rw [h.keep_t hA.2.2,ha] at hi
  exact (h.full _ hA.1).ne hi

theorem short_depth (hd : h.grid.t Q = h.grid.p Q) : h.depth ≤ 2 := by
  have ht : h.after.t Q < h.after.a Q := by rw [h.keep_t h.l_le,h.reduced,hd];omega
  have he := h.after.one_core h.ranks.2.2.2.le ht
  have hh := total_mono (show h.after.points ⊆ h.grid.points ∩ lanes L from
    fun _ hi => h.present hi) h.grid.p
  rw [total_eq (f := h.after.p) (g' := h.grid.p)
    (fun _ hA => h.keep_p (h.present hA).2.2)] at he
  change _ ≤ h.pay L at hh
  have := h.ranks;have := h.num;omega

end FySide

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem all_dirty (hq : Q ∈ h.planes) (hd : h.grid.p Q < h.grid.t Q)
    (hr : R ∈ h.planes) : h.grid.p R < h.grid.t R := by
  by_cases hn : Q = R
  · rwa [← hn]
  exact ((h.side hq hr hn).private_transfer hd).1

theorem dirty_arrows (hq : Q ∈ h.planes) (hd : h.grid.p Q < h.grid.t Q)
    (hl : finrank F₃ L = 2) (hs : 2 ≤ (h.planes ∩ lanes L).ncard) :
    (h.grid.points ∩ lanes L).ncard ≤ 2 := by
  obtain ⟨A,B,hA,hB,hn⟩ := (Set.one_lt_ncard_iff (s := _)).mp hs
  have hc := ((h.side hA.1 hB.1 hn).private_transfer (h.all_dirty hq hd hA.1)).2
  change h.grid.points ∩ lanes (A ⊔ B) ⊆ {A,B} at hc
  rw [join_eq hA.2.1 hB.2.1 hn hl hA.2.2 hB.2.2] at hc
  exact (Set.ncard_mono hc).trans (Set.ncard_pair hn).le

theorem dirty_few (hq : Q ∈ h.planes) (hd : h.grid.p Q < h.grid.t Q) :
    h.planes.ncard ≤ 3 := by
  by_contra! hmany
  have hh (A) (hA : A ∈ h.grid.points) : (insert A h.planes).ncard ≤ 4 := by
    refine arc (fun R hR => h.grid.point_dim ?_) (fun L hl => ?_)
    · exact (Set.insert_subset hA (show h.planes ⊆ h.grid.points from fun _ hi => h.plane_active hi)) hR
    by_cases hn : 2 ≤ (h.planes ∩ lanes L).ncard
    · exact (Set.ncard_mono (Set.inter_subset_inter_left _ (show insert A h.planes ⊆ h.grid.points from
        Set.insert_subset hA (fun _ hi => h.plane_active hi)))).trans (h.dirty_arrows hq hd hl hn)
    have ht : insert A h.planes ∩ lanes L ⊆ insert A (h.planes ∩ lanes L) := by
      intro R hR
      exact hR.1.imp id (fun ht => ⟨ht,hR.2⟩)
    have := (Set.ncard_mono ht).trans (Set.ncard_insert_le _ _);omega
  have hs : h.grid.points ⊆ h.planes := by
    intro A hA
    by_contra hn
    have := hh A hA
    rw [Set.ncard_insert_of_notMem hn] at this;omega
  have hm := hh Q (h.plane_active hq)
  rw [Set.insert_eq_of_mem hq] at hm
  have := Set.ncard_mono hs
  have hv := each_le (ρ := h.grid.points) (n := 3) (f := h.grid.m) (fun A hA => by
    have := h.all_dirty hq hd (hs hA);have := h.plane_values (hs hA);omega)
  have := h.amounts;have := h.passive.2 h.eight;omega

end FyPlain

end

structure FyTriangle (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) (Q R A : Lines F₃) : Prop
    extends FyPlain a b c s P p q t γ where
  qP : Q ∈ toFyPlain.planes
  rP : R ∈ toFyPlain.planes
  aP : A ∈ toFyPlain.planes
  qr : Q ≠ R
  ra : R ≠ A
  aq : A ≠ Q

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyTriangle

variable (h : FyTriangle a b c s P p q t γ Q R A)
include h

theorem rot : FyTriangle a b c s P p q t γ R A Q :=
  ⟨h.toFyPlain,h.rP,h.aP,h.qP,h.ra,h.aq,h.qr⟩

theorem base : FySide a b c s P p q t γ (Q ⊔ R) Q R := h.side h.qP h.rP h.qr

theorem out : ¬A ≤ Q ⊔ R :=
  fun hn => (h.base.third h.aP hn).elim h.aq.symm h.ra

theorem intersect : lanes (Q ⊔ R) ∩ lanes (R ⊔ A) = {R} := by
  have hh : Q ⊔ R ≠ R ⊔ A := fun he => h.out (he.symm ▸ le_sup_right)
  exact Set.ext fun B => ⟨fun hb => at_most_one h.base.dim h.rot.base.dim hh hb.1 hb.2.2 h.base.rin le_sup_left,
    fun hb => by rw [Set.mem_singleton_iff.mp hb];exact ⟨h.base.rin,h.rot.base.qin⟩⟩

theorem sides9 : (lanes (Q ⊔ R) ∪ lanes (R ⊔ A) ∪ lanes (A ⊔ Q)).ncard = 9 := by
  have hh := Set.ncard_union_add_ncard_inter (lanes (Q ⊔ R)) (lanes (R ⊔ A))
  rw [h.intersect,Set.ncard_singleton,four h.base.dim,four h.rot.base.dim] at hh
  have ht := Set.ncard_union_add_ncard_inter (lanes (Q ⊔ R) ∪ lanes (R ⊔ A)) (lanes (A ⊔ Q))
  rw [Set.union_inter_distrib_right,Set.inter_comm (lanes (Q ⊔ R)),h.rot.rot.intersect,h.rot.intersect,
    Set.singleton_union,Set.ncard_pair h.aq.symm,four h.rot.rot.base.dim] at ht
  omega

theorem vertices3 : ({Q,R,A} : Set _).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (show Q ∉ ({R,A} : Set _) from by simp [h.qr,h.aq.symm]),
    Set.ncard_pair h.ra]

theorem vertices : ({Q,R,A} : Set _) ⊆ h.planes :=
  Set.insert_subset h.qP (Set.insert_subset h.rP (Set.singleton_subset_iff.mpr h.aP))

theorem active : ({Q,R,A} : Set _) ⊆ h.grid.points := h.vertices.trans (fun _ hi => h.plane_active hi)

theorem clean : h.grid.t Q = h.grid.p Q := by
  apply le_antisymm _ (h.grid.p_t Q)
  by_contra! hd
  let ρ := h.grid.points \ {Q,R,A}
  have he : h.planes = {Q,R,A} :=
    (Set.eq_of_subset_of_ncard_le h.vertices ((h.dirty_few h.qP hd).trans h.vertices3.ge)).symm
  have ha (B) (hb : B ∈ ρ) : h.grid.a B = 1 :=
    (h.not_plane hb.1 (fun hn => hb.2 (he.le hn))).1
  have hm := h.single_mass (ρ := ρ) Set.sdiff_subset ha
  have hh : total {Q,R,A} h.grid.m ≤ 9 := by
    have := each_le (ρ := {Q,R,A}) (n := 3) (f := h.grid.m) (fun B hB => by
      have := h.all_dirty h.qP hd (h.vertices hB);have := h.plane_values (h.vertices hB);omega)
    rwa [h.vertices3] at this
  let σ := lanes (Q ⊔ R) ∪ lanes (R ⊔ A) ∪ lanes (A ⊔ Q)
  have hs : Disjoint ρ σ := by
    have h1 := (h.base.private_transfer hd).2
    have h2 := (h.rot.base.private_transfer (h.all_dirty h.qP hd h.rP)).2
    have h3 := (h.rot.rot.base.private_transfer (h.all_dirty h.qP hd h.aP)).2
    refine Set.disjoint_left.mpr fun B hB hL => hB.2 ?_
    rcases hL with (hl|hl)|hl
    · exact (h1 ⟨hB.1,hl⟩).imp id Or.inl
    · exact Or.inr (h2 ⟨hB.1,hl⟩)
    exact (h3 ⟨hB.1,hl⟩).elim (fun ha => Or.inr (Or.inr ha)) Or.inl
  have ht := thirteen (ρ := ρ ∪ σ) (by
    rintro B (hB|((hB|hB)|hB))
    · exact h.grid.point_dim hB.1
    all_goals exact hB.1)
  rw [Set.ncard_union_eq hs] at ht
  change ρ.ncard + (_ ∪ _ ∪ _ : Set _).ncard ≤ 13 at ht
  rw [h.sides9] at ht
  have hv := diff h.active h.grid.m
  change _ + total ρ h.grid.m = _ at hv
  have := h.amounts;omega

end FyTriangle

namespace FySide

variable (h : FySide a b c s P p q t γ L Q R)
include h

abbrev extra := h.V₀ \ (h.grid.g Q ∪ h.grid.g R)

theorem union_left : h.extra ∪ h.grid.g R = h.V₀ \ h.grid.g Q := by
  refine le_antisymm (Set.union_subset (fun _ hi => ⟨hi.1,fun hn => hi.2 (Or.inl hn)⟩)
    (fun _ hi => ⟨h.grid.in_band h.r_le hi,fun hn => Set.disjoint_left.mp (h.grid.g_disj h.ne) hn hi⟩))
    (fun _ hi => or_iff_not_imp_right.mpr fun hn => ⟨hi.1,fun hu => hu.elim hi.2 hn⟩)

theorem extra_big (hd : h.grid.t Q = h.grid.p Q) :
    h.depth ≤ h.after.d h.extra := by
  have hh : h.after.d (h.V₀ \ h.grid.g Q) = h.after.d (h.after.s \ h.after.g Q) := by
    refine le_antisymm (h.after.dmono (Set.sdiff_subset_sdiff_left (h.grid.band_in _)))
      (h.after.d_complete Set.sdiff_subset (fun i hi =>
        ⟨(h.grid.band_pt hi.2.1).mp (h.present hi.1.2).2.2,hi.2.2⟩))
  have hs := h.after.dadd h.extra (h.grid.g R)
  rw [h.union_left,hh] at hs
  change _ ≤ _ + h.after.d (h.after.g R) at hs
  rw [h.after.g_rank] at hs
  have ht := h.after.t_eq Q
  rw [h.keep_t h.l_le,hd] at ht
  have hr : h.after.a R = h.grid.p R + 1 := h.swap.reduced
  have := h.pay_eq;have := h.num;have := h.ranks;omega

theorem extra_rank (hd : h.grid.t Q = h.grid.p Q) :
    h.depth ≤ h.after.b h.extra := by
  by_contra! hsmall
  have ht : total {Q,R} h.after.p = h.pay L := by
    rw [plus (show Q ∉ ({R} : Set _) from h.ne),FyArray.single,h.keep_p h.l_le,h.keep_p h.r_le,h.pay_eq]
  have hs : h.after.marks h.after.points \ h.after.marks {Q,R} ⊆ h.extra := by
    intro i hi
    refine ⟨(h.grid.band_pt hi.1.1).mp (h.present hi.1.2).2.2,fun hn => hi.2 ⟨hi.1.1,?_⟩⟩
    exact hn.imp (fun h => h.2) (fun h => h.2)
  have he := h.after.private_cost (t := h.extra) (Set.sdiff_subset.trans (h.grid.band_in _)) hs
    (by have := h.num;have := h.ranks;omega)
  have := h.extra_big hd;have := h.ranks;omega

theorem extra_b (hd : h.grid.t Q = h.grid.p Q) : h.depth ≤ h.grid.b h.extra :=
  (h.extra_rank hd).trans
    ((Nat.le_add_right _ _).trans (h.grid.reduced_b h.H₀ h.extra).le)

theorem side_width (hd : h.grid.t Q = h.grid.p Q) :
    h.grid.b h.V₀ ≤ 2 + h.depth + h.pay L := by
  have hh := h.grid.bmod (h.V₀ \ h.grid.g Q) (h.V₀ \ h.grid.g R)
  have he : (h.V₀ \ h.grid.g Q) ∪ (h.V₀ \ h.grid.g R) = h.V₀ := by
    rw [← Set.sdiff_inter,Set.disjoint_iff_inter_eq_empty.mp (h.grid.g_disj h.ne),Set.sdiff_empty]
  rw [he,show (h.V₀ \ h.grid.g Q) ∩ (h.V₀ \ h.grid.g R) = h.extra by ext;simp [extra];tauto] at hh
  change _ + h.grid.b h.extra ≤ _ at hh
  have h1 := h.grid.point_project h.qin.1 (h.grid.band_in L) (h.grid.in_band h.l_le)
  have h2 := h.grid.point_project h.rin.1 (h.grid.band_in L) (h.grid.in_band h.r_le)
  have := h.plane_values h.left;have := h.plane_values h.right;have := h.pay_eq
  have := h.extra_b hd;have := h.rank
  unfold FySecant.V₀ at *
  omega

theorem shares (hd : h.grid.t Q = h.grid.p Q) (hn : h.depth = 1) :
    1 ≤ finrank F₃ (h.grid.W (h.grid.g Q) ⊓ h.grid.W (h.grid.g R) :
      Submodule F₃ ((M F₃) ⧸ (byCols P))) := by
  have hh := finrank_sup_add_finrank_inf_eq (h.grid.W (h.grid.g Q)) (h.grid.W (h.grid.g R))
  have hs : h.grid.W (h.grid.g Q) ⊔ h.grid.W (h.grid.g R) ≤ h.grid.W h.V₀ :=
    sup_le (FyProd.mono _ (h.grid.in_band h.l_le)) (FyProd.mono _ (h.grid.in_band h.r_le))
  have ht := (finrank_mono hs).trans (h.side_width hd)
  change _ + _ = h.grid.a Q + h.grid.a R at hh
  have := h.pay_eq;have := h.plane_values h.left;have := h.plane_values h.right;omega

theorem shared_in (ha : ¬A ≤ L)
    (hh : 1 ≤ finrank F₃ (h.grid.W (h.grid.g Q) ⊓ h.grid.W (h.grid.g A) :
      Submodule F₃ ((M F₃) ⧸ (byCols P)))) : h.lost Q ≤ h.grid.W (h.grid.g A) := by
  have hv : h.grid.W (h.grid.g A) ≤ h.grid.W h.H₀ := FyProd.mono _ (h.grid.out_band ha)
  have he := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_left (h.grid.W (h.grid.g Q)) hv) (h.losses.1.le.trans hh)
  exact he.ge.trans inf_le_right

theorem shared_width (ha : h.lost Q ≤ h.grid.W (h.grid.g A))
    (hb : h.lost R ≤ h.grid.W (h.grid.g A)) :
    h.grid.b (h.V₀ ∪ h.grid.g A) + 2 ≤ h.grid.b h.V₀ + h.grid.a A := by
  have hu : h.lost R < h.lost Q ⊔ h.lost R := lt_of_le_not_ge le_sup_right
    (fun he => h.loss_distinct h.qin h.rin h.ne h.losses.1 (le_sup_left.trans he))
  have hv : h.lost Q ⊔ h.lost R ≤ h.grid.W h.V₀ ⊓ h.grid.W (h.grid.g A) :=
    le_inf (sup_le (inf_le_left.trans (FyProd.mono _ (h.grid.in_band h.l_le)))
      (inf_le_left.trans (FyProd.mono _ (h.grid.in_band h.r_le)))) (sup_le ha hb)
  have hx := (finrank_lt_finrank_of_lt hu).trans_le (finrank_mono hv)
  change h.lostDim R < _ at hx
  rw [h.losses.2.1] at hx
  have hh := finrank_sup_add_finrank_inf_eq (h.grid.W h.V₀) (h.grid.W (h.grid.g A))
  unfold FyArray.W at hh
  rw [← FyProd.merge] at hh
  exact (Nat.add_le_add_left hx _).trans hh.le

end FySide

namespace FyTriangle

variable (h : FyTriangle a b c s P p q t γ Q R A)
include h

abbrev dues := total h.grid.points h.grid.p
abbrev cost₃ := h.grid.p Q + h.grid.p R + h.grid.p A
abbrev depth₃ := h.base.depth + h.rot.base.depth + h.rot.rot.base.depth

theorem vertex_sum (f : Lines F₃ → ℕ) :
    total {Q,R,A} f = f Q + f R + f A := by
  rw [plus (show Q ∉ ({R,A} : Set _) from by simp [h.qr,h.aq.symm]),
    plus (show R ∉ ({A} : Set _) from h.ra),FyArray.single,add_assoc]

theorem due_total : h.cost₃ + total (h.grid.points \ {Q,R,A}) h.grid.p = h.dues := by
  have hh := diff h.active h.grid.p
  rw [h.vertex_sum] at hh
  exact hh

theorem low_depth (h1 : h.rot.base.depth = 1) (h2 : h.rot.rot.base.depth = 1) :
    5 ≤ h.dues + 2 + h.base.depth := by
  have hu := h.rot.rot.base.shares h.rot.rot.clean h2
  rw [inf_comm] at hu
  have hs := h.base.shared_width (h.base.shared_in h.out hu)
    (h.base.swap.shared_in h.out (h.rot.base.shares h.rot.clean h1))
  let G := h.base.V₀ ∪ h.grid.g A
  have hb : h.grid.b G ≤ 2 + h.base.depth + h.cost₃ := by
    have hh : h.grid.b G + 2 ≤ h.grid.b h.base.V₀ + h.grid.a A := hs
    have he : h.grid.b h.base.V₀ ≤ 2 + h.base.depth + h.pay (Q ⊔ R) := h.base.side_width h.clean
    have hp : h.pay (Q ⊔ R) = h.grid.p Q + h.grid.p R := h.base.pay_eq
    have := h.plane_values h.aP
    unfold cost₃;omega
  have hd : h.grid.d G = 5 + h.base.depth + h.cost₃ := by
    unfold G
    rw [h.grid.band_add h.base.dim (show h.base.V₀ ⊆ h.grid.band (Q ⊔ R) from Set.Subset.rfl) h.out]
    have he : h.grid.d h.base.V₀ = 3 + h.base.depth + h.pay (Q ⊔ R) := h.base.rank
    have hp : h.pay (Q ⊔ R) = h.grid.p Q + h.grid.p R := h.base.pay_eq
    have := h.plane_values h.aP
    unfold cost₃;omega
  by_contra! hsmall
  have ht : h.grid.marks h.grid.points \ h.grid.marks (h.grid.points \ {Q,R,A}) ⊆ G := by
    rw [h.grid.marks_diff]
    have hh : h.grid.marks {Q,R,A} ⊆ G := by
      rw [h.grid.marks_add,h.grid.marks_add,h.grid.marks_one]
      exact Set.union_subset ((h.grid.in_band h.base.l_le).trans Set.subset_union_left)
        (Set.union_subset ((h.grid.in_band h.base.r_le).trans Set.subset_union_left) Set.subset_union_right)
    exact fun _ hi => hh (by_contra (fun hn => hi.2 ⟨hi.1,hn⟩))
  have := h.grid.private_cost (t := G) (Set.union_subset (h.grid.band_in _) (h.grid.g_in _)) ht
    (by have := h.due_total;have := h.five_r;omega)
  have := h.five_r;have := h.eight;omega

theorem depth_lower : 5 ≤ h.dues + h.depth₃ := by
  have h1 := h.base.num.2.2.1
  have h2 := h.rot.base.num.2.2.1
  have h3 := h.rot.rot.base.num.2.2.1
  have ha := h.low_depth
  have hb := h.rot.low_depth
  have hc := h.rot.rot.low_depth
  change _ → h.base.depth = 1 → 5 ≤ h.dues + 2 + h.rot.base.depth at hb
  change h.base.depth = 1 → _ → 5 ≤ h.dues + 2 + h.rot.rot.base.depth at hc
  unfold depth₃;omega

end FyTriangle

namespace FySide

variable (h : FySide a b c s P p q t γ L Q R)
include h

theorem gain (hd : h.grid.t Q = h.grid.p Q) (hg : G ⊆ h.H₀) :
    h.grid.b G + h.depth ≤ h.grid.b (G ∪ h.extra) := by
  have hh : h.after.b G = 0 := by
    have := h.grid.reduced_b h.H₀ G
    rw [inf_eq_left.mpr (FyProd.mono _ hg)] at this
    change h.after.b G + h.grid.b G = h.grid.b G at this
    omega
  have hu := h.grid.b_comp (h.grid.W h.H₀).mkQ (show G ⊆ G ∪ h.extra from Set.subset_union_left)
  change h.after.b (G ∪ h.extra) + _ ≤ _ + h.after.b G at hu
  have := (h.extra_rank hd).trans
    (h.after.bmono (show h.extra ⊆ G ∪ h.extra from Set.subset_union_right))
  omega

end FySide

namespace FyTriangle

variable (h : FyTriangle a b c s P p q t γ Q R A)
include h

abbrev zone (_h : FyTriangle a b c s P p q t γ Q R A) := lanes (Q ⊔ R) ∪ lanes (R ⊔ A) ∪ lanes (A ⊔ Q)
abbrev rest := h.grid.s \ h.grid.marks h.zone

theorem extra_next : h.base.extra ⊆ h.rot.base.H₀ := by
  intro i hi
  refine ⟨hi.1.1,fun hn => hi.2 (Or.inr ⟨hi.1.1,?_⟩)⟩
  have hs : h.grid.atPt i ∈ lanes (Q ⊔ R) ∩ lanes (R ⊔ A) :=
    ⟨⟨h.grid.pt_dim hi.1.1,(h.grid.band_pt hi.1.1).mpr hi.1⟩,
      h.grid.pt_dim hi.1.1,(h.grid.band_pt hi.1.1).mpr hn⟩
  exact h.intersect.le hs

theorem extra_last : h.base.extra ⊆ h.rot.rot.base.H₀ := by
  intro i hi
  refine ⟨hi.1.1,fun hn => hi.2 (Or.inl ⟨hi.1.1,?_⟩)⟩
  have hs : h.grid.atPt i ∈ lanes (A ⊔ Q) ∩ lanes (Q ⊔ R) :=
    ⟨⟨h.grid.pt_dim hi.1.1,(h.grid.band_pt hi.1.1).mpr hn⟩,
      h.grid.pt_dim hi.1.1,(h.grid.band_pt hi.1.1).mpr hi.1⟩
  exact h.rot.rot.intersect.le hs

theorem extra_away : h.base.extra ⊆ h.grid.s \ h.grid.marks {Q,R,A} := by
  intro i hi
  refine ⟨hi.1.1,fun hn => ?_⟩
  rcases hn.2 with he | he | he
  · exact hi.2 (Or.inl ⟨hi.1.1,he⟩)
  · exact hi.2 (Or.inr ⟨hi.1.1,he⟩)
  exact (h.extra_next hi).2 (h.grid.in_band h.rot.base.r_le ⟨hi.1.1,he⟩)

theorem rest_away :
    h.rest ⊆ h.base.H₀ ∧ h.rest ⊆ h.rot.base.H₀ ∧ h.rest ⊆ h.rot.rot.base.H₀ := by
  unfold rest zone
  rw [h.grid.marks_union,h.grid.marks_union,h.grid.marks_here,h.grid.marks_here,h.grid.marks_here]
  exact ⟨fun _ hi => ⟨hi.1,fun he => hi.2 (Or.inl (Or.inl he))⟩,
    fun _ hi => ⟨hi.1,fun he => hi.2 (Or.inl (Or.inr he))⟩,
    fun _ hi => ⟨hi.1,fun he => hi.2 (Or.inr he)⟩⟩

theorem inside_zone : ({Q,R,A} : Set _) ⊆ h.zone :=
  Set.insert_subset (Or.inl (Or.inl h.base.qin)) (Set.insert_subset
    (Or.inl (Or.inl h.base.rin)) (Set.singleton_subset_iff.mpr (Or.inl (Or.inr h.rot.base.rin))))

theorem upper : h.grid.b h.rest + h.depth₃ + h.cost₃ ≤ 5 := by
  let G := h.rest ∪ h.base.extra
  let H := G ∪ h.rot.base.extra
  let S := H ∪ h.rot.rot.base.extra
  have ha : h.grid.b h.rest + h.base.depth ≤ h.grid.b G := h.base.gain h.clean h.rest_away.1
  have hb : h.grid.b G + h.rot.base.depth ≤ h.grid.b H := h.rot.base.gain h.rot.clean
    (Set.union_subset h.rest_away.2.1 h.extra_next)
  have hc : h.grid.b H + h.rot.rot.base.depth ≤ h.grid.b S := h.rot.rot.base.gain h.rot.rot.clean
    (Set.union_subset (Set.union_subset h.rest_away.2.2 h.extra_last) h.rot.extra_next)
  have hs : S ⊆ h.grid.s \ h.grid.marks {Q,R,A} := by
    refine Set.union_subset (Set.union_subset (Set.union_subset
      (Set.sdiff_subset_sdiff_right (h.grid.marks_le h.inside_zone)) h.extra_away) ?_) ?_
    · have he : ({Q,R,A} : Set _) = {R,A,Q} := by ext;simp;tauto
      rw [he];exact h.rot.extra_away
    have he : ({Q,R,A} : Set _) = {A,Q,R} := by ext;simp;tauto
    rw [he];exact h.rot.rot.extra_away
  have hp := h.grid.p_total Set.Subset.rfl (h.grid.marks_in {Q,R,A})
  rw [h.vertex_sum] at hp
  change h.cost₃ + _ ≤ h.grid.r at hp
  have := h.grid.bmono hs
  have := h.five_r
  unfold depth₃;omega

theorem point_rest (_hc : C ∈ h.grid.points) (ho : C ∉ h.zone) :
    h.grid.a C ≤ h.grid.b h.rest :=
  h.grid.bmono fun _ hi => ⟨hi.1,Set.disjoint_left.mp (h.grid.marks_omit ho) hi⟩

theorem only : h.planes = {Q,R,A} := by
  refine le_antisymm (fun C hC => ?_) h.vertices
  have hd : h.dues ≤ 1 := h.fees Set.Subset.rfl
  have he : C ∈ h.zone := by
    by_contra ho
    have := h.point_rest (h.plane_active hC) ho
    change 2 ≤ h.grid.a C at hC
    have := h.depth_lower;have := h.upper;omega
  rcases he with (he|he)|he
  · exact (h.base.third hC he.2).imp Eq.symm (fun hn => Or.inl hn.symm)
  · exact Or.inr ((h.rot.base.third hC he.2).imp Eq.symm Eq.symm)
  exact (h.rot.rot.base.third hC he.2).elim (fun ha => Or.inr (Or.inr ha.symm))
    (fun hq => Or.inl hq.symm)

theorem exacts : h.dues = h.cost₃ ∧ h.depth₃ + h.cost₃ = 5 ∧ h.grid.b h.rest = 0 := by
  have hv : total (h.grid.points \ {Q,R,A}) h.grid.p = 0 := by
    refine (total_eq (g' := fun _ => 0) ?_).trans (by rw [total_const,mul_zero])
    exact fun _ hi => (h.not_plane hi.1 (fun hn => hi.2 (h.only.le hn))).2.2.1
  have := h.due_total;have := h.upper;have := h.depth_lower;omega

theorem in_zone : h.grid.points ⊆ h.zone := by
  intro C hC
  by_contra hn
  have := h.point_rest hC hn
  have := h.exacts;change 0 < h.grid.a C at hC;omega

abbrev lengths₃ := h.base.V₀.ncard + h.rot.base.V₀.ncard + h.rot.rot.base.V₀.ncard
abbrev vertexN := h.grid.m Q + h.grid.m R + h.grid.m A

theorem lengths : 17 + h.vertexN ≤ h.lengths₃ + h.grid.off.ncard := by
  let X := h.base.V₀
  let Y := h.rot.base.V₀
  let Z := h.rot.rot.base.V₀
  have hh : h.grid.s.ncard ≤ (X ∪ Y ∪ Z).ncard + h.grid.off.ncard := by
    refine h.grid.n_complete Set.Subset.rfl ?_
    have ht := h.grid.marks_le h.in_zone
    unfold zone at ht
    rw [h.grid.marks_union,h.grid.marks_union,h.grid.marks_here,h.grid.marks_here,h.grid.marks_here] at ht
    exact Set.inter_subset_left.trans ht
  change s.ncard ≤ _ at hh
  have ht : h.grid.g R ⊆ X ∩ Y :=
    Set.subset_inter (h.grid.in_band h.base.r_le) (h.grid.in_band h.rot.base.l_le)
  have he : h.grid.g A ∪ h.grid.g Q ⊆ (X ∪ Y) ∩ Z :=
    Set.union_subset (Set.subset_inter ((h.grid.in_band h.rot.base.r_le).trans Set.subset_union_right)
      (h.grid.in_band h.rot.rot.base.l_le))
      (Set.subset_inter ((h.grid.in_band h.base.l_le).trans Set.subset_union_left)
      (h.grid.in_band h.rot.rot.base.r_le))
  have hv := Set.ncard_mono he;rw [Set.ncard_union_eq (h.grid.g_disj h.aq)] at hv
  have := Set.ncard_mono ht
  have := Set.ncard_union_add_ncard_inter X Y
  have := Set.ncard_union_add_ncard_inter (X ∪ Y) Z
  have := h.sizes
  change 17 + _ ≤ X.ncard + Y.ncard + Z.ncard + _
  unfold vertexN FyArray.m
  omega

theorem at_least : 26 ≤ h.lengths₃ := by
  have ht := Set.ncard_mono (Set.sdiff_subset_sdiff_left (t := {Q,R,A}) h.in_zone)
  have hh : h.zone.ncard = 9 := h.sides9
  have := Set.ncard_sdiff_add_ncard_of_subset h.inside_zone
  have := h.vertices3
  have := h.single_mass (ρ := h.grid.points \ {Q,R,A}) Set.sdiff_subset
    (fun _ hi => (h.not_plane hi.1 (fun hn => hi.2 (h.only.le hn))).1)
  have hv := diff h.active h.grid.m
  rw [h.vertex_sum] at hv
  change h.vertexN + _ = _ at hv
  have := h.amounts;have := h.lengths;omega

theorem size_choice :
    1 ≤ h.base.depth ∧ h.base.depth ≤ 2 ∧
    h.pay (Q ⊔ R) ≤ 1 ∧ h.pay (Q ⊔ R) = h.grid.p Q + h.grid.p R ∧
    (h.base.V₀.ncard ≤ 6 + h.base.depth + h.pay (Q ⊔ R) ∨
      (h.base.V₀.ncard = 10 ∧ h.base.depth = 2 ∧ h.pay (Q ⊔ R) = 1)) := by
  have hh : h.grid.d h.base.V₀ = 3 + h.base.depth + h.pay (Q ⊔ R) := h.base.rank
  have := h.base.short_depth h.clean
  have := h.base.num.2.2.1
  have hv : h.pay (Q ⊔ R) ≤ 1 := h.base.num.2.2.2.2
  have ht := h.on_line h.base.dim
  have he : h.pay (Q ⊔ R) = h.grid.p Q + h.grid.p R := h.base.pay_eq
  change _ ∧ _ ∧ _ ∧ _ ∧ ( (h.grid.band (Q ⊔ R)).ncard ≤ _ ∨ ((h.grid.band (Q ⊔ R)).ncard = _ ∧ _))
  change h.grid.d (h.grid.band (Q ⊔ R)) = _ at hh
  omega

theorem impossible : False := by
  have ha := h.size_choice
  have hb := h.rot.size_choice
  have hc := h.rot.rot.size_choice
  have hd := h.exacts.2.1
  have he := h.at_least
  have hf : h.cost₃ ≤ 1 := h.exacts.1.ge.trans (h.fees Set.Subset.rfl)
  unfold depth₃ cost₃ at *
  unfold lengths₃ at he
  omega

end FyTriangle

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem planes_two : h.planes.ncard ≤ 2 := by
  by_contra! hmany
  obtain ⟨Q,hq⟩ := Set.nonempty_of_ncard_ne_zero (show h.planes.ncard ≠ 0 by omega)
  have := Set.ncard_sdiff_singleton_add_one hq
  obtain ⟨R,A,hr,ha,hne⟩ := (Set.one_lt_ncard_iff (s := h.planes \ {Q})).mp (by omega)
  exact (show FyTriangle a b c s P p q t γ Q R A from
    ⟨h,hq,hr.1,ha.1,fun hn => hr.2 hn.symm,hne,ha.2⟩).impossible

end FyPlain

end

section

open FyProd

section

variable {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

theorem lane_union (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2) (hne : L ≠ R) :
    (lanes R \ lanes L).ncard = 3 := by
  have hh := Set.ncard_union_add_ncard_inter (lanes R) (lanes L)
  rw [lanes_inter hr hl hne.symm,Set.ncard_singleton,four hr,four hl] at hh
  have ht := Set.ncard_sdiff_add_ncard (lanes R) (lanes L)
  rw [four hl] at ht
  omega

theorem affine_line (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2)
    (hs : ∀ Q ∈ ρ, Q ∉ lanes L) : (ρ ∩ lanes R).ncard ≤ 3 := by
  have := Set.ncard_mono (show ρ ∩ lanes R ⊆ lanes R \ lanes L from
    fun _ hi => ⟨hi.2,hs _ hi.1⟩)
  have := Set.ncard_sdiff_add_ncard (lanes R) (lanes L)
  have := two_lines hr hl;have := four hl;omega

theorem two_rows (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2)
    (hs : ∀ Q ∈ ρ, Q ∉ lanes L) (hu : ρ \ lanes R ⊆ lanes A) (ha : finrank F₃ A = 2) :
    ρ.ncard ≤ 6 := by
  have hh : ρ ⊆ ρ ∩ lanes R ∪ ρ ∩ lanes A := fun _ hi =>
    or_iff_not_imp_left.mpr fun hn => ⟨hi,hu ⟨hi,fun hh => hn ⟨hi,hh⟩⟩⟩
  have := (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)
  have := affine_line hl hr hs;have := affine_line hl ha hs;omega

theorem affine_pair (hl : finrank F₃ L = 2) (hf : flat ρ)
    (hs : ∀ Q ∈ ρ, Q ∉ lanes L) (hn : 7 ≤ ρ.ncard) :
    ∃ M N : Lines F₃, finrank F₃ M = 2 ∧ finrank F₃ N = 2 ∧
      3 ≤ (ρ ∩ lanes M).ncard ∧ 3 ≤ (ρ ∩ lanes N).ncard ∧
      Disjoint (ρ ∩ lanes M) (ρ ∩ lanes N) := by
  obtain ⟨σ,hσ,h7⟩ := Set.exists_subset_card_eq hn
  let Ω := lanes ⊤ \ lanes L
  have hh : Ω.ncard = 9 := by
    have hu := Set.ncard_sdiff_add_ncard_of_subset (show lanes L ⊆ lanes ⊤ from
      fun _ hi => ⟨hi.1,le_top⟩)
    have hv := count_lanes ⊤
    rw [finrank_top,dimV] at hv
    have := four hl;unfold Ω;omega
  have hu : σ ⊆ Ω := fun _ hi => ⟨⟨hf _ (hσ hi),le_top⟩,hs _ (hσ hi)⟩
  obtain ⟨P,Q,hne,hPQ⟩ := Set.ncard_eq_two.mp
    (show (Ω \ σ).ncard = 2 by have := Set.ncard_sdiff_add_ncard_of_subset hu;omega)
  have hp := (Set.insert_subset_iff.mp
    (show insert P {Q} ⊆ Ω from hPQ.ge.trans Set.sdiff_subset))
  have hq := Set.singleton_subset_iff.mp hp.2
  let D := P ⊔ Q
  have hd : finrank F₃ D = 2 := join_dim hp.1.1.1 hq.1.1 hne
  have he : D ≠ L := fun he => hp.1.2 ⟨hp.1.1.1,he ▸ le_sup_left⟩
  let X := D ⊓ L
  have hx : finrank F₃ X = 1 := meet_rank hd hl he
  have ht : ({D,L} : Set _) ⊆ fan X :=
    Set.insert_subset ⟨hd,inf_le_left⟩ (Set.singleton_subset_iff.mpr ⟨hl,inf_le_right⟩)
  obtain ⟨M,N,hmn,hm⟩ := Set.ncard_eq_two.mp (show (fan X \ {D,L}).ncard = 2 by
    have := Set.ncard_sdiff_add_ncard_of_subset ht
    have := fan_count hx;have := Set.ncard_pair he;omega)
  have hM : M ∈ fan X \ {D,L} := hm.ge (Or.inl rfl)
  have hN : N ∈ fan X \ {D,L} := hm.ge (Or.inr rfl)
  have hA (A) (ha : A ∈ fan X \ {D,L}) : 3 ≤ (ρ ∩ lanes A).ncard := by
    refine (lane_union hl ha.1.1 (fun hn => ha.2 (Or.inr hn.symm))).ge.trans ?_
    refine Set.ncard_mono (fun R hR => ⟨hσ ?_,hR.1⟩)
    by_contra hn
    have hr : R ∈ ({P,Q} : Set _) := hPQ.le ⟨⟨⟨hR.1.1,le_top⟩,hR.2⟩,hn⟩
    have hv : R ≤ D := by
      rcases hr with rfl|rfl
      · exact le_sup_left
      exact le_sup_right
    have he := at_most_one ha.1.1 hd (fun he => ha.2 (Or.inl he)) hR.1 hv
      ⟨hx,ha.1.2⟩ inf_le_left
    exact hR.2 ⟨hR.1.1,he.symm ▸ (inf_le_right : X ≤ L)⟩
  refine ⟨M,N,hM.1.1,hN.1.1,hA M hM,hA N hN,Set.disjoint_left.mpr (fun R hR hR' => ?_)⟩
  have he := at_most_one hM.1.1 hN.1.1 hmn hR.2 hR'.2.2 ⟨hx,hM.1.2⟩ hN.1.2
  exact hs R hR.1 ⟨hR.2.1,he.symm ▸ (inf_le_right : X ≤ L)⟩

end FyArray

end

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

theorem band_two (hs : 2 ≤ (h.points ∩ lanes L).ncard) : 2 ≤ h.d (h.band L) := by
  obtain ⟨P,Q,hp,hq,hne⟩ := (Set.one_lt_ncard_iff (s := _)).mp hs
  have hh := h.dmono (Set.union_subset (h.in_band hp.2.2) (h.in_band hq.2.2))
  rw [h.pair_add hp.2.1 hq.2.1 hne] at hh
  exact le_trans (Nat.add_le_add (show 1 ≤ h.a P from hp.1) (show 1 ≤ h.a Q from hq.1)) hh

theorem affine_one (hl : finrank F₃ L = 2) (hs : ∀ Q ∈ h.points, Q ∉ lanes L)
    (he : h.k ≤ h.r + 1) : h.points.ncard ≤ h.k + 1 := by
  by_cases hh : ∀ P ∈ h.points, h.t P = h.a P
  · rw [h.k_exact hh];exact h.total_point.trans (Nat.le_succ _)
  push Not at hh
  obtain ⟨P,_,hp⟩ := hh
  obtain ⟨R,hr,_,_,hoff⟩ := h.codim_one he (lt_of_le_of_ne (h.t_a P) hp)
  have ht := h.t_total Set.Subset.rfl (h.marks_in (h.points \ lanes R))
  have hu : h.band R ⊆ h.s \ h.marks (h.points \ lanes R) := by
    rw [h.marks_diff,h.marks_here]
    exact fun _ hi => ⟨hi.1,fun hn => hn.2 hi⟩
  have ha (Q) (hq : Q ∈ h.points \ lanes R) : 1 ≤ h.t Q := by
    have := hoff Q (fun hn => hq.2 ⟨h.point_dim hq.1,hn⟩)
    have := h.p_t Q;have : 1 ≤ h.a Q := hq.1;omega
  have hc := le_each ha
  have hd := h.dmono hu
  have := affine_line hl hr hs
  have := h.band_two (L := R)
  have := Set.ncard_sdiff_add_ncard h.points (lanes R)
  have := Set.ncard_union_add_ncard_inter h.points (lanes R)
  change _ ≤ h.k at ht
  omega

theorem affine_full (hl : finrank F₃ L = 2) (hs : ∀ Q ∈ h.points, Q ∉ lanes L)
    (he : h.k = h.r + 2) (ha : ∀ Q ∈ h.points, h.a Q = 1 ∧ h.p Q = 0)
    (hn : h.r + 4 ≤ h.points.ncard) : ∀ P ∈ h.points, h.t P < h.a P := by
  intro P hp;by_contra! hsmall
  have := h.t_a P;have := ha P hp
  have := h.prune_r P;have := h.prune_k P
  have hh := (h.prune P).affine_one hl (by
    rw [h.prune_points];exact fun Q hQ => hs Q hQ.1) (by omega)
  rw [h.prune_points] at hh
  have := Set.ncard_sdiff_singleton_add_one hp;omega

theorem affine_rest (he : h.k = h.r + 2) (ha : ∀ Q ∈ h.points, h.p Q = 0)
    (ht : ∀ Q ∈ h.points, h.t Q < h.a Q)
    (hr : finrank F₃ R = 2) (hd : h.b (h.band R) < h.d (h.band R))
    (hb : h.b (h.band R) < h.r) : onLine (h.points \ lanes R) := by
  let j := h.reduce (h.band R)
  have hh : j.k + h.d (h.band R) ≤ h.k := h.reduced_k (h.band_in _)
  have he' : j.r + h.b (h.band R) = h.r := h.reduced_r (h.band_in _)
  have hu : j.r < j.k := by
    by_contra! hn
    have hi := h.reduced_silent (h.band_in R) (ρ := h.points \ lanes R)
      (by rw [h.marks_diff,h.marks_here];exact fun _ hi => by_contra (fun he => hi.2 ⟨hi.1,he⟩)) hn
    rw [total_eq (fun Q hQ => ha Q hQ.1),total_const,mul_zero] at hi
    omega
  obtain ⟨hs,hp⟩ := h.all_lift hr (show j.k + h.d (h.band R) = h.k by omega) ht
  rw [hs];exact j.collinear (by omega) hp

theorem affine_limit (hl : finrank F₃ L = 2) (hs : ∀ Q ∈ h.points, Q ∉ lanes L)
    (he : h.k = h.r + 2) (ha : ∀ Q ∈ h.points, h.a Q = 1 ∧ h.p Q = 0)
    (hn : h.r + 4 ≤ h.points.ncard) : h.r ≤ 2 := by
  by_contra! hbig
  have hh : 7 ≤ h.points.ncard := by omega
  have ht := h.affine_full hl hs he ha hn
  have hp (Q) (hq : Q ∈ h.points) : h.p Q = 0 := (ha Q hq).2
  have hv : h.r = 3 := by
    by_contra hn'
    have ho (Q) (hq : Q ∈ h.points) : h.o Q = 1 := by
      have := ha Q hq;have := h.overlap Q;omega
    have hu := total_eq hp;rw [total_const,mul_zero] at hu
    have := h.codim_two he.le ht ho (by omega) (by omega)
    omega
  have hx (R : Lines F₃) (hr : finrank F₃ R = 2) (h3 : 3 ≤ (h.points ∩ lanes R).ncard) :
      3 ≤ h.b (h.band R) ∧ 3 ≤ h.d (h.band R) := by
    have hd := h.d_line R
    have ha' (Q) (hq : Q ∈ h.points ∩ lanes R) : h.a Q = 1 := (ha Q hq.1).1
    rw [total_eq ha',total_const,mul_one] at hd
    have hw : h.d (h.band R) ≤ h.b (h.band R) := by
      by_contra! hsmall
      obtain ⟨A,hA,hout⟩ := h.affine_rest he hp ht hr hsmall (by
        have := affine_line hl hr hs;omega)
      have := two_rows hl hr hs hout hA;omega
    have := h.inside_line hw
    rw [total_eq ha',total_const,mul_one] at this
    omega
  obtain ⟨M,N,hM,hN,hM3,hN3,hd⟩ := affine_pair hl h.valid hs hh
  have hu : h.b (h.band N) ≤ h.b (h.s \ h.band M) := by
    refine h.b_complete (h.band_in _) (fun i hi => ⟨hi.2.1,fun hn => ?_⟩)
    exact Set.disjoint_left.mp hd
      ⟨hi.1.2,h.pt_dim hi.1.1,(h.band_pt hi.1.1).mpr hn⟩
      ⟨hi.1.2,h.pt_dim hi.1.1,(h.band_pt hi.1.1).mpr hi.2⟩
  have := h.band_project hM
  have := hx M hM hM3;have := hx N hN hN3;omega

theorem rank_two (hs : ρ ⊆ h.points) (hn : 3 ≤ ρ.ncard) (hd : h.d (h.marks ρ) ≤ 2) :
    h.d (h.marks ρ) = 2 ∧ h.b (h.marks ρ) = 1 ∧ onLine ρ := by
  obtain ⟨P,Q,R,hp,hq,hr,h1,h2,h3⟩ := (Set.two_lt_ncard_iff (s := _)).mp hn
  have hp1 := h.point_dim (hs hp);have hq1 := h.point_dim (hs hq)
  have hl := join_dim hp1 hq1 h1
  let G := h.marks ρ
  have hu : h.g P ∪ h.g Q ⊆ G := Set.union_subset (h.marks_g hp) (h.marks_g hq)
  have hh : 2 ≤ h.d (h.g P ∪ h.g Q) := by
    rw [h.pair_add hp1 hq1 h1]
    exact Nat.add_le_add (show 1 ≤ h.a P from hs hp) (show 1 ≤ h.a Q from hs hq)
  have he : h.d G = 2 := le_antisymm hd (hh.trans (h.dmono hu))
  have hv : h.g R ⊆ (G \ h.g P) ∩ (G \ h.g Q) :=
    fun i hi => ⟨⟨h.marks_g hr hi,fun hn => Set.disjoint_left.mp (h.g_disj h2) hn hi⟩,
      h.marks_g hr hi,fun hn => Set.disjoint_left.mp (h.g_disj h3) hn hi⟩
  have hw : 1 ≤ h.b ((G \ h.g P) ∩ (G \ h.g Q)) := le_trans
    (show 1 ≤ h.a R from hs hr) (h.bmono hv)
  refine ⟨he,?_,P ⊔ Q,hl,fun A hA => ⟨h.point_dim (hs hA),?_⟩⟩
  · have hA := h.point_project hp1 (h.marks_in ρ) (h.marks_g hp)
    have hB := h.point_project hq1 (h.marks_in ρ) (h.marks_g hq)
    have ht := h.bmod (G \ h.g P) (G \ h.g Q)
    rw [← Set.sdiff_inter,Set.disjoint_iff_inter_eq_empty.mp (h.g_disj h1),Set.sdiff_empty] at ht
    have := (show 1 ≤ h.a P from hs hp).trans (h.bmono (h.marks_g hp))
    have : 1 ≤ h.a P := hs hp;have : 1 ≤ h.a Q := hs hq
    unfold G at *;omega
  by_contra hn
  have ht := h.dmono (Set.union_subset hu (h.marks_g hA))
  rw [h.band_add hl (Set.union_subset (h.in_band le_sup_left) (h.in_band le_sup_right)) hn] at ht
  have : 1 ≤ h.a A := hs hA;omega

theorem affine_cover (hl : finrank F₃ L = 2) (hs : ∀ Q ∈ h.points, Q ∉ lanes L)
    (he : h.k = h.r + 2) (ha : ∀ Q ∈ h.points, h.a Q = 1 ∧ h.p Q = 0)
    (hn : h.r + 4 ≤ h.points.ncard) (hb : h.r = 2)
    (hc : ∀ G ⊆ h.s, h.b G = 1 → h.d G ≤ 2) :
    ∃ M N : Lines F₃, ∃ ρ ⊆ h.points, finrank F₃ M = 2 ∧ finrank F₃ N = 2 ∧
      ρ ⊆ lanes M ∧ h.points \ ρ ⊆ lanes N ∧
      h.b (h.marks ρ) = 1 ∧ h.d (h.marks ρ) = 2 := by
  obtain ⟨M,hM,h3⟩ : ∃ M : Lines F₃, finrank F₃ M = 2 ∧ 3 ≤ (h.points ∩ lanes M).ncard := by
    by_contra! hh
    have := arc h.valid (fun R hR => Nat.le_of_lt_succ (hh R hR));omega
  by_cases hd : h.d (h.band M) ≤ 2
  · obtain ⟨hd,hb',_⟩ := h.rank_two Set.inter_subset_left h3 (by rw [h.d_on,h.marks_here];exact hd)
    have ht := h.affine_full hl hs he ha hn
    have he' : h.d (h.band M) = 2 := by rwa [h.d_on,h.marks_here] at hd
    have hu : h.b (h.band M) = 1 := by rwa [h.b_on,h.marks_here] at hb'
    obtain ⟨N,hN,hsub⟩ := h.affine_rest he (fun Q hQ => (ha Q hQ).2) ht hM (by omega) (by omega)
    exact ⟨M,N,_,Set.inter_subset_left,hM,hN,Set.inter_subset_right,
      fun _ hi => hsub ⟨hi.1,fun hn => hi.2 ⟨hi.1,hn⟩⟩,hb',hd⟩
  have hs' : 3 ≤ (h.points \ lanes M).ncard := by
    have := affine_line hl hM hs
    have := Set.ncard_sdiff_add_ncard h.points (lanes M)
    have := Set.ncard_union_add_ncard_inter h.points (lanes M);omega
  obtain ⟨Q,hQ⟩ := Set.nonempty_of_ncard_ne_zero (show (h.points \ lanes M).ncard ≠ 0 by omega)
  have hv : h.b (h.marks (h.points \ lanes M)) = 1 := by
    have := (ha Q hQ.1).1.ge.trans (h.bmono (h.marks_g hQ))
    rw [h.b_away,h.marks_here] at this ⊢
    have := h.band_project hM;omega
  obtain ⟨hd,_,N,hN,hsub⟩ := h.rank_two Set.sdiff_subset hs' (hc _ (h.marks_in _) hv)
  exact ⟨N,M,_,Set.sdiff_subset,hN,hM,hsub,fun _ hi => by_contra (fun hn => hi.2 ⟨hi.1,hn⟩),hv,hd⟩

end FyArray

end

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem cut_limit {T' : Set I} (hg : G ⊆ s) (hb : h.grid.b G = 1) (ht : T' ⊆ s) :
    h.grid.d T' ≤ (h.grid.reduce G).d T' + 2 := by
  have hh : (h.grid.reduce G).r = 4 := by
    have := h.grid.reduced_r hg;have := h.five_r;omega
  have he : 6 ≤ (h.grid.reduce G).k := h.no_cut (h.grid.W G).mkQ hh
  have hu := h.grid.d_comp (h.grid.W G).mkQ ht
  change (h.grid.reduce G).k + _ ≤ h.grid.k + (h.grid.reduce G).d T' at hu
  have := h.eight;omega

end FyPlain

namespace FyArray

variable {U : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    (h : FyArray I U)

theorem reduce_inside (G : Set I) : (h.reduce G).d G = 0 := by
  refine FyProd.null.mpr fun i hi => ?_
  have he : (h.reduce G).w i = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (FyProd.mem h.w hi)
  rw [FyProd.line,he,map_zero]

theorem reduce_cover (_hs : ρ ⊆ h.points) (ht : h.points \ ρ ⊆ lanes R) :
    (h.reduce (h.marks ρ)).d h.s ≤ (h.reduce (h.marks ρ)).d (h.band R) := by
  let G := h.marks ρ
  let j := h.reduce G
  have hd : h.k ≤ h.d (G ∪ h.band R) := by
    refine h.d_complete Set.Subset.rfl (fun i hi => or_iff_not_imp_left.mpr fun hn => ?_)
    exact (h.band_pt hi.2).mp (ht ⟨hi.1.2,fun hu => hn ⟨hi.2,hu⟩⟩).2
  have hh := h.d_comp (h.W G).mkQ (Set.union_subset (h.marks_in ρ) (h.band_in R))
  change j.d h.s + h.d (G ∪ h.band R) ≤ h.k + j.d (G ∪ h.band R) at hh
  have he := j.dadd G (h.band R)
  have hz : j.d G = 0 := h.reduce_inside G
  change j.d h.s ≤ j.d (h.band R)
  omega

end FyArray

namespace FySecant

variable (h : FySecant a b c s P p q t γ L)
include h

theorem covered_plane {N D : Lines F₃}
    (hn : finrank F₃ N = 2) (hd : finrank F₃ D = 2)
    (hs : ρ ⊆ h.outside.points) (hu : ρ ⊆ lanes N) (hv : h.outside.points \ ρ ⊆ lanes D)
    (hb : h.outside.b (h.outside.marks ρ) = 1) (hk : h.outside.d (h.outside.marks ρ) = 2)
    (hq : Q ∈ h.planes) (hl : Q ≤ L) : Q ≤ N ∨ Q ≤ D := by
  by_contra! hsmall
  let G := h.outside.marks ρ
  let j := h.grid.reduce G
  let g := h.grid.g Q
  have ha : G ⊆ h.grid.band N := fun i hi =>
    (h.grid.band_pt hi.1.1).mp (hu hi.2).2
  have hg : G ⊆ s := ha.trans (h.grid.band_in N)
  have he : j.d h.H₀ ≤ j.d (h.outside.band D) := h.outside.reduce_cover hs hv
  have ht : h.outside.band D ⊆ j.band D := fun _ hi => ⟨hi.1.1,hi.2⟩
  have hh : j.d h.H₀ + j.a Q ≤ j.d (h.H₀ ∪ g) := by
    refine le_trans (Nat.add_le_add_right he _) ?_
    rw [←j.band_add hd ht hsmall.2]
    exact j.dmono (Set.union_subset_union (fun _ hi => hi.1) Set.Subset.rfl)
  have hp := h.grid.d_comp (h.grid.W G).mkQ (show h.H₀ ⊆ h.H₀ ∪ g from Set.subset_union_left)
  change j.d (h.H₀ ∪ g) + _ ≤ _ + j.d h.H₀ at hp
  have h1 := h.grid.d_comp (h.grid.W h.H₀).mkQ
    (show h.H₀ ∪ g ⊆ h.grid.s from Set.union_subset Set.sdiff_subset (h.grid.g_in Q))
  change h.after.k + _ ≤ h.grid.k + h.after.d (h.H₀ ∪ g) at h1
  have h2 := h.after.dadd h.H₀ g
  have h3 : h.after.d h.H₀ = 0 := h.grid.reduce_inside _
  have h4 : h.after.d g = h.after.a Q := h.after.g_rank _
  have hc := h.cut_limit hg hb (Set.union_subset hg (h.grid.g_in Q))
  rw [h.grid.band_add hn ha hsmall.1] at hc
  change _ ≤ j.d (G ∪ g) + _ at hc
  have h5 := j.dadd G g
  have h6 : j.d G = 0 := h.grid.reduce_inside _
  have h7 : j.d g = j.a Q := j.g_rank _
  change h.grid.d G = 2 at hk
  have := h.lock;have := h.lost_eq Q;have := h.falls hq hl
  change h.after.k + h.grid.d (h.H₀ ∪ g) ≤ _ at h1
  omega

theorem tall (hs : h.planes ⊆ lanes L)
    (ht : h.extRank L + 4 ≤ (h.grid.points \ lanes L).ncard) :
    h.extRank L = 2 ∧ (h.grid.points \ lanes L).ncard + h.planes.ncard ≤ 7 := by
  have hp : h.outside.points = h.grid.points \ lanes L := h.grid.away_points _
  have hx : h.outside.r = h.extRank L := rfl
  have he : h.outside.k = h.outside.r + 2 := h.ranks.1
  have ha (Q) (hq : Q ∈ h.outside.points) : h.outside.a Q = 1 ∧ h.outside.p Q = 0 := by
    obtain ⟨hu,hv⟩ := hp.le hq
    have hn : ¬Q ≤ L := fun hh => hv ⟨h.grid.point_dim hu,hh⟩
    have hb := h.not_plane hu (fun ha => hv (hs ha))
    have hh : h.outside.p Q ≤ h.grid.t Q := h.grid.away_p h.dim hn
    exact ⟨(h.grid.away_a hn).trans hb.1,by omega⟩
  have hh (Q) (hq : Q ∈ h.outside.points) : Q ∉ lanes L := (hp.le hq).2
  have hn : h.outside.r + 4 ≤ h.outside.points.ncard := hp.symm ▸ ht
  have hu := h.outside.affine_limit h.dim hh he ha hn
  have hr : h.outside.r = 2 := by have := h.num;omega
  have hc (G) (hg : G ⊆ h.outside.s) (hb : h.outside.b G = 1) : h.outside.d G ≤ 2 := by
    have hv := h.cut_limit (G := G) (hg.trans Set.sdiff_subset) hb (hg.trans Set.sdiff_subset)
    rw [h.grid.reduce_inside] at hv;exact hv
  obtain ⟨N,D,ρ,hρ,hN,hD,h1,h2,hb,hk⟩ := h.outside.affine_cover h.dim hh he ha hn hr hc
  have h3 : h.outside.points ∪ h.planes ⊆ lanes N ∪ lanes D := by
    rintro Q (hq|hq)
    · exact or_iff_not_imp_left.mpr fun hn => h2 ⟨hq,fun hr => hn (h1 hr)⟩
    exact (h.covered_plane hN hD hρ h1 h2 hb hk hq (hs hq).2).imp
      (fun he => ⟨h.plane_dim hq,he⟩) (fun he => ⟨h.plane_dim hq,he⟩)
  have hd : Disjoint h.outside.points h.planes :=
    Set.disjoint_left.mpr (fun _ hi hj => hh _ hi (hs hj))
  have hv := (Set.ncard_mono h3).trans (two_lines hN hD)
  rw [Set.ncard_union_eq hd,hp] at hv
  exact ⟨hr,hv⟩

theorem row_bound (hs : h.planes ⊆ lanes L) (hq : Q ∈ h.planes) :
    (h.grid.points \ lanes L).ncard ≤ h.extRank L + 4 ∧
    (2 ≤ h.planes.ncard → (h.grid.points \ lanes L).ncard ≤ h.extRank L + 3) := by
  have := h.tall hs
  have := (Set.ncard_pos (s := _)).mpr (show h.planes.Nonempty from ⟨Q,hq⟩);omega

end FySecant

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem plane_total : 15 ≤ total h.planes h.grid.m + (h.grid.points \ h.planes).ncard := by
  have hh := h.single_mass (ρ := h.grid.points \ h.planes) Set.sdiff_subset
    (fun _ hi => (h.not_plane hi.1 hi.2).1)
  have := diff (show h.planes ⊆ h.grid.points from fun _ hi => h.plane_active hi) h.grid.m
  have := h.amounts;omega

theorem marked : h.planes.Nonempty := by
  by_contra hn
  have hh := h.plane_total
  rw [Set.not_nonempty_iff_eq_empty.mp hn,nil,Set.sdiff_empty] at hh
  have := thirteen h.grid.valid;omega

theorem collected (hl : finrank F₃ L = 2) (hs : h.planes ⊆ lanes L) :
    11 ≤ (h.grid.points \ lanes L).ncard + 2*h.planes.ncard + h.pay L := by
  have hu : h.planes ⊆ h.grid.points ∩ lanes L := fun _ hi => ⟨h.plane_active hi,hs hi⟩
  have hc : total h.planes h.grid.m ≤ total h.planes (fun Q => 3 + h.grid.p Q) :=
    total_le (fun Q hQ => (h.plane_values hQ).2.2.1)
  rw [total_add,total_const] at hc
  have hv : total h.planes h.grid.p ≤ h.pay L := total_mono hu _
  have := Set.ncard_sdiff_add_ncard_of_subset (show h.planes ⊆ h.grid.points from
    fun _ hi => h.plane_active hi)
  have := Set.ncard_sdiff_add_ncard h.grid.points (lanes L)
  have := Set.ncard_mono (Set.subset_union_left (s := h.grid.points) (t := lanes L))
  have := four hl;have := h.plane_total;omega

end FyPlain

namespace FySecant

variable (h : FySecant a b c s P p q t γ L)
include h

theorem rows_absurd (hs : h.planes ⊆ lanes L) : False := by
  obtain ⟨Q,hq⟩ := h.marked
  have ht := h.row_bound hs hq
  have hv := h.collected h.dim hs
  have := h.num;have := h.planes_two
  have hm := h.single_mass (ρ := h.grid.points \ lanes L) Set.sdiff_subset
    (fun _ hi => (h.not_plane hi.1 (fun hn => hi.2 (hs hn))).1)
  have hh := (h.grid.n_out L).2
  change (s \ _).ncard ≤ _ at hh
  have := h.band_values h.dim
  unfold FyPlain.extRank at *;omega

end FySecant

namespace FyPlain

variable (h : FyPlain a b c s P p q t γ)

theorem heaviest (hq : Q ∈ h.planes) :
    ∃ L ∈ FyArray.fan Q, h.grid.m Q + 4 ≤ (h.grid.band L).ncard := by
  have hp := h.plane_dim hq
  have he : h.grid.spread Q (FyArray.fan Q) = s := by
    refine le_antisymm (h.grid.spread_in _ _) (fun i hi => ⟨hi,?_⟩)
    by_cases hn : h.grid.atPt i = Q
    · exact Or.inl hn
    exact Or.inr ⟨join_dim hp (h.grid.pt_dim hi) (Ne.symm hn),le_sup_left⟩
  have hh := h.grid.spread_sum hp (Set.Subset.rfl (s := FyArray.fan Q))
  rw [he,h.sizes.1] at hh
  by_contra! hsmall
  have ht := each_le (ρ := FyArray.fan Q) (f := fun L => (h.grid.segment L Q).ncard) (n := 3)
    (fun L hL => by
      have hv := Set.ncard_sdiff_add_ncard_of_subset (h.grid.in_band hL.2)
      change (h.grid.segment L Q).ncard + h.grid.m Q = _ at hv
      have := hsmall L hL;omega)
  rw [fan_count hp] at ht
  have := h.plane_values hq;omega

theorem single_plane (he : h.planes = {Q}) : False := by
  have hq : Q ∈ h.planes := he.ge (Set.mem_singleton Q)
  have hm : 3 ≤ h.grid.m Q := by
    have hh := h.plane_total
    rw [he,FyArray.single] at hh
    have := Set.ncard_sdiff_singleton_add_one (h.plane_active hq)
    have := thirteen h.grid.valid;omega
  obtain ⟨L,hl,hh⟩ := h.heaviest hq
  have hs : h.planes ⊆ lanes L := he.le.trans (Set.singleton_subset_iff.mpr ⟨h.plane_dim hq,hl.2⟩)
  have hp : h.pay L = h.grid.p Q := by
    have hu : Q ∈ h.grid.points ∩ lanes L := ⟨h.plane_active hq,hs hq⟩
    unfold pay
    rw [take_one hu,total_eq (g' := fun _ => 0)
      (fun _ hi => (h.not_plane hi.1.1 (fun hn => hi.2 (he.le hn))).2.2.1),total_const,mul_zero,add_zero]
  have hc : 4 + h.pay L ≤ h.grid.d (h.grid.band L) := by
    have := h.on_line hl.1;have := h.plane_values hq;omega
  exact (show FySecant a b c s P p q t γ L from ⟨h,hl.1,hc⟩).rows_absurd hs

include h in
theorem impossible : False := by
  obtain ⟨Q,hq⟩ := h.marked
  by_cases hn : h.planes.ncard ≤ 1
  · exact h.single_plane (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hq)
      (by rw [Set.ncard_singleton];exact hn)).symm
  obtain ⟨A,B,hne,he⟩ := Set.ncard_eq_two.mp (show h.planes.ncard = 2 by
    have := h.planes_two;omega)
  have hs := h.side (Q := A) (R := B) (he.ge (Or.inl rfl)) (he.ge (Or.inr rfl)) hne
  exact hs.rows_absurd (he.le.trans (Set.insert_subset hs.qin (Set.singleton_subset_iff.mpr hs.rin)))

end FyPlain

end

structure FyPool (a b c : I → M F₃) : Prop where
  caps : AtCaps I
  min : Uniform I 5
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  missing : ∀ Z : M F₃, Z.rank = 1 → wt c Z = 5 →
    ¬Hyper.Shape (normal (rPart Z)) (perp (hull a (seen c Z)))

section

open Hyper FiveOuter

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Set I)} {R A A' C C' : Lines F₃}

namespace FyPool

variable (h : FyPool a b c)

def vertices (_h : FyPool a b c) : Set (Set I) :=
  {t | t.ncard = 5 ∧ ∃ Z : M F₃, Z.rank = 1 ∧ seen c Z = t}

def word (t : Set I) :=
  if ht : t ∈ h.vertices then Classical.choose ht.2 else (0 : M F₃)

abbrev dir (t : Set I) := rPart (h.word t)
def inner (t : Set I) := {i ∈ t | a i ∈ byRows (h.dir t)}
def moves (t : Set I) := {i ∈ t | (a i).rank = 1 ∧ a i ∉ byRows (h.dir t)}
def exits (t : Set I) := {i ∈ h.moves t | ∃ u ∈ h.vertices, i ∈ h.inner u}
def marks := {i | ∃ t ∈ h.vertices, i ∈ h.exits t}
def arrivals (t : Set I) := h.inner t ∩ h.marks
def targets (i : I) := {t ∈ h.vertices | i ∈ h.inner t}
def sources (i : I) := {t ∈ h.vertices | i ∈ h.exits t}
def around (i : I) := {t ∈ h.vertices | i ∈ t}

theorem rep (ht : t ∈ h.vertices) : (h.word t).rank = 1 ∧ seen c (h.word t) = t := by
  unfold word;rw [dite_eq_left ht];exact Classical.choose_spec ht.2

theorem size (ht : t ∈ h.vertices) : t.ncard = 5 := ht.1

theorem rank (ht : t ∈ h.vertices) : (h.word t).rank = 1 := (h.rep ht).1

theorem live (ht : t ∈ h.vertices) : h.word t ≠ 0 := by
  intro hn;have := h.rank ht;rw [hn,rank_zero] at this;omega

theorem weight (ht : t ∈ h.vertices) : wt c (h.word t) = 5 := by
  rw [wt,(h.rep ht).2,h.size ht]

theorem line (ht : t ∈ h.vertices) : finrank F₃ (h.dir t) = 1 :=
  (rPart_dim _).trans (h.rank ht)

theorem parallel (ht : t ∈ h.vertices) (hz : Z.rank = 1) (hs : seen c Z = t) :
    rPart Z = h.dir t := by
  have hh : Z ∈ F₃ ∙ h.word t := by
    by_contra hn
    have := h.caps.union_five h.formula.cycle.cycle h.length ⟨h.live ht,hn⟩ (h.rank ht) hz
      (h.weight ht) (by rw [wt,hs,h.size ht])
    rw [hs,(h.rep ht).2,Set.union_self,h.size ht] at this;omega
  exact Submodule.eq_of_le_of_finrank_eq (rPart_le.mpr
    ((span_singleton_le_iff_mem _ _).mpr (row_space (h.word t)) hh))
    ((rPart_dim _).trans (hz.trans (h.line ht).symm))

theorem apart (ht : t ∈ h.vertices) (hu : u ∈ h.vertices) (hn : t ≠ u) :
    Apart F₃ (h.word t) (h.word u) := by
  refine ⟨h.live ht,fun he => hn ?_⟩
  have hs : u ⊆ t := (h.rep hu).2.ge.trans ((seen_active c he).trans
    ((active_ray c _).le.trans (h.rep ht).2.le))
  exact (Set.eq_of_subset_of_ncard_le hs (by rw [h.size ht,h.size hu])).symm

theorem square (ht : t ∈ h.vertices) :
    ∃ Q : Lines F₃, finrank F₃ Q = 2 ∧ rectangle (normal (h.dir t)) Q ≤ perp (hull a t) := by
  have hh := h.missing _ (h.rank ht) (h.weight ht)
  rw [(h.rep ht).2] at hh
  have he := h.min.five_outer h.caps h.formula h.length (h.rank ht) (h.weight ht)
  rw [(h.rep ht).2] at he
  exact by_contra (fun hn => hh ⟨he.plane,he.block,he.dim,fun Q hQ hu => hn ⟨Q,hQ,hu⟩⟩)

theorem chart (ht : t ∈ h.vertices) :
    ∃ s P p q γ, FyChart a b c s P p q t γ := by
  obtain ⟨Q,hQ,hs⟩ := h.square ht
  have he := h.min.five_outer h.caps h.formula h.length (h.rank ht) (h.weight ht)
  rw [(h.rep ht).2] at he
  obtain ⟨P,_,hP,hsub⟩ := Residual.square_ruling he.plane hQ he.block he.dim hs
  obtain ⟨p,q,hp,hq,hx⟩ := as_dy (h.rank ht)
  let s := active a (byCols P)
  have hc : FyEdge a b c s P p q t := by
    refine ⟨⟨⟨⟨h.formula,hP,rfl⟩,h.caps,h.min,h.length⟩,hp,hq,fun i hi hj =>
      (perp_scope a t ((active_mono a hsub) hj)) hi,?_⟩,ht.1⟩
    rw [← hx,(h.rep ht).2]
  obtain ⟨γ,hγ,h0⟩ := nonzero_of_dim hP.ge
  exact ⟨s,P,p,q,γ,⟨hc,fun H => hc.exact.1.le.trans H.exact.1.ge⟩,hγ,h0⟩

theorem closed (ht : t ∈ h.vertices) :
    ∃ P : Lines F₃, finrank F₃ P = 2 ∧ ∀ i, i ∈ t ↔ rPart (a i) ≤ P := by
  obtain ⟨s,P,p,q,γ,H⟩ := h.chart ht
  refine ⟨normal P,plane_normal H.line,fun i => ?_⟩
  rw [← H.exact.2,rPart_le,←perp_cols,←inactive,H.scope]
  rfl

theorem share (ht : t ∈ h.vertices) (hu : u ∈ h.vertices) (hn : t ≠ u) :
    (t ∩ u).ncard ≤ 1 := by
  have hh := h.caps.union_five h.formula.cycle.cycle h.length (h.apart ht hu hn)
    (h.rank ht) (h.rank hu) (h.weight ht) (h.weight hu)
  rw [(h.rep ht).2,(h.rep hu).2] at hh
  have := Set.ncard_union_add_ncard_inter t u;have := h.size ht;have := h.size hu;omega

theorem share_only (ht : t ∈ h.vertices) (hu : u ∈ h.vertices) (hn : t ≠ u)
    (hi : i ∈ t ∩ u) (hj : j ∈ t ∩ u) : i = j :=
  Set.ncard_le_one_iff_subsingleton.mp (h.share ht hu hn) hi hj

theorem unique_label (ht : t ∈ h.vertices) (hu : u ∈ h.vertices) (hi : i ∈ t)
    (hj : i ∈ u) (hr : (a i).rank ≠ 1) : t = u := by
  obtain ⟨P,hP,hp⟩ := h.closed ht
  obtain ⟨Q,hQ,hq⟩ := h.closed hu
  have hv := rank_nonzero (h.formula.live22 h.length i)
  have hh : rPart (a i) = P :=
    Submodule.eq_of_le_of_finrank_le ((hp i).mp hi) (by rw [rPart_dim,hP];omega)
  have he : rPart (a i) = Q :=
    Submodule.eq_of_le_of_finrank_le ((hq i).mp hj) (by rw [rPart_dim,hQ];omega)
  exact Set.ext fun k => by rw [hp,hq,hh.symm.trans he]

theorem true_dir (ht : t ∈ h.vertices) (hi : i ∈ h.inner t) :
    rPart (a i) = h.dir t :=
  Submodule.eq_of_le_of_finrank_le (rPart_le.mpr hi.2)
    (by rw [h.line ht,rPart_dim];exact rank_nonzero (h.formula.live22 h.length i))

theorem true_rank (ht : t ∈ h.vertices) (hi : i ∈ h.inner t) : (a i).rank = 1 :=
  (rPart_dim _).symm.trans (by rw [h.true_dir ht hi,h.line ht])

theorem true_closed (ht : t ∈ h.vertices) (hi : i ∈ h.inner t) (hj : j ∈ h.inner t)
    (hu : u ∈ h.vertices) (hi' : i ∈ u) : j ∈ u := by
  obtain ⟨P,_,hp⟩ := h.closed hu
  rwa [hp j,h.true_dir ht hj,←h.true_dir ht hi,←hp i]

theorem target_eq (ht : t ∈ h.targets i) (hu : u ∈ h.targets i) : t = u := by
  by_contra hn
  have he := (h.true_dir ht.1 ht.2).symm.trans (h.true_dir hu.1 hu.2)
  have hh := (h.caps.same_row h.formula.cycle.cycle (h.line ht.1)
    (row_space (h.word t)) (rPart_le.mp he.ge) (h.apart ht.1 hu.1 hn) Set.Subset.rfl).1
  rw [(h.rep ht.1).2,(h.rep hu.1).2] at hh
  have := Set.ncard_union_add_ncard_inter t u
  have := (Set.ncard_pos (s := t ∩ u)).mpr ⟨i,ht.2.1,hu.2.1⟩
  have := h.size ht.1;have := h.size hu.1;omega

theorem exit_ne (ht : t ∈ h.sources i) (hu : u ∈ h.targets i) : t ≠ u :=
  fun he => ht.2.1.2.2 (show i ∈ h.inner t from he.symm ▸ hu.2).2

theorem arrival_unique (ht : t ∈ h.vertices) (hi : i ∈ h.arrivals t) (hj : j ∈ h.inner t) :
    i = j := by
  obtain ⟨u,hu,he⟩ := hi.2
  exact h.share_only hu ht (h.exit_ne ⟨hu,he⟩ ⟨ht,hi.1⟩)
    ⟨he.1.1,hi.1.1⟩ ⟨h.true_closed ht hi.1 hj hu he.1.1,hj.1⟩

theorem column_at (ht : t ∈ h.vertices) :
    ∃ Q : Lines F₃, finrank F₃ Q = 1 ∧ ∀ i ∈ h.moves t, cPart (a i) = Q := by
  obtain ⟨Q,hQ,hsub⟩ := h.square ht
  refine ⟨normal Q,normal_line hQ,fun i hi => ?_⟩
  obtain ⟨p,q,hp,hq,hx⟩ := as_dy hi.2.1
  have hn : q ∉ normal (normal (h.dir t)) := by
    rw [normal_normal];intro he
    exact hi.2.2 (hx.symm ▸ dy_rows he p)
  rw [normal_mem] at hn
  push Not at hn
  obtain ⟨x,hx',h0⟩ := hn
  rw [hx,cPart_dy hq]
  refine Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr
    (normal_mem.mpr fun y hy => ?_)) ((finrank_span_singleton hp).trans (normal_line hQ).symm)
  have hh := mem_perp_hull.mp (hsub (dy_rect hx' hy)) i hi.1
  rw [hx,dy,dy,mul_vecMulVec,vecMulVec_mulVec,trace_vecMulVec,smul_dotProduct] at hh
  exact (smul_eq_zero.mp hh).resolve_left (by simpa using h0)

theorem neighbor (ht : t ∈ h.vertices) (hc : FyChart a b c s P p q t γ)
    (hq : Q ∈ hc.partners) :
    ∃ i ∈ h.exits t, ∃ u ∈ h.targets i, u \ t = hc.grid.g Q := by
  obtain ⟨Z,hz,hw,he,_⟩ := (hc.spot hq.1).neighbor_mark hq.2.2
    (by rw [hc.c_dim hq.1];have := hq.2.1;omega)
  have he' : sᶜ = t := hc.exact.2
  have hd : Disjoint t (hc.grid.g Q) := he' ▸ (hc.spot hq.1).disjoint
  rw [he'] at he
  let u := seen c Z
  have hu : u ∈ h.vertices := ⟨hw,Z,hz.rank,rfl⟩
  have hn : t ≠ u := by
    obtain ⟨j,hj⟩ := hz.hits
    exact fun hh => hc.confines (hh.ge hj.2) hj.1
  have hf : u \ t = hc.grid.g Q := by
    refine le_antisymm (fun _ hi => (he.le (Or.inr hi.1)).resolve_left hi.2) ?_
    intro i hi
    have hn' := Set.disjoint_right.mp hd hi
    exact ⟨(he.ge (Or.inr hi)).resolve_left hn',hn'⟩
  have hv : (t ∪ u).ncard = 9 := by
    rw [show t ∪ u = _ from he,Set.ncard_union_eq hd,← congrArg Set.ncard he']
    exact hq.2.2
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (t ∩ u).ncard ≠ 0 by
    have := Set.ncard_union_add_ncard_inter t u;have := h.size ht;have := h.size hu;omega)
  have hx : i ∈ h.inner u := by
    refine ⟨hi.2,?_⟩
    rw [← h.parallel hu hz.rank rfl]
    exact hz.off i ⟨he'.ge hi.1,hi.2⟩
  have hy : u ∈ h.targets i := ⟨hu,hx⟩
  exact ⟨i,⟨⟨hi.1,h.true_rank hu hx,fun ht' => hn (h.target_eq ⟨ht,hi.1,ht'⟩ hy)⟩,
    u,hu,hx⟩,u,hy,hf⟩

theorem two_out (ht : t ∈ h.vertices) : 2 ≤ (h.exits t).ncard := by
  obtain ⟨s,P,p,q,γ,hc⟩ := h.chart ht
  have hh : 1 < hc.partners.ncard :=
    lt_of_not_ge (fun hn => (show FyPlain a b c s P p q t γ from ⟨hc,hn⟩).impossible)
  obtain ⟨Q,R,hQ,hR,hn⟩ := (Set.one_lt_ncard_iff (s := _)).mp hh
  obtain ⟨i,hi,u,hu,he⟩ := h.neighbor ht hc hQ
  obtain ⟨j,hj,v,hv,hf⟩ := h.neighbor ht hc hR
  refine (Set.one_lt_ncard_iff (s := _)).mpr ⟨i,j,hi,hj,fun hij => ?_⟩
  subst j
  have hh := h.target_eq hu hv;subst v
  obtain ⟨k,hk⟩ := hc.grid.point_nonempty hQ.1
  exact Set.disjoint_left.mp (hc.grid.g_disj hn) hk (hf.le (he.ge hk))

end FyPool

end

namespace FyIncidence

variable {α β : Type} [Fintype α] [Fintype β] {A : Set α} {B : Set β}
    {f : α → Set β} {g : β → Set α} {m n : ℕ}

theorem count (p : α → Prop) (A : Set α) :
    (∑ x ∈ A.toFinset, if p x then 1 else 0 : ℕ) = {x ∈ A | p x}.ncard := by
  have hh : A.toFinset.filter (fun x => p x) = {x ∈ A | p x}.toFinset := by
    ext x;rw [Finset.mem_filter,Set.mem_toFinset,Set.mem_toFinset,Set.mem_ofPred]
  rw [Finset.sum_boole,hh,Nat.cast_id,Set.toFinset_card,Set.fintypeCard_eq_ncard]

theorem mass (hf : ∀ x ∈ A, f x ⊆ B) (hg : ∀ y ∈ B, g y ⊆ A)
    (he : ∀ x ∈ A, ∀ y ∈ B, y ∈ f x ↔ x ∈ g y) :
    ∑ x ∈ A.toFinset, (f x).ncard = ∑ y ∈ B.toFinset, (g y).ncard := by
  have hh : ∑ x ∈ A.toFinset, (f x).ncard =
      ∑ x ∈ A.toFinset, ∑ y ∈ B.toFinset, if y ∈ f x then 1 else 0 := by
    refine sum_congr rfl fun x hx => ?_
    have ha := Set.mem_toFinset.mp hx
    rw [count,show {y ∈ B | y ∈ f x} = f x from
      Set.ext fun y => ⟨fun hy => hy.2,fun hy => ⟨hf x ha hy,hy⟩⟩]
  rw [hh,sum_comm]
  refine sum_congr rfl fun y hy => ?_
  have hb := Set.mem_toFinset.mp hy
  rw [count,show {x ∈ A | y ∈ f x} = g y from
    Set.ext fun x => ⟨fun hx => (he x hx.1 y hb).mp hx.2,
      fun hx => ⟨hg y hb hx,(he x (hg y hb hx) y hb).mpr hx⟩⟩]

theorem balance (hf : ∀ x ∈ A, f x ⊆ B) (hg : ∀ y ∈ B, g y ⊆ A)
    (he : ∀ x ∈ A, ∀ y ∈ B, y ∈ f x ↔ x ∈ g y)
    (lo : ∀ x ∈ A, m ≤ (f x).ncard) (hi : ∀ y ∈ B, (g y).ncard ≤ n) :
    A.ncard * m ≤ B.ncard * n ∧
    (A.ncard * m = B.ncard * n →
      (∀ x ∈ A, (f x).ncard = m) ∧ (∀ y ∈ B, (g y).ncard = n)) := by
  have ha (x) (hx : x ∈ A.toFinset) : m ≤ (f x).ncard := lo x (Set.mem_toFinset.mp hx)
  have hb (y) (hy : y ∈ B.toFinset) : (g y).ncard ≤ n := hi y (Set.mem_toFinset.mp hy)
  have h1 := sum_le_sum ha
  have h2 := sum_le_sum hb
  have he' := mass hf hg he
  have hm : (∑ _ ∈ A.toFinset, m) = A.ncard * m := by
    rw [sum_const,smul_eq_mul,Set.toFinset_card,Set.fintypeCard_eq_ncard]
  have hn : (∑ _ ∈ B.toFinset, n) = B.ncard * n := by
    rw [sum_const,smul_eq_mul,Set.toFinset_card,Set.fintypeCard_eq_ncard]
  refine ⟨by omega,fun he => ⟨fun x hx => ?_,fun y hy => ?_⟩⟩
  · exact ((sum_eq_sum_iff_of_le ha).mp (by omega) x (Set.mem_toFinset.mpr hx)).symm
  exact (sum_eq_sum_iff_of_le hb).mp (by omega) y (Set.mem_toFinset.mpr hy)

end FyIncidence

open Hyper FiveOuter

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Set I)} {R A A' C C' : Lines F₃}

namespace FyPool

variable (h : FyPool a b c)

def axis (_h : FyPool a b c) (P : Lines F₃) : Set I := {i | cPart (a i) = P}

theorem axis_cap (hp : finrank F₃ P = 1) : (h.axis P).ncard ≤ 3 :=
  Residual.col_cap h.formula h.length hp (hull_le.mpr fun _ hi => cPart_le.mp (le_of_eq hi))

theorem same (ht : t ∈ h.vertices) (hi : i ∈ h.moves t) (hj : j ∈ h.moves t) :
    cPart (a i) = cPart (a j) := by
  obtain ⟨P,_,hp⟩ := h.column_at ht
  exact (hp _ hi).trans (hp _ hj).symm

theorem mark_rank (hi : i ∈ h.marks) : (a i).rank = 1 := by
  obtain ⟨_,_,ht⟩ := hi
  exact ht.1.2.1

theorem exits_in (ht : t ∈ h.vertices) : h.exits t ⊆ h.marks := fun _ hi => ⟨t,ht,hi⟩

theorem source_in (ht : t ∈ h.sources i) : i ∈ t := ht.2.1.1

theorem source_bound (hi : i ∈ h.marks) :
    (h.sources i).ncard ≤ 2 ∧ ((h.sources i).ncard = 2 →
      ∀ t ∈ h.sources i, (h.moves t).ncard = 2) := by
  let B := h.axis (cPart (a i)) \ {i}
  let f := fun t => h.moves t \ {i}
  let g := fun j => {t ∈ h.sources i | j ∈ h.moves t}
  have hh (t) (ht : t ∈ h.sources i) : f t ⊆ B :=
    fun j hj => ⟨h.same ht.1 hj.1 ht.2.1,hj.2⟩
  have he (t) (ht : t ∈ h.sources i) (j) (hj : j ∈ B) :
      j ∈ f t ↔ t ∈ g j := by
    refine ⟨fun hu => ⟨ht,hu.1⟩,fun hu => ⟨hu.2,hj.2⟩⟩
  have hg (j) (hj : j ∈ B) : (g j).ncard ≤ 1 := by
    refine Set.ncard_le_one_iff_subsingleton.mpr fun t ht u hu => ?_
    by_contra hn
    exact hj.2 (h.share_only ht.1.1 hu.1.1 hn ⟨ht.2.1,hu.2.1⟩
      ⟨h.source_in ht.1,h.source_in hu.1⟩)
  have hlo (t) (ht : t ∈ h.sources i) : 1 ≤ (f t).ncard := by
    have := (h.two_out ht.1).trans
      (Set.ncard_mono (show h.exits t ⊆ h.moves t from fun _ hi => hi.1))
    have := Set.ncard_sdiff_singleton_add_one ht.2.1
    unfold f;omega
  have hc := FyIncidence.balance hh (g := g) (fun _ _ _ ht => ht.1) he hlo hg
  have hv : B.ncard ≤ 2 := by
    have := h.axis_cap ((cPart_dim (a i)).trans (h.mark_rank hi))
    have := Set.ncard_sdiff_singleton_add_one (show i ∈ h.axis (cPart (a i)) from rfl)
    unfold B;omega
  refine ⟨by omega,fun he t ht => ?_⟩
  have ha := (hc.2 (by omega)).1 t ht
  have := Set.ncard_sdiff_singleton_add_one ht.2.1
  unfold f at ha;omega

theorem target_one (hi : i ∈ h.marks) : (h.targets i).ncard = 1 := by
  obtain ⟨t,ht,he⟩ := hi
  obtain ⟨u,hu,hu'⟩ := he.2
  exact Set.ncard_eq_one.mpr ⟨u,Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨hu,hu'⟩,fun _ hj => h.target_eq hj ⟨hu,hu'⟩⟩⟩

theorem upper :
    h.marks.ncard ≤ h.vertices.ncard ∧ (h.marks.ncard = h.vertices.ncard →
      ∀ t ∈ h.vertices, (h.arrivals t).ncard = 1) := by
  have hh (t) (ht : t ∈ h.vertices) : (h.arrivals t).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun _ hi _ hj => h.arrival_unique ht hi hj.1
  have he := FyIncidence.balance (A := h.marks) (B := h.vertices) (f := h.targets)
    (g := h.arrivals) (fun _ _ _ ht => ht.1) (fun _ _ _ hi => hi.2)
    (fun _ hi _ ht => ⟨fun h => ⟨h.2,hi⟩,fun h => ⟨ht,h.1⟩⟩)
    (fun _ hi => (h.target_one hi).ge) hh
  exact ⟨by omega,fun heq => (he.2 (by omega)).2⟩

theorem exacts :
    h.marks.ncard = h.vertices.ncard ∧
    (∀ t ∈ h.vertices, (h.exits t).ncard = 2) ∧
    (∀ i ∈ h.marks, (h.sources i).ncard = 2) := by
  have he := FyIncidence.balance (A := h.vertices) (B := h.marks)
    (f := h.exits) (g := h.sources) (fun _ ht => h.exits_in ht) (fun _ _ _ ht => ht.1)
    (fun _ ht _ _ => ⟨fun hi => ⟨ht,hi⟩,fun hi => hi.2⟩)
    (fun _ ht => h.two_out ht) (fun _ hi => (h.source_bound hi).1)
  have := h.upper.1;exact ⟨by omega,he.2 (by omega)⟩

theorem moves_out (ht : t ∈ h.vertices) : h.moves t = h.exits t := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (h.exits t).ncard ≠ 0 by
    have := h.two_out ht;omega)
  have hm := h.exits_in ht hi
  have hh := (h.source_bound hm).2 (h.exacts.2.2 i hm) t ⟨ht,hi⟩
  exact (Set.eq_of_subset_of_ncard_le (show h.exits t ⊆ h.moves t from fun _ hi => hi.1)
    (by rw [hh,h.exacts.2.1 t ht])).symm

theorem true_mark (ht : t ∈ h.vertices) : h.inner t ⊆ h.marks := by
  have hh := h.upper.2 h.exacts.1 t ht
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (h.arrivals t).ncard ≠ 0 by omega)
  exact fun _ hj => h.arrival_unique ht hi hj ▸ hi.2

theorem at_mark (ht : t ∈ h.vertices) (hi : i ∈ t) :
    i ∈ h.marks ↔ (a i).rank = 1 := by
  refine ⟨h.mark_rank,fun hr => ?_⟩
  by_cases hn : a i ∈ byRows (h.dir t)
  · exact h.true_mark ht ⟨hi,hn⟩
  exact h.exits_in ht ((h.moves_out ht).le ⟨hi,hr,hn⟩)

theorem marks_here (ht : t ∈ h.vertices) : (t ∩ h.marks).ncard = 3 := by
  have he : t ∩ h.marks = h.arrivals t ∪ h.exits t := by
    refine le_antisymm ?_ (Set.union_subset (fun _ hi => ⟨hi.1.1,hi.2⟩)
      (fun _ hi => ⟨hi.1.1,h.exits_in ht hi⟩))
    intro i hi
    by_cases hn : a i ∈ byRows (h.dir t)
    · exact Or.inl ⟨⟨hi.1,hn⟩,hi.2⟩
    exact Or.inr ((h.moves_out ht).le ⟨hi.1,h.mark_rank hi.2,hn⟩)
  have hd : Disjoint (h.arrivals t) (h.exits t) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.1.2.2 hi.1.2
  rw [he,Set.ncard_union_eq hd,h.upper.2 h.exacts.1 t ht,h.exacts.2.1 t ht]

theorem block_here (hi : i ∈ h.marks) : (h.around i).ncard = 3 := by
  have he : h.around i = h.targets i ∪ h.sources i := by
    refine le_antisymm ?_ (Set.union_subset (fun _ ht => ⟨ht.1,ht.2.1⟩)
      (fun _ ht => ⟨ht.1,h.source_in ht⟩))
    intro t ht
    by_cases hn : a i ∈ byRows (h.dir t)
    · exact Or.inl ⟨ht.1,ht.2,hn⟩
    exact Or.inr ⟨ht.1,(h.moves_out ht.1).le ⟨ht.2,h.mark_rank hi,hn⟩⟩
  have hd : Disjoint (h.targets i) (h.sources i) :=
    Set.disjoint_left.mpr fun _ hi hj => h.exit_ne hj hi rfl
  rw [he,Set.ncard_union_eq hd,h.target_one hi,h.exacts.2.2 i hi]

theorem seven (ht : t ∈ h.vertices) : 7 ≤ h.vertices.ncard := by
  let f := fun i => h.around i \ {t}
  let g := fun u => (t ∩ h.marks) ∩ u
  have hh (i) (hi : i ∈ t ∩ h.marks) : 2 ≤ (f i).ncard := by
    unfold f
    rw [Set.ncard_sdiff_singleton_of_mem (show t ∈ h.around i from ⟨ht,hi.1⟩),h.block_here hi.2]
  have hv (u) (hu : u ∈ h.vertices \ {t}) : (g u).ncard ≤ 1 :=
    (Set.ncard_mono (show g u ⊆ t ∩ u from fun _ hi => ⟨hi.1.1,hi.2⟩)).trans
      (h.share ht hu.1 (Ne.symm (show u ≠ t from hu.2)))
  have he := (FyIncidence.balance (A := t ∩ h.marks) (B := h.vertices \ {t}) (f := f) (g := g)
    (fun _ _ _ hu => ⟨hu.1.1,hu.2⟩) (fun _ _ _ hi => hi.1)
    (fun _ hi _ hu => ⟨fun h => ⟨hi,h.1.2⟩,fun h => ⟨⟨hu.1,h.2⟩,hu.2⟩⟩) hh hv).1
  rw [h.marks_here ht] at he
  have := Set.ncard_sdiff_singleton_add_one ht;omega

theorem scarce : h.vertices.ncard ≤ 7 := by
  let f := fun t => t \ h.marks
  have hh (t) (ht : t ∈ h.vertices) : 2 ≤ (f t).ncard := by
    have := Set.ncard_sdiff_add_ncard t h.marks
    have := Set.ncard_union_add_ncard_inter t h.marks
    have := h.size ht;have := h.marks_here ht;unfold f;omega
  have hv (i) (hi : i ∈ h.marksᶜ) : (h.around i).ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun _ ht _ hu =>
      h.unique_label ht.1 hu.1 ht.2 hu.2 (fun hn => hi ((h.at_mark ht.1 ht.2).mpr hn))
  have he := (FyIncidence.balance (A := h.vertices) (B := h.marksᶜ) (f := f) (g := h.around)
    (fun _ _ _ hi => hi.2) (fun _ _ _ ht => ht.1)
    (fun _ ht _ hi => ⟨fun h => ⟨ht,h.1⟩,fun h => ⟨h.2,hi⟩⟩) hh hv).1
  have := h.exacts.1;have := h.length;have := ncard_parts h.marks
  omega

def colors := (cPart ∘ a) '' h.marks
def shade (t : Set I) := (cPart ∘ a) '' h.exits t
def family (P : Lines F₃) := {t ∈ h.vertices | P ∈ h.shade t}

theorem shade_one (ht : t ∈ h.vertices) : (h.shade t).ncard = 1 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (h.exits t).ncard ≠ 0 by
    have := h.two_out ht;omega)
  refine Set.ncard_eq_one.mpr ⟨cPart (a i),Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨i,hi,rfl⟩,?_⟩⟩
  rintro _ ⟨j,hj,rfl⟩;exact h.same ht hj.1 hi.1

theorem family_in (ht : t ∈ h.family P) : h.exits t ⊆ h.axis P := by
  obtain ⟨i,hi,rfl⟩ := ht.2
  exact fun _ hj => h.same ht.1 hj.1 hi.1

theorem common_exit (hp : P ∈ h.colors) (ht : t ∈ h.family P) (hu : u ∈ h.family P) :
    (h.exits t ∩ h.exits u).Nonempty := by
  obtain ⟨i,hi,hx⟩ := hp
  have he : finrank F₃ P = 1 := hx ▸ (cPart_dim (a i)).trans (h.mark_rank hi)
  have := (Set.ncard_mono (Set.union_subset (h.family_in ht) (h.family_in hu))).trans
    (h.axis_cap he)
  have := Set.ncard_union_add_ncard_inter (h.exits t) (h.exits u)
  have := h.exacts.2.1 t ht.1;have := h.exacts.2.1 u hu.1
  exact (Set.ncard_pos (s := _)).mp (by omega)

theorem family_three (hp : P ∈ h.colors) : (h.family P).ncard = 3 := by
  obtain ⟨t,ht⟩ : (h.family P).Nonempty := by
    obtain ⟨i,⟨t,ht,hi⟩,he⟩ := hp
    exact ⟨t,ht,i,hi,he⟩
  obtain ⟨i,j,hne,he⟩ := Set.ncard_eq_two.mp (h.exacts.2.1 t ht.1)
  have hi : i ∈ h.exits t := he.ge (Or.inl rfl)
  have hj : j ∈ h.exits t := he.ge (Or.inr rfl)
  have hu (k) (hk : k ∈ h.exits t) : h.sources k ⊆ h.family P :=
    fun u hu => ⟨hu.1,k,hu.2,h.family_in ht hk⟩
  have hf : h.family P = h.sources i ∪ h.sources j := by
    refine le_antisymm ?_ (Set.union_subset (hu i hi) (hu j hj))
    intro u hu
    obtain ⟨k,hk,hk'⟩ := h.common_exit hp ht hu
    rcases he.le hk with rfl|rfl
    · exact Or.inl ⟨hu.1,hk'⟩
    exact Or.inr ⟨hu.1,hk'⟩
  have hd : h.sources i ∩ h.sources j = {t} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨ht.1,hi⟩,ht.1,hj⟩,fun u hu => ?_⟩
    by_contra hn
    exact hne (h.share_only hu.1.1 ht.1 hn ⟨h.source_in hu.1,hi.1.1⟩ ⟨h.source_in hu.2,hj.1.1⟩)
  have hh := Set.ncard_union_add_ncard_inter (h.sources i) (h.sources j)
  rw [←hf,hd,Set.ncard_singleton,h.exacts.2.2 i (h.exits_in ht.1 hi),
    h.exacts.2.2 j (h.exits_in ht.1 hj)] at hh
  omega

theorem impossible (ht : t ∈ h.vertices) : False := by
  have hh := FyIncidence.mass (A := h.vertices) (B := h.colors) (f := h.shade) (g := h.family)
    (fun _ hu => Set.image_mono (h.exits_in hu)) (fun _ _ _ hu => hu.1)
    (fun _ hu _ _ => ⟨fun hp => ⟨hu,hp⟩,fun hp => hp.2⟩)
  rw [sum_const_nat (fun u hu => h.shade_one (Set.mem_toFinset.mp hu)),
    sum_const_nat (fun P hp => h.family_three (Set.mem_toFinset.mp hp)),
    Set.toFinset_card,Set.toFinset_card,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard] at hh
  have := h.scarce;have := h.seven ht;omega

end FyPool

end

end Lemmata.MatmulRank23.Ternary
