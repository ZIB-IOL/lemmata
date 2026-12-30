module

public import Lemmata.MatmulRank23.Ternary.FiveSections3

/-!
# Directions through a weight-five test (4 of 4)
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

open FyProd

section

variable {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

def lanes (L : Lines F₃) : Set (Lines F₃) := {P | finrank F₃ P = 1 ∧ P ≤ L}
def fan (P : Lines F₃) : Set (Lines F₃) := {L | finrank F₃ L = 2 ∧ P ≤ L}
def flat (ρ : Set (Lines F₃)) : Prop := ∀ Q ∈ ρ, finrank F₃ Q = 1
def onLine (ρ : Set (Lines F₃)) : Prop := ∃ L : Lines F₃, finrank F₃ L = 2 ∧ ρ ⊆ lanes L

theorem join_eq (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 1) (hn : P ≠ Q)
    (hl : finrank F₃ L = 2) (hpl : P ≤ L) (hql : Q ≤ L) : P ⊔ Q = L :=
  Submodule.eq_of_le_of_finrank_eq (sup_le hpl hql) ((join_dim hp hq hn).trans hl.symm)

theorem at_most_one (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2) (hne : L ≠ R)
    (hp : P ∈ lanes L) (hp' : P ≤ R) (hq : Q ∈ lanes L) (hq' : Q ≤ R) : P = Q := by
  by_contra hn
  exact hne ((join_eq hp.1 hq.1 hn hl hp.2 hq.2).symm.trans (join_eq hp.1 hq.1 hn hr hp' hq'))

theorem meet_rank (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2) (hne : L ≠ R) :
    finrank F₃ (L ⊓ R : Lines F₃) = 1 := by
  have hh : L < L ⊔ R := lt_of_le_not_ge le_sup_left (fun hn => hne
    (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans hn) (hr.trans hl.symm)).symm)
  have he := finrank_lt_finrank_of_lt hh
  have hf := Submodule.finrank_le (L ⊔ R)
  rw [dimV] at hf
  have := finrank_sup_add_finrank_inf_eq L R
  omega

theorem lanes_inter (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2) (hne : L ≠ R) :
    lanes L ∩ lanes R = {L ⊓ R} := by
  have hh := meet_rank hl hr hne
  refine Set.ext fun P => ⟨fun hp => Submodule.eq_of_le_of_finrank_eq (le_inf hp.1.2 hp.2.2)
    (hp.1.1.trans hh.symm),?_⟩
  intro hp
  rw [Set.mem_singleton_iff.mp hp]
  exact ⟨⟨hh,inf_le_left⟩,hh,inf_le_right⟩

theorem ncard_vec (L : Lines F₃) : ((L : Set (V F₃)) \ {0}).ncard = 3 ^ finrank F₃ L - 1 := by
  rw [Set.ncard_sdiff_singleton_of_mem (show (0 : V F₃) ∈ (L : Set _) from zero_mem _),
    ← Set.fintypeCard_eq_ncard]
  change Fintype.card L - 1 = _
  exact congrArg (fun n : ℕ => n - 1)
    ((Module.card_eq_pow_finrank (K := F₃) (V := ↥L)).trans (by rw [show Fintype.card F₃ = 3 from ZMod.card _]))

def atlas (L : Lines F₃) : FyArray (V F₃) F₃ where
  l := id
  w := fun _ => 1
  s := (L : Set _) \ {0}
  live := fun _ hi => hi.2

theorem atlas_g (hp : P ∈ lanes L) : (atlas L).g P = (P : Set _) \ {0} := by
  refine Set.ext fun x => ⟨fun hx => ⟨(atlas L).g_le hx,hx.1.2⟩,fun hx => ?_⟩
  exact (atlas L).g_of ⟨hp.2 hx.1,hx.2⟩ hp.1 hx.1

theorem count_lanes (L : Lines F₃) : (lanes L).ncard * 2 = 3 ^ finrank F₃ L - 1 := by
  have hh : (atlas L).marks (lanes L) = (atlas L).s := by
    refine le_antisymm ((atlas L).marks_in _) ?_
    intro x hx
    exact ⟨hx,(atlas L).pt_dim hx,(span_singleton_le_iff_mem _ _).mpr hx.1⟩
  have he := (atlas L).tally (lanes L)
  rw [hh] at he
  have hf : total (lanes L) (atlas L).m = total (lanes L) (fun _ => 2) := by
    refine total_eq fun P hp => ?_
    rw [m,atlas_g hp,ncard_vec,hp.1]
    decide
  rw [hf,total_const] at he
  exact he.symm.trans (ncard_vec L)

theorem four (hl : finrank F₃ L = 2) : (lanes L).ncard = 4 := by
  have hh := count_lanes L;rw [hl] at hh;omega

theorem two_lines (hl : finrank F₃ L = 2) (hr : finrank F₃ R = 2) :
    (lanes L ∪ lanes R).ncard ≤ 7 := by
  by_cases hn : L = R
  · rw [hn,Set.union_self,four hr];decide
  have hh := Set.ncard_inter_add_ncard_union (lanes L) (lanes R)
  rw [lanes_inter hl hr hn,Set.ncard_singleton,four hl,four hr] at hh
  omega

theorem thirteen (hh : flat ρ) : ρ.ncard ≤ 13 := by
  have hs : ρ ⊆ lanes ⊤ := fun _ hp => ⟨hh _ hp,le_top⟩
  have hf := count_lanes ⊤
  rw [finrank_top,dimV] at hf
  have := Set.ncard_mono hs;omega

theorem reverse (hl : P ≤ L) : normal L ≤ normal P :=
  fun _ hx => normal_mem.mpr fun _ hy => normal_mem.mp hx _ (hl hy)

theorem fan_count (hp : finrank F₃ P = 1) : (fan P).ncard = 4 := by
  rw [← four (plane_normal hp)]
  refine Set.ncard_congr (fun L _ => normal L) (fun L hl => ?_)
    (fun L R _ _ he => ?_) (fun Q hq => ?_)
  · exact ⟨by have := normal_dim L;have := hl.1;omega,reverse hl.2⟩
  · rw [← normal_normal L,← normal_normal R,he]
  refine ⟨normal Q,⟨plane_normal hq.1,?_⟩,normal_normal _⟩
  have hh := reverse hq.2
  rwa [normal_normal] at hh

theorem fan_sum (hp : finrank F₃ P = 1) (hf : flat ρ) (hn : P ∉ ρ)
    (f : Lines F₃ → ℕ) :
    total (fan P) (fun L => total (ρ ∩ lanes L) f) = total ρ f := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => simp [total]
  | @insert Q ρ hq _ ih =>
    have hv : P ≠ Q := fun he => hn (Or.inl he)
    have h1 := hf Q (Set.mem_insert _ _)
    have hu := ih (fun _ hi => hf _ (Set.mem_insert_of_mem _ hi)) (fun he => hn (Or.inr he))
    have hj : P ⊔ Q ∈ fan P := ⟨join_dim hp h1 hv,le_sup_left⟩
    let g : Lines F₃ → ℕ := fun L => if P ⊔ Q = L then f Q else 0
    have hg : total (fan P) g = f Q := by
      unfold total g
      exact Finset.sum_ite_eq_of_mem _ _ (fun _ => f Q) (Set.mem_toFinset.mpr hj)
    rw [plus hq,← hg,← hu,← total_add]
    refine total_eq fun L hl => ?_
    by_cases he : P ⊔ Q = L
    · have hL : Q ∈ lanes L := ⟨h1,by rw [← he];exact le_sup_right⟩
      rw [show (insert Q ρ ∩ lanes L) = insert Q (ρ ∩ lanes L) by
        ext x
        constructor
        · rintro ⟨hx,hy⟩;exact hx.elim Or.inl (fun h => Or.inr ⟨h,hy⟩)
        intro hx
        exact hx.elim (fun h => ⟨Or.inl h,h.symm ▸ hL⟩) (fun h => ⟨Or.inr h.1,h.2⟩),
        plus (fun h => hq h.1)]
      simp [g,he]
    have hn' : Q ∉ lanes L := fun ht => he (join_eq hp h1 hv hl.1 hl.2 ht.2)
    rw [show (insert Q ρ ∩ lanes L) = ρ ∩ lanes L by
      ext x
      exact ⟨fun h => ⟨h.1.resolve_left (fun hm => hn' (hm ▸ h.2)),h.2⟩,
        fun h => ⟨Or.inr h.1,h.2⟩⟩]
    simp [g,he]

theorem fan_bound {n : ℕ} (hp : finrank F₃ P = 1) (hf : flat ρ) (hn : P ∉ ρ)
    (hm : ∀ L ∈ fan P, (ρ ∩ lanes L).ncard ≤ n) : ρ.ncard ≤ 4 * n := by
  have hh := fan_sum hp hf hn (fun _ => 1)
  have he : total (fan P) (fun L => total (ρ ∩ lanes L) (fun _ => 1)) ≤
      (fan P).ncard * n := each_le fun L hl => by rw [total_const,mul_one];exact hm L hl
  rwa [hh,total_const,mul_one,fan_count hp] at he

theorem four_rays (hp : finrank F₃ P = 1) (hf : flat ρ) (hn : P ∉ ρ)
    (hm : ∀ L ∈ fan P, (ρ ∩ lanes L).ncard ≤ 1) :
    ρ.ncard ≤ 4 ∧ (ρ.ncard = 4 → ∀ L ∈ fan P, (ρ ∩ lanes L).ncard = 1) := by
  refine ⟨fan_bound hp hf hn hm,fun he L hl => ?_⟩
  have hh := fan_sum hp hf hn (fun _ => 1)
  rw [total_const,he,mul_one] at hh
  by_contra hn'
  have hu : total (fan P \ {L}) (fun L => total (ρ ∩ lanes L) (fun _ => 1)) ≤
      (fan P \ {L}).ncard * 1 := each_le fun Q hq => by
    rw [total_const,mul_one];exact hm Q hq.1
  rw [Set.ncard_sdiff_singleton_of_mem hl,fan_count hp] at hu
  rw [← diff (Set.singleton_subset_iff.mpr hl),show total {L}
      (fun L => total (ρ ∩ lanes L) (fun _ => 1)) = (ρ ∩ lanes L).ncard by
    suffices hu : ∀ f, total {L} f = f L by rw [hu,total_const,mul_one]
    intro f;simp [total]] at hh
  have := hm L hl;omega

theorem intercept {p q r : V F₃}
    (hp : fyPt p ∈ ρ) (hq : fyPt q ∈ ρ) (hr : fyPt r ∈ ρ)
    (hn : fyPt p ≠ fyPt q) (hm : fyPt p ≠ fyPt r) (hk : fyPt q ≠ fyPt r)
    (hf : ∀ L : Lines F₃, finrank F₃ L = 2 → (ρ ∩ lanes L).ncard ≤ 2) :
    p ≠ 0 → q ≠ 0 → r ≠ 0 → Intercepts p q r := by
  intro hp0 hq0 hr0 x hx ha hb hc
  let L : Lines F₃ := normal (fyPt x)
  have hl : finrank F₃ L = 2 := plane_normal (finrank_span_singleton hx)
  have he {p : V F₃} (hp : fyPt p ∈ ρ) (hn : p ⬝ᵥ x = 0)
      (hp0 : p ≠ 0) : fyPt p ∈ ρ ∩ lanes L := by
    refine ⟨hp,finrank_span_singleton hp0,(span_singleton_le_iff_mem _ _).mpr ?_⟩
    refine normal_mem.mpr fun y hy => ?_
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
    rw [dotProduct_smul,hn,smul_zero]
  have hsub : {fyPt p,fyPt q,fyPt r} ⊆ ρ ∩ lanes L :=
    Set.insert_subset_iff.mpr ⟨he hp ha hp0,Set.insert_subset_iff.mpr
      ⟨he hq hb hq0,Set.singleton_subset_iff.mpr (he hr hc hr0)⟩⟩
  have hh := (Set.ncard_mono hsub).trans (hf L hl)
  rw [Set.ncard_insert_of_notMem (show fyPt p ∉ ({fyPt q,fyPt r} : Set _) from not_or.mpr ⟨hn,hm⟩),
    Set.ncard_pair hk] at hh
  omega

theorem arc (hρ : flat ρ) (hf : ∀ L : Lines F₃, finrank F₃ L = 2 → (ρ ∩ lanes L).ncard ≤ 2) :
    ρ.ncard ≤ 4 := by
  by_contra! hbig
  obtain ⟨σ,hs,hh⟩ := Set.exists_subset_card_eq (show 4 ≤ ρ.ncard by omega)
  obtain ⟨R,hr,hr'⟩ := Set.not_subset.mp (show ¬ ρ ⊆ σ from fun h =>
    Nat.not_lt_of_ge ((Set.ncard_mono h).trans hh.le) hbig)
  obtain ⟨P,Q,A,C,h₁,h₂,h₃,h₄,h₅,h₆,rfl⟩ := Set.ncard_eq_four.mp hh
  have hp := hs (show P ∈ ({P,Q,A,C} : Set _) from Or.inl rfl)
  have hq := hs (show Q ∈ ({P,Q,A,C} : Set _) from Or.inr (Or.inl rfl))
  have ha := hs (show A ∈ ({P,Q,A,C} : Set _) from Or.inr (Or.inr (Or.inl rfl)))
  have hc := hs (show C ∈ ({P,Q,A,C} : Set _) from Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨hrp,hrq,hra,hrc⟩ : R ≠ P ∧ R ≠ Q ∧ R ≠ A ∧ R ≠ C := by simpa using hr'
  obtain ⟨p,hp0,rfl⟩ := axis (hρ _ hp)
  obtain ⟨q,hq0,rfl⟩ := axis (hρ _ hq)
  obtain ⟨a,ha0,rfl⟩ := axis (hρ _ ha)
  obtain ⟨c,hc0,rfl⟩ := axis (hρ _ hc)
  obtain ⟨r,hr0,rfl⟩ := axis (hρ _ hr)
  exact no_five_directions
    (intercept hp hq hr h₁ hrp.symm hrq.symm hf hp0 hq0 hr0)
    (intercept hp ha hr h₂ hrp.symm hra.symm hf hp0 ha0 hr0)
    (intercept hq ha hr h₄ hrq.symm hra.symm hf hq0 ha0 hr0)
    (intercept hp hc hr h₃ hrp.symm hrc.symm hf hp0 hc0 hr0)
    (intercept hq hc hr h₅ hrq.symm hrc.symm hf hq0 hc0 hr0)
    (intercept ha hc hr h₆ hra.symm hrc.symm hf ha0 hc0 hr0)
    (intercept hp hq hc h₁ h₃ h₅ hf hp0 hq0 hc0)
    (intercept hp ha hc h₂ h₃ h₆ hf hp0 ha0 hc0)
    (intercept hq ha hc h₄ h₅ h₆ hf hq0 ha0 hc0)
    (intercept hp hq ha h₁ h₂ h₄ hf hp0 hq0 ha0)
    (intercept hp ha hq h₂ h₁ h₄.symm hf hp0 ha0 hq0)

end FyArray

end

variable {U B : Type} [AddCommGroup U] [Module F₃ U] [FiniteDimensional F₃ U]
    [AddCommGroup B] [Module F₃ B] [FiniteDimensional F₃ B]
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyArray

variable (h : FyArray I U)

theorem valid : flat h.points := fun _ hp => h.point_dim hp

theorem marks_here (L : Lines F₃) : h.marks (lanes L) = h.band L := by
  ext i
  exact ⟨fun hi => ⟨hi.1,((h.band_pt hi.1).mp hi.2.2).2⟩,
    fun hi => ⟨hi.1,h.pt_dim hi.1,(h.band_pt hi.1).mpr hi⟩⟩

theorem marks_meet (ρ σ : Set (Lines F₃)) :
    h.marks (ρ ∩ σ) = h.marks ρ ∩ h.marks σ := by
  ext i;simp only [marks,Set.mem_inter_iff,Set.mem_ofPred];tauto

theorem marks_include (ht : t ⊆ h.s) : t ⊆ h.marks h.points ∪ h.off := by
  rw [off,Set.union_sdiff_cancel (h.marks_in _)];exact ht

theorem d_complete (ht : t ⊆ h.s) (hu : h.marks h.points ∩ t ⊆ u) : h.d t ≤ h.d u := by
  have hh : t ⊆ u ∪ h.off :=
    fun i hi => (h.marks_include ht hi).imp_left (fun hm => hu ⟨hm,hi⟩)
  exact (h.dmono hh).trans (by have := h.dadd u h.off;rwa [h.d_off,Nat.add_zero] at this)

theorem b_complete (ht : t ⊆ h.s) (hu : h.marks h.points ∩ t ⊆ u) : h.b t ≤ h.b u := by
  have hh : t ⊆ u ∪ h.off :=
    fun i hi => (h.marks_include ht hi).imp_left (fun hm => hu ⟨hm,hi⟩)
  exact (h.bmono hh).trans (by have := h.badd u h.off;rwa [h.b_off,Nat.add_zero] at this)

theorem n_complete (ht : t ⊆ h.s) (hu : h.marks h.points ∩ t ⊆ u) :
    t.ncard ≤ u.ncard + h.off.ncard := by
  have hh : t ⊆ u ∪ h.off :=
    fun i hi => (h.marks_include ht hi).imp_left (fun hm => hu ⟨hm,hi⟩)
  exact (Set.ncard_mono hh).trans (Set.ncard_union_le _ _)

theorem d_on (ρ : Set (Lines F₃)) :
    h.d (h.marks (h.points ∩ ρ)) = h.d (h.marks ρ) := by
  rw [h.marks_meet]
  exact le_antisymm (h.dmono Set.inter_subset_right)
    (h.d_complete (h.marks_in _) Set.Subset.rfl)

theorem b_on (ρ : Set (Lines F₃)) :
    h.b (h.marks (h.points ∩ ρ)) = h.b (h.marks ρ) := by
  rw [h.marks_meet]
  exact le_antisymm (h.bmono Set.inter_subset_right)
    (h.b_complete (h.marks_in _) Set.Subset.rfl)

theorem d_away (ρ : Set (Lines F₃)) :
    h.d (h.marks (h.points \ ρ)) = h.d (h.s \ h.marks ρ) := by
  rw [h.marks_diff]
  exact le_antisymm (h.dmono (fun _ hi => ⟨hi.1.1,hi.2⟩))
    (h.d_complete Set.sdiff_subset (fun _ hi => ⟨hi.1,hi.2.2⟩))

theorem b_away (ρ : Set (Lines F₃)) :
    h.b (h.marks (h.points \ ρ)) = h.b (h.s \ h.marks ρ) := by
  rw [h.marks_diff]
  exact le_antisymm (h.bmono (fun _ hi => ⟨hi.1.1,hi.2⟩))
    (h.b_complete Set.sdiff_subset (fun _ hi => ⟨hi.1,hi.2.2⟩))

theorem t_single (P : Lines F₃) : h.t P + h.d (h.marks (h.points \ {P})) = h.k := by
  rw [h.d_away,h.marks_one,h.t_eq]

theorem d_line (L : Lines F₃) :
    h.d (h.band L) ≤ total (h.points ∩ lanes L) h.a :=
  (show h.d (h.marks (h.points ∩ lanes L)) = h.d (h.band L) by rw [h.d_on,h.marks_here]).ge.trans
    (h.d_total _)

theorem n_line (L : Lines F₃) :
    total (h.points ∩ lanes L) h.m ≤ (h.band L).ncard ∧
    (h.band L).ncard ≤ total (h.points ∩ lanes L) h.m + h.off.ncard := by
  rw [← h.tally,h.marks_meet,h.marks_here]
  exact ⟨Set.ncard_mono Set.inter_subset_right,h.n_complete (h.band_in _) Set.Subset.rfl⟩

theorem n_out (L : Lines F₃) :
    total (h.points \ lanes L) h.m ≤ (h.s \ h.band L).ncard ∧
    (h.s \ h.band L).ncard ≤ total (h.points \ lanes L) h.m + h.off.ncard := by
  rw [← h.tally,h.marks_diff,h.marks_here]
  exact ⟨Set.ncard_mono (fun _ hi => ⟨hi.1.1,hi.2⟩),
    h.n_complete Set.sdiff_subset (fun _ hi => ⟨hi.1,hi.2.2⟩)⟩

theorem total_point : h.points.ncard ≤ total h.points h.a := by
  have hh := le_each (ρ := h.points) (f := h.a) (n := 1) (fun _ hp => hp)
  rwa [mul_one] at hh

theorem single (P : Lines F₃) (f : Lines F₃ → ℕ) : total {P} f = f P := by simp [total]

theorem d_gap (hp : P ∈ h.points) : h.k + h.part P ≤ total h.points h.a := by
  have he := diff (Set.singleton_subset_iff.mpr hp) h.a
  rw [single] at he
  have := h.t_single P;have := h.d_total (h.points \ {P});have := h.participate P
  omega

theorem off_peak (hp : h.t P < h.a P) (hq : h.t Q = h.a Q) :
    h.o Q + h.r < h.k := by
  have hn : Q ≠ P := fun he => Nat.ne_of_lt hp (he ▸ hq)
  by_contra! hsmall
  have he : h.Peak Q := (h.peak_iff _).mpr (le_antisymm (h.o_bound _) hsmall)
  have hu : Q ∈ h.points := by
    by_contra hn
    have := (h.inactive _).mp hn;have := h.overlap Q
    have hm := h.minimal (by omega) P;omega
  have h1 := h.point_dim hu
  have h2 := h.point_dim (h.part_active hp)
  have hl := join_dim h1 h2 hn
  have hh := h.peak_mark he h1 hl le_sup_left le_sup_right hn
  have hs : h.g P ⊆ h.segment (Q ⊔ P) Q :=
    fun _ hj => ⟨h.in_band le_sup_right hj,fun hi => Set.disjoint_left.mp (h.g_disj hn) hi hj⟩
  have ht : h.segment (Q ⊔ P) Q ⊆ h.s \ h.g Q :=
    fun _ hi => ⟨hi.1.1,hi.2⟩
  have hx : h.a P + h.b (h.segment (Q ⊔ P) Q \ h.g P) ≤ h.d (h.segment (Q ⊔ P) Q) := by
    obtain ⟨p,hp0,rfl⟩ := axis h2
    rw [← h.g_rank]
    exact through hp0 (fun _ hj => h.g_le hj) (fun _ hj hu =>
      hj.2 (h.g_of ((ht hj.1).1) h2 hu)) hs Set.sdiff_subset h.w
  have := h.excess_mono ht Set.sdiff_subset;have := h.t_eq Q
  unfold Peak at he;unfold k at *
  omega

theorem one_drops (he : h.k ≤ h.r + 1) (hp : h.t P < h.a P) (Q : Lines F₃) :
    h.t Q = h.p Q := by
  have := h.ptam Q;have := h.o_bound Q;have := h.overlap Q
  by_cases hn : h.t Q = h.a Q
  · have := h.off_peak hp hn;omega
  omega

theorem one_core (he : h.k ≤ h.r + 1) (hp : h.t P < h.a P) :
    h.r ≤ total h.points h.p + 2 := by
  obtain ⟨L,hl,_,_,hoff⟩ := h.codim_one he hp
  have hh := h.d_gap (h.part_active hp)
  have hn := h.participate P
  have hx : h.r < h.k := by_contra (fun he => (Nat.ne_of_lt hp) (h.minimal (not_lt.mp he) P).2)
  have hs := total_le (ρ := h.points ∩ lanes L) (f := h.a) (g' := fun Q => h.p Q + 1)
    (fun Q _ => by have := h.o_bound Q;have := h.overlap Q;omega)
  rw [total_add,total_const,mul_one] at hs
  have ha := diff (show h.points ∩ lanes L ⊆ h.points from Set.inter_subset_left) h.a
  have hb := diff (show h.points ∩ lanes L ⊆ h.points from Set.inter_subset_left) h.p
  have hc : total (h.points \ (h.points ∩ lanes L)) h.p =
      total (h.points \ (h.points ∩ lanes L)) h.a :=
    total_eq (fun Q hQ => hoff Q (fun hu => hQ.2 ⟨hQ.1,h.point_dim hQ.1,hu⟩))
  have := (Set.ncard_mono (show h.points ∩ lanes L ⊆ lanes L from Set.inter_subset_right)).trans
    (four hl).le
  omega

abbrev sectionAt (t : Set I) (ht : t ⊆ h.s) : FyArray I U :=
  ⟨h.l,h.w,t,fun _ hi => h.live _ (ht hi)⟩

theorem section_g (ht : t ⊆ h.s) (P : Lines F₃) : (h.sectionAt t ht).g P = t ∩ h.g P := by
  ext i;exact ⟨fun hi => ⟨hi.1,ht hi.1,hi.2⟩,fun hi => ⟨hi.1,hi.2.2⟩⟩

theorem section_a (ht : t ⊆ h.s) (hp : h.g P ⊆ t) : (h.sectionAt t ht).a P = h.a P := by
  rw [a,h.section_g ht,Set.inter_eq_self_of_subset_right hp]

theorem section_t (ht : t ⊆ h.s) (hp : h.g P ⊆ t) : h.t P ≤ (h.sectionAt t ht).t P := by
  have hh := h.bump_t ht hp
  unfold FyArray.t
  rw [h.section_g ht,Set.inter_eq_self_of_subset_right hp]
  exact Nat.le_sub_of_add_le hh

abbrev scope (ρ : Set (Lines F₃)) := h.sectionAt (h.marks ρ) (h.marks_in ρ)

theorem scope_a (hp : P ∈ ρ) : (h.scope ρ).a P = h.a P :=
  h.section_a _ (h.marks_g hp)

theorem scope_empty (hp : P ∉ ρ) : (h.scope ρ).g P = ∅ := by
  rw [scope,h.section_g,Set.disjoint_iff_inter_eq_empty.mp (h.marks_omit hp).symm]

theorem scope_zero (hp : P ∉ ρ) : (h.scope ρ).a P = 0 := by
  rw [a,h.scope_empty hp];exact FyProd.zero _

theorem scope_points (ρ : Set (Lines F₃)) : (h.scope ρ).points = h.points ∩ ρ := by
  ext P
  by_cases hp : P ∈ ρ
  · rw [points,Set.mem_ofPred,h.scope_a hp]
    exact ⟨fun h => ⟨h,hp⟩,fun h => h.1⟩
  have hh : P ∉ (h.scope ρ).points := ((h.scope ρ).inactive _).mpr (h.scope_zero hp)
  exact iff_of_false hh (fun h => hp h.2)

theorem interior (he : h.d (h.marks ρ) ≤ h.b (h.marks ρ)) :
    h.d (h.marks ρ) = total (h.points ∩ ρ) h.a := by
  let j := h.scope ρ
  have hh := j.k_exact (fun P _ => (j.minimal he P).2)
  change _ = total (h.scope ρ).points _ at hh
  rw [h.scope_points] at hh
  exact hh.trans (total_eq (fun _ hp => h.scope_a hp.2))

theorem inside_line (he : h.d (h.band L) ≤ h.b (h.band L)) :
    h.d (h.band L) = total (h.points ∩ lanes L) h.a := by
  rw [← h.marks_here L] at he ⊢
  exact h.interior he

theorem captured (hu : h.s \ h.marks ρ ⊆ t) :
    (h.reduce t).points ⊆ ρ := by
  intro P hp;by_contra hn
  have hh : h.g P ⊆ t := fun _ hi => hu ⟨hi.1,Set.disjoint_left.mp (h.marks_omit hn) hi⟩
  exact ((h.reduce t).inactive P).mpr (h.reduce_kill hh) hp

theorem reduced_silent (ht : t ⊆ h.s) (hu : h.marks h.points \ h.marks ρ ⊆ t)
    (he : (h.reduce t).k ≤ (h.reduce t).r) :
    h.r ≤ total ρ h.p + h.b t := by
  let j := h.reduce t
  have hs : j.points ⊆ ρ := by
    intro P hp;by_contra hn
    have hh : j.a P ≤ h.a P := h.a_comp (h.W t).mkQ P
    have hv : P ∈ h.points := Nat.lt_of_lt_of_le hp hh
    have hg : h.g P ⊆ t :=
      fun _ hi => hu ⟨h.marks_g hv hi,Set.disjoint_left.mp (h.marks_omit hn) hi⟩
    exact (j.inactive P).mpr (h.reduce_kill hg) hp
  have hh : j.r ≤ total ρ h.p := by
    rw [j.r_exact (fun P _ => (j.minimal he P).1)]
    exact (total_le (g' := h.p) (fun P _ =>
      (j.minimal he P).1.ge.trans (h.p_comp (h.W t).mkQ P))).trans (total_mono hs h.p)
  exact (h.reduced_r ht).ge.trans (Nat.add_le_add_right hh _)

theorem private_cost (ht : t ⊆ h.s) (hu : h.marks h.points \ h.marks ρ ⊆ t)
    (hf : total ρ h.p + h.b t < h.r) :
    h.d t + h.r < h.k + h.b t := by
  have hh := h.reduced_r ht
  have he := h.reduced_k ht
  have hn : (h.reduce t).r < (h.reduce t).k :=
    lt_of_not_ge (fun hle => Nat.not_lt_of_ge (h.reduced_silent ht hu hle) hf)
  omega

theorem band_cost (L : Lines F₃)
    (hf : total (h.points ∩ lanes L) h.p + h.b (h.s \ h.band L) < h.r) :
    h.d (h.s \ h.band L) + h.r < h.k + h.b (h.s \ h.band L) := by
  refine h.private_cost Set.sdiff_subset ?_ hf
  rw [h.marks_meet,h.marks_here]
  exact fun _ hi => ⟨hi.1.1,fun hl => hi.2 ⟨hi.1,hl⟩⟩

theorem total_ones (hp : ∀ P ∈ ρ, h.o P = 1) :
    total ρ h.a = total ρ h.p + ρ.ncard := by
  have he := total_eq (ρ := ρ) (f := h.a) (g' := fun P => h.p P + 1) (fun P hP => by
    have := hp P hP;have := h.overlap P;omega)
  rwa [total_add,total_const,mul_one] at he

theorem total_bound (hp : ∀ P ∈ ρ, h.o P ≤ 1) :
    total ρ h.a ≤ total ρ h.p + ρ.ncard := by
  have he := total_le (ρ := ρ) (f := h.a) (g' := fun P => h.p P + 1) (fun P hP => by
    have := hp P hP;have := h.overlap P;omega)
  rwa [total_add,total_const,mul_one] at he

theorem outside_large (hl : finrank F₃ L = 2) (hp : ∀ P ∈ h.points ∩ lanes L, h.o P ≤ 1)
    (hf : total h.points h.p + 4 ≤ h.r) (hd : h.b (h.band L) < h.d (h.band L)) :
    total (h.points \ lanes L) h.p + h.b (h.band L) < h.r := by
  have hh := h.total_bound hp
  have := h.d_line L;have := (Set.ncard_mono (show h.points ∩ lanes L ⊆ lanes L from
    Set.inter_subset_right)).trans (four hl).le
  have hg := diff (show h.points ∩ lanes L ⊆ h.points from Set.inter_subset_left) h.p
  rw [show h.points \ (h.points ∩ lanes L) = h.points \ lanes L by
    ext;simp] at hg
  omega

theorem collinear (he : h.k ≤ h.r + 1) (hp : ∀ P ∈ h.points, h.t P < h.a P) :
    onLine h.points := by
  rcases h.points.eq_empty_or_nonempty with h0 | ⟨P,hP⟩
  · have hh : finrank F₃ (⊤ : Lines F₃) = 3 := by rw [finrank_top,dimV]
    obtain ⟨x,_,hx⟩ := nonzero_of_dim (A := (⊤ : Lines F₃)) (by omega)
    exact ⟨normal (fyPt x),plane_normal (finrank_span_singleton hx),by rw [h0];exact Set.empty_subset _⟩
  obtain ⟨L,hl,_,_,hoff⟩ := h.codim_one he (hp _ hP)
  refine ⟨L,hl,fun Q hQ => ⟨h.point_dim hQ,by_contra (fun hn => ?_)⟩⟩
  exact Nat.not_lt_of_ge ((hoff Q hn).ge.trans (h.p_t Q)) (hp Q hQ)

theorem all_lift (hl : finrank F₃ L = 2)
    (hx : (h.reduce (h.band L)).k + h.d (h.band L) = h.k)
    (hp : ∀ P ∈ h.points, h.t P < h.a P) :
    h.points \ lanes L = (h.reduce (h.band L)).points ∧
    ∀ P ∈ (h.reduce (h.band L)).points,
      (h.reduce (h.band L)).t P < (h.reduce (h.band L)).a P := by
  let j := h.reduce (h.band L)
  have he (P : Lines F₃) (hn : ¬ P ≤ L) : j.a P = h.a P := by
    refine le_antisymm (h.a_comp (h.W _).mkQ _) ?_
    have hh := h.reduce_loss_line hl hn;rw [hx] at hh
    exact Nat.le_of_add_le_add_left hh
  have hh : j.points ⊆ h.points \ lanes L := by
    intro P hP
    have hu := h.a_comp (h.W (h.band L)).mkQ P
    refine ⟨Nat.lt_of_lt_of_le hP hu,fun ht =>
      (j.inactive P).mpr (h.reduce_kill (h.in_band ht.2)) hP⟩
  refine ⟨le_antisymm ?_ hh,fun P hP => ?_⟩
  · intro P hP
    have hu := he P (fun ht => hP.2 ⟨h.point_dim hP.1,ht⟩)
    exact (show 0 < j.a P from hu.symm ▸ hP.1)
  have hu := hh hP
  have hv := he P (fun ht => hu.2 ⟨h.point_dim hu.1,ht⟩)
  change j.t P < j.a P
  rw [hv]
  exact (h.t_comp (h.W _).mkQ _).trans_lt (hp P hu.1)

theorem two_free (he : h.k ≤ h.r + 2) (hp : ∀ P ∈ h.points, h.t P < h.a P)
    (ho : ∀ P ∈ h.points, h.o P = 1) (hf : total h.points h.p + 4 ≤ h.r)
    (hn : 8 ≤ h.points.ncard) (hl : finrank F₃ L = 2) :
    h.d (h.band L) = h.b (h.band L) := by
  refine le_antisymm (le_of_not_gt (fun hd => ?_)) (h.cost_ge (h.band_in _))
  have hs := h.outside_large hl (fun P hP => (ho P hP.1).le) hf hd
  let j := h.reduce (h.band L)
  have ha : j.r + h.b (h.band L) = h.r := h.reduced_r (h.band_in _)
  have hb : j.k + h.d (h.band L) ≤ h.k := h.reduced_k (h.band_in _)
  have hc : j.r < j.k := by
    refine lt_of_not_ge (fun hx => Nat.not_lt_of_ge
      (h.reduced_silent (h.band_in _) ?_ hx) hs)
    rw [h.marks_diff,h.marks_here]
    exact fun _ hi => by_contra (fun hn => hi.2 ⟨hi.1,hn⟩)
  have hx : j.k + h.d (h.band L) = h.k := by omega
  obtain ⟨hu,hj⟩ := h.all_lift hl hx hp
  obtain ⟨R,hr,hsub⟩ := j.collinear (by omega) hj
  rw [← hu] at hsub
  have he : h.points ⊆ lanes L ∪ lanes R :=
    fun P hP => or_iff_not_imp_left.mpr fun hn => hsub ⟨hP,hn⟩
  have := (Set.ncard_mono he).trans (two_lines hl hr)
  omega

def deficit (ρ : Set (Lines F₃)) := total ρ h.a + h.d (h.s \ h.marks ρ) - h.k

theorem deficit_eq (ρ : Set (Lines F₃)) :
    h.deficit ρ + h.k = total ρ h.a + h.d (h.s \ h.marks ρ) := by
  refine Nat.sub_add_cancel ?_
  have he := h.dadd (h.marks ρ) (h.s \ h.marks ρ)
  rw [Set.union_sdiff_cancel (h.marks_in ρ)] at he
  exact he.trans (Nat.add_le_add_right (h.d_total _) _)

theorem deficit_mono (ht : ρ ⊆ σ) : h.deficit ρ ≤ h.deficit σ := by
  have hh : h.s \ h.marks ρ ⊆ h.marks (σ \ ρ) ∪ (h.s \ h.marks σ) := by
    rw [h.marks_diff]
    intro i hi;exact or_iff_not_imp_right.mpr fun hn => ⟨by_contra (fun he => hn ⟨hi.1,he⟩),hi.2⟩
  have := (h.dmono hh).trans (h.dadd _ _)
  have := h.d_total (σ \ ρ)
  have := diff ht h.a
  have := h.deficit_eq ρ;have := h.deficit_eq σ;omega

theorem deficit_mod (ρ σ : Set (Lines F₃)) :
    h.deficit (ρ ∪ σ) + h.deficit (ρ ∩ σ) ≤ h.deficit ρ + h.deficit σ := by
  have he : total (ρ ∪ σ) h.a + total (ρ ∩ σ) h.a = total ρ h.a + total σ h.a := by
    unfold total;rw [Set.toFinset_union,Set.toFinset_inter,Finset.sum_union_inter]
  have hh := h.dmod (h.s \ h.marks ρ) (h.s \ h.marks σ)
  rw [← Set.sdiff_inter,← h.marks_meet,show h.s \ h.marks ρ ∩ (h.s \ h.marks σ) =
    h.s \ h.marks (ρ ∪ σ) by rw [h.marks_union];ext i;simp;tauto] at hh
  have := h.deficit_eq (ρ ∪ σ);have := h.deficit_eq (ρ ∩ σ)
  have := h.deficit_eq ρ;have := h.deficit_eq σ;omega

theorem deficit_one (P : Lines F₃) : h.deficit {P} = h.part P := by
  have he := h.deficit_eq {P}
  rw [single,h.marks_one] at he
  have := h.participate P;have := h.t_eq P;omega

theorem deficit_all : h.deficit h.points + h.k = total h.points h.a := by
  rw [h.deficit_eq,h.d_off,add_zero]

theorem deficit_band (L : Lines F₃) :
    h.deficit (h.points ∩ lanes L) + h.k =
      total (h.points ∩ lanes L) h.a + h.d (h.s \ h.band L) := by
  have hh : h.d (h.s \ h.marks (h.points ∩ lanes L)) = h.d (h.s \ h.band L) := by
    rw [← h.d_away,show h.points \ (h.points ∩ lanes L) = h.points \ lanes L by ext;simp,
      h.d_away,h.marks_here]
  rw [h.deficit_eq,hh]

theorem dense_band (he : h.k ≤ h.r + 2)
    (ho : ∀ P ∈ h.points, h.o P = 1) (hl : finrank F₃ L = 2)
    (hd : h.d (h.band L) ≤ h.b (h.band L)) (hn : 3 ≤ (h.points ∩ lanes L).ncard) :
    h.deficit (h.points ∩ lanes L) ≤ 1 := by
  have hh := h.inside_line hd
  have hu := h.total_ones (ρ := h.points ∩ lanes L) (fun P hp => ho P hp.1)
  have hv := h.band_project hl
  have hf := h.band_cost L (by omega)
  have := h.deficit_band L
  omega

theorem split_bound (hρ : flat ρ) (hσ : flat σ) (hne : ρ.Nonempty)
    (hd : Disjoint ρ σ) (hf : ∀ L : Lines F₃, finrank F₃ L = 2 →
      (ρ ∩ lanes L).Nonempty → (σ ∩ lanes L).Nonempty →
      (ρ ∩ lanes L).ncard + (σ ∩ lanes L).ncard ≤ 2) :
    σ.ncard ≤ 4 ∧ (σ.ncard = 4 → ρ.ncard ≤ 1) := by
  obtain ⟨P,hp⟩ := hne
  have hh (L) (hl : L ∈ fan P) : 1 ≤ (ρ ∩ lanes L).ncard :=
    (Set.ncard_pos (s := _)).mpr ⟨P,hp,hρ _ hp,hl.2⟩
  have he (L) (hl : L ∈ fan P) : (σ ∩ lanes L).ncard ≤ 1 := by
    by_contra! hbig
    have := hf L hl.1 ((Set.ncard_pos (s := _)).mp (hh L hl))
      ((Set.ncard_pos (s := _)).mp (by omega))
    have := hh L hl;omega
  obtain ⟨ha,hb⟩ := four_rays (hρ _ hp) hσ (Set.disjoint_left.mp hd hp) he
  refine ⟨ha,fun hn => ?_⟩
  by_contra! hlarge
  obtain ⟨Q,hq,hq'⟩ := Set.not_subset.mp (show ¬ ρ ⊆ {P} from fun hu =>
    Nat.not_lt_of_ge ((Set.ncard_mono hu).trans (Set.ncard_singleton P).le) hlarge)
  have hn' : P ≠ Q := Ne.symm hq'
  have hl := join_dim (hρ _ hp) (hρ _ hq) hn'
  have hv := hb hn _ ⟨hl,le_sup_left⟩
  have ht := hf _ hl ⟨P,hp,hρ _ hp,le_sup_left⟩
    ((Set.ncard_pos (s := _)).mp (by omega))
  have := (Set.one_lt_ncard_iff (s := ρ ∩ lanes (P ⊔ Q))).mpr
    ⟨P,Q,⟨hp,hρ _ hp,le_sup_left⟩,⟨hq,hρ _ hq,le_sup_right⟩,hn'⟩
  omega

theorem connected (hn : 8 ≤ h.points.ncard) (hp : ∀ P ∈ h.points, h.part P = 1)
    (hl : ∀ L : Lines F₃, finrank F₃ L = 2 → 3 ≤ (h.points ∩ lanes L).ncard →
      h.deficit (h.points ∩ lanes L) ≤ 1) : h.deficit h.points ≤ 1 := by
  let ℱ := {ρ : Set (Lines F₃) | ρ ⊆ h.points ∧ h.deficit ρ ≤ 1}
  obtain ⟨P,hP⟩ := Set.nonempty_of_ncard_ne_zero (show h.points.ncard ≠ 0 by omega)
  obtain ⟨ρ,⟨hs,hd⟩,hm⟩ := Set.exists_max_image ℱ Set.ncard (Set.toFinite _) (show ℱ.Nonempty from
    ⟨{P},Set.singleton_subset_iff.mpr hP,(h.deficit_one P).trans_le (hp P hP).le⟩)
  have hr : ρ.Nonempty := (Set.ncard_pos (s := _)).mp
    (by change 1 ≤ ρ.ncard;simpa using hm {P} ⟨Set.singleton_subset_iff.mpr hP,(h.deficit_one P).trans_le (hp P hP).le⟩)
  let σ := h.points \ ρ
  have hσ : flat σ := fun _ hQ => h.valid _ hQ.1
  have hρ : flat ρ := fun _ hQ => h.valid _ (hs hQ)
  have ht : Disjoint ρ σ := Set.disjoint_sdiff_right
  have hf (L : Lines F₃) (hL : finrank F₃ L = 2)
      (hne : (ρ ∩ lanes L).Nonempty) (hne' : (σ ∩ lanes L).Nonempty) :
      (ρ ∩ lanes L).ncard + (σ ∩ lanes L).ncard ≤ 2 := by
    rw [← Set.ncard_union_eq (ht.mono Set.inter_subset_left Set.inter_subset_left),
      ← Set.union_inter_distrib_right,show ρ ∪ σ = h.points from Set.union_sdiff_cancel hs]
    by_contra! hbig
    obtain ⟨Q,hq,hql⟩ := hne
    obtain ⟨R,hr',hrl⟩ := hne'
    have hh := h.deficit_mod ρ (h.points ∩ lanes L)
    have hu := h.deficit_mono (Set.singleton_subset_iff.mpr
      (show Q ∈ ρ ∩ (h.points ∩ lanes L) from ⟨hq,hs hq,hql⟩))
    rw [h.deficit_one,hp _ (hs hq)] at hu
    have := hl L hL hbig
    have hv := hm (ρ ∪ (h.points ∩ lanes L)) ⟨Set.union_subset hs Set.inter_subset_left,by omega⟩
    have hx : insert R ρ ⊆ ρ ∪ (h.points ∩ lanes L) :=
      Set.insert_subset_iff.mpr ⟨Or.inr ⟨hr'.1,hrl⟩,Set.subset_union_left⟩
    have hh' := (Set.ncard_mono hx).trans hv
    rw [Set.ncard_insert_of_notMem hr'.2] at hh';omega
  rcases σ.eq_empty_or_nonempty with h0 | hne
  · have hh := hs.antisymm (Set.sdiff_eq_empty.mp h0)
    rwa [← hh]
  have ha := split_bound hρ hσ hr ht hf
  have hb := split_bound hσ hρ hne ht.symm
    (fun L hl hv hu => by rw [add_comm];exact hf L hl hu hv)
  have hc : σ.ncard + ρ.ncard = h.points.ncard := Set.ncard_sdiff_add_ncard_of_subset hs
  omega

theorem codim_two (he : h.k ≤ h.r + 2) (hp : ∀ P ∈ h.points, h.t P < h.a P)
    (ho : ∀ P ∈ h.points, h.o P = 1) (hf : total h.points h.p + 4 ≤ h.r)
    (hn : 8 ≤ h.points.ncard) :
    h.points.ncard + total h.points h.p ≤ h.k + 1 := by
  have hx : ∀ P ∈ h.points, h.part P = 1 := by
    intro P hP
    have := hp P hP;have := ho P hP;have := h.participate P
    have := h.overlap P;have := h.ptam P;omega
  have hh := h.connected hn hx (fun L hl => h.dense_band he ho hl
    (h.two_free he hp ho hf hn hl).le)
  have := h.deficit_all;have := h.total_ones ho;omega

def arms (P : Lines F₃) : Set (Lines F₃) :=
  {L ∈ fan P | ∃ Q ∈ h.points, P ≠ Q ∧ Q ≤ L}

def spread (P : Lines F₃) (ρ : Set (Lines F₃)) : Set I :=
  {i ∈ h.s | h.atPt i = P ∨ P ⊔ h.atPt i ∈ ρ}

theorem arms_in (P : Lines F₃) : h.arms P ⊆ fan P := fun _ h => h.1

theorem arm_join (hp : finrank F₃ P = 1) (hq : Q ∈ h.points) (hn : P ≠ Q) :
    P ⊔ Q ∈ h.arms P :=
  ⟨⟨join_dim hp (h.point_dim hq) hn,le_sup_left⟩,Q,hq,hn,le_sup_right⟩

theorem spread_in (P : Lines F₃) (ρ : Set (Lines F₃)) : h.spread P ρ ⊆ h.s := fun _ hi => hi.1

theorem spread_pt (P : Lines F₃) (ρ : Set (Lines F₃)) : h.g P ⊆ h.spread P ρ :=
  fun _ hi => ⟨hi.1,Or.inl hi.2⟩

theorem spread_empty (P : Lines F₃) : h.spread P ∅ = h.g P := by ext;simp [spread,g]

theorem spread_add (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (ρ : Set (Lines F₃)) :
    h.spread P (insert L ρ) = h.band L ∪ h.spread P ρ := by
  ext i
  constructor
  · intro hi
    rcases hi.2 with he | he | he
    · exact Or.inr ⟨hi.1,Or.inl he⟩
    · exact Or.inl ((h.band_pt hi.1).mp (by rw [← he];exact le_sup_right))
    exact Or.inr ⟨hi.1,Or.inr he⟩
  rintro (hi|hi)
  · refine ⟨hi.1,or_iff_not_imp_left.mpr fun hn => Or.inl ?_⟩
    exact join_eq hp (h.pt_dim hi.1) (Ne.symm hn) hl.1 hl.2 ((h.band_pt hi.1).mpr hi)
  exact ⟨hi.1,hi.2.imp_right Or.inr⟩

theorem spread_inter (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (hn : L ∉ ρ) :
    h.band L ∩ h.spread P ρ = h.g P := by
  refine le_antisymm ?_ (Set.subset_inter (h.in_band hl.2) (h.spread_pt _ _))
  intro i hi
  refine ⟨hi.1.1,by_contra (fun hg => ?_)⟩
  have he := hi.2.2.resolve_left hg
  exact hn ((join_eq hp (h.pt_dim hi.1.1) (Ne.symm hg) hl.1 hl.2
    ((h.band_pt hi.1.1).mpr hi.1)) ▸ he)

theorem spread_points (hp : finrank F₃ P = 1) :
    h.marks h.points ⊆ h.spread P (h.arms P) := by
  intro i hi
  exact ⟨hi.1,or_iff_not_imp_left.mpr (fun hn => h.arm_join hp hi.2 (Ne.symm hn))⟩

theorem spread_marks (hp : finrank F₃ P = 1) (L : Lines F₃) :
    h.marks h.points ∩ (h.s \ h.band L) ⊆ h.spread P (h.arms P \ {L}) := by
  intro i hi
  refine ⟨hi.1.1,or_iff_not_imp_left.mpr fun hn =>
    ⟨h.arm_join hp hi.1.2 (Ne.symm hn),fun he => hi.2.2 ((h.band_pt hi.1.1).mp ?_)⟩⟩
  rw [← Set.mem_singleton_iff.mp he]
  exact le_sup_right

theorem in_arms (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (hq : Q ∈ h.points) :
    Q ≤ L ∨ ∃ R ∈ h.arms P \ {L}, Q ≤ R := by
  by_cases hh : Q ≤ L
  · exact Or.inl hh
  have hn : P ≠ Q := fun he => hh (he ▸ hl.2)
  exact Or.inr ⟨_,⟨h.arm_join hp hq hn,fun he =>
    hh (by rw [← Set.mem_singleton_iff.mp he];exact le_sup_right)⟩,le_sup_right⟩

theorem add_band (hl : finrank F₃ L = 2) (ht : t ⊆ h.s) :
    h.d (h.band L) + h.b (t \ h.band L) ≤ h.d (h.band L ∪ t) := by
  have hh := h.band_sep hl Set.Subset.rfl (show t \ h.band L ⊆ h.s \ h.band L from
    fun _ hi => ⟨ht hi.1,hi.2⟩)
  rwa [Set.union_sdiff_self] at hh

theorem peak_accumulate (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hl : L ∈ fan P) (hn : L ∉ ρ) :
    h.d (h.band L) + h.d (h.spread P ρ) ≤
      h.d (h.band L ∪ h.spread P ρ) + h.a P := by
  have hh := h.add_band hl.1 (h.spread_in P ρ)
  have he : h.spread P ρ \ h.band L = h.spread P ρ \ h.g P := by
    rw [← h.spread_inter h1 hl hn]
    ext;simp
  rw [he] at hh
  rw [h.peak_set hp h1 (h.spread_in _ _) (h.spread_pt _ _)]
  omega

theorem peak_charge (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hu : ∀ Q ∈ h.points, h.t Q < h.a Q) (hρ : ρ ⊆ h.arms P) :
    ρ.ncard + h.b (h.spread P ρ) ≤ h.d (h.spread P ρ) := by
  induction ρ,Set.toFinite ρ using Set.Finite.induction_on with
  | empty => rw [Set.ncard_empty,zero_add];exact h.cost_ge (h.spread_in _ _)
  | @insert L ρ hn _ ih =>
    obtain ⟨⟨hl,Q,hQ,hneq,hql⟩,hv⟩ := Set.insert_subset_iff.mp hρ
    have hh := h.peak_part hp h1 hl.1 hl.2 hql hneq (h.point_dim hQ)
    have he := h.peak_accumulate hp h1 hl hn
    have hf := h.bmod (h.band L) (h.spread P ρ)
    rw [h.spread_inter h1 hl hn] at hf
    change _ + h.a P ≤ _ at hf
    rw [Set.ncard_insert_of_notMem hn,h.spread_add h1 hl]
    have := h.participate Q;have := hu Q hQ;have := ih hv;omega

theorem peak_count (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hu : ∀ Q ∈ h.points, h.t Q < h.a Q) :
    (h.arms P).ncard + h.r ≤ h.k := by
  have := h.excess (h.spread_in P (h.arms P))
  have := h.peak_charge hp h1 hu (Set.Subset.rfl (s := h.arms P))
  omega

theorem point_project (h1 : finrank F₃ P = 1) (hs : t ⊆ h.s) (ht : h.g P ⊆ t) :
    h.a P + h.b (t \ h.g P) ≤ h.d t := by
  obtain ⟨p,hp0,rfl⟩ := axis h1
  rw [← h.g_rank]
  exact through hp0 (fun _ hi => h.g_le hi) (fun _ hi he =>
    hi.2 (h.g_of (hs hi.1) h1 he)) ht Set.sdiff_subset h.w

theorem peak_other (hp : h.Peak P) (h1 : finrank F₃ P = 1)
    (hu : ∀ Q ∈ h.points, h.t Q < h.a Q) (hQ : Q ∈ h.points) (hn : P ≠ Q) :
    (h.arms P).ncard + h.o Q + h.r ≤ h.k + 1 := by
  let L := P ⊔ Q
  let ρ := h.arms P \ {L}
  let T := h.spread P ρ
  have hl : L ∈ h.arms P := h.arm_join h1 hQ hn
  have ha : ρ.ncard + 1 = (h.arms P).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hl)
    rwa [Set.ncard_singleton] at this
  have hb : ρ.ncard + h.b T ≤ h.d T := h.peak_charge hp h1 hu Set.sdiff_subset
  have hc : h.d (h.band L) + h.d T ≤ h.d (h.band L ∪ T) + h.a P :=
    h.peak_accumulate hp h1 hl.1 (fun hi => hi.2 rfl)
  have hd : h.d (h.band L ∪ T) ≤ h.k :=
    h.dmono (Set.union_subset (h.band_in _) (h.spread_in _ _))
  have he := h.point_project (h.point_dim hQ) (h.band_in L) (h.in_band le_sup_right)
  have hf : h.b (h.s \ h.g Q) ≤ h.b ((h.band L \ h.g Q) ∪ T) := by
    refine h.b_complete Set.sdiff_subset fun i hi => ?_
    by_cases hz : i ∈ h.band L
    · exact Or.inl ⟨hz,hi.2.2⟩
    exact Or.inr (h.spread_marks h1 L ⟨hi.1,hi.2.1,hz⟩)
  have hg := h.bmod (h.band L \ h.g Q) T
  have hh : h.a P ≤ h.b ((h.band L \ h.g Q) ∩ T) :=
    h.bmono (show h.g P ⊆ (h.band L \ h.g Q) ∩ T from fun _ hi =>
      ⟨⟨h.in_band le_sup_left hi,Set.disjoint_left.mp (h.g_disj hn) hi⟩,h.spread_pt _ _ hi⟩)
  have := h.p_eq Q;have := h.overlap Q;omega

theorem two_arms (hp : finrank F₃ P = 1) (ha : ¬ onLine h.points) : 2 ≤ (h.arms P).ncard := by
  have hf : 0 < (fan P).ncard := by rw [fan_count hp];decide
  obtain ⟨L,hl⟩ := (Set.ncard_pos (s := _)).mp hf
  obtain ⟨Q,hq,hql⟩ := Set.not_subset.mp (show ¬ h.points ⊆ lanes L from
    fun hs => ha ⟨L,hl.1,hs⟩)
  obtain ⟨R,hr,_⟩ := (h.in_arms hp hl hq).resolve_left (fun hn => hql ⟨h.point_dim hq,hn⟩)
  obtain ⟨A,hA,hAR⟩ := Set.not_subset.mp (show ¬ h.points ⊆ lanes R from
    fun hs => ha ⟨R,hr.1.1.1,hs⟩)
  obtain ⟨C,hC,_⟩ := (h.in_arms hp hr.1.1 hA).resolve_left (fun hn => hAR ⟨h.point_dim hA,hn⟩)
  exact (Set.one_lt_ncard_iff (s := _)).mpr ⟨C,R,hC.1,hr.1,hC.2⟩

theorem pair_arms (hp : finrank F₃ P = 1) (ha : (h.arms P).ncard = 2) :
    ∃ L R : Lines F₃, L ≠ R ∧ h.arms P = {L,R} ∧ L ∈ fan P ∧ R ∈ fan P ∧
      h.points ⊆ lanes L ∪ lanes R := by
  obtain ⟨L,R,hn,he⟩ := Set.ncard_eq_two.mp ha
  have hl := h.arms_in P (he.ge (show L ∈ ({L,R} : Set _) from Or.inl rfl))
  have hr := h.arms_in P (he.ge (show R ∈ ({L,R} : Set _) from Or.inr rfl))
  refine ⟨L,R,hn,he,hl,hr,fun Q hQ => ?_⟩
  rcases h.in_arms hp hl hQ with hh | ⟨A,hA,hqa⟩
  · exact Or.inl ⟨h.point_dim hQ,hh⟩
  have heq : A = R := (he.le hA.1).resolve_left hA.2
  exact Or.inr ⟨h.point_dim hQ,heq ▸ hqa⟩

theorem band_inter (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (hr : R ∈ fan P) (hn : L ≠ R) :
    h.band L ∩ h.band R = h.g P := by
  refine le_antisymm ?_ (Set.subset_inter (h.in_band hl.2) (h.in_band hr.2))
  intro i hi
  exact ⟨hi.1.1,at_most_one hl.1 hr.1 hn ⟨h.pt_dim hi.1.1,(h.band_pt hi.1.1).mpr hi.1⟩
    ((h.band_pt hi.2.1).mpr hi.2) ⟨hp,hl.2⟩ hr.2⟩

theorem band_segment (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (hr : R ∈ fan P) (hn : L ≠ R)
    (hu : h.points ⊆ lanes L ∪ lanes R) :
    h.b (h.segment L P) = h.b (h.s \ h.band R) ∧ h.d (h.segment L P) = h.d (h.s \ h.band R) := by
  have ht : h.segment L P ⊆ h.s \ h.band R :=
    fun _ hi => ⟨hi.1.1,fun hv => hi.2 ((h.band_inter hp hl hr hn).le ⟨hi.1,hv⟩)⟩
  have hv : h.marks h.points ∩ (h.s \ h.band R) ⊆ h.segment L P :=
    fun _ hi => ⟨(h.band_pt hi.1.1).mp
      (((hu hi.1.2).resolve_right (fun hs => hi.2.2 ((h.band_pt hi.1.1).mp hs.2))).2),
      fun he => hi.2.2 (h.in_band hr.2 he)⟩
  exact ⟨le_antisymm (h.bmono ht) (h.b_complete Set.sdiff_subset hv),
    le_antisymm (h.dmono ht) (h.d_complete Set.sdiff_subset hv)⟩

theorem two_ranks (he : h.Peak P) (hp : finrank F₃ P = 1)
    (hl : L ∈ fan P) (hr : R ∈ fan P) (hn : L ≠ R)
    (hu : h.points ⊆ lanes L ∪ lanes R) :
    h.b (h.s \ h.band L) + h.b (h.s \ h.band R) + h.p P = h.r := by
  have hh := h.peak_split he hp hl.1 hl.2
  rw [(h.band_segment hp hl hr hn hu).1,add_comm] at hh
  rw [hh,add_comm,h.p_eq]

theorem two_sizes (hp : finrank F₃ P = 1) (hl : L ∈ fan P) (hr : R ∈ fan P)
    (hn : L ≠ R) (hu : h.points ⊆ lanes L ∪ lanes R) :
    h.s.ncard ≤ (h.s \ h.band L).ncard + (h.s \ h.band R).ncard + h.m P ∧
    (h.s \ h.band L).ncard + (h.s \ h.band R).ncard + h.m P ≤ h.s.ncard + h.off.ncard := by
  have hh := Set.ncard_inter_add_ncard_union (h.band L) (h.band R)
  rw [h.band_inter hp hl hr hn] at hh
  have ht := Set.ncard_sdiff_add_ncard_of_subset (h.band_in L)
  have hv := Set.ncard_sdiff_add_ncard_of_subset (h.band_in R)
  have hw := Set.ncard_mono (Set.union_subset (h.band_in L) (h.band_in R))
  have hz : h.s.ncard ≤ (h.band L ∪ h.band R).ncard + h.off.ncard := by
    refine h.n_complete Set.Subset.rfl ?_
    have he := h.marks_le hu
    rw [h.marks_union,h.marks_here,h.marks_here] at he
    exact Set.inter_subset_left.trans he
  unfold m;omega

end FyArray

end

/-- Choosing a generator of a ruling gives the same exterior product
description at support fourteen, sixteen or seventeen. -/
structure RulingChart (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (γ : V F₃) : Prop extends RulingFrame a b c s P where
  basis : γ ∈ P
  basis0 : γ ≠ 0

namespace RulingChart

open TightRay FiveOuter FyArray

variable {γ : V F₃} (h : RulingChart a b c s P γ)

abbrev grid : FyArray I ((M F₃) ⧸ (byCols P)) where
  l := FyAngle.lift a γ
  w := FyAngle.exterior c P
  s := s
  live := fun _ hi => (h.column hi h.basis h.basis0).1

include h in
theorem regular : fyPt γ = P :=
  Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr h.basis)
    ((finrank_span_singleton h.basis0).trans h.line.symm)

theorem tests (x : V F₃) (i : I) : i ∈ seen a (dy γ x) ↔ h.grid.l i ⬝ᵥ x ≠ 0 := by
  change trace (a i * dy γ x) ≠ 0 ↔ _
  rw [dy,mul_vecMulVec,trace_vecMulVec]

theorem g_le_group (_hi : i ∈ s) : h.grid.g (h.grid.atPt i) ⊆ group a P i := by
  intro j hj
  obtain ⟨d,hd⟩ := mem_span_singleton.mp (h.grid.g_le hj)
  have he : (a j - d • a i) *ᵥ γ = 0 := by rw [sub_mulVec,smul_mulVec,sub_eq_zero];exact hd.symm
  have hh : a j - d • a i ∈ perp (byCols P) := by
    rw [← h.regular]
    exact inactive.mp (hidden_line (a := fun _ : Unit => a j - d • a i) (i := ()) he)
  refine ⟨h.scope.ge hj.1,?_⟩
  rintro ⟨X,hx,hX⟩
  have hv := mem_perp.mp hh X hx.1
  have hu : trace (a i * X) = 0 := hx.2
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,hu,smul_zero,sub_zero] at hv
  exact hX hv

theorem g_eq (hi : i ∈ s) : h.grid.g (h.grid.atPt i) = group a P i := by
  refine le_antisymm (h.g_le_group hi) ?_
  intro j hj
  have hs := h.sub i hj
  refine h.grid.g_of hs (h.grid.pt_dim hi) (by_contra (fun he => ?_))
  have hap : Apart F₃ (h.grid.l i) (h.grid.l j) := ⟨h.grid.live _ hi,he⟩
  obtain ⟨x,hx,hx'⟩ := hap.dual_first
  exact (h.tests x j).mp (cell_seen (dy_cols h.basis x)
    ((h.tests x i).mpr (hx.trans_ne one_ne_zero)) hj) hx'

theorem band_eq (hl : finrank F₃ L = 2) :
    ∃ x : V F₃, x ≠ 0 ∧ s \ h.grid.band L = seen a (dy γ x) := by
  obtain ⟨x,hx,hf⟩ := form hl
  refine ⟨x,hx,Set.ext fun i => ?_⟩
  refine ⟨fun hi => (h.tests x i).mpr (fun he => hi.2 ⟨hi.1,(hf _).mpr he⟩),fun hi => ?_⟩
  exact ⟨h.scope.le (seen_active _ (dy_cols h.basis _) hi),fun hn => (h.tests x i).mp hi ((hf _).mp hn.2)⟩

theorem costs (ht : G ⊆ s) :
    fyDim b s G + h.grid.d G ≤ G.ncard ∧
    G.ncard + 9 + h.grid.k ≤ fyDim b s G + h.grid.d G + s.ncard ∧
    width b G + h.grid.k ≤ G.ncard + h.grid.d (s \ G) :=
  FyAngle.bounds h.toRulingFrame h.basis ht

end RulingChart

structure FyChart (a b c : I → M F₃) (s : Set I) (P : Lines F₃)
    (p q : V F₃) (t : Set I) (γ : V F₃) : Prop
    extends FyRim a b c s P p q t, RulingChart a b c s P γ

section

open TightRay FiveOuter FyArray

variable {γ η ξ m n f g u' : V F₃} {W : M F₃}
    {ρ σ τ : Set (Lines F₃)} {R A A' C C' : Lines F₃}

namespace FyChart

variable (h : FyChart a b c s P p q t γ)

theorem spot (hQ : Q ∈ h.grid.points) : FySpur a b c s P p q t (h.grid.g Q) := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty hQ
  rw [← hi.2,h.g_eq hi.1];exact h.spur hi.1

theorem Wrank (G : Set I) : h.grid.b G = fyRead c P G := FyAngle.exterior_rank _ _ _

theorem five_r : h.grid.r = 5 := (h.Wrank s).trans h.exterior

theorem range : 5 ≤ h.grid.k ∧ 9 + h.grid.k ≤ s.ncard := by
  refine ⟨h.five_r.ge.trans h.grid.minRank,?_⟩
  have hh := (h.costs (G := s) Set.Subset.rfl).2.2
  have he : h.grid.d ∅ = 0 := FyProd.zero _
  rwa [Set.sdiff_self,he,Nat.add_zero,h.full] at hh

theorem c_dim (hQ : Q ∈ h.grid.points) : fyDim c s (h.grid.g Q) = h.grid.p Q + 1 := by
  have hh := (h.spot hQ).read
  have ht := h.grid.p_eq Q
  rw [h.five_r] at ht
  change _ + h.grid.b (s \ h.grid.g Q) = _ at ht
  rw [h.Wrank] at ht
  omega

theorem g_costs (_hQ : Q ∈ h.grid.points) :
    fyDim b s (h.grid.g Q) + h.grid.a Q ≤ h.grid.m Q ∧
    h.grid.m Q + 9 + h.grid.k ≤ fyDim b s (h.grid.g Q) + h.grid.a Q + s.ncard ∧
    width b (h.grid.g Q) + h.grid.t Q ≤ h.grid.m Q := by
  have hh := h.costs (G := h.grid.g Q) (h.grid.g_in _)
  rw [h.grid.g_rank] at hh
  have ht := h.grid.t_eq Q
  change _ + h.grid.d (s \ h.grid.g Q) = _ at ht
  unfold FyArray.m
  omega

theorem g_min (hQ : Q ∈ h.grid.points) :
    1 ≤ width b (h.grid.g Q) ∧ (2 ≤ h.grid.m Q → 2 ≤ width b (h.grid.g Q)) := by
  obtain ⟨i,hi⟩ := h.grid.point_nonempty hQ
  have hh : FiveSwap.Distinct b (h.grid.g Q) := by
    rw [← hi.2,h.g_eq hi.1];exact h.second i
  have ht := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi))
  rw [finrank_span_singleton (h.formula.cycle.live22 h.length _)] at ht
  refine ⟨ht,fun h2 => ?_⟩
  obtain ⟨j,k,hj,hk,hjk⟩ := (Set.one_lt_ncard_iff (s := h.grid.g Q)).mp h2
  have he := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk)))
  rw [(hh hj hk hjk).dim] at he
  exact he

theorem spot_c (hQ : Q ∈ h.grid.points) :
    sᶜ.ncard + h.grid.m Q ≤ 12 ∧ h.grid.p Q ≤ 2 ∧
    (1 ≤ h.grid.p Q → 9 ≤ sᶜ.ncard + h.grid.m Q) ∧
    (2 ≤ h.grid.p Q → 12 = sᶜ.ncard + h.grid.m Q) := by
  have hh := (h.spot hQ).stats_c
  rw [h.c_dim hQ] at hh
  have := (h.spot hQ).sizes
  unfold FyArray.m;omega

theorem spot_b (hQ : Q ∈ h.grid.points) :
    fyDim b s (h.grid.g Q) ≤ 2 ∧
    (2 ≤ fyDim b s (h.grid.g Q) → 10 ≤ sᶜ.ncard + h.grid.m Q) ∧
    (2 ≤ fyDim b s (h.grid.g Q) → 1 ≤ h.grid.p Q → 11 ≤ sᶜ.ncard + h.grid.m Q) := by
  have hh := (h.spot hQ).stats_b
  refine ⟨hh.1,hh.2,fun hb hp => ?_⟩
  unfold FyArray.m
  by_contra! hsmall
  exact (h.spot hQ).no_ten (by have := hh.2 hb;omega)
    (by rw [h.c_dim hQ];omega) hb

theorem local_stats (hQ : Q ∈ h.grid.points) :
    1 ≤ h.grid.a Q ∧ h.grid.m Q + h.grid.k + 7 ≤ h.grid.a Q + s.ncard ∧
    (1 ≤ h.grid.t Q → h.grid.t Q + 2 ≤ h.grid.m Q) ∧
    (h.grid.m Q + h.grid.k + 7 = h.grid.a Q + s.ncard →
      10 ≤ sᶜ.ncard + h.grid.m Q ∧
      (1 ≤ h.grid.p Q → 11 ≤ sᶜ.ncard + h.grid.m Q)) := by
  have hh := h.g_costs hQ
  have := h.spot_b hQ
  have := h.g_min hQ
  refine ⟨hQ,?_⟩;omega

theorem band_values (hl : finrank F₃ L = 2) :
    let U := s \ h.grid.band L
    let j := h.grid.b U
    let w := width b U
    1 ≤ j ∧ 4 ≤ w ∧ w + j ≤ U.ncard ∧
    ((U.ncard = 5 ∧ j = 1 ∧ w = 4) ∨ (U.ncard = 7 ∧ j = 2 ∧ w = 5) ∨
      (9 ≤ U.ncard ∧ 3 ≤ j ∧ 6 ≤ w ∧ (11 ≤ U.ncard → 4 ≤ j ∧ 7 ≤ w))) := by
  obtain ⟨x,hx,he⟩ := h.band_eq hl
  dsimp only
  rw [h.Wrank,he]
  exact h.data (dy_cols h.basis _) (dy_ne h.basis0 hx)

theorem spread : ¬ onLine h.grid.points := by
  rintro ⟨L,hl,hh⟩
  have he := (h.band_values hl).1
  have hu := h.grid.b_away (lanes L)
  rw [Set.sdiff_eq_empty.mpr hh,h.grid.marks_none,h.grid.marks_here] at hu
  have hz : h.grid.b ∅ = 0 := FyProd.zero _
  rw [← hu,hz] at he;omega

theorem band_scope (hu : G ⊆ h.grid.band L) : focus b s G ≤ byCols L := by
  have hr : byRows (normal L) ≤ hull b (s \ G) := by
    refine rows_le_iff.mpr fun r hr v => ?_
    have ht : seen a (dy γ r) ⊆ s \ G := by
      intro i hi
      refine ⟨h.scope.le (seen_active _ (dy_cols h.basis _) hi),fun hn => ?_⟩
      exact (h.tests r i).mp hi ((dotProduct_comm _ _).trans (normal_mem.mp hr _ (hu hn).2))
    have hv := (h.formula.gives ht).right_space
    rw [rPart_dy h.basis0] at hv
    exact rows_ray.mp hv v
  have hh := perp_hull_le_cols hr
  rwa [normal_normal] at hh

theorem band_short (hl : finrank F₃ L = 2) (hu : G ⊆ h.grid.band L) :
    (3 ≤ fyDim b s G → 12 ≤ sᶜ.ncard + G.ncard) ∧
    (4 ≤ fyDim b s G → 15 ≤ sᶜ.ncard + G.ncard) ∧
    (5 ≤ fyDim b s G → 17 ≤ sᶜ.ncard + G.ncard) := by
  have hh := h.caps.heavy_twelve h.formula.cycle h.length hl (h.band_scope hu)
    (s := sᶜ ∪ G) (hs := focus_scope _ _ _) (hu := fun _ _ h0 => (h.min.any_five h.formula.cycle h0).1)
  have he := h.caps.block h.formula.cycle hl (h.band_scope hu) (focus_scope _ _ _)
  have := Set.ncard_union_le sᶜ G;unfold fyDim;omega

include h in
theorem two_short (hd : 2 ≤ fyDim b s G) : 9 ≤ sᶜ.ncard + G.ncard := by
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd
  exact (h.caps.heavy_nine h.formula.cycle h.length hxy.dim
    ((active_mono _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))).trans (focus_scope _ _ _))
    (fun _ _ h0 => (h.min.any_five h.formula.cycle h0).1)).trans (Set.ncard_union_le _ _)

end FyChart

end

section

open FyArray

section

variable {v' γ η ξ m n f g u' : V F₃} {W B : M F₃} {R A A' C C' : Lines F₃}

namespace FyAny

theorem free (hf : Formula a b c) (hn : Fintype.card I ≤ 22) (d : I → F₃)
    (hd : ∀ Y Z : M F₃, ∑ i, d i * trace (b i * Y) * trace (c i * Z) = 0)
    (j : I) : d j = 0 := by
  by_contra hv
  let a' : I → M F₃ := fun i => a i - d i • ((d j)⁻¹ • a j)
  have he : Formula a' b c := by
    intro X Y Z
    have hh := hf X Y Z
    let r := trace (((d j)⁻¹ • a j) * X)
    rw [hh,← sub_zero (∑ i, _),← mul_zero r,← hd Y Z,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a' i = _ from rfl,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul]
    change _ = (trace (a i * X) - d i * r) * _ * _
    ring
  exact he.live22 hn j (by simp [a',smul_inv_smul₀ hv])

theorem projected (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hk : ∀ i ∈ seen a X, i ∉ t → B * c i = 0)
    (hl : ∀ i ∈ seen a X, i ∈ t → B * c i = c i) : seen a (B * X) = seen a X ∩ t := by
  let f : I → F₃ := fun i => if i ∈ t then trace (a i * X) else 0
  have he (Y : M F₃) : B * X * Y = ∑ i, (f i * trace (b i * Y)) • c i := by
    rw [Matrix.mul_assoc,hf.output X Y,Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul]
    by_cases hi : i ∈ seen a X
    · by_cases ht : i ∈ t
      · simp [f,ht,hl i hi ht]
      simp [f,ht,hk i hi ht]
    have hz : trace (a i * X) = 0 := not_not.mp hi
    simp [f,hz]
  have hfree := free hf hn (fun i => trace (a i * (B * X)) - f i) (by
    intro Y Z
    simp only [sub_mul,Finset.sum_sub_distrib]
    rw [← hf (B*X),he Y,Matrix.sum_mul,trace_sum]
    simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,sub_self])
  ext i
  change trace (a i * (B * X)) ≠ 0 ↔ trace (a i * X) ≠ 0 ∧ i ∈ t
  rw [sub_eq_zero.mp (hfree i)]
  by_cases hi : i ∈ t <;> simp [f,hi]

omit [Fintype I] in
theorem project_id (hv : x ⬝ᵥ v' = 1) (hx : X ∈ byCols (fyPt v')) :
    dy v' x * X = X := by
  ext i j
  have hh : (dy v' x * X)ᵀ j = Xᵀ j := by
    change dy v' x *ᵥ Xᵀ j = Xᵀ j
    obtain ⟨d,hd⟩ := mem_span_singleton.mp (mem_cols.mp hx j)
    rw [← hd,Matrix.mulVec_smul,dy,vecMulVec_mulVec,hv]
    simp
  exact congrFun hh i

omit [Fintype I] in
theorem project_zero (hv : x ∈ normal P) (hx : X ∈ byCols P) :
    dy v' x * X = 0 := by
  ext i j
  have hh : (dy v' x * X)ᵀ j = 0 := by
    change dy v' x *ᵥ Xᵀ j = 0
    rw [dy,vecMulVec_mulVec,normal_mem.mp hv _ (mem_cols.mp hx j)]
    simp
  exact congrFun hh i

end FyAny

end

variable {γ η ξ m n f g u' : V F₃} {W B : M F₃} {R A A' C C' : Lines F₃}

namespace FyAny

theorem partial_contraction (hf : Formula a b c) (hu : Uniform I 5) (hn : Fintype.card I ≤ 22)
    (hx : X.rank = 2) (hy : Y.rank = 2) (hz : Z.rank = 2)
    (hw : wt a X = 6) (hv : wt a Y = 6) (ht : wt a Z = 6)
    (hxy : seen a X ∪ seen a Y = s) (hxz : seen a X ∪ seen a Z = s)
    (hyz : seen a Y ∪ seen a Z = s)
    (hs : s.ncard = 9) (he : width c s = 9) : False := by
  have hc := hf.left_at_min (X := X) (by rw [hw,hx])
  have hd := hf.left_at_min (X := Y) (by rw [hv,hy])
  have hg := hf.left_at_min (X := Z) (by rw [ht,hz])
  have hp := (cPart_dim _).trans hx
  have hq := (cPart_dim _).trans hy
  have hr := (cPart_dim _).trans hz
  have hh : ¬ hull c s ≤ byCols (cPart Y) := by
    intro ht
    have := finrank_mono ht
    rw [← width,he,cols_dim,hq] at this;omega
  have hn' : cPart X ≠ cPart Z := by
    intro hk
    have ha := he
    rw [← hxz,width,hull_union_eq,hc,hg,hk,sup_idem,cols_dim,hr] at ha
    omega
  have hl := meet_rank hp hr hn'
  have hu' (i : I) (hi : i ∈ seen a X) (hj : i ∉ seen a Y) :
      c i ∈ byCols (cPart X ⊓ cPart Z) := by
    have hi' : i ∈ seen a Z := (hyz.ge (hxy.le (Or.inl hi))).resolve_left hj
    exact cPart_le.mp (le_inf (cPart_le.mpr (hc.le (mem_hull c hi)))
      (cPart_le.mpr (hg.le (mem_hull c hi'))))
  obtain ⟨v,hv0,hlv⟩ := axis hl
  have hvout : v ∉ cPart Y := by
    intro hk
    refine hh (hull_le.mpr fun i hi => ?_)
    by_cases hj : i ∈ seen a Y
    · exact hd.le (mem_hull c hj)
    have hc' := cPart_le.mpr (hu' i ((hxy.ge hi).resolve_right hj) hj)
    rw [hlv] at hc'
    exact cPart_le.mp (hc'.trans ((span_singleton_le_iff_mem _ _).mpr hk))
  obtain ⟨x,_,hx'⟩ := form hq
  have hvx : x ⬝ᵥ v ≠ 0 := fun h => hvout ((hx' _).mpr ((dotProduct_comm _ _).trans h))
  let y := (x ⬝ᵥ v)⁻¹ • x
  have hyv : y ⬝ᵥ v = 1 := by rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hvx]
  have hym : y ∈ normal (cPart Y) := by
    refine smul_mem _ _ (normal_mem.mpr fun w hw => ?_)
    exact (dotProduct_comm _ _).trans ((hx' _).mp hw)
  have he' := projected (X := X) (B := dy v y) (t := (seen a Y)ᶜ) hf hn
    (fun i _ hi => project_zero hym (hd.le (mem_hull _ (not_not.mp hi))))
    (fun i hi hj => project_id hyv (by rw [← hlv];exact hu' i hi hj))
  have hm : wt a (dy v y * X) = 3 := by
    have hh := Set.ncard_sdiff_add_ncard (seen a X) (seen a Y)
    rw [hxy,hs,← wt,hv] at hh
    rw [wt,he'];change (seen a X \ seen a Y).ncard = _;omega
  have := (hu.any_five hf (X := dy v y * X) (by intro h;simp [h,wt,seen] at hm)).1
  omega

theorem basis_price (hf : Formula a b c) (hu : Uniform I 5)
    (hs : s.ncard = 9) (hb : width b s = 9) (hc : width c s = 9)
    (ht : seen a X ⊆ s) (h0 : X ≠ 0) : (wt a X = 6 ∧ X.rank = 2) ∨ wt a X = 9 := by
  have := width_drop b ht;have := width_drop c ht
  have := hf.factor_rank X;have := hf.weight X;have := Set.ncard_mono ht
  have := (hu.any_five hf h0).1
  unfold wt at *;omega

theorem narrow_nine (hf : Formula a b c) (hu : Uniform I 5) (hn : Fintype.card I ≤ 22)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 9)
    (hb : width b (active a S) = 9) (hc : width c (active a S) = 9) : False := by
  obtain ⟨X,hx,Y,hy,ha⟩ := some_pair hd.ge
  have hx' := basis_price hf hu hs hb hc (seen_active a hx) ha.1
  have hy' := basis_price hf hu hs hb hc (seen_active a hy) ha.ne
  have hp := basis_price hf hu hs hb hc (seen_active a (add_mem hx hy)) ha.plus.ne
  have hm := basis_price hf hu hs hb hc (seen_active a (sub_mem hx hy)) ha.minus.ne
  have hxy := ha.seen_union hd hx hy a
  have hxp := ha.plus.seen_union hd hx (add_mem hx hy) a
  have hxm := ha.minus.seen_union hd hx (sub_mem hx hy) a
  have hyp : seen a Y ∪ seen a (X + Y) = active a S := by
    rw [add_comm];exact ha.symm.plus.seen_union hd hy (add_mem hy hx) a
  have hym : seen a Y ∪ seen a (X - Y) = active a S := by
    have hh : Apart F₃ Y (X - Y) :=
      ⟨ha.ne,fun h => ha.symm.2 (by simpa using add_mem h (mem_span_singleton_self Y))⟩
    exact hh.seen_union hd hy (sub_mem hx hy) a
  have hpm := (High.pm_union a X Y).trans hxy
  have he := four_weights a X Y
  rw [hxy,hs] at he
  by_cases h1 : wt a X = 9
  · exact partial_contraction hf hu hn (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hyp hym hpm hs hc
  by_cases h2 : wt a Y = 9
  · exact partial_contraction hf hu hn (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hxp hxm hpm hs hc
  by_cases h3 : wt a (X + Y) = 9
  · exact partial_contraction hf hu hn (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hxy hxm hym hs hc
  exact partial_contraction hf hu hn (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hxy hxp hyp hs hc

theorem split (H : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5) (hn : Fintype.card I ≤ 22)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 9) :
    ∃ X ∈ S, ∃ Y ∈ S, X.rank = 1 ∧ Y.rank = 1 ∧ Apart F₃ X Y := by
  by_cases hl : finrank F₃ (leftDirs S) ≤ 2
  · obtain ⟨P,hp,hP⟩ := AtCaps.in_plane hl
    exact H.split_nine hf hp (left_min.mp hP) hd rfl hs
  by_cases hr : finrank F₃ (rightDirs S) ≤ 2
  · obtain ⟨P,hp,hP⟩ := AtCaps.in_plane hr
    exact H.split_rows_nine hf hp (right_min.mp hP) hd rfl hs
  have := (hf.computes (Set.Subset.refl (active a S))).left_dim
  have := (hf.computes (Set.Subset.refl (active a S))).right_dim
  have := width_le_dim b (active a S);have := width_le_dim c (active a S)
  exact (narrow_nine hf hu hn hd hs (by omega) (by omega)).elim

def marked (a : I → M F₃) (S : Family F₃) : Set (M F₃) :=
  {X ∈ S | X.rank = 1 ∧ (wt a X = 5 ∨ wt a X = 7)}

theorem small_pair (H : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hd : finrank F₃ T = 2)
    (hs : (active a T).ncard = 9) (hx : X ∈ T) (hy : Y ∈ T)
    (hr : X.rank = 1) (hr' : Y.rank = 1) (ha : Apart F₃ X Y) :
    (wt a X = 5 ∨ wt a X = 7) ∧ (wt a Y = 5 ∨ wt a Y = 7) ∧
    (wt a X = 5 ∨ wt a Y = 5) ∧
    (wt a X = 7 → ∃ U ∈ T, U.rank = 2 ∧ wt a U = 6 ∧ seen a Y ∪ seen a U = active a T) := by
  obtain ⟨hp,hm⟩ := High.split_ranks (H.no_pure hf hd hs.le ha hx hy) hx hy hd ha hr hr'
  have hl := High.pair_square hx hy hd ha hr hr' (add_mem hx hy) hp
  have hh := H.rank_two_sum hf ((cPart_dim _).trans hp) ((rPart_dim _).trans hp)
    (hl (add_mem hx hy)) (hl (sub_mem hx hy)) hp hm
    (by rw [High.pm_union,ha.seen_union hd hx hy,hs];decide)
  have he := four_weights a X Y
  rw [ha.seen_union hd hx hy,hs] at he
  have := H.dyad hf hn hr;have := H.dyad hf hn hr'
  have := (hu.any_five hf ha.1).1;have := (hu.any_five hf ha.ne).1
  refine ⟨by omega,by omega,by omega,fun h7 => ?_⟩
  have hnp : wt a (X+Y) ≠ 7 := H.no_rank_two_seven hu hf hn hp
  have hnm : wt a (X-Y) ≠ 7 := H.no_rank_two_seven hu hf hn hm
  have := hf.weight (X+Y);have := hf.weight (X-Y)
  by_cases hw : wt a (X+Y) = 6
  · refine ⟨_,add_mem hx hy,hp,hw,?_⟩
    rw [add_comm];exact ha.symm.plus.seen_union hd hy (add_mem hy hx) a
  have hy' : Apart F₃ Y (X-Y) :=
    ⟨ha.ne,fun h => ha.symm.2 (by simpa using add_mem h (mem_span_singleton_self Y))⟩
  exact ⟨_,sub_mem hx hy,hm,by omega,hy'.seen_union hd hy (sub_mem hx hy) a⟩

theorem marks (H : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5) (hn : Fintype.card I ≤ 22)
    (hle : T ≤ S) (hd : finrank F₃ T = 2) (hs : (active a T).ncard = 9) :
    ∃ X ∈ marked a S, ∃ Y ∈ marked a S, wt a X = 5 ∧ T = F₃ ∙ X ⊔ F₃ ∙ Y := by
  obtain ⟨X,hx,Y,hy,hr,hr',ha⟩ := split H hf hu hn hd hs
  obtain ⟨hw,hv,he,_⟩ := small_pair H hf hu hn hd hs hx hy hr hr' ha
  rcases he with he|he
  · exact ⟨X,⟨hle hx,hr,hw⟩,Y,⟨hle hy,hr',hv⟩,he,(ha.basis hd hx hy).symm⟩
  exact ⟨Y,⟨hle hy,hr',hv⟩,X,⟨hle hx,hr,hw⟩,he,(ha.symm.basis hd hy hx).symm⟩

end FyAny

end

section

open FyAny

structure FyLow (a b c : I → M F₃) (S : Family F₃) (s : Set I) : Prop where
  caps : AtCaps I
  min : Uniform I 5
  formula : Formula a b c
  length : Fintype.card I ≤ 22
  scope : active a S ⊆ s
  dim : finrank F₃ S = 3
  size : s.ncard ≤ 11

namespace FyLow

variable (h : FyLow a b c S s)
include h

theorem sub (hx : X ∈ S) : seen a X ⊆ s :=
  (seen_active a hx).trans h.scope

theorem nine (ha : Apart F₃ X Y) :
    9 ≤ (seen a X ∪ seen a Y).ncard := by
  have he := ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self X))
    (mem_sup_right (mem_span_singleton_self Y)) a
  exact h.caps.heavy_nine h.formula h.length ha.dim he.ge
    (fun _ _ h0 => (h.min.any_five h.formula h0).1)

theorem left : 3 ≤ finrank F₃ (leftDirs S) := by
  by_contra hn
  obtain ⟨P,hp,he⟩ := AtCaps.in_plane (by omega : finrank F₃ (leftDirs S) ≤ 2)
  have := h.caps.heavy_twelve h.formula h.length hp (left_min.mp he) h.dim.ge h.scope
    (fun _ _ h0 => (h.min.any_five h.formula h0).1)
  have := h.size;omega

theorem right : 3 ≤ finrank F₃ (rightDirs S) := by
  by_contra hn
  obtain ⟨P,hp,he⟩ := AtCaps.in_plane (by omega : finrank F₃ (rightDirs S) ≤ 2)
  have := h.caps.twelve_rows h.formula h.min h.length hp (right_min.mp he) h.dim.ge h.scope
  have := h.size;omega

theorem wide : width b s = 9 := by
  have := (h.formula.computes h.scope).right_dim
  have := h.right;have := width_le_dim b s;omega

theorem seven (hx : X.rank = 1) (hw : wt a X = 7) : width b (seen a X) = 5 := by
  have he : FiveRay a b c (active a (byCols (cPart X))) (cPart X) :=
    ⟨⟨h.formula,(cPart_dim _).trans hx,rfl⟩,h.caps,h.min,h.length⟩
  have := he.data (cPart_le.mp le_rfl) (by intro h0;rw [h0,rank_zero] at hx;omega)
  unfold wt at hw;dsimp at this;omega

theorem isolated (hr : X.rank = 1) (hw : wt a X = 7) (hx : X ∈ S)
    (hi : i ∈ s \ seen a X) : b i ∉ hull b (s \ {i}) := by
  intro hn
  have ht : seen a X ⊆ s \ {i} := fun j hj => ⟨h.sub hx hj,fun he =>
    hi.2 (by rw [← show j = i from he];exact hj)⟩
  have hl : hull b s ≤ hull b (s \ {i}) := by
    refine hull_le.mpr fun j hj => ?_
    by_cases hji : j = i
    · exact hji.symm ▸ hn
    exact mem_hull b ⟨hj,hji⟩
  have : 9 ≤ width b (s \ {i}) := h.wide.ge.trans (finrank_mono hl)
  have hh := width_drop b ht
  rw [Set.ncard_sdiff_singleton_of_mem hi.1,h.seven hr hw,←wt,hw] at hh
  have := h.size;omega

theorem label (hr : X.rank = 1) (hw : wt a X = 7) (hx : X ∈ S)
    (hy : Y ∈ S) (hi : i ∈ seen a Y \ seen a X) : c i ∈ byCols (cPart Y) := by
  have hs := h.sub hy hi.1
  obtain ⟨Z,hz,hi'⟩ := separator (h.isolated hr hw hx ⟨hs,hi.2⟩)
  have hu : Y * Z ∈ byCols (cPart Y) := by
    apply cPart_le.mp
    rintro _ ⟨v,rfl⟩
    exact ⟨Z *ᵥ v,by simp [mulVec_mulVec]⟩
  rw [(h.formula.gives (h.sub hy)).out,Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr hs)] at hu
  · exact (smul_mem_iff _ (mul_ne_zero hi.1 hi')).mp hu
  intro j hj hji
  rw [mem_perp_hull.mp hz j ⟨Set.mem_toFinset.mp hj,hji⟩,mul_zero,zero_smul]

end FyLow

end

structure FyMarked (a b c : I → M F₃) (S : Family F₃) (s : Set I) (X Y Z : M F₃) : Prop
    extends FyLow a b c S s where
  x : X ∈ FyAny.marked a S
  y : Y ∈ FyAny.marked a S
  z : Z ∈ FyAny.marked a S
  basis : S = F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z

section

open FyAny

namespace FyMarked

variable (h : FyMarked a b c S s X Y Z)
include h

theorem swap : FyMarked a b c S s X Z Y :=
  ⟨h.toFyLow,h.x,h.z,h.y,by rw [h.basis,sup_right_comm]⟩

theorem cycle : FyMarked a b c S s Y Z X :=
  ⟨h.toFyLow,h.y,h.z,h.x,h.basis.trans (sup_rotate ..)⟩

theorem apart : Apart F₃ X Y := by
  have hx : X ≠ 0 := by intro h0; have hh := h.x.2.1; rw [h0,rank_zero] at hh;omega
  have hz : Z ≠ 0 := by intro h0; have hh := h.z.2.1; rw [h0,rank_zero] at hh;omega
  refine ⟨hx,fun he => ?_⟩
  have hd := h.dim
  rw [h.basis,sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr he)] at hd
  have hh := finrank_sup_add_finrank_inf_eq (F₃ ∙ X) (F₃ ∙ Z)
  rw [hd,finrank_span_singleton hx,finrank_span_singleton hz] at hh
  omega

theorem cols : Disjoint (cPart Y) (cPart Z) := by
  have hl : leftDirs S ≤ cPart X ⊔ cPart Y ⊔ cPart Z := by
    rw [left_min,h.basis]
    simp only [sup_le_iff,span_singleton_le_iff_mem,← cPart_le]
    exact ⟨⟨le_sup_left.trans le_sup_left,le_sup_right.trans le_sup_left⟩,le_sup_right⟩
  have he := h.left.trans (finrank_mono hl)
  have := finrank_sup_add_finrank_inf_eq (cPart X ⊔ cPart Y) (cPart Z)
  have := finrank_sup_add_finrank_inf_eq (cPart X) (cPart Y)
  have := (cPart_dim _).trans h.x.2.1;have := (cPart_dim _).trans h.y.2.1
  have := (cPart_dim _).trans h.z.2.1
  apply Disjoint.mono_left (show cPart Y ≤ cPart X ⊔ cPart Y from le_sup_right)
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

theorem rows : Disjoint (rPart X ⊔ rPart Y) (rPart Z) := by
  have hl : rightDirs S ≤ rPart X ⊔ rPart Y ⊔ rPart Z := by
    rw [right_min,h.basis]
    simp only [sup_le_iff,span_singleton_le_iff_mem,← rPart_le]
    exact ⟨⟨le_sup_left.trans le_sup_left,le_sup_right.trans le_sup_left⟩,le_sup_right⟩
  have he := h.right.trans (finrank_mono hl)
  have := finrank_sup_add_finrank_inf_eq (rPart X ⊔ rPart Y) (rPart Z)
  have := finrank_sup_add_finrank_inf_eq (rPart X) (rPart Y)
  have := (rPart_dim _).trans h.x.2.1;have := (rPart_dim _).trans h.y.2.1
  have := (rPart_dim _).trans h.z.2.1
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

theorem exterior (hx : wt a X = 7) :
    Disjoint (seen a Y \ seen a X) (seen a Z \ seen a X) := by
  refine Set.disjoint_left.mpr fun i hi hj => ?_
  have h1 := h.label h.x.2.1 hx h.x.1 h.y.1 hi
  have h2 := h.label h.x.2.1 hx h.x.1 h.z.1 hj
  have hl := le_inf (cPart_le.mpr h1) (cPart_le.mpr h2)
  rw [h.cols.eq_bot] at hl
  have hh : c i ∈ byCols ⊥ := cPart_le.mp hl
  rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (byCols ⊥) = 0 by simp [cols_dim])] at hh
  exact h.formula.cycle.cycle.live22 h.length i hh

theorem size_xy (hx : wt a X = 7) :
    (seen a X ∪ seen a Y).ncard = 9 := by
  have hh : (seen a Y \ seen a X) ∪ (seen a Z \ seen a X) ⊆ s \ seen a X :=
    Set.union_subset (fun _ hi => ⟨h.sub h.y.1 hi.1,hi.2⟩) (fun _ hi => ⟨h.sub h.z.1 hi.1,hi.2⟩)
  have he := Set.ncard_mono hh
  rw [Set.ncard_union_eq (h.exterior hx)] at he
  have := Set.ncard_sdiff_add_ncard_of_subset (h.sub h.x.1)
  have := Set.ncard_sdiff_add_ncard (seen a Y) (seen a X)
  have := Set.ncard_sdiff_add_ncard (seen a Z) (seen a X)
  have := h.nine h.apart.symm
  have := h.nine h.swap.apart.symm
  have := h.size
  rw [Set.union_comm];unfold wt at hx;omega

theorem data_xy (hx : wt a X = 7) : wt a Y = 5 ∧
    ∃ U, rPart U ≤ rPart X ⊔ rPart Y ∧ U.rank = 2 ∧ wt a U = 6 ∧
      seen a Y ∪ seen a U = seen a X ∪ seen a Y := by
  have hx' : X ∈ F₃ ∙ X ⊔ F₃ ∙ Y := mem_sup_left (mem_span_singleton_self X)
  have hy' : Y ∈ F₃ ∙ X ⊔ F₃ ∙ Y := mem_sup_right (mem_span_singleton_self Y)
  have hu := h.apart.seen_union h.apart.dim hx' hy' a
  obtain ⟨_,_,hd,ht⟩ := FyAny.small_pair h.caps h.formula h.min h.length h.apart.dim
    (by rw [← hu,h.size_xy hx]) hx' hy' h.x.2.1 h.y.2.1 h.apart
  obtain ⟨U,hu',hr,hw,he⟩ := ht hx
  have hl : F₃ ∙ X ⊔ F₃ ∙ Y ≤ byRows (rPart X ⊔ rPart Y) := by
    simp only [sup_le_iff,span_singleton_le_iff_mem,← rPart_le]
    exact ⟨le_sup_left,le_sup_right⟩
  exact ⟨hd.resolve_left (by rw [hx];decide),U,rPart_le.mpr (hl hu'),hr,hw,he.trans hu.symm⟩

theorem meet (hy : wt a Y = 5) (hz : wt a Z = 5) :
    (seen a Y ∩ seen a Z).ncard ≤ 1 := by
  have := h.nine h.cycle.apart
  have := Set.ncard_union_add_ncard_inter (seen a Y) (seen a Z)
  unfold wt at *;omega

theorem has_seven : wt a X = 7 ∨ wt a Y = 7 ∨ wt a Z = 7 := by
  by_contra! hh
  have hx := h.x.2.2.resolve_right hh.1
  have hy := h.y.2.2.resolve_right hh.2.1
  have hz := h.z.2.2.resolve_right hh.2.2
  have he := Set.ncard_mono (Set.union_subset (Set.union_subset (h.sub h.x.1) (h.sub h.y.1))
    (h.sub h.z.1))
  have hl : (seen a X ∪ seen a Y) ∩ seen a Z ⊆ seen a X ∩ seen a Z ∪ seen a Y ∩ seen a Z :=
    fun _ hi => hi.1.imp (fun hj => ⟨hj,hi.2⟩) (fun hj => ⟨hj,hi.2⟩)
  have := (Set.ncard_mono hl).trans (Set.ncard_union_le _ _)
  have hm := Set.ncard_union_add_ncard_inter (seen a X ∪ seen a Y) (seen a Z)
  have := h.nine h.apart;have := h.meet hy hz;have := h.cycle.swap.meet hx hz
  have := h.size;unfold wt at hz;omega

theorem no_seven (hx : wt a X = 7) : False := by
  obtain ⟨hy,U,hU,hr,hw,he⟩ := h.data_xy hx
  have hz := (h.swap.data_xy hx).1
  let t := (seen a X ∩ seen a Z) \ seen a Y
  have ht : 1 < t.ncard := by
    have := h.meet hy hz
    have hh := Set.ncard_union_add_ncard_inter (seen a X) (seen a Z)
    rw [h.swap.size_xy hx] at hh
    have hl : seen a X ∩ seen a Z ⊆ t ∪ seen a Y ∩ seen a Z := by
      intro i hi
      by_cases hj : i ∈ seen a Y
      · exact Or.inr ⟨hj,hi.2⟩
      exact Or.inl ⟨hi,hj⟩
    have := (Set.ncard_mono hl).trans (Set.ncard_union_le _ _)
    unfold wt at *;omega
  have htU : t ⊆ seen a U := fun _ hi => (he.ge (Or.inl hi.1.1)).resolve_left hi.2
  have htZ : t ⊆ seen a Z := fun _ hi => hi.1.2
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := t)).mp ht
  have hb : 2 ≤ width b t := by
    have := finrank_mono (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
      ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hi)))
    rwa [(h.formula.five_apart h.length h.z.2.1 hz (htZ hi) (htZ hj) hij).dim] at this
  have hh : hull b t ≤ byRows (rPart X ⊔ rPart Y) := by
    have hu := hull_mono b htU
    rw [h.formula.right_at_min (by rw [hr,hw])] at hu
    exact fun _ hh => rPart_le.mp ((rPart_le.mpr (hu hh)).trans hU)
  have hd : hull b t ⊓ byRows (rPart Z) = ⊥ := by
    have hl : hull b t ⊓ byRows (rPart Z) ≤ byRows ⊥ := by
      rw [← h.rows.eq_bot]
      exact fun _ hx => rPart_le.mp (le_inf (rPart_le.mpr (hh hx.1)) (rPart_le.mpr hx.2))
    rw [Submodule.finrank_eq_zero.mp (show finrank F₃ (byRows ⊥) = 0 by simp [rows_dim])] at hl
    exact le_bot_iff.mp hl
  have hm := finrank_sup_add_finrank_inf_eq (hull b t) (byRows (rPart Z))
  rw [hd,finrank_bot,rows_dim,rPart_dim,h.z.2.1,←width] at hm
  have hl := finrank_mono (sup_le (hull_mono b htZ)
    (h.formula.gives (Set.Subset.refl (seen a Z))).right_space)
  rw [← width,(h.formula.five_width h.length h.z.2.1 hz).1] at hl
  omega

theorem absurd : False := by
  rcases h.has_seven with he|he|he
  · exact h.no_seven he
  · exact h.cycle.no_seven he
  exact h.cycle.cycle.no_seven he

end FyMarked

end

namespace FyAny

theorem step (hx : X ∉ S) : finrank F₃ ↥(S ⊔ F₃ ∙ X) = finrank F₃ S + 1 := by
  have h0 : X ≠ 0 := by intro he;exact hx (he.symm ▸ zero_mem _)
  have := finrank_sup_add_finrank_inf_eq S (F₃ ∙ X)
  rw [finrank_span_singleton h0] at this
  have := finrank_lt_finrank_of_lt (show S < S ⊔ F₃ ∙ X from
    lt_of_le_not_ge le_sup_left (fun hn => hx (hn (mem_sup_right (mem_span_singleton_self X)))))
  omega

theorem pair_in (hx : X ∈ S) (hy : Y ∈ S) : F₃ ∙ X ⊔ F₃ ∙ Y ≤ S := by
  rw [sup_le_iff,span_singleton_le_iff_mem,span_singleton_le_iff_mem]
  exact ⟨hx,hy⟩

theorem has_three (hd : 3 ≤ finrank F₃ S) : ∃ T ≤ S, finrank F₃ T = 3 := by
  obtain ⟨X,hx,Y,hy,ha⟩ := some_pair (by omega : 2 ≤ finrank F₃ S)
  obtain ⟨Z,hz,ho⟩ := outside (A := S) (B := F₃ ∙ X ⊔ F₃ ∙ Y) (by rw [ha.dim];omega)
  exact ⟨_,sup_le (pair_in hx hy) ((span_singleton_le_iff_mem _ _).mpr hz),
    by rw [FyAny.step ho,ha.dim]⟩

end FyAny

open FyAny

namespace FyLow

variable (h : FyLow a b c S s)
include h

theorem plane : ∃ T ≤ S, finrank F₃ T = 2 ∧ marked a S ⊆ T := by
  by_cases he : (marked a S).Nonempty
  · obtain ⟨X,hx⟩ := he
    have h0 : X ≠ 0 := by intro he;have hh := hx.2.1;rw [he,rank_zero] at hh;omega
    by_cases hn : marked a S ⊆ F₃ ∙ X
    · obtain ⟨Y,hy,ho⟩ := outside (B := F₃ ∙ X) (A := S) (by
        rw [finrank_span_singleton h0,h.dim];decide)
      exact ⟨_,pair_in hx.1 hy,Apart.dim ⟨h0,ho⟩,fun _ hi => mem_sup_left (hn hi)⟩
    obtain ⟨Y,hy,ho⟩ := Set.not_subset.mp hn
    have ha : Apart F₃ X Y := ⟨h0,ho⟩
    refine ⟨_,pair_in hx.1 hy.1,ha.dim,fun Z hz => ?_⟩
    by_contra hZ
    have hh : S = F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ Z := by
      exact (Submodule.eq_of_le_of_finrank_eq (sup_le (pair_in hx.1 hy.1)
        ((span_singleton_le_iff_mem _ _).mpr hz.1)) (by rw [FyAny.step hZ,ha.dim,h.dim])).symm
    exact (show FyMarked a b c S s X Y Z from ⟨h,hx,hy,hz,hh⟩).absurd
  obtain ⟨X,hx,Y,hy,ha⟩ := some_pair (show 2 ≤ finrank F₃ S by rw [h.dim];decide)
  exact ⟨_,pair_in hx hy,ha.dim,fun i hi => (he ⟨i,hi⟩).elim⟩

theorem ten (hm : marked a S ⊆ T)
    (hx : X ∈ S) (hy : Y ∈ S) (ho : Y ∉ T) (ha : Apart F₃ X Y) :
    10 ≤ (seen a X ∪ seen a Y).ncard := by
  by_contra hn
  have hh : (seen a X ∪ seen a Y).ncard = 9 := by have := h.nine ha;omega
  have hx' : X ∈ F₃ ∙ X ⊔ F₃ ∙ Y := mem_sup_left (mem_span_singleton_self X)
  have hy' : Y ∈ F₃ ∙ X ⊔ F₃ ∙ Y := mem_sup_right (mem_span_singleton_self Y)
  obtain ⟨U,hu,V,hv,_,he⟩ := FyAny.marks h.caps h.formula h.min h.length (pair_in hx hy)
    ha.dim (by rw [← ha.seen_union ha.dim hx' hy' a,hh])
  apply ho
  rw [he] at hy'
  exact pair_in (hm hu) (hm hv) hy'

theorem supplementary (ht : finrank F₃ T = 2) (hl : T ≤ S)
    (hx : X ∈ T) (hi : i ∈ seen a X) :
    ∃ Y ∈ cut a S i, ∃ Z ∈ cut a S i, Y ≠ 0 ∧ Y ∈ T ∧ Z ∉ T := by
  have hd : finrank F₃ (cut a S i) = 2 := by
    have := dim_cut a S (seen_active a (hl hx) hi)
    have := h.dim
    unfold cut;omega
  have he := finrank_sup_add_finrank_inf_eq (cut a S i) T
  have := finrank_mono (sup_le (cut_le (a := a) (S := S) (i := i)) hl)
  have := h.dim
  obtain ⟨Y,hy,hy0⟩ := nonzero_of_dim (A := cut a S i ⊓ T) (by omega)
  have hh : ¬ cut a S i ≤ T := by
    intro hn
    have hp := Submodule.eq_of_le_of_finrank_eq hn (hd.trans ht.symm)
    have : X ∈ cut a S i := by
      rw [hp]
      exact hx
    exact hi this.2
  obtain ⟨Z,hz,ho⟩ := Set.not_subset.mp hh
  exact ⟨Y,hy.1,Z,hz,hy0,hy.2,ho⟩

theorem no_five (hx : X ∈ marked a S) (hw : wt a X = 5) : False := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (seen a X).ncard ≠ 0 from
    ne_of_eq_of_ne hw (by decide))
  obtain ⟨T,hl,ht,hm⟩ := h.plane
  obtain ⟨Y,hy,Z,hz,h0,hty,ho⟩ := h.supplementary ht hl (hm hx) hi
  let t := active a S \ seen a X
  have ha (V) (hv : V ∈ cut a S i) (hv0 : V ≠ 0) : Apart F₃ X V := by
    refine Apart.symm ⟨hv0,fun h => hi ?_⟩
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp h
    rw [Matrix.mul_smul,trace_smul,show trace (a i * V) = 0 from hv.2,smul_zero]
  have hv : 4 ≤ wt (maskList a t) Y := by
    have hh := h.nine (ha _ hy h0)
    rw [union_mask _ hx.1 hy.1,hw] at hh
    exact Nat.le_of_add_le_add_left hh
  have he (V) (hv : V ∈ cut a S i) (hV : V ∉ T) : 5 ≤ wt (maskList a t) V := by
    have hV0 : V ≠ 0 := by intro hh;apply hV;rw [hh];exact zero_mem _
    have hh := h.ten hm hx.1 hv.1 hV (ha _ hv hV0)
    rw [union_mask _ hx.1 hv.1,hw] at hh
    exact Nat.le_of_add_le_add_left hh
  have := he Z hz ho
  have := he (Z + Y) (add_mem hz hy) (fun h => ho (by simpa using sub_mem h hty))
  have := he (Z - Y) (sub_mem hz hy) (fun h => ho (by simpa using add_mem h hty))
  have hh := four_weights (maskList a t) Z Y
  have hl : seen (maskList a t) Z ∪ seen (maskList a t) Y ⊆ t :=
    Set.union_subset (by rw [mask_seen];exact Set.inter_subset_left)
      (by rw [mask_seen];exact Set.inter_subset_left)
  have := Set.ncard_mono hl
  have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx.1)
  have := Set.ncard_mono h.scope
  have := h.size
  unfold t at *;unfold wt at hw;omega

theorem code : ElevenCode a S := by
  refine ⟨h.dim,(Set.ncard_mono h.scope).trans h.size,fun X _ h0 => ?_,fun T ht hd => ?_⟩
  · have := (h.min.any_five h.formula h0).1
    exact Set.nonempty_of_ncard_ne_zero (s := seen a X) (by unfold wt at this;omega)
  have := h.caps.heavy_nine h.formula h.length hd (Set.Subset.refl _)
    (fun _ _ h0 => (h.min.any_five h.formula h0).1)
  by_contra hn
  obtain ⟨X,hx,_,_,hw,_⟩ := FyAny.marks h.caps h.formula h.min h.length ht hd (by omega)
  exact h.no_five hx hw

theorem absurd : False := by
  obtain ⟨T,_,ht,hm⟩ := h.plane
  have hh (X : S) :
      8 ≤ wt a X.val + (if X = 0 then 7 else 0) + if X.val ∈ T then 1 else 0 := by
    by_cases h0 : X = 0
    · simp [h0]
    have hn : X.val ≠ 0 := fun h => h0 (Subtype.ext h)
    have hl := h.code.lower X.property hn
    rw [ite_eq_right h0]
    split
    · omega
    next hx =>
      have hw : wt a X.val ≠ 7 := by
        intro he
        have := h.formula.weight X.val
        have := rank_nonzero hn
        by_cases hr : X.val.rank = 1
        · exact hx (hm ⟨X.property,hr,Or.inr he⟩)
        exact h.caps.no_rank_two_seven h.min h.formula h.length (by omega) he
      omega
  have he := Finset.sum_le_sum (s := Finset.univ) (fun X _ => hh X)
  rw [sum_const,sum_add_distrib,sum_add_distrib,smul_eq_mul,card_univ,sum_boole,Nat.cast_id,
    ← Fintype.card_subtype] at he
  simp only [sum_ite_eq',mem_univ,ite_true] at he
  have hc : Fintype.card {X : S // X.val ∈ T} ≤ Fintype.card T :=
    Fintype.card_le_of_injective (fun X => ⟨X.1.1,X.2⟩) (fun X Y e =>
      Subtype.ext (Subtype.ext (congrArg (fun x : T => x.val) e)))
  rw [Module.card_eq_pow_finrank (K := F₃) (V := ↥T),ht,show Fintype.card F₃ = 3 by decide] at hc
  rw [Module.card_eq_pow_finrank (K := F₃),h.dim,show Fintype.card F₃ = 3 by decide] at he
  have hu := total_weight (by decide) a S
  rw [h.dim] at hu
  have := h.code.size
  omega

end FyLow

theorem AtCaps.any_twelve (H : AtCaps I) (hf : Formula a b c) (hu : Uniform I 5)
    (hn : Fintype.card I ≤ 22) (hd : 3 ≤ finrank F₃ S) (hs : active a S ⊆ s) :
    12 ≤ s.ncard := by
  by_contra he
  obtain ⟨T,hl,ht⟩ := FyAny.has_three hd
  exact (show FyLow a b c T s from
    ⟨H,hu,hf,hn,(active_mono a hl).trans hs,ht,by omega⟩).absurd

end

end Lemmata.MatmulRank23.Ternary
