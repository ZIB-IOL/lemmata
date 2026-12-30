module

public import Lemmata.MatmulRank23.Ternary.TwoAtoms1

/-!
# Disjoint atoms in different slots (2 of 5)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.Ds

open Matrix Module Submodule Finset Splice
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {U V E F A B C D S R : Space K I}
    {x y z w u v : I → K} {i j k : I} {s t r : Set I}

section

variable {L : Type} [Field L] (f : K →+* L)

theorem induced_cost (A : Space K I) (t : Set I) :
    cost (induced f A) t = cost A t := by
  have he (x : I → K) : f ∘ retain K t x = retain L t (f ∘ x) := by
    funext i
    rw [Function.comp_apply,hold,hold]
    split <;> simp
  have hh : (induced f A).map (retain L t) = induced f (A.map (retain K t)) := by
    apply le_antisymm
    · rw [map_le_iff_le_comap,induced_le]
      intro x hx
      rw [mem_comap,← he]
      exact in_induced f ⟨_,hx,rfl⟩
    refine (induced_le f).mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,in_induced f hx,(he x).symm⟩
  rw [cost,hh,induced_dim,cost]

omit [Fintype I] in
theorem induced_spots (A : Space K I) : spots (induced f A) = spots A := by
  ext i
  constructor
  · rintro ⟨x,hx,hx0⟩
    by_contra hn
    have hh : induced f A ≤ silent i :=
      (induced_le f).mpr fun y hy => show f (y i) = 0 by rw [abs_zero hn hy,map_zero]
    exact hx0 (hh hx)
  rintro ⟨x,hx,hx0⟩
  exact ⟨_,in_induced f hx,(map_ne_zero_iff f f.injective).mpr hx0⟩

theorem short_word (h : cost A t < finrank K A) :
    ∃ x ∈ A, x ≠ 0 ∧ supp x ⊆ tᶜ := by
  have := cost_pay A t
  obtain ⟨x,hx,hx0⟩ := nonzero_of_dim (A := A ⊓ (retain K t).ker) (by omega)
  exact ⟨x,hx.1,hx0,fun _ hi hj => hi (Splice.discard.mp hx.2 _ hj)⟩

theorem short_cost (hx : x ∈ A) (hx0 : x ≠ 0) (ht : supp x ⊆ tᶜ) : cost A t < finrank K A := by
  have he : x ∈ A ⊓ (retain K t).ker :=
    ⟨hx,Splice.discard.mpr fun _ hi => by_contra fun hn => ht hn hi⟩
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr he)
  rw [finrank_span_singleton hx0] at hh
  have := cost_pay A t
  omega

theorem induced_word {u : I → L} (hu : u ∈ induced f A) (hu' : u ≠ 0) :
    ∃ x ∈ A, x ≠ 0 ∧ supp x ⊆ supp u := by
  have hh := short_cost hu hu' (t := (supp u)ᶜ) (by rw [compl_compl])
  rw [induced_dim,induced_cost] at hh
  simpa only [compl_compl] using short_word hh

theorem Engine.induce (h : Engine U V E F) :
    Engine (induced f U) (induced f V) (induced f E) (induced f F) := by
  exact ⟨h.size,induced_mono f h.left,induced_mono f h.right,
    (induced_dim _ _).trans h.two,(induced_dim _ _).trans h.two',
    (induced_dim _ _).trans h.five,(induced_dim _ _).trans h.five',
    by rw [← induced_joint,← induced_cross,induced_dim,induced_dim];exact h.enough⟩

end

/-- The properties used when there is just one simultaneous zero
    and neither side has a private word on the zero set. -/
structure Rigid (U V E F : Space K I) : Prop extends Engine U V E F where
  sole : (same U V).ncard = 1
  large : 5 ≤ cost F (spots U)
  wide : ∀ x ∈ U, x ≠ 0 → 8 ≤ (supp x).ncard ∧ 4 ≤ cost F (supp x)
  gain : 6 ≤ finrank K (crossed U F)
  large' : 5 ≤ cost E (spots V)
  wide' : ∀ x ∈ V, x ≠ 0 → 8 ≤ (supp x).ncard ∧ 4 ≤ cost E (supp x)
  gain' : 6 ≤ finrank K (crossed E V)

namespace Rigid

variable (h : Rigid U V E F)
include h

theorem swap : Rigid V U F E :=
  ⟨h.toEngine.swap,by rw [same,Set.inter_comm];exact h.sole,h.large',h.wide',
    by rw [cross_comm];exact h.gain',h.large,h.wide,by rw [cross_comm];exact h.gain⟩

theorem clean : Clean U V := by
  intro x hx hx0 y hy hy0 he
  have hd : Disjoint (supp x) (supp y) :=
    Set.disjoint_left.mpr fun i hi hj => mul_ne_zero hi hj (congrFun he i)
  obtain ⟨i,hi,hj⟩ := Set.nonempty_of_ncard_ne_zero
    (show (same U V).ncard ≠ 0 by rw [h.sole];decide)
  have hs : supp x ∪ supp y ⊆ {i}ᶜ := by
    rintro j hji rfl
    exact hji.elim (fun h => hi (supp_sub hx h)) (fun h => hj (supp_sub hy h))
  have hs' := Set.ncard_mono hs
  rw [Set.ncard_union_eq hd] at hs'
  have := (h.wide x hx hx0).1
  have := (h.wide' y hy hy0).1
  have := ncard_parts ({i} : Set I)
  rw [Set.ncard_singleton,h.size] at this
  omega

theorem uv : 3 ≤ finrank K (crossed U V) ∧ finrank K (crossed U V) ≤ 4 := by
  have := h.clean.bound (by rw [h.two];decide) (by rw [h.two'];decide)
  have hh := cross_bound U V
  rw [h.two,h.two'] at this hh
  omega

theorem gap_limit : cost E (gap U V) ≤ 1 := by
  have hs : crossed U F ≤ joint U V E F := le_sup_left
  have ht : crossed E V ≤ joint U V E F := le_sup_right
  have he : cost (crossed U F) (gap U V) = 0 := by
    refine cost_zero ?_
    intro i hi hj
    exact hi.1 (hit_cross hj)
  have := cost_gap hs (gap U V)
  have := cost_mono ht (gap U V)
  have := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  have := h.gain
  have := h.seven
  omega

theorem induce {L : Type} [Field L] (f : K →+* L) :
    Rigid (induced f U) (induced f V) (induced f E) (induced f F) := by
  refine ⟨h.toEngine.induce f,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same,absent,absent,induced_spots,induced_spots]
    exact h.sole
  · rw [induced_cost,induced_spots]
    exact h.large
  · intro x hx hx0
    obtain ⟨u,hu,hu0,hs⟩ := induced_word f hx hx0
    rw [induced_cost]
    exact ⟨(h.wide _ hu hu0).1.trans (Set.ncard_mono hs),
      (h.wide _ hu hu0).2.trans (subcost _ hs)⟩
  · rw [← induced_cross,induced_dim]
    exact h.gain
  · rw [induced_cost,induced_spots]
    exact h.large'
  · intro x hx hx0
    obtain ⟨u,hu,hu0,hs⟩ := induced_word f hx hx0
    rw [induced_cost]
    exact ⟨(h.wide' _ hu hu0).1.trans (Set.ncard_mono hs),
      (h.wide' _ hu hu0).2.trans (subcost _ hs)⟩
  rw [← induced_cross,induced_dim]
  exact h.gain'

end Rigid

theorem Frame.rigid {U V E F : Space F₃ I} (h : Frame U V E F)
    (ht : (same U V).ncard = 1) (hu : 5 ≤ cost F (spots U))
    (hv : 5 ≤ cost E (spots V)) : Rigid U V E F :=
  ⟨h.toEngine,ht,hu,fun _ hx hx0 => ⟨(h.face.weight _ hx hx0).1,(h.group_rank hx hx0 hu).1⟩,
    by have := h.gain;omega,hv,fun _ hx hx0 =>
      ⟨(h.back.weight _ hx hx0).1,(h.swap.group_rank hx hx0 hv).1⟩,
    by rw [cross_comm];have := h.swap.gain;omega⟩

def Full (U : Space K I) (x : I → K) := x ∈ U ∧ supp x = spots U

theorem Full.ne (hx : Full U x) (h : finrank K U = 2) : x ≠ 0 := by
  obtain ⟨y,hy,hy'⟩ := nonzero_of_dim (A := U) (by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy'
  have hh : i ∈ spots U := ⟨_,hy,hi⟩
  rw [← hx.2] at hh
  intro hx0;exact hh (by rw [hx0];rfl)

omit [Fintype I] in
theorem together (hx : Apart K x y) (r : K) : Apart K (x + r • y) y :=
  Apart.symm ⟨hx.ne,fun hh => hx.symm.2 (by simpa using sub_mem hh (smul_mem _ r (mem_span_singleton_self y)))⟩

omit [Fintype I] in
theorem together_two (hx : Apart K x y) {r s : K} (hr : r ≠ s) :
    Apart K (x + r • y) (x + s • y) := by
  refine ⟨(together hx r).1,fun hs => ?_⟩
  exact (together hx r).2 (line_recover hr (mem_span_singleton_self _) hs).2

theorem equal_supp (hd : finrank K U = 2) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart K x y) {r s : K} (hr : r ≠ s)
    (he : supp (x + r • y) = supp (x + s • y)) : Full U (x + r • y) := by
  have hh := add_mem hx (smul_mem _ r hy)
  refine ⟨hh,Set.Subset.antisymm (supp_sub hh) ?_⟩
  rintro i ⟨u,hu,hu'⟩ hn
  obtain ⟨a,b,rfl⟩ := ha.expand hd hx hy hu
  have hs : (x + s • y) i = 0 := by_contra fun h => (show (x + r • y) i ≠ 0 from (show i ∈ supp (x + r • y) by rw [he];exact h)) hn
  obtain ⟨h₁,h₂⟩ := line_recover (A := silent i) (x := x) (y := y) hr
    hn hs
  exact hu' (add_mem (smul_mem _ a h₁) (smul_mem _ b h₂))

section

variable [Infinite K]

theorem colored {T : Type} [Finite T] (f : (I → K) → T)
    (hd : finrank K U = 2) (hx : x ∈ U) (hy : y ∈ U) (ha : Apart K x y) :
    ∃ r s : K, r ≠ s ∧ Full U (x + r • y) ∧ Full U (x + s • y) ∧
      f (x + r • y) = f (x + s • y) := by
  obtain ⟨r,s,_,hr,_,_,he,_⟩ := three_colors fun t : K =>
    (supp (x + t • y),f (x + t • y))
  have he' := congrArg Prod.fst he
  exact ⟨r,s,hr,equal_supp hd hx hy ha hr he',
    equal_supp hd hx hy ha hr.symm he'.symm,congrArg Prod.snd he⟩

theorem colored_pair {T : Type} [Finite T] (f : (I → K) → T)
    (hd : finrank K U = 2) :
    ∃ x y, Full U x ∧ Full U y ∧ Apart K x y ∧ f x = f y := by
  obtain ⟨x,hx,y,hy,ha⟩ := some_pair hd.ge
  obtain ⟨r,s,h,hr,hs,he⟩ := colored f hd hx hy ha
  exact ⟨_,_,hr,hs,together_two ha h,he⟩

theorem full_triple (hd : finrank K U = 2) :
    ∃ x y z, Full U x ∧ Full U y ∧ Full U z ∧ Apart K x y ∧
      Apart K x z ∧ Apart K y z := by
  obtain ⟨x,hx,y,hy,ha⟩ := some_pair hd.ge
  obtain ⟨r,s,t,hrs,hrt,hst,hs,ht⟩ := three_colors fun t : K => supp (x + t • y)
  exact ⟨_,_,_,equal_supp hd hx hy ha hrs hs,equal_supp hd hx hy ha hrs.symm hs.symm,
    equal_supp hd hx hy ha hrt.symm ht.symm,together_two ha hrs,
    together_two ha hrt,together_two ha hst⟩

theorem full_pair (hd : finrank K U = 2) :
    ∃ x y, Full U x ∧ Full U y ∧ Apart K x y := by
  obtain ⟨x,y,_,hx,hy,_,ha,_⟩ := full_triple hd
  exact ⟨x,y,hx,hy,ha⟩

end

omit [Fintype I] in
theorem act (x : I → K) (hy : y ∈ A) : x*y ∈ action A x := ⟨_,hy,rfl⟩

omit [Fintype I] in
theorem lifted (h : y ∈ action A x) : ∃ z ∈ A, x*z = y := h

omit [Fintype I] in
theorem act_mono (x : I → K) (h : A ≤ B) : action A x ≤ action B x :=
  Submodule.map_mono h

omit [Fintype I] in
theorem acted (hx : x ∈ A) : action B x ≤ crossed A B :=
  by rw [cross_comm];exact action_sub hx

theorem act_bound (A : Space K I) (x : I → K) :
    finrank K (action A x) ≤ finrank K A := by
  unfold action
  have := dim_map (scale x) A
  omega

theorem act_cost (A : Space K I) (x : I → K) :
    finrank K (action A x) = cost A (supp x) := by
  rw [← cost_clear_on (show spots (action A x) ⊆ supp x from fun i hi => (hit_action hi).2)]
  exact cost_faithful _ fun _ h => h

theorem cross_two (A : Space K I) (hd : finrank K B = 2)
    (hx : x ∈ B) (hy : y ∈ B) (hxy : Apart K x y) :
    crossed A B = action A x ⊔ action A y := by
  refine le_antisymm (cross_le.mpr ?_) (sup_le (action_sub hx) (action_sub hy))
  intro z hz w hw
  obtain ⟨a,b,rfl⟩ := hxy.expand hd hx hy hw
  rw [mul_comm,add_mul,smul_mul_assoc,smul_mul_assoc]
  exact add_mem (mem_sup_left (smul_mem _ _ (act x hz))) (mem_sup_right (smul_mem _ _ (act y hz)))

namespace Rigid

variable (h : Rigid U V E F)
include h

theorem act_full (hx : Full U x) : finrank K (action F x) = 5 := by
  rw [act_cost,hx.2]
  exact le_antisymm ((cost_bound _ _).trans h.five'.le) h.large

theorem drop (hx : x ∈ U) (hx0 : x ≠ 0) (hy : y ∈ F) (hz : z ∈ F)
    (hsep : Separate V y z) (he : x*y ∈ action V x) (hf : x*z ∈ action V x) :
    False := by
  obtain ⟨u,hu,hu'⟩ := lifted he
  obtain ⟨v,hv,hv'⟩ := lifted hf
  let L := F ⊓ (retain K (supp x)).ker
  have hh : y-u ∈ L := by
    refine ⟨sub_mem hy (h.right hu),Splice.discard.mpr ?_⟩
    exact fun i hi => sub_eq_zero.mpr (mul_left_cancel₀ hi (congrFun hu'.symm i))
  have hk : z-v ∈ L := by
    refine ⟨sub_mem hz (h.right hv),Splice.discard.mpr ?_⟩
    exact fun i hi => sub_eq_zero.mpr (mul_left_cancel₀ hi (congrFun hv'.symm i))
  have ht : V ⊔ K ∙ y ⊔ K ∙ z ≤ V ⊔ L := by
    refine sup_le (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_))
      ((span_singleton_le_iff_mem _ _).mpr ?_)
    · simpa only [add_sub_cancel] using add_mem (mem_sup_left hu) (mem_sup_right hh)
    simpa only [add_sub_cancel] using add_mem (mem_sup_left hv) (mem_sup_right hk)
  have := cost_pay F (supp x)
  have := (h.wide _ hx hx0).2
  have := h.five'
  have := dim_join V L
  have := finrank_mono ht
  have := hsep.dim
  unfold L at *
  omega

end Rigid

/-- Neutral products, allowing arbitrary errors on the simultaneous zero set. -/
def thin (U V E F : Space K I) := joint U V E F ⊔ (retain K (same U V)ᶜ).ker

omit [Fintype I] in
theorem thin_symm (U V E F : Space K I) : thin U V E F = thin V U F E := by
  rw [thin,thin,joint_symm,same,same,Set.inter_comm]

omit [Fintype I] in
theorem in_thin (hx : x ∈ joint U V E F) (hy : ∀ i ∈ (same U V)ᶜ, x i = y i) :
    y ∈ thin U V E F := by
  have hh : y-x ∈ (retain K (same U V)ᶜ).ker :=
    Splice.discard.mpr fun i hi => sub_eq_zero.mpr (hy i hi).symm
  simpa only [add_sub_cancel,thin] using add_mem (mem_sup_left hx) (mem_sup_right hh)

def couple (E F : Space K I) (g h : I → K) := action E h ⊓ action F g

structure Mates (E F : Space K I) (g h x y : I → K) : Prop where
  fst : x ∈ E
  snd : y ∈ F
  eq : h*x = g*y

section

variable {g l a b c d : I → K}

omit [Fintype I] in
theorem Mates.swap (h : Mates E F g l x y) : Mates F E l g y x := ⟨h.snd,h.fst,h.eq.symm⟩

omit [Fintype I] in
theorem Mates.sub (h : Mates E F g l x y) (k : Mates E F g l z w) :
    Mates E F g l (x-z) (y-w) :=
  ⟨sub_mem h.fst k.fst,sub_mem h.snd k.snd,by rw [mul_sub,mul_sub,h.eq,k.eq]⟩

omit [Fintype I] in
theorem Mates.smul (h : Mates E F g l x y) (r : K) :
    Mates E F g l (r • x) (r • y) :=
  ⟨smul_mem _ _ h.fst,smul_mem _ _ h.snd,by rw [mul_smul_comm,mul_smul_comm,h.eq]⟩

omit [Fintype I] in
theorem mates_of_mem (hx : x ∈ couple E F g l) :
    ∃ a b, Mates E F g l a b ∧ l*a = x ∧ g*b = x := by
  obtain ⟨a,ha,he⟩ := lifted hx.1
  obtain ⟨b,hb,hf⟩ := lifted hx.2
  exact ⟨a,b,⟨ha,hb,he.trans hf.symm⟩,he,hf⟩

omit [Fintype I] in
theorem Mates.wedge_mem (ha : Mates E F g l a b) (hc : Mates E F g l c d)
    (hg : Full U g) (hl : Full V l) :
    wedge a b c d ∈ thin U V E F := by
  refine mem_sup_right (Splice.discard.mpr ?_)
  intro i hi
  by_cases hg' : g i = 0
  · have hl' : l i ≠ 0 := by
      intro he
      apply hi
      simp only [same,absent,Set.mem_inter_iff,Set.mem_compl_iff,← hg.2,← hl.2]
      exact ⟨not_not.mpr hg',not_not.mpr he⟩
    have hh : l*wedge a b c d = 0 := by
      rw [wedge,mul_sub,← mul_assoc,ha.eq,← mul_assoc,hc.eq]
      ring
    exact (mul_eq_zero.mp (show l i * wedge a b c d i = 0 from congrFun hh i)).resolve_left hl'
  have hh : g*wedge a b c d = 0 := by
    rw [wedge,mul_sub,mul_left_comm g a,← hc.eq,mul_left_comm g c,← ha.eq]
    ring
  exact (mul_eq_zero.mp (show g i * wedge a b c d i = 0 from congrFun hh i)).resolve_left hg'

theorem ker_rank (K : Type) [Field K] (s : Set I) :
    finrank K (retain K sᶜ).ker ≤ s.ncard :=
  cost_supported (fun _ ⟨_,hx,hx'⟩ => by_contra fun h => hx' (Splice.discard.mp hx _ h))

namespace Rigid

variable (h : Rigid U V E F)
include h

theorem thin_eq (hx : x ∈ thin U V E F) (hx' : x ∉ joint U V E F) :
    thin U V E F = joint U V E F ⊔ K ∙ x := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr hx))
  rw [dim_extend hx']
  exact (dim_join _ _).trans (Nat.add_le_add_left ((ker_rank K _).trans h.sole.le) _)

theorem matched (hg : Full U g) (hl : Full V l) :
    3 ≤ finrank K (couple E F g l) := by
  have hh := finrank_sup_add_finrank_inf_eq (action E l) (action F g)
  rw [h.act_full hg,h.swap.act_full hl] at hh
  have := finrank_mono (show action E l ⊔ action F g ≤ joint U V E F from
    sup_le ((action_sub hl.1).trans le_sup_right) ((acted hg.1).trans le_sup_left))
  have := h.seven
  unfold couple
  omega

omit h [Fintype I] in
theorem find_pair (ha : ¬ couple E F g l ≤ action A l)
    (hb : ¬ couple E F g l ≤ action B g) :
    ∃ a b, Mates E F g l a b ∧ a ∉ A ∧ b ∉ B := by
  obtain ⟨x,hx,hx',hx''⟩ := common_outside ha hb
  obtain ⟨a,b,hp,rfl,he⟩ := mates_of_mem hx
  exact ⟨_,_,hp,fun hn => hx' (act _ hn),fun hn => hx'' (he ▸ act _ hn)⟩

theorem live (hg : Full U g) (hl : Full V l) :
    ∃ a b, Mates E F g l a b ∧ a ∉ U ∧ b ∉ V := by
  have := h.matched hg hl
  have := h.two
  have := h.two'
  have := act_bound U l
  have := act_bound V g
  exact find_pair (fun hh => by have := finrank_mono hh;omega)
    (fun hh => by have := finrank_mono hh;omega)

end Rigid

end

structure Single (U V E F : Space K I) (x y : I → K) : Prop where
  fst : x ∈ E
  snd : y ∈ F
  left : x ∉ U
  right : y ∉ V
  mem : x*y ∈ thin U V E F

namespace Single

omit [Fintype I] in
theorem swap (k : Single U V E F x y) : Single V U F E y x :=
  ⟨k.snd,k.fst,k.right,k.left,by rw [thin_symm,mul_comm];exact k.mem⟩

end Single

namespace Rigid

variable {g l a b c d : I → K}
variable (h : Rigid U V E F)
include h

theorem single_span (k : Single U V E F x y) :
    thin U V E F ≤ joint U (V ⊔ K ∙ y) E F := by
  rw [h.thin_eq k.mem (h.avoid k.fst k.snd k.left k.right)]
  refine sup_le (grow_joint le_rfl le_sup_left) ((span_singleton_le_iff_mem _ _).mpr ?_)
  exact mem_sup_right (crossing k.fst (mem_sup_right (mem_span_singleton_self _)))

theorem single_lift (k : Single U V E F x y)
    (hx : z ∈ E) (hy : w ∈ F) (hn : z ∉ U) (he : z*w ∈ thin U V E F) :
    w ∈ V ⊔ K ∙ y :=
  h.bar_right hx hy le_sup_left
    (sup_le h.right ((span_singleton_le_iff_mem _ _).mpr k.snd)) hn (h.single_span k he)

theorem one_small (k : Single U V E F x y) (hg : Full U g) (hl : Full V l)
    (hp : Mates E F g l a b) (ha : a ∉ U) (hb : b ∉ V) :
    couple E F g l ≤ action (U ⊔ K ∙ a) l ∨
      couple E F g l ≤ action (V ⊔ K ∙ b) g := by
  by_contra! hn
  obtain ⟨c,d,hq,hc,hd⟩ := find_pair hn.1 hn.2
  have he : thin U V E F ≤ joint (U ⊔ K ∙ x) V E F := by
    rw [thin_symm,joint_symm]
    exact h.swap.single_span k.swap
  refine h.rank_two hp.fst hq.fst hp.snd hq.snd ⟨ha,hc⟩ ⟨hb,hd⟩ le_sup_left
    (sup_le h.left ((span_singleton_le_iff_mem _ _).mpr k.fst)) ?_
    (he (hp.wedge_mem hq hg hl))
  rw [dim_extend k.left,h.two]

theorem single_fill (k : Single U V E F x y) (hg : Full U g) (hl : Full V l) :
    action E l ⊔ action F g = joint U V E F := by
  have hm : finrank K (couple E F g l) ≤ 3 := by
    obtain ⟨a,b,hp,ha,hb⟩ := h.live hg hl
    rcases h.one_small k hg hl hp ha hb with h' | h'
    · exact (finrank_mono h').trans ((act_bound _ _).trans (by rw [dim_extend ha,h.two]))
    exact (finrank_mono h').trans ((act_bound _ _).trans (by rw [dim_extend hb,h.two']))
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le ((action_sub hl.1).trans le_sup_right) ((acted hg.1).trans le_sup_left))
  have hh := finrank_sup_add_finrank_inf_eq (action E l) (action F g)
  rw [h.act_full hg,h.swap.act_full hl] at hh
  have := h.seven
  unfold couple at hm
  change finrank K (joint U V E F) ≤ _
  omega

theorem single_neutral (k : Single U V E F x y) (hg : Full U g) (hl : Full V l)
    (hp : Mates E F g l a b) (ha : a ∉ U)
    (hle : couple E F g l ≤ action (U ⊔ K ∙ a) l) :
    action U l ≤ action (V ⊔ K ∙ y) g := by
  have he : couple E F g l = action (U ⊔ K ∙ a) l := by
    apply Submodule.eq_of_le_of_finrank_le hle
    exact (act_bound _ _).trans (by rw [dim_extend ha,h.two]; exact h.matched hg hl)
  rintro _ ⟨c,hc,rfl⟩
  have hm : l*c ∈ couple E F g l := he.ge (act _ (mem_sup_left hc))
  obtain ⟨d,hd,hd'⟩ := lifted hm.2
  have hq : Mates E F g l c d := ⟨h.left hc,hd,hd'.symm⟩
  refine ⟨d,h.single_lift k hp.fst hd ha ?_,hd'⟩
  have hh : c*b ∈ thin U V E F := mem_sup_left (mem_sup_left (crossing hc hp.snd))
  simpa only [wedge,sub_add_cancel] using add_mem (hp.wedge_mem hq hg hl) hh

theorem single_or (k : Single U V E F x y) (hg : Full U g) (hl : Full V l) :
    action U l ≤ action (V ⊔ K ∙ y) g ∨ action V g ≤ action (U ⊔ K ∙ x) l := by
  obtain ⟨a,b,hp,ha,hb⟩ := h.live hg hl
  rcases h.one_small k hg hl hp ha hb with hh|hh
  · exact Or.inl (h.single_neutral k hg hl hp ha hh)
  apply Or.inr
  exact h.swap.single_neutral k.swap hl hg hp.swap hb
    (by rw [couple,inf_comm];exact hh)

end Rigid

section

variable [Infinite K]

omit [Fintype I] [Infinite K] in
theorem three_cases {a b c : Prop} : (a ∧ b ∨ ¬ a ∧ ¬ b) ∨ (a ∧ c ∨ ¬ a ∧ ¬ c) ∨
    (b ∧ c ∨ ¬ b ∧ ¬ c) := by tauto

theorem rectangle (h : finrank K U = 2) (k : finrank K V = 2)
    (p : (I → K) → (I → K) → Prop) :
    ∃ x y, Full U x ∧ Full U y ∧ Apart K x y ∧
      ∃ z w, Full V z ∧ Full V w ∧ Apart K z w ∧
        ((p x z ∧ p x w ∧ p y z ∧ p y w) ∨ (¬ p x z ∧ ¬ p x w ∧ ¬ p y z ∧ ¬ p y w)) := by
  obtain ⟨x,y,u,hx,hy,hu,hxy,hxu,hyu⟩ := full_triple h
  obtain ⟨z,w,hz,hw,hzw,he⟩ := colored_pair (fun l => (p x l,p y l,p u l)) k
  obtain ⟨h₁,h₂,h₃⟩ : p x z = p x w ∧ p y z = p y w ∧ p u z = p u w :=
    by simpa only [Prod.mk.injEq] using he
  rcases three_cases (a := p x z) (b := p y z) (c := p u z) with h|h|h
  · exact ⟨_,_,hx,hy,hxy,_,_,hz,hw,hzw,by rw [← h₁,← h₂];tauto⟩
  · exact ⟨_,_,hx,hu,hxu,_,_,hz,hw,hzw,by rw [← h₁,← h₃];tauto⟩
  exact ⟨_,_,hy,hu,hyu,_,_,hz,hw,hzw,by rw [← h₂,← h₃];tauto⟩

namespace Rigid

variable (h : Rigid U V E F)
include h

omit [Infinite K] in
theorem rectangle_case (hy : y ∉ V) (hu : u ∈ U) (hv : v ∈ U) (ha : Apart K u v)
    (hz : z ∈ V) (hw : w ∈ V) (hb : Apart K z w)
    (huz : action U z ≤ action (V ⊔ K ∙ y) u)
    (huw : action U w ≤ action (V ⊔ K ∙ y) u)
    (hvz : action U z ≤ action (V ⊔ K ∙ y) v)
    (hvw : action U w ≤ action (V ⊔ K ∙ y) v) :
    finrank K (crossed U V) = 3 ∧ crossed U (V ⊔ K ∙ y) ≤ crossed U V := by
  let L : Space K I := V ⊔ K ∙ y
  have hh (g : I → K) (hgz : action U z ≤ action L g) (hgw : action U w ≤ action L g) :
      finrank K (crossed U V) = 3 ∧ action L g = crossed U V := by
    have hl : crossed U V ≤ action L g := by
      rw [cross_two _ h.two' hz hw hb]
      exact sup_le hgz hgw
    have hs : finrank K (action L g) ≤ 3 :=
      (act_bound _ _).trans (by unfold L;rw [dim_extend hy,h.two'])
    exact ⟨le_antisymm ((finrank_mono hl).trans hs) h.uv.1,
      (Submodule.eq_of_le_of_finrank_le hl (hs.trans h.uv.1)).symm⟩
  refine ⟨(hh u huz huw).1,?_⟩
  rw [cross_comm,cross_two _ h.two hu hv ha]
  exact sup_le (hh u huz huw).2.le (hh v hvz hvw).2.le

theorem single_choice (k : Single U V E F x y) :
    (finrank K (crossed U V) = 3 ∧ crossed U (V ⊔ K ∙ y) ≤ crossed U V) ∨
    (finrank K (crossed V U) = 3 ∧ crossed V (U ⊔ K ∙ x) ≤ crossed V U) := by
  obtain ⟨u,v,hu,hv,ha,z,w,hz,hw,hb,hp⟩ := rectangle h.two h.two'
    (fun g l => action U l ≤ action (V ⊔ K ∙ y) g)
  rcases hp with ⟨huz,huw,hvz,hvw⟩|⟨huz,huw,hvz,hvw⟩
  · exact Or.inl (h.rectangle_case k.right hu.1 hv.1 ha hz.1 hw.1 hb huz huw hvz hvw)
  exact Or.inr (h.swap.rectangle_case k.left hz.1 hw.1 hb hu.1 hv.1 ha
    ((h.single_or k hu hz).resolve_left huz) ((h.single_or k hv hz).resolve_left hvz)
    ((h.single_or k hu hw).resolve_left huw) ((h.single_or k hv hw).resolve_left hvw))

end Rigid

end

namespace Rigid

variable {g l a b c d : I → K}
variable (h : Rigid U V E F)
include h

theorem pair_rise (hd : finrank K (crossed U V) = 3)
    (hg : g ∈ U) (hu : u ∈ U) (ha : Apart K g u) :
    ∃ l ∈ V, ∃ v ∈ V, Apart K l v ∧ u*l = g*v := by
  have hh := finrank_sup_add_finrank_inf_eq (action V u) (action V g)
  rw [← cross_two V h.two hu hg ha.symm,cross_comm,hd,
    action_size h.clean.symm hu ha.ne,action_size h.clean.symm hg ha.1,h.two'] at hh
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := action V u ⊓ action V g) (by omega)
  obtain ⟨l,hl,rfl⟩ := lifted hx.1
  obtain ⟨v,hv,he⟩ := lifted hx.2
  refine ⟨l,hl,v,hv,⟨fun h => hx' (by rw [h,mul_zero]),fun h' => ?_⟩,he.symm⟩
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp h'
  apply h.clean _ (sub_mem hu (smul_mem _ t hg)) _ _ hl _ _
  · intro hn
    exact ha.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp hn).symm⟩)
  · intro hn; exact hx' (by rw [hn,mul_zero])
  rw [sub_mul,smul_mul_assoc,← he,mul_smul_comm,sub_self]

theorem align [Infinite K] (hd : finrank K (crossed U V) = 3) :
    ∃ g l u v, Full U g ∧ Full V l ∧ u ∈ U ∧ v ∈ V ∧ Apart K g u ∧
      Apart K l v ∧ u*l = g*v := by
  obtain ⟨g,hg,u,hu,ha⟩ := some_pair h.two.ge
  obtain ⟨l,hl,v,hv,hb,he⟩ := h.pair_rise hd hg hu ha
  obtain ⟨r,s,_,hr,_,_,hp,_⟩ := three_colors fun t : K =>
    (supp (g + t • u),supp (l + t • v))
  refine ⟨_,_,u,v,equal_supp h.two hg hu ha hr (congrArg Prod.fst hp),
    equal_supp h.two' hl hv hb hr (congrArg Prod.snd hp),hu,hv,together ha r,together hb r,?_⟩
  rw [add_mul,mul_add,he,mul_smul_comm,smul_mul_assoc]

end Rigid

def core (U V E F : Space K I) := joint U V E F ⊓ (retain K (gap U V)).ker

namespace Rigid

variable {g l a b c d : I → K}
variable (h : Rigid U V E F)
include h

theorem transport (k : Single U V E F x y) (hg : Full U g) (hl : Full V l)
    (hu : u ∈ U) (hv : v ∈ V) (he : u*l = g*v) (hz : z ∈ core U V E F) :
    u*z ∈ action (core U V E F) g := by
  have hz₁ := hz.1
  rw [← h.single_fill k hg hl] at hz₁
  obtain ⟨z,hz₂,w,hw,rfl⟩ := mem_sup.mp hz₁
  obtain ⟨a,ha,rfl⟩ := lifted hz₂
  obtain ⟨b,hb,rfl⟩ := lifted hw
  rw [mul_add,← mul_assoc,he,mul_assoc,mul_left_comm u g,← mul_add]
  refine act _ ⟨add_mem (mem_sup_right (action_sub hv (act _ ha))) (mem_sup_left (crossing hu hb)),Splice.discard.mpr ?_⟩
  intro i hi
  have he₁ := Splice.discard.mp hz.2 i hi
  have hei : g i = 0 := by_contra fun hn => hi.1 ⟨_,hg.1,hn⟩
  have hej : u i = 0 := by_contra fun hn => hi.1 ⟨_,hu,hn⟩
  have hl₁ : l i ≠ 0 := (show i ∈ supp l by rw [hl.2];exact hi.2)
  simp only [Pi.add_apply,Pi.mul_apply,hei,zero_mul,add_zero] at he₁
  simp only [Pi.add_apply,Pi.mul_apply,hej,(mul_eq_zero.mp he₁).resolve_left hl₁,mul_zero,zero_mul,add_zero]

theorem transport_plane [Infinite K] (k : Single U V E F x y) (hd : finrank K (crossed U V) = 3)
    (ha : a ∈ E ⊓ (retain K (gap U V)).ker) : ∃ g, Full U g ∧ action (crossed U V) a ≤ action (core U V E F) g := by
  obtain ⟨g,l,u,v,hg,hl,hu,hv,hu',_,he⟩ := h.align hd
  refine ⟨g,hg,?_⟩
  rw [action,map_le_iff_le_comap,cross_le]
  intro z hz w hw
  obtain ⟨r,s,rfl⟩ := hu'.expand h.two hg.1 hu hz
  have hh : a*w ∈ core U V E F := ⟨mem_sup_right (crossing ha.1 hw),
    Splice.discard.mpr fun i hi => by rw [Pi.mul_apply,Splice.discard.mp ha.2 i hi,zero_mul]⟩
  change a * (_*w) ∈ action (core U V E F) g
  rw [mul_left_comm,add_mul,smul_mul_assoc,smul_mul_assoc]
  exact add_mem (smul_mem _ _ (act _ hh)) (smul_mem _ _ (h.transport k hg hl hu hv he hh))

theorem single_bad [Infinite K] (k : Single U V E F x y)
    (hd : finrank K (crossed U V) = 3) (hu : crossed U (V ⊔ K ∙ y) ≤ crossed U V) :
    False := by
  have := cost_pay E (gap U V)
  have := h.gap_limit
  have := h.five
  obtain ⟨a,ha,hx⟩ := outside (B := U ⊔ K ∙ x) (A := E ⊓ (retain K (gap U V)).ker)
    (by rw [dim_extend k.left,h.two];omega)
  obtain ⟨g,hg,hg'⟩ := h.transport_plane k hd ha
  obtain ⟨z,hz,he⟩ := lifted (hg' (act a (hu (crossing hg.1 (mem_sup_right
    (mem_span_singleton_self y))))))
  apply hx
  refine h.swap.single_lift k.swap k.snd ha.1 k.right ?_
  rw [thin_symm,mul_comm]
  refine in_thin hz.1 ?_
  intro i hi
  by_cases hg0 : g i = 0
  · have hgu : i ∉ spots U := by rw [← hg.2];exact not_not.mpr hg0
    have hgv : i ∈ spots V := by_contra fun hn => hi ⟨hgu,hn⟩
    rw [Pi.mul_apply,Splice.discard.mp ha.2 i ⟨hgu,hgv⟩,zero_mul]
    exact Splice.discard.mp hz.2 i ⟨hgu,hgv⟩
  apply mul_left_cancel₀ hg0
  rw [mul_left_comm a g] at he
  exact congrFun he i

end Rigid

theorem Rigid.no_single [Infinite K] (h : Rigid U V E F) (k : Single U V E F x y) :
    False := by
  rcases h.single_choice k with ⟨hd,hu⟩|⟨hd,hu⟩
  · exact h.single_bad k hd hu
  exact h.swap.single_bad k.swap hd hu

/-- Neutral products that can arise in one matching equation. -/
def neutral (U V : Space K I) (g l : I → K) := action U l ⊔ action V g

structure Regular (U V : Space K I) (g l : I → K) : Prop where
  left : Full U g
  right : Full V l
  size : finrank K (neutral U V g l) = 3

section

variable {g l a b c d : I → K}

omit [Fintype I] in
theorem neutral_symm (U V : Space K I) (g l : I → K) :
    neutral U V g l = neutral V U l g := by rw [neutral,neutral,sup_comm]

omit [Fintype I] in
theorem neutral_le (hg : g ∈ U) (hl : l ∈ V) :
    neutral U V g l ≤ crossed U V := sup_le (action_sub hl) (acted hg)

omit [Fintype I] in
theorem Regular.swap (hc : Regular U V g l) : Regular V U l g :=
  ⟨hc.right,hc.left,by rw [neutral_symm];exact hc.size⟩

namespace Rigid

variable (h : Rigid U V E F)
include h

theorem neutral_low (hg : g ∈ U) (hg0 : g ≠ 0) :
    finrank K (action V g) = 2 := (action_size h.clean.symm hg hg0).trans h.two'

theorem neutral_size (hg : g ∈ U) (hg0 : g ≠ 0) (hl : l ∈ V) (hl0 : l ≠ 0) :
    finrank K (neutral U V g l) ≤ 3 := by
  have hh : g*l ∈ action U l ⊓ action V g := ⟨mul_comm l g ▸ act _ hg,act _ hl⟩
  have hm := finrank_mono ((span_singleton_le_iff_mem _ _).mpr hh)
  rw [finrank_span_singleton (h.clean _ hg hg0 _ hl hl0)] at hm
  have hk := finrank_sup_add_finrank_inf_eq (action U l) (action V g)
  rw [h.neutral_low hg hg0,h.swap.neutral_low hl hl0] at hk
  unfold neutral
  omega

theorem irregular (hg : Full U g) (hl : Full V l) (hn : ¬ Regular U V g l) :
    action U l ≤ action V g := by
  have := h.neutral_size hg.1 (hg.ne h.two) hl.1 (hl.ne h.two')
  have := h.neutral_low hg.1 (hg.ne h.two)
  have he : finrank K (neutral U V g l) ≠ 3 := fun hh => hn ⟨hg,hl,hh⟩
  exact le_sup_left.trans (Submodule.eq_of_le_of_finrank_le
    (show action V g ≤ neutral U V g l from le_sup_right) (by omega)).ge

theorem almost_regular (hg : Full U g) (hl : Full V l) (hv : Full V v) (ha : Apart K l v) :
    Regular U V g l ∨ Regular U V g v := by
  by_contra! hh
  have hm : crossed U V ≤ action V g := by
    rw [cross_two _ h.two' hl.1 hv.1 ha]
    exact sup_le (h.irregular hg hl hh.1) (h.irregular hg hv hh.2)
  have := finrank_mono hm
  have := h.neutral_low hg.1 (hg.ne h.two)
  have := h.uv
  omega

theorem regular_pair [Infinite K] (hg : Full U g) :
    ∃ l v, Regular U V g l ∧ Regular U V g v ∧ Apart K l v := by
  obtain ⟨l,v,w,hl,hv,hw,ha,hb,hc⟩ := full_triple h.two'
  rcases h.almost_regular hg hl hv ha with h₁|h₁
  · rcases h.almost_regular hg hv hw hc with h₂|h₂
    · exact ⟨_,_,h₁,h₂,ha⟩
    exact ⟨_,_,h₁,h₂,hb⟩
  rcases h.almost_regular hg hl hw hb with h₂|h₂
  · exact ⟨_,_,h₂,h₁,ha⟩
  exact ⟨_,_,h₁,h₂,hc⟩

theorem neutral_join (hg : g ∈ U) (hu : u ∈ U) (ha : Apart K g u) (hl : l ∈ V) :
    neutral U V g l ⊔ neutral U V u l = crossed U V := by
  refine le_antisymm (sup_le (neutral_le hg hl) (neutral_le hu hl)) ?_
  rw [cross_comm,cross_two _ h.two hg hu ha]
  exact sup_le_sup le_sup_right le_sup_right

theorem neutral_inter (hd : finrank K (crossed U V) = 4) (hg : g ∈ U) (hu : u ∈ U)
    (ha : Apart K g u) (hl : l ∈ V) (hl0 : l ≠ 0) :
    neutral U V g l ⊓ neutral U V u l = action U l := by
  have hm := finrank_sup_add_finrank_inf_eq (neutral U V g l) (neutral U V u l)
  rw [h.neutral_join hg hu ha hl,hd] at hm
  have := h.neutral_size hg ha.1 hl hl0
  have := h.neutral_size hu ha.ne hl hl0
  have := h.swap.neutral_low hl hl0
  symm
  exact Submodule.eq_of_le_of_finrank_le (le_inf le_sup_left le_sup_left) (by omega)

theorem regular_four (hd : finrank K (crossed U V) = 4) (hg : Full U g) (hl : Full V l) :
    Regular U V g l := by
  obtain ⟨u,hu,ha⟩ := pair_inside h.two.ge hg.1 (hg.ne h.two)
  have hm := finrank_sup_add_finrank_inf_eq (neutral U V g l) (neutral U V u l)
  rw [h.neutral_join hg.1 hu ha hl.1,hd,h.neutral_inter hd hg.1 hu ha hl.1 (hl.ne h.two'),
    h.swap.neutral_low hl.1 (hl.ne h.two')] at hm
  have := h.neutral_size hg.1 ha.1 hl.1 (hl.ne h.two')
  have := h.neutral_size hu ha.ne hl.1 (hl.ne h.two')
  exact ⟨hg,hl,by omega⟩

end Rigid

end

structure Double (U V E F : Space K I) (a b c d : I → K) : Prop where
  fst : a ∈ E
  snd : b ∈ F
  third : c ∈ E
  last : d ∈ F
  left : Separate U a c
  right : Separate V b d
  mem : wedge a b c d ∈ thin U V E F

section

variable {g l a b c d : I → K}

omit [Fintype I] in
theorem Double.swap (t : Double U V E F a b c d) : Double V U F E b a d c := by
  refine ⟨t.snd,t.fst,t.last,t.third,t.right,t.left,?_⟩
  rw [thin_symm,wedge,mul_comm b,mul_comm d]
  simpa only [wedge,neg_sub] using neg_mem t.mem

namespace Rigid

variable [Infinite K] (h : Rigid U V E F)
include h

theorem neutral_match (hg : Full U g) (hl : Full V l) (hp : Mates E F g l x y)
    (hu : x ∈ U) : y ∈ V := by
  obtain ⟨a,b,ha,ha',_⟩ := h.live hg hl
  have hh : x*b ∈ thin U V E F := mem_sup_left (mem_sup_left (crossing hu ha.snd))
  by_contra hn
  exact h.no_single (Single.mk ha.fst hp.snd ha' hn
    (by simpa only [wedge,sub_add_cancel] using add_mem (ha.wedge_mem hp hg hl) hh))

theorem regular_wide (hr : Regular U V g l) (ha : a ∉ U) :
    ¬ couple E F g l ≤ action (U ⊔ K ∙ a) l := by
  intro he
  have he' : couple E F g l = action (U ⊔ K ∙ a) l := by
    apply Submodule.eq_of_le_of_finrank_le he
    exact (act_bound _ _).trans (by rw [dim_extend ha,h.two]; exact h.matched hr.left hr.right)
  have hh : action U l ≤ action V g := by
    rintro _ ⟨z,hz,rfl⟩
    have hm : l*z ∈ couple E F g l := he'.ge (act _ (mem_sup_left hz))
    obtain ⟨w,hw,hw'⟩ := lifted hm.2
    exact ⟨w,h.neutral_match hr.left hr.right ⟨h.left hz,hw,hw'.symm⟩ hz,hw'⟩
  have := hr.size
  rw [neutral,sup_eq_right.mpr hh,h.neutral_low hr.left.1 (hr.left.ne h.two)] at this
  contradiction

theorem regular_double (hr : Regular U V g l) :
    ∃ a b c d, Double U V E F a b c d ∧ Mates E F g l a b ∧ Mates E F g l c d := by
  obtain ⟨a,b,ha,ha',hb'⟩ := h.live hr.left hr.right
  obtain ⟨c,d,hc,hc',hd'⟩ := find_pair (h.regular_wide hr ha')
    (B := V ⊔ K ∙ b) (by rw [couple,inf_comm];exact h.swap.regular_wide hr.swap hb')
  exact ⟨_,_,_,_,⟨ha.fst,ha.snd,hc.fst,hc.snd,⟨ha',hc'⟩,⟨hb',hd'⟩,
    ha.wedge_mem hc hr.left hr.right⟩,ha,hc⟩

theorem some_double : ∃ a b c d, Double U V E F a b c d := by
  obtain ⟨g,_,hg,_⟩ := full_pair h.two
  obtain ⟨l,_,hl,_⟩ := h.regular_pair hg
  obtain ⟨a,b,c,d,he,_⟩ := h.regular_double hl
  exact ⟨a,b,c,d,he⟩

omit [Infinite K] in
theorem double_span (t : Double U V E F a b c d) :
    thin U V E F = joint U V E F ⊔ K ∙ wedge a b c d :=
  h.thin_eq t.mem (h.rank_two t.fst t.third t.snd t.last t.left t.right le_rfl h.left
    (by rw [h.two];decide))

omit [Infinite K] in
theorem double_plane (t : Double U V E F a b c d) (r : Double U V E F x y z w) :
    a ∈ U ⊔ K ∙ x ⊔ K ∙ z ∧ c ∈ U ⊔ K ∙ x ⊔ K ∙ z := by
  let L : Space K I := U ⊔ K ∙ x ⊔ K ∙ z
  have hu : U ≤ L := le_sup_left.trans le_sup_left
  have hl : L ≤ E := sup_le (sup_le h.left ((span_singleton_le_iff_mem _ _).mpr r.fst))
    ((span_singleton_le_iff_mem _ _).mpr r.third)
  have hx : x ∈ L := mem_sup_left (mem_sup_right (mem_span_singleton_self _))
  have hz : z ∈ L := mem_sup_right (mem_span_singleton_self _)
  have hh : thin U V E F ≤ joint L V E F := by
    rw [h.double_span r]
    exact sup_le (grow_joint hu le_rfl) ((span_singleton_le_iff_mem _ _).mpr
      (mem_sup_left (sub_mem (crossing hx r.last) (crossing hz r.snd))))
  exact h.strip_both hu hl t.fst t.third t.snd t.last t.right (hh t.mem)

end Rigid

/-- Two simultaneous congruences, up to a common rescaling of the second factor. -/
def Conform (U V : Space K I) (a b c d g l : I → K) (r : K) : Prop :=
  g*b - r • (l*a) ∈ neutral U V g l ∧ g*d - r • (l*c) ∈ neutral U V g l

omit [Fintype I] in
theorem Mates.pull (hp : Mates E F g l x y) (hq : Mates E F g l z w)
    (ha : a ∈ U ⊔ K ∙ x ⊔ K ∙ z) :
    ∃ p q, Mates E F g l p q ∧ a-p ∈ U := by
  obtain ⟨r,hr⟩ := in_extra ha
  obtain ⟨s,hs⟩ := in_extra hr
  refine ⟨_,_,(hp.smul (-s)).sub (hq.smul r) |>.smul (-1),?_⟩
  convert hs using 1
  module

omit [Fintype I] in
theorem congruent (hp : Mates E F g l x y)
    (hx : a-x ∈ U) {r : K} (hr : r ≠ 0) (hy : y-r • b ∈ V) :
    g*b - r⁻¹ • (l*a) ∈ neutral U V g l := by
  apply ((neutral U V g l).smul_mem_iff hr).mp
  rw [smul_sub,smul_inv_smul₀ hr]
  have hh : l*(a-x) + g*(y-r • b) ∈ neutral U V g l :=
    add_mem (mem_sup_left (act _ hx)) (mem_sup_right (act _ hy))
  rw [mul_sub,mul_sub,hp.eq,mul_smul_comm] at hh
  convert neg_mem hh using 1
  abel

namespace Rigid

variable [Infinite K] (h : Rigid U V E F)
include h

theorem conform (t : Double U V E F a b c d) (hr : Regular U V g l) :
    ∃ r : K, r ≠ 0 ∧ Conform U V a b c d g l r := by
  obtain ⟨x₀,y₀,z₀,w₀,m,hp₀,hq₀⟩ := h.regular_double hr
  obtain ⟨ha,hc⟩ := h.double_plane t m
  obtain ⟨x,y,hp,hx⟩ := hp₀.pull hq₀ ha
  obtain ⟨z,w,hq,hz⟩ := hp₀.pull hq₀ hc
  have he : wedge a y c w ∈ thin U V E F := by
    have hh := hp.wedge_mem hq hr.left hr.right
    have hu : (a-x)*w - (c-z)*y ∈ thin U V E F :=
      mem_sup_left (mem_sup_left (sub_mem (crossing hx hq.snd) (crossing hz hp.snd)))
    rw [sub_mul,sub_mul] at hu
    convert add_mem hh hu using 1
    unfold wedge
    abel
  rw [h.double_span t] at he
  obtain ⟨r,hr'⟩ := in_extra he
  have hk : wedge (y-r • b) a (w-r • d) c ∈ joint V U F E := by
    rw [joint_symm,wedge,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,
      mul_comm y,mul_comm w,mul_comm b,mul_comm d]
    rw [wedge,wedge,smul_sub] at hr'
    convert neg_mem hr' using 1
    abel
  obtain ⟨hy,hw⟩ := h.swap.strip_both le_rfl h.right (sub_mem hp.snd (smul_mem _ r t.snd))
    (sub_mem hq.snd (smul_mem _ r t.last)) t.fst t.third t.left hk
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [zero_smul,sub_zero] at hy
    have hx' := h.swap.neutral_match hr.right hr.left hp.swap hy
    exact t.left.1 (by simpa using add_mem hx hx')
  exact ⟨r⁻¹,inv_ne_zero h0,congruent hp hx h0 hy,congruent hq hz h0 hw⟩

end Rigid

/-- Two classes in a quotient of dimension at most one. -/
theorem collision (ha : A ≤ B) (hd : finrank K B ≤ finrank K A + 1)
    (hx : x ∈ B) (hy : y ∈ B) : y ∈ A ∨ ∃ r : K, x - r • y ∈ A := by
  by_cases hh : y ∈ A
  · exact Or.inl hh
  have he : A ⊔ K ∙ y = B := Submodule.eq_of_le_of_finrank_le
    (sup_le ha ((span_singleton_le_iff_mem _ _).mpr hy)) (by rw [dim_extend hh];exact hd)
  exact Or.inr (in_extra (he.ge hx))

namespace Rigid

variable [Infinite K] (h : Rigid U V E F)
include h

theorem neutral_test (hg : Full U g) (hl : Full V l)
    (hx : x ∈ E) (he : l*x ∈ neutral U V g l) : x ∈ U := by
  obtain ⟨p,hp,q,hq,hh⟩ := mem_sup.mp he
  obtain ⟨u,hu,rfl⟩ := lifted hp
  obtain ⟨v,hv,rfl⟩ := lifted hq
  have hm : Mates E F g l (x-u) v := by
    refine ⟨sub_mem hx (h.left hu),h.right hv,?_⟩
    rw [mul_sub,← hh,add_sub_cancel_left]
  simpa only [sub_add_cancel] using add_mem (h.swap.neutral_match hl hg hm.swap hv) hu

theorem oblique (t : Double U V E F a b c d) (hl : Full V l)
    (ha : l*a ∈ crossed U V) (hc : l*c ∈ crossed U V) : False := by
  obtain ⟨g,_,hg,_⟩ := h.swap.regular_pair hl
  have hr := hg.swap
  rcases collision (neutral_le hr.left.1 hl.1) (by rw [hr.size];exact h.uv.2) ha hc with hh|⟨r,hh⟩
  · exact t.left.right (h.neutral_test hr.left hl t.third hh)
  have he := h.neutral_test hr.left hl (sub_mem t.fst (smul_mem _ r t.third))
    (by rw [mul_sub,mul_smul_comm];exact hh)
  apply t.left.symm.2
  simpa only [sub_add_cancel] using add_mem (mem_sup_left he)
    (mem_sup_right (smul_mem _ r (mem_span_singleton_self c)))

theorem oblique_right (t : Double U V E F a b c d) (hg : Full U g)
    (hb : g*b ∈ crossed U V) (hd : g*d ∈ crossed U V) : False := by
  rw [cross_comm] at hb hd
  exact h.swap.oblique t.swap hg hb hd

omit h [Infinite K] [Fintype I] in
theorem confine {r : K} (hg : g ∈ U) (hl : l ∈ V)
    (hc : Conform U V a b c d g l r) :
    g*b - r • (l*a) ∈ crossed U V ∧ g*d - r • (l*c) ∈ crossed U V :=
  ⟨neutral_le hg hl hc.1,neutral_le hg hl hc.2⟩

theorem locate (t : Double U V E F a b c d) :
    ∃ x ∈ U, x ≠ 0 ∧ x*b ∈ crossed U V ∧ x*d ∈ crossed U V := by
  obtain ⟨l,_,hl,_⟩ := full_pair h.two'
  obtain ⟨g,u,hg,hu,ha⟩ := h.swap.regular_pair hl
  obtain ⟨r,hr,h₁⟩ := h.conform t hg.swap
  obtain ⟨s,_,h₂⟩ := h.conform t hu.swap
  obtain ⟨hgb,hgd⟩ := confine hg.right.1 hl.1 h₁
  obtain ⟨hub,hud⟩ := confine hu.right.1 hl.1 h₂
  refine ⟨s • g - r • u,sub_mem (smul_mem _ _ hg.right.1) (smul_mem _ _ hu.right.1),?_,?_,?_⟩
  · intro hn
    rw [sub_eq_add_neg,← neg_smul] at hn
    exact (neg_ne_zero.mpr hr) (ha.cancel _ _ hn).2
  · convert sub_mem (smul_mem _ s hgb) (smul_mem _ r hub) using 1
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc]
    module
  convert sub_mem (smul_mem _ s hgd) (smul_mem _ r hud) using 1
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc]
  module

theorem on_edge (t : Double U V E F a b c d) (hi : i ∈ gap V U) :
    b i = 0 ∧ d i = 0 := by
  obtain ⟨g,_,hg,_⟩ := full_pair h.two
  obtain ⟨l,_,hl,_⟩ := h.regular_pair hg
  obtain ⟨r,_,hh⟩ := h.conform t hl
  have he (z) (hz : z ∈ crossed U V) : z i = 0 := by
    rw [cross_comm] at hz
    exact by_contra fun hn => hi.1 (hit_cross ⟨_,hz,hn⟩)
  obtain ⟨he₁,he₂⟩ := confine hg.1 hl.right.1 hh
  have h₁ := he _ he₁
  have h₂ := he _ he₂
  have hg' : g i ≠ 0 := (show i ∈ supp g by rw [hg.2];exact hi.2)
  have hl' : l i = 0 := by_contra fun hn => hi.1 ⟨_,hl.right.1,hn⟩
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,hl',zero_mul,smul_zero,sub_zero] at h₁ h₂
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hg',(mul_eq_zero.mp h₂).resolve_left hg'⟩

omit [Infinite K] in
theorem triple_action (hx : x ∈ U) (hx0 : x ≠ 0) (hd : finrank K (crossed U V) = 3)
    (hi : i ∈ spots U ∩ spots V) (hi' : x i = 0) :
    action V x = crossed U V ⊓ silent i := by
  apply Submodule.eq_of_le_of_finrank_le
  · refine le_inf (acted hx) ?_
    rintro _ ⟨y,_,rfl⟩
    exact show x i * y i = 0 by rw [hi',zero_mul]
  have := (hit_mult hi.1 hi.2 (le_refl _)).loss
  rw [h.neutral_low hx hx0]
  omega

theorem triple_kernel (t : Double U V E F a b c d)
    (hx : x ∈ U) (hx0 : x ≠ 0) (hd : finrank K (crossed U V) = 3)
    (hb : x*b ∈ crossed U V) (hc : x*d ∈ crossed U V) :
    ∃ i ∈ spots U ∩ spots V, x i = 0 := by
  by_contra! hne
  have he (z : I → K) (hz : z ∈ F) (hz' : x*z ∈ action V x)
      (hz'' : ∀ i ∈ gap V U, z i = 0) : z ∈ V := by
    obtain ⟨y,hy,hy'⟩ := lifted hz'
    have hzero : y-z ∈ (retain K (spots U)).ker := by
      refine Splice.discard.mpr ?_
      intro i hi
      by_cases hi' : i ∈ spots V
      · exact sub_eq_zero.mpr (mul_left_cancel₀ (hne i ⟨hi,hi'⟩) (congrFun hy' i))
      have hyi : y i = 0 := by_contra fun hn => hi' ⟨_,hy,hn⟩
      rw [Pi.sub_apply,hyi,hz'' i ⟨hi',hi⟩,sub_self]
    have hke : F ⊓ (retain K (spots U)).ker = ⊥ :=
      Submodule.finrank_eq_zero.mp (by have := h.five';have := h.large;have := cost_pay F (spots U);omega)
    have hm : y-z ∈ (⊥ : Space K I) := hke.le ⟨sub_mem (h.right hy) hz,hzero⟩
    exact (sub_eq_zero.mp ((mem_bot _).mp hm)) ▸ hy
  rcases collision (acted hx) (by rw [h.neutral_low hx hx0,hd]) hb hc with hh|⟨r,hh⟩
  · exact t.right.right (he _ t.last hh fun _ hi => (h.on_edge t hi).2)
  have hk := he (b-r • d) (sub_mem t.snd (smul_mem _ _ t.last))
    (by rw [mul_sub,mul_smul_comm];exact hh)
    (fun i hi => by rw [Pi.sub_apply,Pi.smul_apply,(h.on_edge t hi).1,(h.on_edge t hi).2,
      smul_zero,sub_self])
  apply t.right.symm.2
  simpa only [sub_add_cancel] using add_mem (mem_sup_left hk)
    (mem_sup_right (smul_mem _ r (mem_span_singleton_self d)))

theorem triple_bad (t : Double U V E F a b c d)
    (hx : x ∈ U) (hx0 : x ≠ 0) (hd : finrank K (crossed U V) = 3)
    (hb : x*b ∈ crossed U V) (hc : x*d ∈ crossed U V) : False := by
  obtain ⟨i,hi,hi'⟩ := h.triple_kernel t hx hx0 hd hb hc
  apply h.drop hx hx0 t.snd t.last t.right
  · rw [h.triple_action hx hx0 hd hi hi']
    exact ⟨hb,show x i*b i = 0 by rw [hi',zero_mul]⟩
  rw [h.triple_action hx hx0 hd hi hi']
  exact ⟨hc,show x i*d i = 0 by rw [hi',zero_mul]⟩

end Rigid

/- Membership in the neutral subspace after translating x along g. -/
omit [Fintype I] in
theorem cancel_along {q r : K} (hv : v ∈ V)
    (hi : g*b - r • (l*a) - g*v ∈ action U l)
    (hq : (x + q • g)*b - (q*r) • (l*a) ∈ neutral U V (x+q • g) l) :
    x*b - x*v ∈ neutral U V (x+q • g) l := by
  have hh : (x+q • g)*v ∈ neutral U V (x+q • g) l := mem_sup_right (act _ hv)
  have he : q • (g*b - r • (l*a) - g*v) ∈ neutral U V (x+q • g) l :=
    mem_sup_left (smul_mem _ _ hi)
  convert sub_mem (sub_mem hq hh) he using 1
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc]
  module

namespace Rigid

variable [Infinite K] (h : Rigid U V E F)
include h

theorem along (t : Double U V E F a b c d) (hd : finrank K (crossed U V) = 4)
    (hb : x*b ∈ crossed U V) (hc : x*d ∈ crossed U V)
    (hg : Full U g) (hl : Full V l)
    {r q : K} (hk : Conform U V a b c d g l r) (hq : Full U (x+q • g)) :
    Conform U V a b c d (x+q • g) l (q*r) := by
  obtain ⟨s,_,hs⟩ := h.conform t (h.regular_four hd hq hl)
  obtain ⟨hg₁,hg₂⟩ := confine hg.1 hl.1 hk
  obtain ⟨hq₁,hq₂⟩ := confine hq.1 hl.1 hs
  have he : q*r - s = 0 := by
    by_contra hn
    apply h.oblique t hl
    · apply ((crossed U V).smul_mem_iff hn).mp
      convert sub_mem hq₁ (add_mem hb (smul_mem _ q hg₁)) using 1
      rw [add_mul,smul_mul_assoc]
      module
    apply ((crossed U V).smul_mem_iff hn).mp
    convert sub_mem hq₂ (add_mem hc (smul_mem _ q hg₂)) using 1
    rw [add_mul,smul_mul_assoc]
    module
  exact (sub_eq_zero.mp he).symm ▸ hs

omit [Infinite K] in
theorem residual_neutral (hd : finrank K (crossed U V) = 4) (hx : x ∈ U)
    (hg : Full U g) (ha : Apart K x g) (hl : Full V l)
    {r q s : K} (hne : q ≠ s)
    (hi : g*b - r • (l*a) ∈ neutral U V g l)
    (hq : (x + q • g)*b - (q*r) • (l*a) ∈ neutral U V (x+q • g) l)
    (hs : (x + s • g)*b - (s*r) • (l*a) ∈ neutral U V (x+s • g) l) :
    x*b ∈ neutral U V x l := by
  obtain ⟨p,hp,w,hw,he⟩ := mem_sup.mp hi
  obtain ⟨v,hv,rfl⟩ := lifted hw
  have hp' : g*b - r • (l*a) - g*v ∈ action U l := by rw [← he,add_sub_cancel_right];exact hp
  have hh : x*b - x*v ∈ action U l := by
    rw [← h.neutral_inter hd (add_mem hx (smul_mem _ q hg.1))
      (add_mem hx (smul_mem _ s hg.1)) (together_two ha hne) hl.1 (hl.ne h.two')]
    exact ⟨cancel_along hv hp' hq,cancel_along hv hp' hs⟩
  exact mem_sup.mpr ⟨_,hh,_,act _ hv,sub_add_cancel _ _⟩

theorem four_neutral (t : Double U V E F a b c d) (hd : finrank K (crossed U V) = 4)
    (hx : x ∈ U) (hx0 : x ≠ 0) (hb : x*b ∈ crossed U V) (hc : x*d ∈ crossed U V)
    (hl : Full V l) :
    x*b ∈ neutral U V x l ∧ x*d ∈ neutral U V x l := by
  obtain ⟨g,_,hg,_⟩ := full_pair h.two
  have ha : Apart K x g := by
    refine ⟨hx0,fun hn => ?_⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hn
    apply h.oblique_right t hg <;> rw [← hr,smul_mul_assoc]
    · exact smul_mem _ _ hb
    exact smul_mem _ _ hc
  obtain ⟨q,s,hne,hq,hs,_⟩ := colored supp h.two hx hg.1 ha
  obtain ⟨r,_,hk⟩ := h.conform t (h.regular_four hd hg hl)
  have hp := h.along t hd hb hc hg hl hk hq
  have ht := h.along t hd hb hc hg hl hk hs
  exact ⟨h.residual_neutral hd hx hg ha hl hne hk.1 hp.1 ht.1,
    h.residual_neutral hd hx hg ha hl hne hk.2 hp.2 ht.2⟩

theorem four_bad (t : Double U V E F a b c d)
    (hx : x ∈ U) (hx0 : x ≠ 0) (hd : finrank K (crossed U V) = 4)
    (hb : x*b ∈ crossed U V) (hc : x*d ∈ crossed U V) : False := by
  obtain ⟨l,v,hl,hv,ha⟩ := full_pair h.two'
  have he := h.four_neutral t hd hx hx0 hb hc hl
  have hf := h.four_neutral t hd hx hx0 hb hc hv
  rw [neutral_symm] at he hf
  have hh := h.swap.neutral_inter (by rw [cross_comm];exact hd) hl.1 hv.1 ha hx hx0
  apply h.drop hx hx0 t.snd t.last t.right
  · rw [← hh]
    exact ⟨he.1,hf.1⟩
  rw [← hh]
  exact ⟨he.2,hf.2⟩

end Rigid

end

theorem Rigid.eliminate [Infinite K] (h : Rigid U V E F) : False := by
  obtain ⟨a,b,c,d,t⟩ := h.some_double
  obtain ⟨x,hx,hx0,hb,hc⟩ := h.locate t
  have hh : finrank K (crossed U V) = 3 ∨ finrank K (crossed U V) = 4 :=
    by have := h.uv;omega
  rcases hh with hd|hd
  · exact h.triple_bad t hx hx0 hd hb hc
  exact h.four_bad t hx hx0 hd hb hc

theorem Rigid.impossible (h : Rigid U V E F) : False :=
  (h.induce (extension K)).eliminate

/-- A single simultaneous zero forces a private word on at least one side. -/
theorem Frame.sole {U V E F : Space F₃ I} (h : Frame U V E F) (ht : (same U V).ncard = 1) :
    cost F (spots U) = 4 ∨ cost E (spots V) = 4 := by
  by_contra! hh
  have := h.one_private
  have := h.swap.one_private
  exact (h.rigid ht (by omega) (by omega)).impossible

/-- A hyperplane containing the neutral plane has only two new word directions.
    The missing three product tests cannot be supported on eight positions. -/
def Broad (U V E F : Space K I) : Prop :=
  ∀ A ≤ E, U ≤ A → finrank K A = 4 → ∀ t : Set I, t.ncard ≤ 8 →
    t.ncard ≤ cost (crossed A F ⊔ joint U V E F) t + 2

theorem two_complements (hu : U ≤ A) (hd : finrank K A = 4) (ht : finrank K U = 2) :
    ∃ B : Space K I, finrank K B ≤ 2 ∧ U ⊔ B = A := by
  obtain ⟨x,hx,hx'⟩ := outside (A := A) (B := U) (by omega)
  obtain ⟨y,hy,hy'⟩ := outside (A := A) (B := U ⊔ K ∙ x) (by rw [dim_extend hx'];omega)
  refine ⟨K ∙ x ⊔ K ∙ y,(dim_join _ _).trans
    (Nat.add_le_add (dim_line_le x) (dim_line_le y)),?_⟩
  rw [← sup_assoc]
  exact Submodule.eq_of_le_of_finrank_eq (sup_le (sup_le hu
    ((span_singleton_le_iff_mem _ _).mpr hx)) ((span_singleton_le_iff_mem _ _).mpr hy))
    (by rw [dim_extend hy',dim_extend hx',ht,hd])

section

variable {a b c : I → M F₃} {P Q L : Lines F₃} {X Y Z : M F₃}
    {H G : Family F₃} {d e : Set I} {A : Space F₃ s}

namespace Stage

variable (h : Stage a b c P Q s d e)
include h

theorem hyperplane (ha : A ≤ cRead a s P) (hu : cRead a s (normal Q) ≤ A)
    (hd : finrank F₃ A = 4) :
    ∃ L : Lines F₃, finrank F₃ L = 2 ∧
      crossed A (rRead c s Q) ⊔ joint (cRead a s (normal Q)) (rRead c s (normal P))
        (cRead a s P) (rRead c s Q) ≤ (byRows L).comap (synth b s) := by
  obtain ⟨B,hB,hA⟩ := two_complements hu hd h.frame.two
  obtain ⟨L,hL,hL'⟩ := Output.projected h.toSkew B hB
  have hn := (Output.neutral h.toSkew).trans
    (show (synth b s).ker ≤ (byRows L).comap (synth b s) from fun _ hx =>
      Submodule.mem_comap.mpr ((LinearMap.mem_ker.mp hx).symm ▸ zero_mem _))
  refine ⟨L,hL,sup_le (cross_le.mpr ?_) hn⟩
  rintro x hx _ ⟨Z,hz,rfl⟩
  obtain ⟨u,hu',z,hz',rfl⟩ := mem_sup.mp (hA.ge hx)
  rw [add_mul]
  refine add_mem (hn (mem_sup_left (crossing hu' ⟨Z,hz,rfl⟩))) ?_
  obtain ⟨X,hX,rfl⟩ := ha (hA.le (mem_sup_right hz'))
  rw [mem_comap,mul_comm,h.toSkew.product hX hz]
  exact hL' _ hX hz' _ hz

theorem broad
    (hk : finrank F₃ (joint (cRead a s (normal Q)) (rRead c s (normal P))
      (cRead a s P) (rRead c s Q)) = 7) :
    Broad (cRead a s (normal Q)) (rRead c s (normal P)) (cRead a s P) (rRead c s Q) := by
  intro A ha hu hd t ht
  by_contra! hsmall
  let R := crossed A (rRead c s Q) ⊔ joint (cRead a s (normal Q)) (rRead c s (normal P))
    (cRead a s P) (rRead c s Q)
  obtain ⟨L,hL,hR⟩ := h.hyperplane ha hu hd
  have he := h.engine.lower_left hu ha
  rw [hk,hd] at he
  have hh : tᶜ.ncard ≤ finrank F₃ (R ⊓ (retain F₃ t).ker : Space F₃ s) := by
    have := cost_pay R t
    have := ncard_parts t
    have := h.frame.size
    unfold R at *
    omega
  have hm : hull b (Subtype.val '' (tᶜ : Set s)) ≤ byRows L := by
    apply hull_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have he : spots (R ⊓ (retain F₃ t).ker) ⊆ tᶜ := by
      rintro j ⟨x,hx,hx'⟩ htj
      exact hx' (Splice.discard.mp hx.2 _ htj)
    have hh' := hR (single_space he hh hi).1
    rw [← single_sum b s i]
    exact hh'
  have := h.caps.physical h.formula.cycle hL hm
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at this
  have := ncard_parts t
  have := h.frame.size
  omega

end Stage

end

theorem cost_cross_bound (A B : Space K I) (s : Set I) :
    cost (crossed A B) s ≤ cost A s * cost B s := by
  rw [cost,retained_product]
  exact cross_bound _ _

theorem cost_replaced (A : Space K I) (h : B ≤ C) (ht : cost C t ≤ cost B t) :
    cost (crossed A C) t = cost (crossed A B) t := by
  unfold cost at *
  rw [retained_product,retained_product,Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono h) ht]

theorem cost_void (A B : Space K I) (ht : t ⊆ absent A) :
    cost (crossed A B) t = 0 :=
  cost_zero fun _ hi hj => ht hi (hit_cross hj)

theorem cost_compressed (h : cost A t ≤ 1) (B : Space K I) :
    cost (crossed A B) t ≤ cost B t :=
  (cost_cross_bound _ _ _).trans ((Nat.mul_le_mul_right _ h).trans (one_mul _).le)

theorem annihilating_word (hd : finrank K U = 2) (ht : cost U t ≤ 1) :
    ∃ x ∈ U, x ≠ 0 ∧ t ⊆ zeros x := by
  obtain ⟨x,hx,hx0,hh⟩ := short_word (A := U) (t := t) (by omega)
  exact ⟨x,hx,hx0,fun _ hi he => hh he hi⟩

theorem hit_band (hd : finrank K U = 2) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart K x y) (hi : i ∈ band U x) : y i ≠ 0 := by
  intro hi'
  obtain ⟨w,hw,hw'⟩ := hi.1
  obtain ⟨a,b,rfl⟩ := ha.expand hd hx hy hw
  exact hw' (by simp [not_not.mp hi.2,hi'])

theorem different_bands (hd : finrank K U = 2) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart K x y) (hi : i ∈ t) (hj : j ∈ t)
    (hix : i ∈ band U x) (hjy : j ∈ band U y) : 2 ≤ cost U t := by
  by_contra! hh
  obtain ⟨z,hz,hz0,hz'⟩ := annihilating_word hd (t := t) (by omega)
  obtain ⟨a,b,rfl⟩ := ha.expand hd hx hy hz
  have h₁ := miss_zero.mp (hz' hi)
  have h₂ := miss_zero.mp (hz' hj)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,not_not.mp hix.2,not_not.mp hjy.2,
    mul_zero,zero_add,add_zero] at h₁ h₂
  exact hz0 (by rw [(mul_eq_zero.mp h₁).resolve_right (hit_band hd hx hy ha hix),
    (mul_eq_zero.mp h₂).resolve_right (hit_band hd hy hx ha.symm hjy),zero_smul,zero_smul,zero_add])

namespace Engine

variable (h : Engine U V E F)
include h

theorem joint_band (hx : x ∈ U) (hx0 : x ≠ 0) :
    cost (joint U V E F) (band U x) + finrank K (crossed U F) ≤
      finrank K (joint U V E F) + cost F (band U x) :=
  (cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) _).trans
    (Nat.add_le_add_left (cost_compressed (one_band h.two hx hx0) F) _)

omit h in
theorem two_rooms (ht : 2 ≤ cost U (absent V)) (hz : ∀ i, Hit F i) :
    finrank K (crossed E V) + 2 ≤ finrank K (joint U V E F) := by
  have he := cost_gap (show crossed E V ≤ joint U V E F from le_sup_right) (absent V)
  rw [cross_comm E V,cost_void _ _ (Set.Subset.refl _),cross_comm V E] at he
  have := cost_mono (show crossed U F ≤ joint U V E F from le_sup_left) (absent V)
  have := cost_increase U (show absent V ⊆ spots F from fun i _ => hz i)
  omega

end Engine

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

structure Locked (U V E F : Space F₃ I) : Prop extends Frame U V E F where
  fee : cost F (spots U) = 4
  short : finrank F₃ (crossed U F) = 5

namespace Locked

variable (h : Locked U V E F)
include h

theorem limits : 3 ≤ (absent U).ncard ∧ (absent U).ncard ≤ 4 :=
  ⟨(h.alt_private h.fee.le).2,h.face.few⟩

theorem price (hx : x ∈ U) (hx0 : x ≠ 0) : cost F (band U x) ≤ 2 := by
  have := h.band_upper hx hx0
  rw [h.fee,h.short] at this
  omega

theorem many (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 3 ≤ (band U x).ncard) :
    cost F (band U x) = 2 ∧ cost F (supp x) = 3 ∧ (supp x).ncard = 8 ∧
      (band U x).ncard + (absent U).ncard = 8 :=
  h.equality_band hx hx0 h.fee.le h.short.le (by
    by_contra! hh
    have := h.back.small (band U x) (by omega)
    omega)

theorem low (hx : x ∈ U) (hx0 : x ≠ 0) (hg : (band U x).ncard ≤ 2) :
    cost F (band U x) ≤ 1 := by
  by_contra! hh
  have := h.equality_band hx hx0 h.fee.le h.short.le hh
  have := h.face.few
  omega

theorem band_word (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 3 ≤ (band U x).ncard) :
    ∃ y ∈ F, supp y ⊆ zeros x ∧ band U x ⊆ supp y :=
  h.spare hx hx0 h.fee.le h.short.le (h.many hx hx0 hg).1.ge

omit [Fintype I] h in
theorem private_support (x : I → F₃) :
    spots (F ⊓ (retain F₃ (supp x)).ker) ⊆ zeros x := by
  rintro i ⟨z,hz,hz'⟩ hi
  exact hz' (Splice.discard.mp hz.2 _ hi)

end Locked

/-- If the restrictions of F to the active sites and to a word cost four
and three dimensions, the tests in F killing the word form a plane.
Exactly one dimension of the plane is seen on the remaining band.
This is the same estimate whether the crossed space has size five or six. -/
theorem Frame.band_private (h : Frame U V E F) (hx : x ∈ U) (hx0 : x ≠ 0)
    (hf : cost F (spots U) = 4) (hc : cost F (supp x) = 3) :
    7 ≤ cost E (band U x) + (absent U).ncard := by
  let B := F ⊓ (retain F₃ (supp x)).ker
  have hs : spots B ⊆ zeros x := Locked.private_support _
  have hb : finrank F₃ B = 2 := by
    have := cost_pay F (supp x)
    have := h.five'
    unfold B
    omega
  have hv : Disjoint B V := by
    rw [Submodule.disjoint_def]
    intro y hy hy'
    by_contra hy0
    apply h.clean _ hx hx0 _ hy' hy0
    funext i
    by_cases h : y i = 0
    · exact mul_eq_zero_of_right _ h
    exact mul_eq_zero_of_left (miss_zero.mp (hs ⟨_,hy,h⟩)) _
  have hy : cost B (band U x) = 1 := by
    have he : B ⊓ (retain F₃ (band U x)).ker = F ⊓ (retain F₃ (spots U)).ker := by
      refine le_antisymm ?_ ?_
      · rintro y ⟨hy,hk⟩
        refine ⟨hy.1,Splice.discard.mpr ?_⟩
        intro i hi
        by_cases hh : i ∈ supp x
        · exact Splice.discard.mp hy.2 _ hh
        exact Splice.discard.mp hk _ ⟨hi,hh⟩
      rintro _ ⟨hz,he⟩
      exact ⟨⟨hz,Splice.discard.mpr fun _ hi => Splice.discard.mp he _ (supp_sub hx hi)⟩,
        Splice.discard.mpr fun _ hi => Splice.discard.mp he _ hi.1⟩
    have hh := cost_pay B (band U x)
    rw [he,hb] at hh
    have := cost_pay F (spots U)
    have := h.five'
    omega
  have hm := h.big_plane (show B ≤ F from inf_le_left) hv
  have hu := (cost_increase B (show band U x ⊆ spots U from Set.sdiff_subset)).trans (cost_bound _ _)
  rw [cross_comm B U] at hu
  have ht := cost_clear_on (A := crossed B E) (s := zeros x) (by
    rw [cross_sites]
    exact Set.inter_subset_left.trans hs)
  rw [zeros_as_union hx] at ht
  have := cost_compressed hy.le E
  have := cost_split (crossed B E) (absent U) (band U x)
  have := cost_le (crossed B E) (absent U)
  rw [cross_comm E B] at hm
  omega

namespace Locked

variable (h : Locked U V E F)
include h

theorem private_rank (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 3 ≤ (band U x).ncard) :
    7 ≤ cost E (band U x) + (absent U).ncard :=
  h.band_private hx hx0 h.fee ((h.many hx hx0 hg).2.1)

theorem big_axis (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 5 ≤ (band U x).ncard) :
    cost V (band U x) ≤ 1 := by
  by_contra! hh
  have he := h.lower (band U x)
  have hl := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (band U x)
  rw [cost_replaced E h.right ((h.price hx hx0).trans hh)] at he
  have := h.joint_band hx hx0
  have := h.price hx hx0
  have := h.short
  omega

end Locked

namespace Frame

variable (h : Frame U V E F)
include h

theorem band_limit (hx : x ∈ U) (hx0 : x ≠ 0) (ht : (same U V).ncard ≤ 2) :
    cost F (band U x) ≤ 3 := by
  by_cases hc : 5 ≤ cost F (spots U)
  · have := h.band_upper hx hx0
    have := h.seven_left
    omega
  have hh := h.alt_private (by omega)
  have := h.big_partner hx hx0 (by omega)
  have := h.one_private
  omega

theorem price_limit (ht : t ⊆ spots U) (he : cost U t ≤ 1) :
    cost F t + cost F (spots U) ≤ finrank F₃ (crossed U F) + 1 := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two he
  have hh : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  exact (Nat.add_le_add_right (subcost _ hh) _).trans (h.band_upper hx hx0)

theorem line_limit (ht : t ⊆ spots U) (he : cost U t ≤ 1) (hs : (same U V).ncard ≤ 2) :
    cost F t ≤ 3 := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two he
  have hh : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  exact (subcost _ hh).trans (h.band_limit hx hx0 hs)

theorem line_size (ht : t ⊆ spots U) (he : cost U t ≤ 1) :
    t.ncard + (absent U).ncard ≤ 8 := by
  obtain ⟨x,hx,hx0,hx'⟩ := annihilating_word h.two he
  have hh : t ⊆ band U x := fun _ hi => ⟨ht hi,hx' hi⟩
  have := Set.ncard_mono hh
  have := band_card hx
  have := zeros_card x
  have := (h.face.weight x hx hx0).1
  have := h.size
  omega

end Frame

namespace Locked

variable (h : Locked U V E F)
include h

theorem two_fives (hf : (absent U).ncard = 3) :
    ∃ x ∈ U, ∃ y ∈ U, Apart F₃ x y ∧
      5 ≤ (band U x).ncard ∧ 5 ≤ (band U y).ncard := by
  obtain ⟨q⟩ := quartet h.two
  have hh (i : Fin 4) : (q.set i).ncard ≤ 2 ∨ (q.set i).ncard = 5 := by
    by_cases hn : (q.set i).ncard ≤ 2
    · exact Or.inl hn
    have hm := (h.many (q.mem i) (q.nz i) (by exact Nat.lt_of_not_ge hn)).2.2.2
    exact Or.inr (by unfold Quartet.set;omega)
  suffices he : ∃ i j : Fin 4, i ≠ j ∧ 5 ≤ (q.set i).ncard ∧ 5 ≤ (q.set j).ncard by
    obtain ⟨i,j,hij,hi,hj⟩ := he
    exact ⟨_,q.mem i,_,q.mem j,q.apart _ _ hij,hi,hj⟩
  have ht := q.total
  have := seats_card U
  have := h.size
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  by_contra! hn
  have := hn 0 1 (by decide)
  have := hn 0 2 (by decide)
  have := hn 0 3 (by decide)
  have := hn 1 2 (by decide)
  have := hn 1 3 (by decide)
  have := hn 2 3 (by decide)
  omega

theorem off_cost (hx : x ∈ U) (hx0 : x ≠ 0) (hg : 5 ≤ (band U x).ncard)
    (ht : (same U V).ncard ≤ 2) (hf : (absent U).ncard = 3) :
    1 ≤ (band U x ∩ absent V).ncard ∧
    7 ≤ finrank F₃ (crossed E V) + (band U x ∩ absent V).ncard := by
  have he := h.big_axis hx hx0 hg
  have hh := h.private_rank hx hx0 (by omega)
  have hc := (subcost V (Set.inter_subset_left (s := band U x) (t := spots V))).trans he
  have hm := h.swap.line_limit Set.inter_subset_right hc
    (by rw [same,Set.inter_comm];exact ht)
  have hp := h.swap.price_limit Set.inter_subset_right hc
  rw [cross_comm V E] at hp
  have := h.swap.one_private
  have hk := cost_split E (band U x ∩ spots V) (band U x ∩ absent V)
  rw [← Set.inter_union_distrib_left,absent,Set.union_compl_self,Set.inter_univ] at hk
  have := cost_le E (band U x ∩ absent V)
  unfold absent at *
  omega

end Locked

theorem Locked.four (h : Locked U V E F) (ht : (same U V).ncard ≤ 2) :
    (absent U).ncard = 4 := by
  by_contra hn
  have hf : (absent U).ncard = 3 := by have := h.limits;omega
  obtain ⟨x,hx,y,hy,ha,h₁,h₂⟩ := h.two_fives hf
  obtain ⟨hx',hk⟩ := h.off_cost hx ha.1 h₁ ht hf
  obtain ⟨hy',hl⟩ := h.off_cost hy ha.ne h₂ ht hf
  obtain ⟨i,hi,hi'⟩ := Set.nonempty_of_ncard_ne_zero
    (show (band U x ∩ absent V).ncard ≠ 0 by omega)
  obtain ⟨j,hj,hj'⟩ := Set.nonempty_of_ncard_ne_zero
    (show (band U y ∩ absent V).ncard ≠ 0 by omega)
  have := Engine.two_rooms (E := E) (different_bands h.two hx hy ha hi' hj' hi hj) h.back.full
  have := h.seven
  have hd : Disjoint (band U x ∩ absent V) (band U y ∩ absent V) :=
    Set.disjoint_left.mpr fun _ hi hj => hj.1.2 (hit_band h.two hx hy ha hi.1)
  have hh : (band U x ∩ absent V) ∪ (band U y ∩ absent V) ⊆ gap V U :=
    Set.union_subset (fun _ hi => ⟨hi.2,hi.1.1⟩) (fun _ hi => ⟨hi.2,hi.1.1⟩)
  have hm := Set.ncard_mono hh
  rw [Set.ncard_union_eq hd] at hm
  have := gap_card V U
  have := h.back.few
  have he := h.common.ncard_pos
  rw [same,Set.inter_comm] at he
  unfold same at *
  omega

end

abbrev localWords (A : Space K I) (s : Set I) := A.map (retain K s)
abbrev mute (A : Space K I) (s : Set I) := A ⊓ (retain K s).ker

omit [Fintype I] in
theorem muted (hx : x ∈ mute A t) (hi : i ∈ t) : x i = 0 := Splice.discard.mp hx.2 _ hi

theorem cost_by
    (hh : ∀ y ∈ A, ∃ r : K, ∀ i ∈ t, y i = r*x i) : cost A t ≤ 1 :=
  (cost_pull (B := K ∙ x) fun _ hy => by
    obtain ⟨r,hr⟩ := hh _ hy
    exact ⟨_,smul_mem _ r (mem_span_singleton_self _),hr⟩).trans (dim_line_le _)

theorem one_support (hh : cost A t ≤ 1) (hx : x ∈ A) (hi : i ∈ t) (hi' : x i ≠ 0)
    (hj : j ∈ t) (hj' : Hit A j) : x j ≠ 0 := by
  obtain ⟨y,hy,hy'⟩ := hj'
  obtain ⟨r,hr⟩ := cost_one hh hx hi hi' hy
  exact right_ne_zero_of_mul (by rw [← hr j hj];exact hy')

theorem one_split (hh : cost A t ≤ 1) (hx : x ∈ A) (ht : t ⊆ spots A) :
    t ⊆ supp x ∨ t ⊆ zeros x := by
  by_cases hn : t ⊆ zeros x
  · exact Or.inr hn
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
  exact Or.inl (fun _ hj => one_support hh hx hi (not_not.mp hi') hj (ht hj))

theorem line_restrict (h : cost A t ≤ 1) (hx : x ∈ A) (hy : y ∈ A)
    (ht : t ⊆ supp x) : ∃ r : K, ∀ i ∈ t, y i = r*x i := by
  rcases t.eq_empty_or_nonempty with ht'|⟨i,hi⟩
  · exact ⟨0,by simp [ht']⟩
  exact cost_one h hx hi (ht hi) hy

theorem line_cover (hx : x ∈ A) (hk : cost A t ≤ 1) (hl : t ⊆ supp x)
    (hh : ∀ y ∈ B, y*x ∈ S) : localWords (crossed B A) t ≤ localWords S t := by
  rw [localWords,localWords,map_le_iff_le_comap,cross_le]
  intro y hy z hz
  obtain ⟨r,hr⟩ := line_restrict hk hx hz hl
  refine ⟨_,smul_mem S r (hh _ hy),retained ?_⟩
  intro i hi
  rw [Pi.smul_apply,Pi.mul_apply,Pi.mul_apply,hr i hi,smul_eq_mul,mul_left_comm]

theorem cost_tariff (ha : A ≤ E) (hu : U ≤ A) (hv : V ≤ F) (t : Set I) :
    cost (crossed A F ⊔ joint U V E F) t ≤
      cost (crossed A F) t + (finrank K E - finrank K A) * cost V t := by
  have hh := grow_left (Submodule.map_mono (f := retain K t) ha)
    (show (⊥ : Space K I) ≤ localWords V t from bot_le) (by
      refine cross_le.mpr ?_
      intro _ _ _ hy
      rw [(mem_bot _).mp hy,mul_zero]
      exact zero_mem _)
    (cross_mono (le_refl _) (Submodule.map_mono (f := retain K t) hv))
  rw [finrank_bot,Nat.sub_zero] at hh
  have he : cost E t - cost A t ≤ finrank K E - finrank K A := by have := cost_gap ha t;omega
  have h' : crossed A F ⊔ joint U V E F = crossed E V ⊔ crossed A F :=
    le_antisymm (sup_le le_sup_right (sup_le ((cross_mono hu le_rfl).trans le_sup_right)
      le_sup_left)) (sup_le (le_sup_right.trans le_sup_right) le_sup_left)
  rw [h',cost,cost,Submodule.map_sup,retained_product,retained_product]
  exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)

/-- Two occurrences of a single projective column of F. -/
structure Duo (F : Space K I) (t : Set I) : Prop where
  size : t.ncard = 2
  cost : cost F t ≤ 1

omit [Fintype I] in
theorem Duo.some (h : Duo F t) : t.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by rw [h.size];decide)

theorem Duo.split (h : Duo F t) (hf : ∀ i, Hit F i) (hx : x ∈ F) :
    t ⊆ supp x ∨ t ⊆ zeros x := one_split h.cost hx (fun i _ => hf i)

theorem Duo.gone (h : Duo F t) (hf : ∀ i, Hit F i) (hv : V ≤ F)
    (hi : i ∈ t) (hi' : i ∈ absent V) : t ⊆ absent V := by
  rintro j hj ⟨x,hx,hx'⟩
  exact hi' ⟨_,hx,one_support h.cost (hv hx) hj hx' hi (hf i)⟩

theorem collinear_cost (hc : cost F t ≤ 2) (hx : x ∈ F) (hy : y ∈ F)
    (ht : t ⊆ supp x) (ht' : t.Nonempty)
    (hn : ¬∃ r : K, ∀ i ∈ t, y i = r*x i) {r : K} (hs : s ⊆ t)
    (he : ∀ i ∈ s, y i = r*x i) : cost F s ≤ 1 := by
  obtain ⟨i,hi⟩ := ht'
  refine cost_by (x := x) ?_
  intro z hz
  obtain ⟨a,b,hh⟩ := cost_two hc hx hy hi (ht hi) hn hz
  refine ⟨a+b*r,fun j hj => ?_⟩
  rw [hh _ (hs hj),he _ hj,add_mul,mul_assoc]

theorem not_line (hc : 2 ≤ cost F t) {x : I → K} :
    ∃ y ∈ F, ¬∃ r : K, ∀ i ∈ t, y i = r*x i := by
  by_contra! hh
  have he := cost_by (A := F) (x := x) (t := t) hh
  omega

section

variable {F : Space F₃ I} {x y : I → F₃}

theorem four_match (hc : cost F t = 2) (ht : t.ncard = 4) (hx : x ∈ F)
    (ht' : t ⊆ supp x) : ∃ r ⊆ t, Duo F r := by
  obtain ⟨y,hy,hn⟩ := not_line (x := x) hc.ge
  let f : I → F₃ := fun i => y i / x i
  have hh : ¬ Set.InjOn f t := by
    intro hi
    have := Set.ncard_mono (Set.subset_univ (f '' t))
    rw [hi.ncard_image,ht,Set.ncard_univ,Nat.card_eq_fintype_card,ZMod.card] at this
    omega
  unfold Set.InjOn at hh
  push Not at hh
  obtain ⟨i,hi,j,hj,he,hij⟩ := hh
  have hs : ({i,j} : Set I) ⊆ t := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
  refine ⟨{i,j},hs,Set.ncard_pair hij,
    collinear_cost hc.le hx hy ht' ⟨_,hi⟩ hn (r := f i) hs ?_⟩
  intro k hk
  have hf : f k = f i := by
    rcases (by simpa using hk : k = i ∨ k = j) with rfl|rfl
    · rfl
    exact he.symm
  rw [← hf]
  exact (div_mul_cancel₀ _ (ht' (hs hk))).symm

theorem two_duos (hsmall : ∀ t, cost F t ≤ 1 → t.ncard ≤ 2)
    (hc : cost F t ≤ 2) (ht : t.ncard = 4) (hx : x ∈ F) (hy : y ∈ F)
    (ht' : t ⊆ supp x) (ht'' : t ⊆ supp y)
    (hn : ¬∃ r : F₃, ∀ i ∈ t, y i = r*x i) :
    ∃ r s, r ∪ s = t ∧ Disjoint r s ∧ Duo F r ∧ Duo F s := by
  let R := {i ∈ t | y i = x i}
  let S := t \ R
  have he : R ∪ S = t := Set.union_sdiff_self.trans (Set.union_eq_self_of_subset_left (show R ⊆ t from fun _ hi => hi.1))
  have hd : Disjoint R S := Set.disjoint_left.mpr fun _ hi hj => hj.2 hi
  have ht0 := Set.nonempty_of_ncard_ne_zero (show t.ncard ≠ 0 by omega)
  have hr := collinear_cost hc hx hy ht' ht0 hn (r := 1)
    (show R ⊆ t from fun _ hi => hi.1) (fun _ hi => by rw [one_mul];exact hi.2)
  have hs := collinear_cost hc hx hy ht' ht0 hn (r := -1)
    (show S ⊆ t from Set.sdiff_subset) (fun i hi =>
      (show ∀ x y : F₃, x ≠ 0 → y ≠ 0 → y ≠ x → y = -1*x by decide)
        _ _ (ht' hi.1) (ht'' hi.1) (fun hn => hi.2 ⟨hi.1,hn⟩))
  have hi := Set.ncard_union_eq hd
  rw [he] at hi
  have := hsmall _ hr
  have := hsmall _ hs
  exact ⟨_,_,he,hd,⟨by omega,hr⟩,by omega,hs⟩

end

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

/-- A nonempty band of size at least two. -/
structure Lane (U : Space F₃ I) (x : I → F₃) : Prop where
  mem : x ∈ U
  ne : x ≠ 0
  many : 2 ≤ (band U x).ncard

structure Trio (U : Space F₃ I) (x y z : I → F₃) : Prop where
  fst : Lane U x
  snd : Lane U y
  last : Lane U z
  left : Apart F₃ x y
  right : Apart F₃ x z
  tail : Apart F₃ y z

theorem Lane.upper (h : Frame U V E F) (hf : (absent U).ncard = 4) (hx : Lane U x) :
    (band U x).ncard ≤ 4 := by
  have := h.line_size (t := band U x) Set.sdiff_subset (one_band h.two hx.mem hx.ne)
  omega

theorem Lane.duo (h : Locked U V E F) (hf : (absent U).ncard = 4) (hx : Lane U x) :
    ∃ t ⊆ band U x, Duo F t := by
  by_cases hh : (band U x).ncard ≤ 2
  · exact ⟨_,Set.Subset.refl _,le_antisymm hh hx.many,h.low hx.mem hx.ne hh⟩
  have hm := h.many hx.mem hx.ne (by omega)
  obtain ⟨y,hy,_,hy'⟩ := h.band_word hx.mem hx.ne (by omega)
  exact four_match hm.1 (by omega) hy hy'

theorem band_disjoint (hd : finrank F₃ U = 2) (hx : x ∈ U) (hy : y ∈ U)
    (ha : Apart F₃ x y) : Disjoint (band U x) (band U y) :=
  Set.disjoint_left.mpr fun _ hi hj => hj.2 (hit_band hd hx hy ha hi)

omit [Fintype I] in
theorem Lane.apart (hx : Lane U x) (_hy : Lane U y)
    (hi : i ∈ band U x) (hj : i ∉ band U y) : Apart F₃ x y := by
  refine ⟨hx.ne,fun hh => ?_⟩
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hh
  exact hj ⟨hi.1,not_not.mpr (by rw [Pi.smul_apply,not_not.mp hi.2,smul_zero])⟩

omit [Fintype I] in
theorem Trio.swap (h : Trio U x y z) : Trio U y x z :=
  ⟨h.snd,h.fst,h.last,h.left.symm,h.tail,h.right⟩

omit [Fintype I] in
theorem Trio.cycle (h : Trio U x y z) : Trio U y z x :=
  ⟨h.snd,h.last,h.fst,h.tail,h.left.symm,h.right.symm⟩

def Filled (U : Space F₃ I) (x y z : I → F₃) :=
  (band U x).ncard = 4 ∧ (band U y).ncard = 4 ∧ (band U z).ncard = 4 ∧
  band U x ∪ band U y ∪ band U z = spots U

omit [Fintype I] in
theorem Filled.cycle (h : Filled U x y z) : Filled U y z x :=
  ⟨h.2.1,h.2.2.1,h.1,by rw [Set.union_comm _ (band U x),← Set.union_assoc];exact h.2.2.2⟩

namespace Locked

variable (h : Locked U V E F) (hf : (absent U).ncard = 4)
include h hf

theorem pattern (hx : x ∈ U) (hx0 : x ≠ 0) :
    (band U x).ncard ≤ 2 ∨ (band U x).ncard = 4 := by
  by_cases hn : (band U x).ncard ≤ 2
  · exact Or.inl hn
  have := h.many hx hx0 (by omega)
  exact Or.inr (by omega)

theorem at_lane (hi : i ∈ spots U) : ∃ x, Lane U x ∧ i ∈ band U x := by
  obtain ⟨q⟩ := quartet h.two
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp (q.cover.ge hi)
  refine ⟨_,⟨q.mem g,q.nz g,?_⟩,hg⟩
  have hh (g) : (q.set g).ncard ≤ 2 ∨ (q.set g).ncard = 4 := h.pattern hf (q.mem g) (q.nz g)
  have := hh 0
  have := hh 1
  have := hh 2
  have := hh 3
  have hne : (q.set g).Nonempty := ⟨_,hg⟩
  have he := hne.ncard_pos
  have := q.total
  have := h.size
  have := seats_card U
  change 2 ≤ (q.set g).ncard
  rcases (show ∀ g : Fin 4, g=0 ∨ g=1 ∨ g=2 ∨ g=3 by decide) g with rfl|rfl|rfl|rfl <;> omega

theorem length_X : (spots U).ncard = 12 := by
  have := h.size
  have := seats_card U
  omega

theorem beyond (ht : t.ncard < 12) : ∃ x i, Lane U x ∧ i ∈ band U x ∧ i ∉ t := by
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp
    (show ¬ spots U ⊆ t from fun hn => by have := Set.ncard_mono hn;have := h.length_X hf;omega)
  obtain ⟨x,hx,hx'⟩ := h.at_lane hf hi
  exact ⟨x,i,hx,hx',hi'⟩

theorem trio : ∃ x y z, Trio U x y z := by
  obtain ⟨x,_,hx,_⟩ := h.beyond hf (t := ∅) (by simp)
  have := hx.upper h.toFrame hf
  obtain ⟨y,_,hy,hy',hi⟩ := h.beyond hf (t := band U x) (by omega)
  have := hy.upper h.toFrame hf
  obtain ⟨z,_,hz,hz',hj⟩ := h.beyond hf (t := band U x ∪ band U y)
    (by have := Set.ncard_union_le (band U x) (band U y);omega)
  exact ⟨x,y,z,hx,hy,hz,(hy.apart hx hy' hi).symm,
    (hz.apart hx hz' (fun hn => hj (Or.inl hn))).symm,
    (hz.apart hy hz' (fun hn => hj (Or.inr hn))).symm⟩

theorem filled (ht : Trio U x y z)
    (hn : ∀ w, Lane U w → Apart F₃ x w → Apart F₃ y w → Apart F₃ z w → False) :
    Filled U x y z := by
  have he : band U x ∪ band U y ∪ band U z = spots U := by
    refine Set.Subset.antisymm
      (Set.union_subset (Set.union_subset Set.sdiff_subset Set.sdiff_subset) Set.sdiff_subset) ?_
    intro i hi
    obtain ⟨w,hw,hw'⟩ := h.at_lane hf hi
    by_contra hk
    exact hn w hw (hw.apart ht.fst hw' (fun hn => hk (Or.inl (Or.inl hn)))).symm
      (hw.apart ht.snd hw' (fun hn => hk (Or.inl (Or.inr hn)))).symm
      (hw.apart ht.last hw' (fun hn => hk (Or.inr hn))).symm
  have hh := Set.ncard_union_le (band U x ∪ band U y) (band U z)
  rw [he,h.length_X hf] at hh
  have := Set.ncard_union_le (band U x) (band U y)
  have := ht.fst.upper h.toFrame hf
  have := ht.snd.upper h.toFrame hf
  have := ht.last.upper h.toFrame hf
  exact ⟨by omega,by omega,by omega,he⟩

omit hf in
theorem private_full (ht : Trio U x y z) (hs : Filled U x y z)
    (hu : u ∈ F) (hu' : u ∈ (retain F₃ (band U x)).ker) {i j : I}
    (hi : i ∈ band U y) (hj : j ∈ band U z) (hi' : u i = 0) (hj' : u j = 0) :
    u ∈ (retain F₃ (spots U)).ker := by
  have hxy := band_disjoint h.two ht.fst.mem ht.snd.mem ht.left
  have hxz := band_disjoint h.two ht.fst.mem ht.last.mem ht.right
  have hyz := band_disjoint h.two ht.snd.mem ht.last.mem ht.tail
  obtain ⟨v,hv,hv',hv''⟩ := h.band_word ht.snd.mem ht.snd.ne (by rw [hs.2.1];decide)
  obtain ⟨w,hw,hw',hw''⟩ := h.band_word ht.last.mem ht.last.ne (by rw [hs.2.2.1];decide)
  have hm : mute F (spots U) ≤ mute F (band U x) ⊓ silent i ⊓ silent j := by
    intro f hf
    exact ⟨⟨⟨hf.1,Splice.discard.mpr fun _ hk => Splice.discard.mp hf.2 _ hk.1⟩,Splice.discard.mp hf.2 _ hi.1⟩,Splice.discard.mp hf.2 _ hj.1⟩
  have hg (x y : I → F₃) (hy : y ∈ U) (t : I → F₃) (h : supp t ⊆ zeros y)
      (hd : Disjoint (band U x) (band U y)) (i) (hi : i ∈ band U x) : t i = 0 := by
    by_contra hn
    rw [zeros_as_union hy] at h
    exact (h hn).elim (fun h => h hi.1) (fun h => Set.disjoint_left.mp hd hi h)
  have hp : Pair (mute F (band U x)) i j :=
    ⟨⟨v,⟨hv,Splice.discard.mpr (hg x y ht.snd.mem v hv' hxy)⟩,hv'' hi⟩,
      w,⟨⟨hw,Splice.discard.mpr (hg x z ht.last.mem w hw' hxz)⟩,
        hg y z ht.last.mem w hw' hyz i hi⟩,hw'' hj⟩
  have hl := hp.loss
  have he := (h.many ht.fst.mem ht.fst.ne (by rw [hs.1];decide)).1
  have := cost_pay F (band U x)
  have := cost_pay F (spots U)
  have := h.fee
  have heq := Submodule.eq_of_le_of_finrank_le hm (by unfold mute at *;omega)
  exact (heq.ge ⟨⟨⟨hu,hu'⟩,hi'⟩,hj'⟩).2

end Locked

theorem Locked.must_repeat (h : Locked U V E F) (ht : Trio U x y z) (hs : Filled U x y z)
    (hu : u ∈ V) (hu' : u ≠ 0) (hh : band U x ⊆ supp u) {i j : I}
    (hi : i ∈ band U y) (hj : j ∈ band U z) (hi' : u i = 0) (hj' : u j = 0) :
    ∃ r s, r ∪ s = band U x ∧ Disjoint r s ∧ Duo F r ∧ Duo F s := by
  obtain ⟨v,hv,hv',hv''⟩ := h.band_word ht.fst.mem ht.fst.ne (by rw [hs.1];decide)
  apply two_duos h.back.small (h.price ht.fst.mem ht.fst.ne) hs.1 hv (h.right hu) hv'' hh
  rintro ⟨r,hr⟩
  have hit := hit_band h.two ht.snd.mem ht.fst.mem ht.left.symm hi
  have hjt := hit_band h.two ht.last.mem ht.fst.mem ht.right.symm hj
  have hh := h.private_full ht hs (sub_mem (h.right hu) (smul_mem _ r hv))
    (Splice.discard.mpr fun k hk => sub_eq_zero.mpr (hr k hk)) hi hj
    (by rw [Pi.sub_apply,Pi.smul_apply,hi',show v i = 0 from by_contra fun hn => hv' hn hit,
      smul_zero,sub_self])
    (by rw [Pi.sub_apply,Pi.smul_apply,hj',show v j = 0 from by_contra fun hn => hv' hn hjt,
      smul_zero,sub_self])
  exact h.clean _ ht.fst.mem ht.fst.ne _ hu hu' (by
    funext k
    by_cases hn : x k = 0
    · exact mul_eq_zero_of_left hn _
    have he := Splice.discard.mp hh _ (supp_sub ht.fst.mem hn)
    rw [Pi.sub_apply,Pi.smul_apply,show v k = 0 from by_contra fun hm => hv' hm hn,
      smul_zero,sub_zero] at he
    exact mul_eq_zero_of_right _ he)

end

/-- In both exceptional counts the increase from UF to S is all
    detected on positions where only the second plane is active. -/
structure OpenGap (U V E F : Space F₃ I) : Prop extends Locked U V E F where
  far : (absent U).ncard = 4
  tax : finrank F₃ (joint U V E F) ≤ 5 + cost E (gap U V)

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace OpenGap

variable (h : OpenGap U V E F)
include h

theorem charges :
    cost (joint U V E F) (gap U V) = cost E (gap U V) ∧
    cost (crossed E V) (gap U V) = cost E (gap U V) := by
  have hh := cost_gap (show crossed U F ≤ joint U V E F from le_sup_left) (gap U V)
  rw [h.short,cost_void U F (show gap U V ⊆ absent U from Set.inter_subset_left)] at hh
  have := cost_mono (show crossed E V ≤ joint U V E F from le_sup_right) (gap U V)
  have := cost_increase E (show gap U V ⊆ spots V from Set.inter_subset_right)
  have := h.tax
  omega

theorem kernel : mute (joint U V E F) (gap U V) = crossed U F := by
  symm
  have hl : crossed U F ≤ mute (joint U V E F) (gap U V) := by
    intro x hx
    refine ⟨mem_sup_left hx,Splice.discard.mpr ?_⟩
    exact fun _ hi => by_contra fun hn => hi.1 (hit_cross ⟨_,hx,hn⟩)
  apply Submodule.eq_of_le_of_finrank_le hl
  have := cost_pay (joint U V E F) (gap U V)
  have := h.charges.1
  have := h.tax
  have := h.short
  unfold mute
  omega

theorem deposit (hz : z ∈ V) (ht : ∀ i ∈ gap U V, i ∉ s → z i = 0)
    (hy : y ∈ mute E s) : y*z ∈ crossed U F := by
  rw [← h.kernel]
  refine ⟨mem_sup_right (crossing hy.1 hz),Splice.discard.mpr ?_⟩
  intro i hi
  by_cases hh : i ∈ s
  · exact mul_eq_zero_of_left (Splice.discard.mp hy.2 i hh) _
  exact mul_eq_zero_of_right _ (ht _ hi hh)

theorem local_cost (hz : z ∈ V) (ht : ∀ i ∈ gap U V, i ∉ s → z i = 0)
    (hf : cost F t ≤ 1) (he : t ⊆ supp z) :
    localWords (crossed (mute E s) F) t ≤ localWords (crossed U F) t :=
  line_cover (h.right hz) hf he (fun _ => h.deposit hz ht)

theorem match_gap (hz : z ∈ V) (ht : gap U V ⊆ zeros z)
    (hf : Duo F t) (hu : cost U t ≤ 1) (he : t.ncard ≤ cost (crossed E F) t) :
    t ⊆ zeros z := by
  rcases hf.split h.back.full (h.right hz) with hh|hh
  · have hm : cost (crossed E F) t ≤ cost (crossed U F) t := by
      refine finrank_mono (line_cover (h.right hz) hf.cost hh ?_)
      intro y hy
      rw [← h.kernel]
      refine ⟨mem_sup_right (crossing hy hz),Splice.discard.mpr ?_⟩
      exact fun _ hi => mul_eq_zero_of_right _ (miss_zero.mp (ht hi))
    have := cost_compressed hu F
    have := hf.cost
    have := hf.size
    omega
  exact hh

end OpenGap

end

theorem pair_ncard (hs : s ⊆ t) (hr : r ⊆ t) (hd : Disjoint s r) :
    s.ncard + r.ncard ≤ t.ncard := by
  rw [← Set.ncard_union_eq hd]
  exact Set.ncard_mono (Set.union_subset hs hr)

theorem triple_ncard {w : Set I} (hs : s ⊆ t) (hr : r ⊆ t) (hw : w ⊆ t)
    (hd : Disjoint s r) (he : Disjoint s w) (hf : Disjoint r w) :
    s.ncard + r.ncard + w.ncard ≤ t.ncard := by
  rw [← Set.ncard_union_eq hd]
  exact pair_ncard (Set.union_subset hs hr) hw (Set.disjoint_union_left.mpr ⟨he,hf⟩)

structure Solo (U V E F : Space F₃ I) : Prop extends OpenGap U V E F where
  unit : (same U V).ncard = 1
  broad : Broad U V E F

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem solo (h : Frame U V E F) (hu : cost F (spots U) = 4) (ht : (same U V).ncard = 1)
    (hb : Broad U V E F) : Solo U V E F := by
  obtain ⟨h₁,h₂,h₃⟩ := h.sole_private hu.le ht
  have hh : Locked U V E F := ⟨h,hu,h₂⟩
  exact ⟨⟨hh,hh.four (by omega),by omega⟩,ht,hb⟩

namespace Solo

variable (h : Solo U V E F)
include h

theorem seven_eq : finrank F₃ (joint U V E F) = 7 := (h.sole_private h.fee.le h.unit).1

theorem expense : cost E (gap U V) = 2 := (h.sole_private h.fee.le h.unit).2.2

theorem size_gap : (gap U V).ncard = 3 := by
  have := gap_card U V
  have := h.unit
  have := h.far
  omega

theorem free : t.ncard ≤ cost (crossed E F) t := by
  have := h.lower t
  have := h.seven_eq
  omega

theorem axis (hz : z ∈ V) (hz0 : z ≠ 0) : (zeros z).ncard ≤ 8 := by
  have := h.size
  have := (h.back.weight z hz hz0).1
  have := zeros_card z
  omega

theorem one_matches (hz : z ∈ V) (ht : gap U V ⊆ zeros z)
    (hx : Lane U x) :
    2 ≤ (band U x ∩ zeros z).ncard := by
  obtain ⟨t,ht',hd⟩ := hx.duo h.toLocked h.far
  have he := h.match_gap hz ht hd ((subcost U ht').trans (one_band h.two hx.mem hx.ne)) h.free
  exact hd.size.ge.trans (Set.ncard_mono (Set.subset_inter ht' he))

theorem open_cost : cost V (gap U V) = 2 := by
  have := cost_bound V (gap U V)
  have := h.two'
  by_contra hn
  obtain ⟨v,hv,hv0,he⟩ := annihilating_word h.two' (t := gap U V) (by omega)
  obtain ⟨x,y,z,ht⟩ := h.trio h.far
  have hx := h.one_matches hv he ht.fst
  have hy := h.one_matches hv he ht.snd
  have hz := h.one_matches hv he ht.last
  have hm := triple_ncard (t := spots U ∩ zeros v)
    (show band U x ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (show band U y ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (show band U z ∩ zeros v ⊆ _ from Set.inter_subset_inter_left _ Set.sdiff_subset)
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.snd.mem ht.left))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.last.mem ht.right))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.snd.mem ht.last.mem ht.tail))
  have hk := pair_ncard he (show spots U ∩ zeros v ⊆ zeros v from Set.inter_subset_right)
    (Set.disjoint_left.mpr fun _ hi hj => hi.1 hj.1)
  have := h.size_gap
  have := h.axis hv hv0
  omega

end Solo

end

theorem cost_submod (A : Space K I) (s t : Set I) :
    cost A (s ∪ t) + cost A (s ∩ t) ≤ cost A s + cost A t := by
  have hh : mute A s ⊔ mute A t ≤ mute A (s ∩ t) := by
    refine sup_le ?_ ?_
    · exact fun _ hx => ⟨hx.1,Splice.discard.mpr fun _ hi => Splice.discard.mp hx.2 _ hi.1⟩
    exact fun _ hx => ⟨hx.1,Splice.discard.mpr fun _ hi => Splice.discard.mp hx.2 _ hi.2⟩
  have he : mute A s ⊓ mute A t ≤ mute A (s ∪ t) := fun _ hx =>
    ⟨hx.1.1,Splice.discard.mpr fun _ hi => hi.elim (Splice.discard.mp hx.1.2 _)
      (Splice.discard.mp hx.2.2 _)⟩
  have := finrank_mono hh
  have := finrank_mono he
  have := finrank_sup_add_finrank_inf_eq (mute A s) (mute A t)
  have := cost_pay A s
  have := cost_pay A t
  have := cost_pay A (s ∩ t)
  have := cost_pay A (s ∪ t)
  unfold mute at *
  omega

theorem cost_strict (A : Space K I) (hx : x ∈ A) (ht : ∀ i ∈ t, x i = 0)
    (hi : i ∈ s) (hi' : x i ≠ 0) (hs : t ⊆ s) : cost A t < cost A s :=
  lt_of_not_ge fun hn => hi' (cost_no_loss hs hn hx ht i hi)

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

/-- Two directions on the three positions where just V is active,
    each represented by a word vanishing on the direction. -/
structure Fork (U V E F : Space F₃ I) (u v : I → F₃) : Prop extends Solo U V E F where
  mem : u ∈ V
  mem' : v ∈ V
  pair : Apart F₃ u v
  cover : gap U V ⊆ band V u ∪ band V v
  twice : (absent U ∩ band V u).ncard = 2
  once : (absent U ∩ band V v).ncard = 1

namespace Solo

variable (h : Solo U V E F)
include h

theorem vanish_price (hz : z ∈ V) (hi : i ∈ gap U V) (hi' : z i = 0)
    (ht : t ⊆ gap U V) (hz' : t ⊆ supp z) :
    cost E t ≤ 1 := by
  obtain ⟨x,hx,hx'⟩ := h.face.full i
  obtain ⟨y,hy,hy'⟩ := hi.2
  have hl := h.charges.2
  have hk : cost (action E z) (gap U V) < cost (crossed E V) (gap U V) := by
    apply finrank_lt_finrank_of_lt
    apply lt_of_le_not_ge (Submodule.map_mono (action_sub hz))
    intro hn
    obtain ⟨p,hp,he⟩ := hn (show retain F₃ (gap U V) (x*y) ∈ _ from ⟨_,crossing hx hy,rfl⟩)
    obtain ⟨q,_,rfl⟩ := lifted hp
    have := agree_iff.mp he _ hi
    rw [Pi.mul_apply,hi',zero_mul] at this
    exact mul_ne_zero hx' hy' this.symm
  have hm := subcost (action E z) ht
  rw [cost_faithful E (T := t) (fun _ hj => hz' hj)] at hm
  have := h.expense
  omega

theorem fork : ∃ u v, Fork U V E F u v := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero
    (show (gap U V).ncard ≠ 0 by rw [h.size_gap];decide)
  obtain ⟨u,hu,hu0,hui⟩ := can_kill h.two' i
  obtain ⟨j,hj,huj⟩ : ∃ j ∈ gap U V, u j ≠ 0 := by
    by_contra! hh
    have he := short_cost hu hu0 (t := gap U V) (fun _ hn hg => hn (hh _ hg))
    rw [h.open_cost,h.two'] at he
    contradiction
  obtain ⟨v,hv,hv0,hvj⟩ := can_kill h.two' j
  have ha : Apart F₃ u v := Apart.symm ⟨hv0,fun hn => by
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hn
    exact huj (by rw [Pi.smul_apply,hvj,smul_zero])⟩
  have he : gap U V ∩ supp u ∪ gap U V ∩ supp v = gap U V := by
    refine Set.Subset.antisymm (Set.union_subset Set.inter_subset_left Set.inter_subset_left) ?_
    intro k hk
    by_cases hn : k ∈ supp u
    · exact Or.inl ⟨hk,hn⟩
    exact Or.inr ⟨hk,hit_band h.two' hu hv ha ⟨hk.2,hn⟩⟩
  have hd : Disjoint (gap U V ∩ supp u) (gap U V ∩ supp v) := by
    refine Set.disjoint_left.mpr ?_
    intro k hi' hj'
    have hh := cost_submod E (gap U V ∩ supp u) (gap U V ∩ supp v)
    rw [he,h.expense] at hh
    have := h.vanish_price hu hi hui Set.inter_subset_left
      (show gap U V ∩ supp u ⊆ supp u from Set.inter_subset_right)
    have := h.vanish_price hv hj hvj Set.inter_subset_left
      (show gap U V ∩ supp v ⊆ supp v from Set.inter_subset_right)
    have := cost_pos (show k ∈ (gap U V ∩ supp u) ∩ (gap U V ∩ supp v) from
      ⟨hi',hj'⟩) (h.face.full k)
    omega
  have hs : gap U V ⊆ band V u ∪ band V v := by
    intro k hk
    by_cases hn : k ∈ supp u
    · exact Or.inr ⟨hk.2,fun hh => Set.disjoint_left.mp hd ⟨hk,hn⟩ ⟨hk,hh⟩⟩
    exact Or.inl ⟨hk.2,hn⟩
  have hh : (absent U ∩ band V u) ∪ (absent U ∩ band V v) = gap U V :=
    Set.Subset.antisymm (Set.union_subset (fun _ hi => ⟨hi.1,hi.2.1⟩)
      (fun _ hi => ⟨hi.1,hi.2.1⟩)) (fun _ hi =>
       (hs hi).elim (fun h => Or.inl ⟨hi.1,h⟩) (fun h => Or.inr ⟨hi.1,h⟩))
  have hi' : (absent U ∩ band V u).Nonempty := ⟨i,hi.1,hi.2,not_not.mpr hui⟩
  have hj' : (absent U ∩ band V v).Nonempty := ⟨j,hj.1,hj.2,not_not.mpr hvj⟩
  have hk := h.size_gap
  rw [← hh,Set.ncard_union_eq (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    (band_disjoint h.two' hu hv ha))] at hk
  have := hi'.ncard_pos
  have := hj'.ncard_pos
  by_cases hn : (absent U ∩ band V u).ncard = 2
  · exact ⟨u,v,h,hu,hv,ha,hs,hn,by omega⟩
  exact ⟨v,u,h,hv,hu,ha.symm,by rw [Set.union_comm];exact hs,by omega,by omega⟩

end Solo

end

/-- One oriented side of a fork. -/
structure Wing (U V E F : Space F₃ I) (u v : I → F₃) : Prop extends Solo U V E F where
  mem : u ∈ V
  mem' : v ∈ V
  pair : Apart F₃ u v
  cover : gap U V ⊆ band V u ∪ band V v
  first : (absent U ∩ band V u).Nonempty
  last : (absent U ∩ band V v).Nonempty

def mark (U V : Space K I) (u : I → K) := absent U ∩ band V u

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem Fork.wing (h : Fork U V E F u v) : Wing U V E F u v :=
  ⟨h.toSolo,h.mem,h.mem',h.pair,h.cover,
    Set.nonempty_of_ncard_ne_zero (by rw [h.twice];decide),
    Set.nonempty_of_ncard_ne_zero (by rw [h.once];decide)⟩

namespace Wing

variable (h : Wing U V E F u v)
include h

theorem swap : Wing U V E F v u :=
  ⟨h.toSolo,h.mem',h.mem,h.pair.symm,by rw [Set.union_comm];exact h.cover,h.last,h.first⟩

theorem charge : cost E (mark U V u) = 1 := by
  obtain ⟨i,hi⟩ := h.first
  obtain ⟨j,hj,hj'⟩ := h.last
  exact le_antisymm (h.vanish_price h.mem' ⟨hj,hj'.1⟩ (not_not.mp hj'.2)
    (fun _ hk => ⟨hk.1,hk.2.1⟩) (fun _ hk => hit_band h.two' h.mem h.mem' h.pair hk.2))
    (cost_pos hi (h.face.full i))

theorem double_cover : mark U V u ∪ mark U V v = gap U V :=
  Set.Subset.antisymm (Set.union_subset (fun _ hi => ⟨hi.1,hi.2.1⟩)
    (fun _ hi => ⟨hi.1,hi.2.1⟩)) (fun _ hi =>
     (h.cover hi).elim (fun h => Or.inl ⟨hi.1,h⟩) (fun h => Or.inr ⟨hi.1,h⟩))

theorem span : mute E (mark U V u) ⊔ mute E (mark U V v) = E := by
  have he : mute E (mark U V u) ⊓ mute E (mark U V v) ≤ mute E (gap U V) := by
    intro x hx
    refine ⟨hx.1.1,Splice.discard.mpr ?_⟩
    rw [← h.double_cover]
    exact fun _ hi => hi.elim (Splice.discard.mp hx.1.2 _) (Splice.discard.mp hx.2.2 _)
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  have := finrank_mono he
  have := finrank_sup_add_finrank_inf_eq (mute E (mark U V u)) (mute E (mark U V v))
  have := cost_pay E (mark U V u)
  have := cost_pay E (mark U V v)
  have := cost_pay E (gap U V)
  have := h.charge
  have := h.swap.charge
  have := h.expense
  unfold mute at *
  omega

theorem local_cross (hf : cost F t ≤ 1) (ht : t ⊆ supp v) :
    localWords (crossed (mute E (mark U V u)) F) t ≤ localWords (crossed U F) t :=
  h.local_cost h.mem' (fun _ hi hn =>
    not_not.mp ((h.cover hi).resolve_left (fun hm => hn ⟨hi.1,hm⟩)).2) hf ht

theorem miss_both (hf : Duo F t) (ht : t ⊆ supp u) (hs : t ⊆ supp v)
    (hu : cost U t ≤ 1) : False := by
  have hh : localWords (crossed E F) t ≤ localWords (crossed U F) t := by
    rw [localWords,localWords,map_le_iff_le_comap,cross_le]
    intro x hx y hy
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp (h.span.ge hx)
    rw [add_mul,mem_comap,map_add]
    exact add_mem (h.local_cross hf.cost hs ⟨_,crossing hp hy,rfl⟩)
      (h.swap.local_cross hf.cost ht ⟨_,crossing hq hy,rfl⟩)
  have he : t.ncard ≤ cost (crossed U F) t := h.free.trans (finrank_mono hh)
  have := cost_compressed hu F
  have := hf.cost
  have := hf.size
  omega

theorem sort (hf : Duo F t) (hu : cost U t ≤ 1) :
    t ⊆ absent V ∨ t ⊆ band V u ∨ t ⊆ band V v := by
  by_cases hn : t ⊆ spots V
  · rcases hf.split h.back.full (h.right h.mem) with hh|hh
    · rcases hf.split h.back.full (h.right h.mem') with hk|hk
      · exact (h.miss_both hf hh hk hu).elim
      exact Or.inr (Or.inr fun _ hi => ⟨hn hi,hk hi⟩)
    exact Or.inr (Or.inl fun _ hi => ⟨hn hi,hh hi⟩)
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp hn
  exact Or.inl (hf.gone h.back.full h.right hi hi')

end Wing

end

/-- A repeated pair on the indicated second direction. -/
structure Marked (U V F : Space F₃ I) (u : I → F₃) (t : Set I) : Prop
    extends Duo F t where
  live : t ⊆ spots U
  limit : Splice.cost U t ≤ 1
  side : t ⊆ band V u

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

theorem marked (h : Frame U V E F) (hx : Lane U x) (ht : t ⊆ band U x)
    (hd : Duo F t) (hu : t ⊆ band V u) : Marked U V F u t :=
  ⟨hd,ht.trans Set.sdiff_subset,(subcost U ht).trans (one_band h.two hx.mem hx.ne),hu⟩

namespace Wing

variable (h : Wing U V E F u v)
include h

theorem few_at (ht : t ⊆ band V u) (hs : t ⊆ spots U)
    (hn : (mark U V u).ncard + t.ncard ≤ 8) :
    (mark U V u).ncard + t.ncard ≤ cost (crossed (mute E (mark U V u)) F) t + 3 := by
  let L := mute E (mark U V u)
  have hl : U ≤ L := fun _ hx =>
    ⟨h.left hx,Splice.discard.mpr fun _ hi => abs_zero hi.1 hx⟩
  have he : finrank F₃ L = 4 := by
    have := cost_pay E (mark U V u)
    have := h.charge
    have := h.five
    unfold L mute
    omega
  have hd : Disjoint (mark U V u) t := Set.disjoint_left.mpr fun _ hi hj => hi.1 (hs hj)
  have hh := h.broad L inf_le_left hl he (mark U V u ∪ t) (by rwa [Set.ncard_union_eq hd])
  rw [Set.ncard_union_eq hd] at hh
  have hf := hh.trans (Nat.add_le_add_right
    (cost_tariff (show L ≤ E from inf_le_left) hl h.right _) _)
  have hc : cost (crossed L F) (mark U V u) = 0 := by
    apply cost_void
    rintro i hi ⟨x,hx,hx'⟩
    exact hx' (Splice.discard.mp hx.2 _ hi)
  have := cost_split (crossed L F) (mark U V u) t
  have := (subcost V (Set.union_subset
    (show mark U V u ⊆ band V u from Set.inter_subset_right) ht)).trans
    (one_band h.two' h.mem h.pair.1)
  rw [h.five,he,show 5-4 = 1 by decide,one_mul] at hf
  unfold L at *
  omega

theorem pair_price (ht : Marked U V F u t) :
    cost (crossed (mute E (mark U V u)) F) t ≤ 1 :=
  (finrank_mono (h.local_cross ht.cost (fun _ hi =>
    hit_band h.two' h.mem h.mem' h.pair (ht.side hi)))).trans
      ((cost_compressed ht.limit F).trans ht.cost)

theorem one_only (ht : Marked U V F u t) (hs : Marked U V F u s) (hd : Disjoint t s)
    (ha : (mark U V u).ncard = 2) : False := by
  have hh := h.few_at (Set.union_subset ht.side hs.side) (Set.union_subset ht.live hs.live)
    (by rw [Set.ncard_union_eq hd,ht.size,hs.size,ha];decide)
  rw [Set.ncard_union_eq hd,ht.size,hs.size,ha] at hh
  have := cost_split (crossed (mute E (mark U V u)) F) t s
  have := h.pair_price ht
  have := h.pair_price hs
  omega

end Wing

end

theorem cost_earn (h : A ≤ B) (hs : s ⊆ t) :
    cost B s + cost A t ≤ cost B t + cost A s := by
  have hh := cost_gap (Submodule.map_mono (f := retain K t) h) s
  rw [cost_cut _ hs,cost_cut _ hs] at hh
  exact hh

theorem strict_cross (hx : x ∈ A) (hi : i ∈ s)
    (hi' : x i = 0) (ha : Hit A i) (hb : Hit B i) :
    cost (action B x) s < cost (crossed A B) s := by
  obtain ⟨y,hy,hy'⟩ := ha
  obtain ⟨z,hz,hz'⟩ := hb
  apply finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge (Submodule.map_mono (acted hx))
  intro hn
  obtain ⟨p,hp,he⟩ := hn (show retain K s (y*z) ∈ _ from ⟨_,crossing hy hz,rfl⟩)
  obtain ⟨q,_,rfl⟩ := lifted hp
  have := agree_iff.mp he _ hi
  rw [Pi.mul_apply,hi',zero_mul] at this
  exact mul_ne_zero hy' hz' this.symm

section

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Wing

variable (h : Wing U V E F u v)
include h

theorem plane (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hi : i ∈ band U x) (hj : j ∈ band U y) (hi' : i ∈ band V u) (hj' : j ∈ band V u) :
    3 ≤ cost E (band V u) := by
  have he := cost_earn h.left (show mark U V u ⊆ band V u from Set.inter_subset_right)
  have hz : cost U (mark U V u) = 0 := cost_zero fun _ hi => hi.1
  have := different_bands h.two hx.mem hy.mem ha hi' hj' hi hj
  have := h.charge
  omega

theorem filled_reverse (hp : 3 ≤ cost E (band V u)) :
    crossed E V = joint U V E F ∧ (absent V).ncard = 1 := by
  have he := h.toFrame.swap.band_upper h.mem h.pair.1
  have ht : (same V U).ncard = 1 := by rw [same,Set.inter_comm];exact h.unit
  have ho : 5 ≤ cost E (spots V) := by
    by_contra! hn
    have := h.toFrame.swap.sole_private (by omega) ht
    have := h.toFrame.swap.one_private
    omega
  rw [cross_comm] at he
  have hk := h.seven
  have hh : crossed E V = joint U V E F :=
    Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  have hl := Frame.gap_limit V U F E
  rw [cross_comm,joint_symm,hh] at hl
  have hf : ¬(gap V U).Nonempty := by
    rintro ⟨i,hi⟩
    have := cost_pos hi (h.back.full i)
    omega
  exact ⟨hh,by
    have he := gap_card V U
    rw [Set.not_nonempty_iff_eq_empty.mp hf,Set.ncard_empty,ht] at he
    omega⟩

theorem exclusive (hd : (absent V).ncard ≠ 1)
    (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hi : i ∈ band U x) (hj : j ∈ band U y) (hi' : i ∈ band V u) (hj' : j ∈ band V u) :
    False := hd (h.filled_reverse (h.plane hx hy ha hi hj hi' hj')).2

theorem no_third (ht : Trio U x y z) (hr : Marked U V F u r)
    (hrs : r ⊆ band U x)
    (hj : j ∈ band U y) (hj' : j ∈ band V u) (hi : i ∈ band U z) (hi' : i ∈ band V u) :
    False := by
  obtain ⟨k,hk⟩ := hr.some
  have hp := h.plane ht.fst ht.snd ht.left (hrs hk) hj (hr.side hk) hj'
  have he := (h.filled_reverse hp).1
  have hd := h.toFrame.swap.band_limit h.mem h.pair.1
    (by rw [same,Set.inter_comm];exact (show (same U V).ncard ≤ 2 by rw [h.unit];decide))
  have hc : cost (crossed U F) (band V u) ≤ 2 := by
    have hm := cost_earn (show crossed U F ≤ joint U V E F from le_sup_left)
      (show mark U V u ⊆ band V u from Set.inter_subset_right)
    have hz := cost_void U F (show mark U V u ⊆ absent U from Set.inter_subset_left)
    have hh := cost_increase E (show mark U V u ⊆ spots V from fun _ hi => hi.2.1)
    have hu := cost_compressed (one_band h.two' h.mem h.pair.1) E
    rw [cross_comm] at hu
    rw [← he] at hm
    have := h.charge
    omega
  have hs := strict_cross ht.snd.mem hj' (not_not.mp hj.2) hj.1 (h.back.full j)
  have hh : insert i r ⊆ band V u := Set.insert_subset hi' hr.side
  have hl := subcost (action F y) hh
  rw [cost_faithful _ (by
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl|hk
    · exact hit_band h.two ht.last.mem ht.snd.mem ht.tail.symm hi
    exact hit_band h.two ht.fst.mem ht.snd.mem ht.left (hrs hk))] at hl
  have hnot : i ∉ r := fun hn =>
    Set.disjoint_left.mp (band_disjoint h.two ht.fst.mem ht.last.mem ht.right) (hrs hn) hi
  have := h.back.small (insert i r) (by omega)
  rw [Set.ncard_insert_of_notMem hnot,hr.size] at this
  contradiction

end Wing

end

def Occurs (U F : Space K I) (x : I → K) (s : Set I) :=
  ∃ r ⊆ band U x, Duo F r ∧ r ⊆ s

omit [Fintype I] in
theorem Occurs.some (h : Occurs U F x s) : ∃ i ∈ band U x, i ∈ s := by
  obtain ⟨r,hr,hd,hs⟩ := h
  obtain ⟨i,hi⟩ := hd.some
  exact ⟨i,hr hi,hs hi⟩

theorem Occurs.size (h : Occurs U F x s) : 2 ≤ (band U x ∩ s).ncard := by
  obtain ⟨r,hr,hd,hs⟩ := h
  exact hd.size.ge.trans (Set.ncard_mono (Set.subset_inter hr hs))

variable {U V E F A B C D S R : Space F₃ I} {x y z w u v : I → F₃}

namespace Wing

variable (h : Wing U V E F u v)
include h

theorem blank (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hx' : Occurs U F x (absent V)) (hy' : Occurs U F y (absent V)) :
    False := by
  have hh : (band U x ∩ absent V).ncard + (band U y ∩ absent V).ncard ≤
      (gap V U).ncard := pair_ncard (fun _ hi => ⟨hi.2,hi.1.1⟩)
        (fun _ hi => ⟨hi.2,hi.1.1⟩)
        (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
          (band_disjoint h.two hx.mem hy.mem ha))
  have hk := gap_card V U
  rw [same,Set.inter_comm,← same,h.unit] at hk
  have := h.back.few
  have := hx'.size
  have := hy'.size
  omega

theorem distinct (hd : (absent V).ncard ≠ 1)
    (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hx' : Occurs U F x (band V u)) (hy' : Occurs U F y (band V u)) :
    False := by
  obtain ⟨i,hi,hi'⟩ := hx'.some
  obtain ⟨j,hj,hj'⟩ := hy'.some
  exact h.exclusive hd hx hy ha hi hj hi' hj'

theorem once (hp : (mark U V u).ncard = 2)
    (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hx' : Occurs U F x (band V u)) (hy' : Occurs U F y (band V u)) :
    False := by
  obtain ⟨r,hr,hd,hs⟩ := hx'
  obtain ⟨t,ht,he,hk⟩ := hy'
  exact h.one_only (marked h.toFrame hx hr hd hs) (marked h.toFrame hy ht he hk)
    (Disjoint.mono hr ht (band_disjoint h.two hx.mem hy.mem ha)) hp

theorem away (ht : Trio U x y z) (hy : Occurs U F y (band V u))
    (hz : Occurs U F z (band V u)) :
    Disjoint (band U x) (band V u) := by
  obtain ⟨r,hr,hd,hs⟩ := hy
  obtain ⟨j,hj,hj'⟩ := hz.some
  exact Set.disjoint_left.mpr fun _ hi hi' =>
    h.no_third ht.cycle (marked h.toFrame ht.snd hr hd hs) hr hj hj' hi hi'

theorem not_three (ht : Trio U x y z) (hx : Occurs U F x (band V u))
    (hy : Occurs U F y (band V u)) (hz : Occurs U F z (band V u)) : False := by
  obtain ⟨i,hi,hi'⟩ := hx.some
  exact Set.disjoint_left.mp (h.away ht hy hz) hi hi'

theorem colors (hx : Lane U x) :
    Occurs U F x (band V u) ∨ Occurs U F x (band V v) ∨ Occurs U F x (absent V) := by
  obtain ⟨r,hr,hd⟩ := hx.duo h.toLocked h.far
  rcases h.sort hd ((subcost U hr).trans (one_band h.two hx.mem hx.ne)) with hh|hh|hh
  · exact Or.inr (Or.inr ⟨_,hr,hd,hh⟩)
  · exact Or.inl ⟨_,hr,hd,hh⟩
  exact Or.inr (Or.inl ⟨_,hr,hd,hh⟩)

theorem no_zero (hd : (absent V).ncard = 1) : Disjoint (spots U) (absent V) := by
  have hk := gap_card V U
  rw [same,Set.inter_comm,← same,h.unit] at hk
  exact Set.disjoint_left.mpr fun i hi hi' => by
    have := (show (gap V U).Nonempty from ⟨i,hi',hi⟩).ncard_pos
    omega

theorem away_one (hd : (absent V).ncard ≠ 1)
    (hx : Lane U x) (hy : Lane U y) (ha : Apart F₃ x y)
    (hy' : Occurs U F y (band V u)) : Disjoint (band U x) (band V u) := by
  obtain ⟨j,hj,hj'⟩ := hy'.some
  exact Set.disjoint_left.mpr fun _ hi hi' => h.exclusive hd hx hy ha hi hj hi' hj'

theorem double_mark (hx : Lane U x) (hv : band U x ⊆ supp v)
    (hr : r ⊆ band U x) (hd : Duo F r) : Marked U V F u r := by
  refine marked h.toFrame hx hr hd ?_
  rcases h.sort hd ((subcost U hr).trans (one_band h.two hx.mem hx.ne)) with hh|hh|hh
  · obtain ⟨i,hi⟩ := hd.some
    exact (hh hi ⟨v,h.mem',hv (hr hi)⟩).elim
  · exact hh
  obtain ⟨i,hi⟩ := hd.some
  exact ((hh hi).2 (hv (hr hi))).elim

theorem covered (ht : Trio U x y z) (hf : Filled U x y z)
    (hp : (mark U V u).ncard = 2 ∨ (absent V).ncard = 4)
    (hy : ∃ i ∈ band U y, v i = 0) (hz : ∃ i ∈ band U z, v i = 0)
    (ha : Disjoint (band U x) (band V v)) :
    ¬ Disjoint (band U x) (absent V) := by
  intro hn
  have hh : band U x ⊆ supp v := by
    intro i hi
    have hu : i ∈ spots V := by_contra fun hm => Set.disjoint_left.mp hn hi hm
    exact by_contra fun hm => Set.disjoint_left.mp ha hi ⟨hu,hm⟩
  obtain ⟨i,hi,hi'⟩ := hy
  obtain ⟨j,hj,hj'⟩ := hz
  obtain ⟨r,s,he,hd,hr,hs⟩ :=
    h.must_repeat ht hf h.mem' h.pair.ne hh hi hj hi' hj'
  have hr' := h.double_mark ht.fst hh (Set.union_subset_iff.mp he.le).1 hr
  have hs' := h.double_mark ht.fst hh (Set.union_subset_iff.mp he.le).2 hs
  rcases hp with hp|hp
  · exact h.one_only hr' hs' hd hp
  have he' : band U x ⊆ band V u := he.ge.trans (Set.union_subset hr'.side hs'.side)
  have hc := pair_ncard (show mark U V u ⊆ band V u from Set.inter_subset_right) he'
    (Set.disjoint_left.mpr fun _ hi hj => hi.1 hj.1)
  have := h.toFrame.swap.line_size (t := band V u) Set.sdiff_subset (one_band h.two' h.mem h.pair.1)
  have := (show (mark U V u).Nonempty from h.first).ncard_pos
  have := hf.1
  omega

end Wing

omit [Fintype I] in
theorem hit_direction (ho : Occurs U F x (band V u)) : ∃ i ∈ band U x, u i = 0 := by
  obtain ⟨i,hi,hi'⟩ := ho.some
  exact ⟨i,hi,not_not.mp hi'.2⟩

omit [Fintype I] in
theorem hit_blank (ho : Occurs U F x (absent V)) (hu : u ∈ V) :
    ∃ i ∈ band U x, u i = 0 := by
  obtain ⟨i,hi,hi'⟩ := ho.some
  exact ⟨i,hi,abs_zero hi' hu⟩

namespace Fork

variable (h : Fork U V E F u v)
include h

theorem single (hd : (absent V).ncard = 1) (hx : Lane U x) :
    Occurs U F x (band V u) ∨ Occurs U F x (band V v) := by
  rcases h.wing.colors hx with hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr hh
  obtain ⟨_,hi,hi'⟩ := hh.some
  exact (Set.disjoint_left.mp (h.wing.no_zero hd) hi.1 hi').elim

theorem single_bad (hd : (absent V).ncard = 1) (ht : Trio U x y z)
    (hx : Occurs U F x (band V u)) : False := by
  have hy := (h.single hd ht.snd).resolve_left (h.wing.once h.twice ht.fst ht.snd ht.left hx)
  have hz := (h.single hd ht.last).resolve_left (h.wing.once h.twice ht.fst ht.last ht.right hx)
  have hs := h.filled h.far ht (by
    intro w hw ha hb hc
    rcases h.single hd hw with hh|hh
    · exact h.wing.once h.twice ht.fst hw ha hx hh
    exact h.wing.swap.not_three ⟨hw,ht.snd,ht.last,hb.symm,hc.symm,ht.tail⟩ hh hy hz)
  exact h.wing.covered ht hs (Or.inl h.twice) (hit_direction hy) (hit_direction hz)
    (h.wing.swap.away ht hy hz) (Disjoint.mono Set.sdiff_subset le_rfl (h.wing.no_zero hd))

theorem extra_bad (hd : (absent V).ncard ≠ 1) (ht : Trio U x y z)
    (hx : Occurs U F x (band V u)) (hy : Occurs U F y (band V v))
    (hz : Occurs U F z (absent V)) : False := by
  have hs := h.filled h.far ht (by
    intro w hw ha hb hc
    rcases h.wing.colors hw with hh|hh|hh
    · exact h.wing.distinct hd ht.fst hw ha hx hh
    · exact h.wing.swap.distinct hd ht.snd hw hb hy hh
    exact h.wing.blank ht.last hw hc hz hh)
  have hn := h.wing.covered ht hs (Or.inl h.twice) (hit_direction hy) (hit_blank hz h.mem')
    (h.wing.swap.away_one hd ht.fst ht.snd ht.left hy)
  have he : 1 ≤ (band U x ∩ absent V).ncard :=
    (Set.not_disjoint_iff_nonempty_inter.mp hn).ncard_pos
  have hl := triple_ncard
    (show band U x ∩ absent V ⊆ gap V U from fun _ hi => ⟨hi.2,hi.1.1⟩)
    (show band U y ∩ absent V ⊆ gap V U from fun _ hi => ⟨hi.2,hi.1.1⟩)
    (show band U z ∩ absent V ⊆ gap V U from fun _ hi => ⟨hi.2,hi.1.1⟩)
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.snd.mem ht.left))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.fst.mem ht.last.mem ht.right))
    (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (band_disjoint h.two ht.snd.mem ht.last.mem ht.tail))
  have hk := gap_card V U
  rw [same,Set.inter_comm,← same,h.unit] at hk
  have := h.back.few
  have := hz.size
  have hm : Disjoint (band U y) (absent V) := by
    by_contra hn
    have := (Set.not_disjoint_iff_nonempty_inter.mp hn).ncard_pos
    omega
  exact h.wing.swap.covered ht.cycle hs.cycle (Or.inr (by omega))
    (hit_blank hz h.mem) (hit_direction hx)
    (h.wing.away_one hd ht.snd ht.fst ht.left.symm hx) hm

theorem sorted (hd : (absent V).ncard ≠ 1) (ht : Trio U x y z)
    (hx : Occurs U F x (band V u)) : False := by
  have hy := (h.wing.colors ht.snd).resolve_left (h.wing.distinct hd ht.fst ht.snd ht.left hx)
  have hz := (h.wing.colors ht.last).resolve_left (h.wing.distinct hd ht.fst ht.last ht.right hx)
  rcases hy with hy|hy
  · exact h.extra_bad hd ht hx hy (hz.resolve_left
      (h.wing.swap.distinct hd ht.snd ht.last ht.tail hy))
  have ht' : Trio U x z y := ht.cycle.swap.cycle.cycle
  exact h.extra_bad hd ht' hx (hz.resolve_right (h.wing.blank ht.snd ht.last ht.tail hy)) hy

theorem impossible : False := by
  obtain ⟨x,y,z,ht⟩ := h.trio h.far
  by_cases hd : (absent V).ncard = 1
  · exact h.wing.swap.not_three ht
      ((h.single hd ht.fst).resolve_left (h.single_bad hd ht))
      ((h.single hd ht.snd).resolve_left (h.single_bad hd ht.cycle))
      ((h.single hd ht.last).resolve_left (h.single_bad hd ht.cycle.cycle))
  have hx := (h.wing.colors ht.fst).resolve_left (h.sorted hd ht)
  have hy := (h.wing.colors ht.snd).resolve_left (h.sorted hd ht.cycle)
  have hz := (h.wing.colors ht.last).resolve_left (h.sorted hd ht.cycle.cycle)
  rcases hx with hx|hx
  · exact h.wing.blank ht.snd ht.last ht.tail
      (hy.resolve_left (h.wing.swap.distinct hd ht.fst ht.snd ht.left hx))
      (hz.resolve_left (h.wing.swap.distinct hd ht.fst ht.last ht.right hx))
  exact h.wing.swap.distinct hd ht.snd ht.last ht.tail
    (hy.resolve_right (h.wing.blank ht.fst ht.snd ht.left hx))
    (hz.resolve_right (h.wing.blank ht.fst ht.last ht.right hx))

end Fork

theorem Solo.impossible (h : Solo U V E F) : False := by
  obtain ⟨_,_,hh⟩ := h.fork
  exact hh.impossible

theorem Frame.at_least_two (h : Frame U V E F)
    (hb : finrank F₃ (joint U V E F) = 7 → Broad U V E F ∧ Broad V U F E) :
    2 ≤ (same U V).ncard := by
  by_contra! hn
  have ht : (same U V).ncard = 1 := by have := h.common.ncard_pos;omega
  rcases h.sole ht with he|he
  · exact (solo h he ht (hb (h.sole_private he.le ht).1).1).impossible
  have ht' : (same V U).ncard = 1 := by rw [same,Set.inter_comm];exact ht
  have hk := (h.swap.sole_private he.le ht').1
  rw [joint_symm] at hk
  exact (solo h.swap he ht' (hb hk).2).impossible

end

end Lemmata.MatmulRank23.Ternary.Ds
