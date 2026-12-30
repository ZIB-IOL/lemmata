module

public import Lemmata.MatmulRank23.Ternary.PrivateAtoms1

/-!
# Tests supported on a single group (2 of 2)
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
variable {D E G H v w : Set I} {x y z p q r : V F₃} {L R : Lines F₃} {k l : I}

open Hyper High FiveOuter

variable {Z₀ : M F₃} {d e f g : Set I} {A B C : M F₃} {W : Family F₃}

/- Sg denotes the group together with the zero positions. -/
local notation "Sg" => s \ (u \ g)
/- Bg denotes the B tests supported there on the exterior. -/
local notation "Bg" => perp (hull b (u \ g))

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem all_here (hx : X ∈ S)
    (hu : ∀ j ∈ sᶜ, ∃ Y, AtPort a b c Z₀ i P s u T g X j Y ∧ Y ∈ S) : Bg ≤ S := by
  let R := Bg ⊓ S
  let f := LinearMap.mulRight F₃ Z₀
  have hh : hull a sᶜ ≤ R.map f := by
    refine hull_le.mpr fun j hj => ?_
    obtain ⟨Y,hY,hy⟩ := hu j hj
    exact ⟨Y,⟨hY.local_y,hy⟩,hY.answer⟩
  have he : F₃ ∙ X ≤ R ⊓ f.ker :=
    (span_singleton_le_iff_mem _ _).mpr ⟨⟨h.here,hx⟩,h.killed⟩
  refine le_trans (eq_of_le_of_finrank_le (show R ≤ Bg from inf_le_left) ?_).ge inf_le_right
  have ht := finrank_mono hh;rw [← width,h.inner_free,h.inside] at ht
  have hv := finrank_mono he
  rw [finrank_span_singleton (show X ≠ 0 from by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)] at hv
  have := dim_map f R
  rw [h.dim]
  omega

open AtPort

theorem two_lines (hY : AtPort a b c Z₀ i P s u T g X j Y)
    (hu : ∀ k ∈ sᶜ, ∃ Z, AtPort a b c Z₀ i P s u T g X k Z ∧ coreLine X Z = coreLine X Y) :
    False := by
  let L := coreLine X Y
  have mem {A : M F₃} (hA : L ≤ normal (rPart A)) : A ∈ byRows (normal L) := by
    refine mem_rows.mpr fun k p hp => ?_
    exact (dotProduct_comm _ _).trans (hA hp _ (mem_rows.mp (row_space A) k))
  have hs : Bg ≤ byRows (normal L) := by
    refine h.all_here (mem inf_le_left) fun k hk => ?_
    obtain ⟨Z,hZ,he⟩ := hu k hk
    exact ⟨_,hZ,mem (he.ge.trans inf_le_right)⟩
  have ht := finrank_mono (right_min.mpr hs)
  rw [h.right,finrank_top,dimV,plane_normal hY.line_dim] at ht
  omega

end AtQuart

section

open AtPort

structure AtPorts (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) (j k l : I) (A B C : M F₃) : Prop
    extends AtQuart a b c Z₀ i P s u T g X where
  first : AtPort a b c Z₀ i P s u T g X j A
  second : AtPort a b c Z₀ i P s u T g X k B
  third : AtPort a b c Z₀ i P s u T g X l C
  names : sᶜ = {j,k,l}
  ac : coreLine X A ≠ coreLine X C
  bc : coreLine X B ≠ coreLine X C

theorem AtQuart.ports (h : AtQuart a b c Z₀ i P s u T g X) :
    ∃ j k l A B C, AtPorts a b c Z₀ i P s u T g X j k l A B C := by
  obtain ⟨j,k,l,hjk,hjl,hkl,he⟩ := Set.ncard_eq_three.mp h.inside
  obtain ⟨A,hA⟩ := h.port (show j ∈ sᶜ by rw [he];simp)
  obtain ⟨B,hB⟩ := h.port (show k ∈ sᶜ by rw [he];simp)
  obtain ⟨C,hC⟩ := h.port (show l ∈ sᶜ by rw [he];simp)
  by_cases hac : coreLine X A = coreLine X C
  · have hbc : coreLine X B ≠ coreLine X C := by
      intro hbc
      refine h.two_lines hC fun m hm => ?_
      rw [he] at hm
      rcases hm with rfl|rfl|rfl
      · exact ⟨_,hA,hac⟩
      · exact ⟨_,hB,hbc⟩
      exact ⟨_,hC,rfl⟩
    exact ⟨_,_,_,_,_,_,h,hA,hC,hB,by grind,hac ▸ hbc.symm,hbc.symm⟩
  by_cases hbc : coreLine X B = coreLine X C
  · exact ⟨_,_,_,_,_,_,h,hB,hC,hA,by grind,fun hn => hac (hn.symm.trans hbc),Ne.symm hac⟩
  exact ⟨_,_,_,_,_,_,h,hA,hB,hC,he,hac,hbc⟩

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem full :
    byCols (cPart (a j)) ⊔ byCols (cPart (a k)) ⊔ byCols (cPart (a l)) = ⊤ := by
  let L := cPart (a j) ⊔ cPart (a k) ⊔ cPart (a l)
  have he : byRows (normal P) ≤ byCols L := by
    rw [← perp_cols,← h.inner,h.names]
    unfold L
    rw [cols_sup,cols_sup]
    apply hull_le.mpr
    rintro _ (rfl|rfl|rfl)
    · exact mem_sup_left (mem_sup_left (columns _))
    · exact mem_sup_left (mem_sup_right (columns _))
    exact mem_sup_right (columns _)
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.line.ge
  rw [← cols_sup,← cols_sup]
  apply top_unique
  exact fun M _ => mem_cols.mpr fun m => (dy_cols_iff hq0).mp (he (dy_rows hq _))

omit h [Fintype I] in
theorem grow (hS : S ≤ T) (W : Family F₃) :
    finrank F₃ (T ⊔ W : Family F₃) + finrank F₃ S ≤
      finrank F₃ (S ⊔ W : Family F₃) + finrank F₃ T := by
  have := finrank_sup_add_finrank_inf_eq T W
  have := finrank_sup_add_finrank_inf_eq S W
  have := finrank_mono (inf_le_inf_left W hS)
  rw [inf_comm W,inf_comm W] at this
  omega

theorem cost :
    rate (perp (hull c (seen b X))) A + rate (perp (hull c (seen b X))) B + rate (perp (hull c (seen b X))) C ≤ readWidth a (byCols P) (Sg \ seen b X) := by
  have h₁ := grow h.first.span (byCols (cPart (a k)) ⊔ byCols (cPart (a l)))
  rw [← sup_assoc,h.full,finrank_top,dimM,cols_dim,h.first.atom_line] at h₁
  have h₂ := grow h.second.span (send (perp (hull c (seen b X))) A ⊔ byCols (cPart (a l)))
  rw [sup_left_comm,sup_left_comm (send _ B),cols_dim,h.second.atom_line] at h₂
  have h₃ := grow h.third.span (send (perp (hull c (seen b X))) A ⊔ send (perp (hull c (seen b X))) B)
  rw [sup_comm,cols_dim,h.third.atom_line,sup_comm (send (perp (hull c (seen b X))) C),sup_assoc,sup_assoc] at h₃
  have h₄ := finrank_mono (sup_le h.first.remaining (sup_le h.second.remaining h.third.remaining))
  rw [← width,h.add_inner] at h₄
  have := h.first.quota;have := h.second.quota;have := h.third.quota
  omega

end AtPorts

end

namespace AtRead

theorem rel_lower (a c : I → M F₃) (S T : Family F₃) (ht : t ⊆ active c T) :
    readWidth a S t ≤ finrank F₃ (relations a c S T t) := by
  induction S using WellFounded.induction (measure (fun R : Family F₃ => finrank F₃ R)).wf with
  | h S ih =>
    by_cases hz : readWidth a S t = 0
    · omega
    obtain ⟨i,hi,ha⟩ : ∃ i ∈ t, i ∈ active a S := by
      by_contra! h
      exact hz ((read_zero _ _ _).mpr h)
    obtain ⟨X,hx,hX⟩ := ha
    obtain ⟨Z,hz,hZ⟩ := ht hi
    let V := S ⊓ perp (hull a {i})
    have hh : V < S := lt_of_le_not_ge inf_le_left fun he =>
      hX (mem_perp_hull.mp (he hx).2 i rfl)
    have h₀ : relations a c V T t < relations a c S T t := by
      refine lt_of_le_not_ge (iSup_le fun Y => iSup_le fun hy => ?_) ?_
      · exact le_trans (Submodule.map_mono (Submodule.map_mono hh.le)) (raw_sub _ _ _ _ hy)
      intro he
      let f := LinearMap.proj (R := F₃) (φ := fun _ : t => F₃) ⟨i,hi⟩
      have hk : relations a c V T t ≤ f.ker := by
        refine iSup_le fun Y => iSup_le fun hy => ?_
        rintro _ ⟨_,⟨B,hB,rfl⟩,rfl⟩
        exact mul_eq_zero_of_right _ (mem_perp_hull.mp hB.2 i rfl)
      exact mul_ne_zero hZ hX (hk (he (raw_sub _ _ _ _ hz ⟨_,⟨X,hx,rfl⟩,rfl⟩)))
    have := ih V (finrank_lt_finrank_of_lt hh)
    have := finrank_lt_finrank_of_lt h₀
    have := read_drop a S t {i}
    have := read_mono a V (show t \ {i} ⊆ t from Set.sdiff_subset)
    have := (read_le a S {i}).trans (Set.ncard_singleton _).le
    unfold V at *;omega

theorem upper (h : Formula a b c) (hs : active a S ∩ active b W ∩ active c T ⊆ t)
    (hz : ∀ X ∈ S, ∀ Y ∈ W, ∀ Z ∈ T, trace (X * Y * Z) = 0) :
    finrank F₃ (relations b a W S t) + readWidth c T t ≤ t.ncard := by
  rw [← Set.fintypeCard_eq_ncard,readWidth]
  have he : relations b a W S t ≤ ann (T.map (words c t)) := by
    refine iSup_le fun X => iSup_le fun hx => ?_
    rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩
    apply mem_ann.mpr
    rintro _ ⟨Z,hZ,rfl⟩
    have hu := (Set.inter_subset_inter
      (Set.inter_subset_inter (seen_active a hx) (seen_active b hy)) (seen_active c hZ)).trans hs
    exact (h.projected_trace hu).symm.trans (hz X hx Y hy Z hZ)
  exact code_orth (fun _ hx => mem_ann.mp (he hx))

theorem triple (h : Formula a b c) (hs : active a S ∩ active b W ∩ active c T ⊆ t)
    (ht : t ⊆ active a S)
    (hz : ∀ X ∈ S, ∀ Y ∈ W, ∀ Z ∈ T, trace (X * Y * Z) = 0) :
    readWidth b W t + readWidth c T t ≤ t.ncard :=
  (Nat.add_le_add_right (rel_lower b a W S ht) _).trans (upper h hs hz)

end AtRead

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

open AtPort

omit h [Fintype I] in
theorem on_rest : active c (perp (hull c (seen b X))) ⊆ (seen b X)ᶜ := by
  rintro j ⟨Z,hz,hh⟩ hj
  exact hh (mem_perp_hull.mp hz _ hj)

theorem triple (hv : S ≤ Bg) (hw : W ≤ (perp (hull c (seen b X))))
    (hy : ∀ Y ∈ S, ∀ Z ∈ W, Y * Z = 0) :
    readWidth b S (Sg \ seen b X) + readWidth c W (Sg \ seen b X) ≤ (Sg \ seen b X).ncard := by
  have ha := (active_mono b hv).trans h.scope4
  have hc := (active_mono c hw).trans on_rest
  refine AtRead.triple h.formula (S := byCols P) ?_ ?_ ?_
  · rw [h.outer];exact fun _ hi => ⟨(ha hi.1.2).resolve_left (fun hn => hn hi.1.1),hc hi.2⟩
  · rw [h.outer];grind
  intro _ _ Y hY Z hZ
  rw [Matrix.mul_assoc,hy Y hY Z hZ,mul_zero,trace_zero]

theorem outside (hl : finrank F₃ L = 1) (hw : W ≤ (perp (hull c (seen b X)))) (hl' : W ≤ byCols L) :
    finrank F₃ W ≤ readWidth c W (Sg \ seen b X) + 1 := by
  have hn : W ⊓ perp (hull c (Sg \ seen b X)) ≤ rectangle L (normal P) := by
    refine le_inf (inf_le_left.trans hl') ?_
    rw [← perp_cols]
    refine le_trans ?_ (perp_anti h.c_large)
    rintro Z ⟨hz,hz'⟩
    refine mem_perp_hull.mpr fun k hk => ?_
    by_cases hn : k ∈ (seen b X)
    · exact mem_perp_hull.mp (hw hz) _ hn
    exact mem_perp_hull.mp hz' _ ⟨hk,hn⟩
  have hh := finrank_mono hn
  rw [line_rect hl,h.line] at hh
  have := read_sum c W (Sg \ seen b X);omega

theorem cut (hv : S ≤ Bg) (hY : AtPort a b c Z₀ i P s u T g X j Y)
    (hs : S ≤ byRows (normal (coreLine X Y))) :
    readWidth b S (Sg \ seen b X) + finrank F₃ (perp (hull c (seen b X))) ≤ (Sg \ seen b X).ncard + rate (perp (hull c (seen b X))) Y + 2 := by
  let L := coreLine X Y
  let U := (perp (hull c (seen b X))) ⊓ byCols L
  have ht := h.triple hv (show U ≤ (perp (hull c (seen b X))) from inf_le_left) (fun _ hx _ hy =>
    perp_cols_mul (by rw [perp_cols];exact hs hx) hy.2)
  have := h.outside hY.line_dim (show U ≤ (perp (hull c (seen b X))) from inf_le_left) inf_le_right
  have := hY.loss
  unfold U L at *;omega

end AtQuart

section

open AtPort

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem distinct : j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  have hh := h.inside
  rw [h.names] at hh
  have ht (x y : I) : ({x,y} : Set I).ncard ≤ 2 := by
    have := Set.ncard_insert_le x {y};rw [Set.ncard_singleton] at this;exact this
  refine ⟨?_,?_,?_⟩ <;> intro he
  · rw [show ({j,k,l} : Set I) = {k,l} from by grind] at hh
    have := ht k l;omega
  · rw [show ({j,k,l} : Set I) = {k,l} from by grind] at hh
    have := ht k l;omega
  rw [show ({j,k,l} : Set I) = {j,l} from by grind] at hh
  have := ht j l;omega

def side (K : Family F₃) (b : I → M F₃) (l : I) := K ⊓ perp (hull b {l})

omit h [Fintype I] in
theorem side_le (K : Family F₃) (b : I → M F₃) (l : I) : side K b l ≤ K := inf_le_left

theorem side_dim : 3 ≤ finrank F₃ (side Bg b l) := by
  have := read_sum b Bg {l};have := read_le b Bg {l}
  have := Set.ncard_singleton l;have := h.dim
  unfold side;omega

theorem side_seen : active b (side Bg b l) ⊆ (sᶜ \ {l}) ∪ Sg := by
  have ht := (active_mono b (side_le _ b l)).trans h.scope4
  have hu : active b (side Bg b l) ⊆ {l}ᶜ := (active_mono _ inf_le_right).trans (perp_scope _ _)
  grind

theorem side_sub (he : coreLine X A = coreLine X B) :
    side Bg b l ≤ byRows (normal (coreLine X A)) := by
  let L := coreLine X A
  let R := byRows (normal L) ⊓ perp (hull b {l})
  have mem {Y : M F₃} (hy : L ≤ normal (rPart Y)) (hn : l ∉ seen b Y) : Y ∈ R := by
    refine ⟨mem_rows.mpr fun k p hp => ?_,mem_perp_hull.mpr ?_⟩
    · exact (dotProduct_comm _ _).trans (hy hp _ (mem_rows.mp (row_space Y) k))
    rintro _ rfl;exact not_not.mp hn
  have hl := h.third.inside_j
  have hs : Bg ≤ R ⊔ F₃ ∙ C := by
    refine h.all_here (mem_sup_left (mem inf_le_left fun hi => hl (h.outer_seen hi))) ?_
    intro m hm
    rw [h.names] at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨_,h.first,mem_sup_left (mem inf_le_right fun hi => h.distinct.2.1
        (Eq.symm (h.first.single.le ⟨hi,hl⟩)))⟩
    · exact ⟨_,h.second,mem_sup_left (mem (he.le.trans inf_le_right) fun hi => h.distinct.2.2
        (Eq.symm (h.second.single.le ⟨hi,hl⟩)))⟩
    exact ⟨_,h.third,mem_sup_right (mem_span_singleton_self _)⟩
  rintro Y ⟨hy,hz⟩
  obtain ⟨Z,hZ,F,hF,rfl⟩ := Submodule.mem_sup.mp (hs hy)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hF
  have ht := mem_perp_hull.mp hz l rfl
  rw [mul_add,Matrix.mul_smul,trace_add,mem_perp_hull.mp hZ.2 l rfl,zero_add,trace_smul,smul_eq_mul] at ht
  have hr := (mul_eq_zero.mp ht).resolve_right (h.third.single.ge (Set.mem_singleton _)).1
  rw [hr,zero_smul,add_zero];exact hZ.1

end AtPorts

end

namespace AtFrame

theorem close (h : AtFrame a b c Z₀ i P s u) (hy : Y ∈ byRows (normal L))
    (hs : seen b Y ∩ s ⊆ t) (ht : hull c t ≤ byRows (normal L)) :
    hull c (seen b Y) ≤ byRows (normal L) := by
  rw [← perp_cols] at ht ⊢
  refine hull_le.mpr fun k hk => mem_perp.mpr fun Z hZ => by_contra fun hn => ?_
  have hi : seen b Y ∩ seen c Z ⊆ sᶜ := by
    rintro j ⟨hj,hj'⟩ hs'
    exact hj' (mem_perp.mp (ht (mem_hull c (hs ⟨hj,hs'⟩))) _ hZ)
  have he := h.formula.cycle.inter_relation hi ⟨hk,hn⟩ (perp_cols_mul
    (by rw [perp_cols];exact hy) hZ)
  exact he.ne h.inner_free

end AtFrame

section

open AtPort

theorem AtQuart.full_zone (h : AtQuart a b c Z₀ i P s u T g X)
    (hi : (seen b X).ncard = 7) (hl : finrank F₃ L = 1) (ht : hull c (seen b X) ≤ byRows (normal L))
    (hy : Y ∈ Bg) (hy' : Y ∈ byRows (normal L)) (hz : Y ∈ perp (hull b (Sg \ seen b X))) :
    Y ∈ perp (hull b sᶜ) := by
  have ha : seen b Y ∩ s ⊆ (seen b X) := by
    intro k hk
    have hh := ((seen_active b hy).trans h.scope4 hk.1).resolve_left (fun hn => hn hk.2)
    exact by_contra fun hn => hk.1 (mem_perp_hull.mp hz _ ⟨hh,hn⟩)
  have hb := h.close hy' ha ht
  refine mem_perp_hull.mpr fun k hk => by_contra fun hn => ?_
  have hh : hull c (insert k (seen b X)) ≤ byRows (normal L) := by
    refine hull_le.mpr ?_
    rintro j (rfl|hj)
    · exact hb (mem_hull c hn)
    exact ht (mem_hull c hj)
  have hv := h.caps.physical h.formula.cycle.cycle (plane_normal hl) hh
  rw [Set.ncard_insert_of_notMem (fun hj => hk (h.outer_seen hj)),hi] at hv
  omega

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem bounds3 :
    rate (perp (hull c (seen b X))) A + rate (perp (hull c (seen b X))) B + rate (perp (hull c (seen b X))) C ≤ (Sg \ seen b X).ncard ∧
    finrank F₃ (perp (hull c (seen b X))) ≤ rate (perp (hull c (seen b X))) A + rate (perp (hull c (seen b X))) C + 2 ∧
    finrank F₃ (perp (hull c (seen b X))) ≤ rate (perp (hull c (seen b X))) B + rate (perp (hull c (seen b X))) C + 2 ∧
    ((rate (perp (hull c (seen b X))) A = rate (perp (hull c (seen b X))) B ∧ coreLine X A = coreLine X B) ∨
      (finrank F₃ (perp (hull c (seen b X))) ≤ rate (perp (hull c (seen b X))) A + rate (perp (hull c (seen b X))) B + 2 ∧ coreLine X A ≠ coreLine X B)) := by
  refine ⟨h.cost.trans (read_le _ _ _),h.first.different h.third h.ac,
    h.second.different h.third h.bc,?_⟩
  by_cases he : coreLine X A = coreLine X B
  · exact Or.inl ⟨h.first.same h.second he,he⟩
  exact Or.inr ⟨h.first.different h.second he,he⟩

theorem seven (hi : (seen b X).ncard = 7) :
    rate (perp (hull c (seen b X))) A = 1 ∧ rate (perp (hull c (seen b X))) B = 1 ∧ rate (perp (hull c (seen b X))) C = 1 ∧ (Sg \ seen b X).ncard = 3 ∧ readWidth a (byCols P) (Sg \ seen b X) = 3 := by
  obtain ⟨ho,ha,hb,hh⟩ := h.bounds3
  have hc := h.choices
  have hd := h.w_dim
  have ht := h.cost
  have hu := read_le a (byCols P) (Sg \ seen b X)
  rcases hh with ⟨he,hL⟩|⟨he,hL⟩
  · by_cases hz : 1 ≤ rate (perp (hull c (seen b X))) A
    · omega
    have hp := h.first.physical (by omega)
    have h₁ := h.cut (side_le _ b l) h.first (h.side_sub hL)
    have hl : side Bg b l ⊓ perp (hull b (Sg \ seen b X)) ≤ Bg ⊓ perp (hull b sᶜ) :=
      fun Y hy => ⟨hy.1.1,h.full_zone hi h.first.line_dim hp hy.1.1 (h.side_sub hL hy.1) hy.2⟩
    rw [h.span_x] at hl
    have := (finrank_mono hl).trans (dim_line_le X)
    have := read_sum b (side Bg b l) (Sg \ seen b X)
    have := h.side_dim
    omega
  omega

theorem nine (hi : (seen b X).ncard = 9) :
    rate (perp (hull c (seen b X))) A = 0 ∧ rate (perp (hull c (seen b X))) B = 0 ∧ rate (perp (hull c (seen b X))) C = 1 ∧ (Sg \ seen b X).ncard = 1 ∧
      coreLine X A = coreLine X B ∧ readWidth b (side Bg b l) (Sg \ seen b X) = 0 := by
  have hd := h.w_dim;have hc := h.choices
  obtain ⟨ho,ha,hb,hh⟩ := h.bounds3
  rcases hh with ⟨he,hL⟩|⟨he,hL⟩
  · have := h.cut (side_le _ b l) h.first (h.side_sub hL)
    exact ⟨by omega,by omega,by omega,by omega,hL,by omega⟩
  omega

end AtPorts

end

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

def mask (c : I → M F₃) (L : Lines F₃) (t : Set I) :=
  t ∩ active c (byCols L)

theorem filtered (hv : S ≤ Bg) (hs : S ≤ byRows (normal L))
    (ht : hull c (seen b X) ≤ byRows (normal L)) :
    readWidth b S (mask c L (Sg \ seen b X)) + readWidth a (byCols P) (Sg \ seen b X) ≤ (Sg \ seen b X).ncard := by
  let R := mask c L (Sg \ seen b X)
  have ha := (active_mono b hv).trans h.scope4
  have he : active c (byCols L) ⊆ (seen b X)ᶜ := by
    rw [← perp_cols] at ht
    rintro k ⟨Z,hZ,hz⟩ hk
    exact hz (mem_perp.mp (ht (mem_hull c hk)) _ hZ)
  have hc : active c (byCols L) ∩ active a (byCols P) ∩ active b S ⊆ R := by
    rw [h.outer]
    exact fun _ hk => ⟨⟨(ha hk.2).resolve_left (fun hn => hn hk.1.2),he hk.1.1⟩,hk.1.1⟩
  have hh := AtRead.triple h.formula.cycle.cycle hc Set.inter_subset_right (by
    intro Z hZ A _ Y hY
    rw [trace_mul_cycle,perp_cols_mul (by rw [perp_cols];exact hs hY) hZ,
      zero_mul,trace_zero])
  have := read_drop a (byCols P) (Sg \ seen b X) R
  have := read_le a (byCols P ⊓ perp (hull a R)) ((Sg \ seen b X) \ R)
  have := Set.ncard_sdiff_add_ncard_of_subset (show R ⊆ (Sg \ seen b X) from Set.inter_subset_left)
  unfold R at *;omega

def localBlock (b c : I → M F₃) (L : Lines F₃) (t : Set I) (S : Family F₃) :=
  S ⊓ perp (hull b (mask c L t))

theorem filtered_scope (hv : S ≤ Bg) (hs : S ≤ byRows (normal L))
    (ht : hull c (seen b X) ≤ byRows (normal L)) :
    hull c (active b (localBlock b c L (Sg \ seen b X) S)) ≤ byRows (normal L) := by
  refine hull_le.mpr ?_
  rintro k ⟨Y,hY,hk⟩
  refine h.close (hs hY.1) (Set.Subset.refl _) ?_ (mem_hull _ hk)
  rw [← perp_cols] at ht ⊢
  refine hull_le.mpr ?_
  rintro j ⟨hj,hj'⟩
  by_cases hn : j ∈ (seen b X)
  · exact ht (mem_hull _ hn)
  have hh := ((seen_active b (hv hY.1)).trans h.scope4 hj).resolve_left (fun hh => hh hj')
  exact mem_perp.mpr fun Z hZ => by_contra fun hz =>
    hj (mem_perp_hull.mp hY.2 _ ⟨⟨hh,hn⟩,Z,hZ,hz⟩)

open AtPort

theorem filtered_count (hv : S ≤ Bg) (hs : S ≤ byRows (normal L))
    (hl : finrank F₃ L = 1) (ht : hull c (seen b X) ≤ byRows (normal L)) :
    let V := localBlock b c L (Sg \ seen b X) S
    finrank F₃ S + readWidth a (byCols P) (Sg \ seen b X) ≤ finrank F₃ V + (Sg \ seen b X).ncard ∧
    finrank F₃ V ≤ 2 ∧
    (2 ≤ finrank F₃ V → ∃ Y ∈ V, Y.rank = 1 ∧ wt b Y = 3) := by
  intro V
  have hh := h.caps.physical h.formula.cycle.cycle (plane_normal hl) (h.filtered_scope hv hs ht)
  change (active b V).ncard ≤ 7 at hh
  have hm : finrank F₃ V ≤ 2 := by
    have := (h.caps.block' h.formula.cycle (plane_normal hl)
      (show V ≤ byRows (normal L) from inf_le_left.trans hs) (Set.Subset.refl _)).1
    omega
  refine ⟨?_,hm,?_⟩
  · have := h.filtered hv hs ht
    have := read_sum b S (mask c L (Sg \ seen b X))
    unfold V localBlock;omega
  intro he
  by_contra hn
  have hh' := h.caps.heavy_nine h.formula.cycle h.length (hm.antisymm he) (Set.Subset.refl _)
    (fun Y hY hY' => Residual.any_weight h.formula.cycle h.length hY'
      (fun hh => hn ⟨_,hY,hh⟩))
  omega

theorem small_block (hY : AtPort a b c Z₀ i P s u T g X j Y) :
    ∃ S : Family F₃, S ≤ Bg ∧ S ≤ byRows (normal (coreLine X Y)) ∧ 2 ≤ finrank F₃ S := by
  have hj : j ∈ seen b Y := (hY.single.ge (Set.mem_singleton j)).1
  have ha := apart_by_index (X := Y) (Y := X)
    (by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)
    hj (fun hn => hY.inside_j (h.outer_seen hn))
  have mem {A : M F₃} (hA : coreLine X Y ≤ normal (rPart A)) :
      A ∈ byRows (normal (coreLine X Y)) := by
    refine mem_rows.mpr fun k p hp => ?_
    exact (dotProduct_comm _ _).trans (hA hp _ (mem_rows.mp (row_space A) k))
  refine ⟨_,?_,?_,ha.dim.ge⟩
  · exact sup_le ((span_singleton_le_iff_mem _ _).mpr hY.local_y)
      ((span_singleton_le_iff_mem _ _).mpr h.here)
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr (mem inf_le_right))
    ((span_singleton_le_iff_mem _ _).mpr (mem inf_le_left))

end AtQuart

section

open AtPort

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem lone {j' : I} (hi : (seen b X).ncard = 5) (hY : AtPort a b c Z₀ i P s u T g X j' Y)
    (hy : rate (perp (hull c (seen b X))) Y = 1) (hr : 5 ≤ readWidth a (byCols P) (Sg \ seen b X)) :
    ∃ Z ∈ Bg, Z ∈ byRows (normal (coreLine X Y)) ∧ Z.rank = 1 ∧ wt b Z = 3 := by
  obtain ⟨S,hS,hS',hS''⟩ := h.small_block hY
  have := h.choices
  have := h.w_dim
  obtain ⟨hh,ht,hu⟩ := h.filtered_count hS hS' hY.line_dim (hY.physical (by omega))
  obtain ⟨Z,hZ,hz,hw⟩ := hu (by omega)
  exact ⟨_,hS hZ.1,hS' hZ.1,hz,hw⟩

theorem repeated (hi : (seen b X).ncard = 5) (he : coreLine X A = coreLine X B)
    (hr : rate (perp (hull c (seen b X))) A = 1) :
    readWidth a (byCols P) (Sg \ seen b X) = 4 ∧ (Sg \ seen b X).ncard = 5 ∧
    ∃ Z ∈ Bg, Z ∈ byRows (normal (coreLine X A)) ∧ Z.rank = 1 ∧ wt b Z = 3 := by
  have := h.choices
  have := h.w_dim
  have := h.cost
  have := h.first.different h.third h.ac
  have := h.first.same h.second he
  have := h.side_dim
  obtain ⟨hh,ht,hu⟩ := h.filtered_count (side_le _ b l) (h.side_sub he) h.first.line_dim
    (h.first.physical (by omega))
  refine ⟨by clear hu;omega,by clear hu;omega,?_⟩
  obtain ⟨Z,hZ,hz,hw⟩ := hu (by omega)
  exact ⟨_,hZ.1.1,h.side_sub he hZ.1,hz,hw⟩

theorem five (hi : (seen b X).ncard = 5) :
    (Sg \ seen b X).ncard = 5 ∧
    ((rate (perp (hull c (seen b X))) A = 1 ∧ rate (perp (hull c (seen b X))) B = 1 ∧ rate (perp (hull c (seen b X))) C = 2 ∧ coreLine X A = coreLine X B ∧
      readWidth a (byCols P) (Sg \ seen b X) = 4) ∨
    (rate (perp (hull c (seen b X))) A + rate (perp (hull c (seen b X))) B + rate (perp (hull c (seen b X))) C = 5 ∧ readWidth a (byCols P) (Sg \ seen b X) = 5)) ∧
    ∃ Z ∈ Bg, Z.rank = 1 ∧ wt b Z = 3 := by
  have := h.choices;have := h.w_dim
  have := h.first.quota;have := h.second.quota;have := h.third.quota
  have := h.cost;have := read_le a (byCols P) (Sg \ seen b X)
  obtain ⟨_,ha,hb,hh⟩ := h.bounds3
  by_cases hr : 5 ≤ readWidth a (byCols P) (Sg \ seen b X)
  · have hl : ∃ Z ∈ Bg, Z.rank = 1 ∧ wt b Z = 3 := by
      by_cases hA : rate (perp (hull c (seen b X))) A = 1
      · obtain ⟨Z,hZ,_,ht⟩ := h.lone hi h.first hA hr;exact ⟨_,hZ,ht⟩
      by_cases hB : rate (perp (hull c (seen b X))) B = 1
      · obtain ⟨Z,hZ,_,ht⟩ := h.lone hi h.second hB hr;exact ⟨_,hZ,ht⟩
      obtain ⟨Z,hZ,_,ht⟩ := h.lone hi h.third (by omega) hr;exact ⟨_,hZ,ht⟩
    refine ⟨by omega,Or.inr ⟨?_,by omega⟩,hl⟩
    by_contra hn
    obtain ⟨he,hL⟩ := hh.resolve_right (by rintro ⟨_,_⟩;omega)
    have := h.repeated hi hL (by omega);omega
  obtain ⟨he,hL⟩ := hh.resolve_right (by rintro ⟨_,_⟩;omega)
  obtain ⟨h₁,h₂,Z,hZ,_,hz,hw⟩ := h.repeated hi hL (by omega)
  exact ⟨h₂,Or.inl ⟨by omega,by omega,by omega,hL,h₁⟩,_,hZ,hz,hw⟩

end AtPorts

end

theorem AtCaps.heavy_twelve' (h : AtCaps I) (hf : Formula a b c)
    (hn : Fintype.card I ≤ 22) (hp : finrank F₃ P = 2)
    (hl : S ≤ byRows P) (hd : 3 ≤ finrank F₃ S) (hs : active a S ⊆ s)
    (hu : ∀ X ∈ S, X ≠ 0 → 5 ≤ wt a X) : 12 ≤ s.ncard := by
  refine h.heavy_twelve hf.flip hn hp (S := turn S)
    (fun _ hx => flip_rows.mp (hl (turn_mem.mp hx))) (by rw [turn_dim];exact hd)
    (by rw [flip_active];exact hs) ?_
  intro X hx hx'
  have ht := hu _ (turn_mem.mp hx) (fun he => hx' (transpose_eq_zero.mp he))
  simpa only [wt_transpose,transpose_transpose] using
    (show 5 ≤ wt (flipList a) Xᵀᵀ by rw [wt_transpose];exact ht)

section

open AtPort

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem nine_atom (hi : (seen b X).ncard = 9) :
    ∃ Z ∈ side Bg b l, Z.rank = 1 ∧ wt b Z = 3 := by
  obtain ⟨_,_,_,_,he,hv⟩ := h.nine hi
  have hs : active b (side Bg b l) ⊆ (sᶜ \ {l}) ∪ (seen b X) := by
    have hh := (read_zero _ _ _).mp hv
    intro m hm
    exact (h.side_seen hm).imp_right fun hg => by_contra fun hn => hh ⟨hg,hn⟩ hm
  by_contra hn
  have ht := h.caps.heavy_twelve' h.formula.cycle h.length (plane_normal h.first.line_dim)
    (h.side_sub he) h.side_dim hs (fun Y hY hY' => Residual.any_weight
      h.formula.cycle h.length hY' fun hh => hn ⟨_,hY,hh⟩)
  have := Set.ncard_union_le (sᶜ \ {l}) (seen b X)
  rw [Set.ncard_sdiff_singleton_of_mem h.third.inside_j,h.inside] at this
  omega

end AtPorts

theorem AtQuart.full_size (h : AtQuart a b c Z₀ i P s u T g X) : (Sg).ncard = 10 := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h.ports
  have := Set.ncard_sdiff_add_ncard_of_subset h.on_group
  rcases h.choices with ⟨hi,_⟩|⟨hi,_⟩|⟨hi,_⟩
  · have := (hh.five hi).1;omega
  · have := (hh.seven hi).2.2.2.1;omega
  have := (hh.nine hi).2.2.2.1;omega

end

structure AtStar (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (Y : M F₃) : Prop extends AtFrame a b c Z₀ i P s u where
  rank_y : Y.rank = 1
  weight_y : wt b Y = 3

namespace AtStar

variable (h : AtStar a b c Z₀ i P s u Y)
include h

theorem hits : i ∈ seen b Y := by
  by_contra hn
  have := h.missed Y (by intro he;have := h.rank_y;rw [he,rank_zero] at this;omega) hn
  have := h.weight_y;omega

theorem single : seen b Y ∩ sᶜ = {i} := by
  have ht := Near.atom_meet h.formula.cycle h.rank_y h.weight_y h.rank h.weight
  rw [h.seen_eq] at ht
  exact (Set.eq_of_subset_of_ncard_le (show {i} ⊆ seen b Y ∩ sᶜ from Set.singleton_subset_iff.mpr ⟨h.hits,h.pin⟩)
    (ht.trans (Set.ncard_singleton _).ge)).symm

theorem c_rows : hull c (seen b Y) = byRows (rPart Y) :=
  h.formula.cycle.right_at_min (by rw [h.weight_y,h.rank_y])

theorem a_cols : hull a (seen b Y) = byCols (cPart Y) :=
  h.formula.cycle.left_at_min (by rw [h.weight_y,h.rank_y])

theorem confined : Y ∈ (perp (hull b u)) := by
  have hn : byRows (rPart Y) ⊓ perp (F₃ ∙ Z₀) < byRows (rPart Y) := by
    refine lt_of_le_not_ge inf_le_left fun he => h.seen_eq.ge h.pin ?_
    have ht := he (h.c_rows.le (mem_hull c h.hits))
    exact mem_perp.mp ht.2 _ (mem_span_singleton_self _)
  have he : rectangle P (rPart Y) = byRows (rPart Y) ⊓ perp (F₃ ∙ Z₀) := by
    refine eq_of_le_of_finrank_le (le_inf inf_le_right ?_) ?_
    · have hZ : F₃ ∙ Z₀ ≤ perp (byCols P) := by
        rw [perp_cols,h.normal_eq]
        exact (span_singleton_le_iff_mem _ _).mpr (row_space _)
      exact le_trans inf_le_left (by simpa only [perp_perp] using perp_anti hZ)
    have ht := finrank_lt_finrank_of_lt hn
    rw [rows_dim,rPart_dim,h.rank_y] at ht
    rw [rect_dim h.plane,rPart_dim,h.rank_y]
    exact Nat.le_of_lt_succ ht
  refine mem_perp_hull.mpr fun k hk => by_contra fun hh => ?_
  have hZ : c k ∈ perp (F₃ ∙ Z₀) := by
    refine mem_perp.mpr fun V hV => ?_
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hV
    have hz : trace (c k * Z₀) = 0 := by_contra fun he => h.seen_eq.le he (h.sub hk)
    rw [Matrix.mul_smul,trace_smul,hz,smul_zero]
  exact (h.on_zero (h.sub hk)).mpr (he.ge ⟨h.c_rows.le (mem_hull c hh),hZ⟩).1 hk

theorem pair : (seen b Y ∩ (s \ u)).ncard = 2 := by
  have he : seen b Y ∩ (s \ u) = seen b Y \ (seen b Y ∩ sᶜ) := by
    have := (seen_active b h.confined).trans h.both_sides;grind
  have := Set.ncard_sdiff_add_ncard_of_subset (show seen b Y ∩ sᶜ ⊆ seen b Y from Set.inter_subset_left)
  rw [← he,h.single,Set.ncard_singleton] at this
  have := h.weight_y;unfold wt at *;omega

theorem reach : rectangle P (rPart Y) ≤ hull c (seen b Y ∩ (s \ u)) := by
  have hh := h.computes.supported_rect h.plane (seen b Y ∩ (s \ u))
  have hy : Y ∈ perp (hull b (s \ (seen b Y ∩ (s \ u)))) := by
    refine mem_perp_hull.mpr fun k hk => by_contra fun hn => hk.2 ⟨hn,hk.1,?_⟩
    exact fun hu => hn (mem_perp_hull.mp h.confined _ hu)
  exact (inf_le_inf_left _ (rows_sub (rPart_le.mpr ((right_min.mp le_rfl) hy)))).trans hh

theorem separate (_hx : X.rank = 1) (hs : seen b X ⊆ s) : rPart X ≠ rPart Y := by
  intro he
  have hz : X * Z₀ = 0 := h.formula.cycle.product_disjoint hs h.seen_eq.le
  have hl := at_zero_cols hz
  rw [he,← perp_rows,← h.c_rows] at hl
  exact h.seen_eq.ge h.pin (mem_perp_hull.mp hl _ h.hits)

theorem two (hx : X.rank = 1) (hs : seen b X ⊆ s) :
    2 ≤ readWidth c (byCols (normal (rPart X))) (seen b Y ∩ (s \ u)) := by
  have hh : hull c (seen b Y ∩ (s \ u)) ⊓ perp (byCols (normal (rPart X))) = ⊥ := by
    rw [perp_cols,normal_normal]
    refine eq_bot_iff.mpr fun A hA => ?_
    exact different_rulings hx h.rank_y (h.separate hx hs) hA.2
      (h.c_rows.le (hull_mono c Set.inter_subset_left hA.1))
  have hl := finrank_mono h.reach
  rw [rect_dim h.plane,rPart_dim,h.rank_y,← width] at hl
  have hr := Splice.read_defect c (byCols (normal (rPart X))) (seen b Y ∩ (s \ u))
  rw [hh,finrank_bot] at hr;omega

end AtStar

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem group_rank :
    readWidth a (byCols P) g + finrank F₃ Bg ≤ g.ncard + finrank F₃ (perp (hull b u)) := by
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := h.covered
  have he : s ∩ seen c Z ⊆ g ∪ (u \ g) := by
    have hh := (seen_active c (h.pencil hZ)).trans h.total.le
    exact fun k hk => or_iff_not_imp_left.mpr fun hn =>
      ⟨(hh hk.2).resolve_left (fun hn => hn hk.1),hn⟩
  have hh := h.formula.projected_relations (cols_sends le_rfl) h.outer.le (h.annihilator hZ)
    hz he h.out
  have hm := read_sum b Bg g
  have hl : Bg ⊓ perp (hull b g) ≤ (perp (hull b u)) := by
    rintro Y ⟨hy,hz⟩
    refine mem_perp_hull.mpr fun m hm => ?_
    by_cases hn : m ∈ g
    · exact mem_perp_hull.mp hz _ hn
    exact mem_perp_hull.mp hy _ ⟨hm,hn⟩
  have := finrank_mono hl;omega

theorem over_zero :
    readWidth c (byCols (normal (rPart X))) ((seen b X) ∩ (s \ u)) ≤ finrank F₃ (perp (hull b u)) := by
  let V := byCols P ⊓ perp (hull a g)
  have he : active b (F₃ ∙ X) ∩ active c (byCols (normal (rPart X))) ∩ active a V ⊆ (seen b X) ∩ (s \ u) := by
    rw [active_line]
    refine fun k hk => ⟨hk.1.1,(h.on_group hk.1.1).1,fun hu => ?_⟩
    obtain ⟨A,hA,hk'⟩ := hk.2
    exact hk' (mem_perp_hull.mp hA.2 _ (by_contra fun hn => (h.on_group hk.1.1).2 ⟨hu,hn⟩))
  have hh := AtRead.triple h.formula.cycle he (by rw [active_line];exact Set.inter_subset_left) (by
    intro Y hy Z hz A _
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    rw [Matrix.smul_mul,perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _) hz,
      smul_zero,zero_mul,trace_zero])
  have hd := read_drop a (byCols P) Sg g
  rw [show Sg \ g = (s \ u) from by have := h.toAtGroup.small;grind] at hd
  have ht := read_drop a V (s \ u) ((seen b X) ∩ (s \ u))
  have := read_le a (V ⊓ perp (hull a ((seen b X) ∩ (s \ u)))) ((s \ u) \ ((seen b X) ∩ (s \ u)))
  have := Set.ncard_sdiff_add_ncard_of_subset (show (seen b X) ∩ (s \ u) ⊆ (s \ u) from Set.inter_subset_right)
  have := h.group_rank;have := h.a_width;have := h.zone;have := h.dim
  unfold V at *;omega

end AtQuart

namespace AtZeroPair

variable (h : AtZeroPair a b c Z₀ i P s u T)
include h

theorem used : (s \ u) ⊆ active b (perp (hull b u)) := by
  let t := (s \ u) ∩ active b (perp (hull b u))
  have ht : t ⊆ s := Set.inter_subset_left.trans Set.sdiff_subset
  have he : (perp (hull b u)) = perp (hull b (s \ t)) := by
    refine le_antisymm ?_ (perp_anti (hull_mono b (show u ⊆ s \ t from
      fun _ hh => ⟨h.sub hh,fun hn => hn.1.2 hh⟩)))
    intro Y hy
    refine mem_perp_hull.mpr fun k hk => by_contra fun hn => hk.2 ⟨⟨hk.1,?_⟩,Y,hy,hn⟩
    exact fun hu => hn (mem_perp_hull.mp hy _ hu)
  have hh := Near.columns_bound (t := s \ t) h.formula h.plane h.outer.le
  rw [← he,Set.sdiff_sdiff_cancel_left ht] at hh
  obtain ⟨_,_,Y,hy,_,hr,_,_,hw⟩ := h.pair
  have hs : seen b Y ⊆ sᶜ ∪ t :=
    fun k hk => or_iff_not_imp_left.mpr fun hn => ⟨⟨by_contra hn,fun hu =>
      hk (mem_perp_hull.mp hy _ hu)⟩,_,hy,hk⟩
  have := h.deficiency ht hs
  have := h.caps.dyad_width h.formula.cycle h.length hr
  have := h.column_dim;have := h.dim;have := h.five
  change (seen b Y).ncard = 5 at hw
  have hu := Set.eq_of_subset_of_ncard_le (show t ⊆ (s \ u) from Set.inter_subset_left) (by omega)
  exact hu.ge.trans Set.inter_subset_right

end AtZeroPair

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

section

open AtPort

theorem under_star (hy : AtStar a b c Z₀ i P s u Y) (hs : seen b Y ∩ (s \ u) ⊆ (seen b X)) :
    AtZeroPair a b c Z₀ i P s u T ∧
    hull c ((seen b X) ∩ (s \ u)) ≤ byRows (normal (coreLine X Y)) := by
  let R := seen b Y ∩ (s \ u)
  let U := (seen b X) ∩ (s \ u)
  have hr : R ⊆ U := Set.subset_inter hs Set.inter_subset_right
  have hh := hy.two h.short_rank h.outer_seen
  have ht := h.over_zero
  have hu := h.private_two
  have hw := read_mono c (byCols (normal (rPart X))) hr
  have he : readWidth c (byCols (normal (rPart X))) R = readWidth c (byCols (normal (rPart X))) U ∧ finrank F₃ (perp (hull b u)) = 2 := by
    unfold R U at *;omega
  refine ⟨⟨h.toAtAxis,he.2⟩,?_⟩
  have hl : byCols (normal (rPart X)) ⊓ perp (hull c U) = byCols (normal (rPart X)) ⊓ perp (hull c R) := by
    refine eq_of_le_of_finrank_eq (inf_le_inf_left _ (perp_anti (hull_mono c hr))) ?_
    have := read_sum c (byCols (normal (rPart X))) R
    have := read_sum c (byCols (normal (rPart X))) U
    omega
  have hm : byCols (coreLine X Y) ≤ perp (hull c U) := by
    refine le_trans ?_ (inf_le_right (a := byCols (normal (rPart X))))
    rw [hl]
    refine le_inf (cols_sub inf_le_left) ?_
    exact le_trans (cols_sub (show coreLine X Y ≤ normal (rPart Y) from inf_le_right)) (by
      rw [← perp_rows,← hy.c_rows];exact perp_anti (hull_mono c Set.inter_subset_left))
  rw [← perp_cols];simpa only [perp_perp] using perp_anti hm

theorem other_rows
    (ht : (Sg \ seen b X).ncard ≤ 1) (hl : hull c ((seen b X) ∩ (s \ u)) ≤ byRows (normal L)) :
    (perp (hull b u)) ≤ byRows (normal L) := by
  have he : readWidth c (byCols L) (s \ u) ≤ 1 := by
    have hh := read_drop c (byCols L) (s \ u) ((seen b X) ∩ (s \ u))
    have hz : readWidth c (byCols L) ((seen b X) ∩ (s \ u)) = 0 := by
      rw [← perp_cols] at hl
      refine (read_zero _ _ _).mpr ?_
      rintro m hm ⟨Z,hZ,hz⟩
      exact hz (mem_perp.mp (hl (mem_hull c hm)) _ hZ)
    have h₁ := read_le c (byCols L ⊓ perp (hull c ((seen b X) ∩ (s \ u)))) ((s \ u) \ ((seen b X) ∩ (s \ u)))
    have h₂ := Set.ncard_mono (show (s \ u) \ ((seen b X) ∩ (s \ u)) ⊆ (Sg \ seen b X) from by grind)
    omega
  intro Y hy
  refine mem_rows.mpr fun k p hp => ?_
  by_cases hp0 : p = 0
  · rw [hp0,dotProduct_zero]
  let R := F₃ ∙ p
  have hr : R ≤ L := (span_singleton_le_iff_mem _ _).mpr hp
  have ht' : finrank F₃ (rectangle R (normal P)) <
      finrank F₃ (byCols R ⊓ perp (hull c (s \ u)) : Family F₃) := by
    have := read_subspace c (s \ u) (cols_sub hr)
    have hh := read_sum c (byCols R) (s \ u)
    rw [cols_dim,show finrank F₃ R = 1 from finrank_span_singleton hp0] at hh
    unfold R at *
    rw [line_rect (finrank_span_singleton hp0),h.line]
    omega
  obtain ⟨B,hB,hout⟩ := Lemmata.MatmulRank23.Ternary.outside ht'
  have hu : Y * B ∈ byRows (normal P) := by
    rw [← perp_cols,← h.inner]
    refine hull_mono a ?_ (h.formula.cycle.inter_product ((seen_active b hy).trans h.both_sides)
      (Set.Subset.refl _))
    exact fun _ hk => hk.1.resolve_right fun hn => hk.2 (mem_perp_hull.mp hB.2 _ hn)
  have hc := hB.1
  unfold R at hc
  rw [← fan_image] at hc
  obtain ⟨q,rfl⟩ := hc
  change Y * dy p q ∈ _ at hu
  rw [dy,mul_vecMulVec] at hu
  have hz : Y *ᵥ p = 0 := by_contra fun hn => hout ⟨hB.1,dy_rows ((dy_rows_iff hn).mp hu) p⟩
  exact congrFun hz k

end

theorem off_group :
    readWidth b Bg ((Sg \ seen b X) ∩ g) + 7 ≤ (Sg \ seen b X).ncard + width a (seen b X) := by
  obtain ⟨_,_,_,_,_,Z,hZ,hz⟩ := h.covered
  let V := byCols P ⊓ perp (hull a (seen b X))
  let d := (Sg \ seen b X) ∩ g
  have he : active c (F₃ ∙ Z) ∩ active a V ∩ active b Bg ⊆ d := by
    rw [active_line]
    intro k hk
    have hs := h.outer.le (active_mono a (show V ≤ byCols P from inf_le_left) hk.1.2)
    have hu := h.scope.ge ⟨hs,seen_active c (h.pencil hZ) hk.1.1⟩
    have hg := (h.scope4 hk.2).resolve_left (fun hn => hn hs)
    obtain ⟨A,hA,hA'⟩ := hk.1.2
    exact ⟨⟨hg,fun hi => hA' (mem_perp_hull.mp hA.2 _ hi)⟩,by_contra fun hn => hg.2 ⟨hu,hn⟩⟩
  have hh := AtRead.triple h.formula.cycle.cycle he (by
    rw [active_line];exact Set.inter_subset_right.trans hz) (by
      intro A hA B hB C _
      rw [← trace_mul_cycle]
      exact mem_perp'.mp ((span_singleton_le_iff_mem _ _).mpr (h.annihilator hZ) hA) _
        (cols_sends (show V ≤ byCols P from inf_le_left) hB C))
  have hl := read_drop a (byCols P) Sg (seen b X)
  have ht := read_drop a V (Sg \ seen b X) d
  have := read_le a (V ⊓ perp (hull a d)) ((Sg \ seen b X) \ d)
  have := Set.ncard_sdiff_add_ncard_of_subset (show d ⊆ (Sg \ seen b X) from Set.inter_subset_left)
  have := h.a_width;have := h.a_seen
  unfold d V at *;omega

theorem active_width : 6 ≤ readWidth a (byCols P) (Sg ∩ active b Bg) := by
  refine h.in_zone (Set.inter_subset_left.trans Set.sdiff_subset)
    ((Set.ncard_mono Set.inter_subset_left).trans h.zone.2) (h.dim.ge.trans (finrank_mono ?_))
  intro Y hy
  refine mem_perp_hull.mpr fun k hk => by_contra fun hn => hk.2 ⟨?_,Y,hy,hn⟩
  exact (h.scope4 (seen_active b hy hn)).resolve_left fun he => he hk.1

theorem hits_rest : 1 ≤ readWidth b Bg (Sg \ seen b X) := by
  by_contra! hn
  have hh := (read_zero _ _ _).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn))
  have hs : Sg ∩ active b Bg ⊆ (seen b X) :=
    fun _ hj => by_contra fun he => hh ⟨hj.1,he⟩ hj.2
  have := h.active_width.trans (read_mono _ _ hs)
  have := h.a_seen;have := h.choices
  omega

theorem star_side (hy : AtStar a b c Z₀ i P s u Y) (hs : seen b Y ∩ (s \ u) ⊆ (seen b X))
    (ht : (Sg \ seen b X).ncard ≤ 1) (hl : L ≤ AtPort.coreLine X Y) :
    AtZeroPair a b c Z₀ i P s u T ∧ (perp (hull b u)) ≤ byRows (normal L) := by
  obtain ⟨hh,hp⟩ := h.under_star hy hs
  exact ⟨hh,h.other_rows ht (hp.trans (rows_sub fun _ h _ hy => h _ (hl hy)))⟩

end AtQuart

section

open AtPort

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem side_exact (he : coreLine X A = coreLine X B) :
    Bg ⊓ byRows (normal (coreLine X A)) = side Bg b l := by
  refine (eq_of_le_of_finrank_le (le_inf (side_le _ b l) (h.side_sub he)) ?_).symm
  have hh : Bg ⊓ byRows (normal (coreLine X A)) < Bg := by
    refine lt_of_le_not_ge inf_le_left fun hu => ?_
    have ht := finrank_mono (right_min.mpr (hu.trans inf_le_right))
    rw [h.right,finrank_top,dimV,plane_normal h.first.line_dim] at ht
    omega
  have ht := finrank_lt_finrank_of_lt hh
  rw [h.dim] at ht
  exact (Nat.le_of_lt_succ ht).trans h.side_dim

theorem no_nine (hi : (seen b X).ncard = 9) : False := by
  obtain ⟨_,_,_,ho,he,hr⟩ := h.nine hi
  obtain ⟨Y,hy,hY,hY'⟩ := h.nine_atom hi
  have hs : AtStar a b c Z₀ i P s u Y := ⟨h.toAtFrame,hY,hY'⟩
  have hn := (read_zero _ _ _).mp hr
  have ht : seen b Y ∩ (s \ u) ⊆ (seen b X) := fun k hk =>
    by_contra fun hh => hn ⟨⟨hk.2.1,fun hu => hk.2.2 hu.1⟩,hh⟩ (seen_active b hy hk.1)
  have hl : coreLine X A ≤ coreLine X Y :=
    le_inf inf_le_left (fun _ hx _ hy' =>
      (dotProduct_comm _ _).trans ((rPart_le.mpr (h.side_sub he hy)) hy' _ hx))
  obtain ⟨hk,hp⟩ := h.star_side hs ht ho.le hl
  have hh : (perp (hull b u)) ≤ side Bg b l := (h.side_exact he) ▸
    le_inf (perp_anti (hull_mono b Set.sdiff_subset)) hp
  have hsub : (Sg \ seen b X) ⊆ g := by
    intro m hm
    by_contra hv
    have hu : m ∈ (s \ u) := ⟨hm.1.1,fun h => hm.1.2 ⟨h,hv⟩⟩
    exact hn hm (active_mono _ hh (hk.used hu))
  have hc := h.off_group
  rw [Set.inter_eq_self_of_subset_left hsub] at hc
  have := h.hits_rest;have := h.choices
  omega

end AtPorts

end

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

open AtPort

theorem covers_rest (hA : AtPort a b c Z₀ i P s u T g X j A)
    (hB : AtPort a b c Z₀ i P s u T g X k B)
    (hC : AtPort a b c Z₀ i P s u T g X l C)
    (hn : sᶜ = {j,k,l}) :
    Bg ≤ F₃ ∙ X ⊔ F₃ ∙ A ⊔ F₃ ∙ B ⊔ F₃ ∙ C := by
  refine h.all_here (mem_sup_left (mem_sup_left (mem_sup_left (mem_span_singleton_self _)))) ?_
  intro m hm
  rw [hn] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨_,hA,mem_sup_left (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))⟩
  · exact ⟨_,hB,mem_sup_left (mem_sup_right (mem_span_singleton_self _))⟩
  exact ⟨_,hC,mem_sup_right (mem_span_singleton_self _)⟩

omit h in
theorem hit_cost (hC : AtPort a b c Z₀ i P s u T g X l C)
    (hU : finrank F₃ S ≤ 6) (hV : byCols (cPart (a l)) ⊔ S = ⊤)
    (hr : 1 ≤ rate (perp (hull c (seen b X))) C) :
    ¬ send (perp (hull c (seen b X))) C ≤ S ⊔ F₃ ∙ a l := by
  intro hl
  have hh := AtPorts.grow hC.span S
  rw [hV,finrank_top,dimM,cols_dim,hC.atom_line,hC.quota.1] at hh
  have he := finrank_mono (sup_le hl le_sup_left)
  have := dim_join S (F₃ ∙ a l)
  have := dim_line_le (K := F₃) (a l)
  omega

theorem rest_term (hy : Y ∈ Bg) (hz : Z ∈ (perp (hull c (seen b X)))) (hY : Y ∈ perp (hull b (Sg \ seen b X))) :
    Y * Z ∈ hull a sᶜ := by
  refine hull_mono a ?_ (h.formula.cycle.inter_product (Set.Subset.refl _) (Set.Subset.refl _))
  rintro k ⟨hk,hk'⟩
  exact ((seen_active b hy).trans h.scope4 hk).resolve_right fun hg =>
    hk (mem_perp_hull.mp hY _ ⟨hg,fun hi => hk' (mem_perp_hull.mp hz _ hi)⟩)

theorem last_missing (hA : AtPort a b c Z₀ i P s u T g X j A)
    (hB : AtPort a b c Z₀ i P s u T g X k B)
    (hC : AtPort a b c Z₀ i P s u T g X l C)
    (hn : sᶜ = {j,k,l}) (hj : j ≠ l) (hk : k ≠ l)
    (hV : byCols (cPart (a l)) ⊔ (byCols (cPart (a j)) ⊔ byCols (cPart (a k))) = ⊤)
    (hr : 1 ≤ rate (perp (hull c (seen b X))) C) (hy : Y ∈ Bg) (hY : Y ∈ perp (hull b (Sg \ seen b X))) :
    l ∉ seen b Y := by
  let S := byCols (cPart (a j)) ⊔ byCols (cPart (a k))
  have hs : finrank F₃ S ≤ 6 := by
    have := dim_join (byCols (cPart (a j))) (byCols (cPart (a k)))
    rw [cols_dim,hA.atom_line,cols_dim,hB.atom_line] at this
    exact this
  have ht : hull a sᶜ ≤ S ⊔ F₃ ∙ a l := by
    rw [hn];refine hull_le.mpr ?_
    rintro _ (rfl|rfl|rfl)
    · exact mem_sup_left (mem_sup_left (columns _))
    · exact mem_sup_left (mem_sup_right (columns _))
    exact mem_sup_right (mem_span_singleton_self _)
  obtain ⟨U,hU,V,hV',rfl⟩ := Submodule.mem_sup.mp (h.covers_rest hA hB hC hn hy)
  obtain ⟨v,rfl⟩ := mem_span_singleton.mp hV'
  have hu : ∀ Z ∈ (perp (hull c (seen b X))), U * Z ∈ S := by
    intro Z hZ
    obtain ⟨H,hH,B',hB',rfl⟩ := Submodule.mem_sup.mp hU
    obtain ⟨X',hX',A',hA',rfl⟩ := Submodule.mem_sup.mp hH
    obtain ⟨x,rfl⟩ := mem_span_singleton.mp hX'
    obtain ⟨y,rfl⟩ := mem_span_singleton.mp hA'
    obtain ⟨z,rfl⟩ := mem_span_singleton.mp hB'
    have h₀ : X * Z = 0 := perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _) (h.w_sub hZ)
    rw [add_mul,add_mul,Matrix.smul_mul,h₀,smul_zero,zero_add,Matrix.smul_mul,Matrix.smul_mul]
    exact add_mem (mem_sup_left (smul_mem _ _ (hA.span ⟨Z,hZ,rfl⟩)))
      (mem_sup_right (smul_mem _ _ (hB.span ⟨Z,hZ,rfl⟩)))
  have hv : v = 0 := by
    by_contra hn'
    apply hit_cost hC hs hV hr
    rintro _ ⟨Z,hZ,rfl⟩
    have hh := ht (h.rest_term hy hZ hY)
    rw [add_mul,Matrix.smul_mul] at hh
    have hv := sub_mem hh (mem_sup_left (hu Z hZ))
    rw [add_sub_cancel_left] at hv
    exact (smul_mem_iff _ hn').mp hv
  rw [hv,zero_smul,add_zero]
  have hl : F₃ ∙ X ⊔ F₃ ∙ A ⊔ F₃ ∙ B ≤ perp (hull b {l}) := by
    refine sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_perp_hull.mpr ?_))
      ((span_singleton_le_iff_mem _ _).mpr (mem_perp_hull.mpr ?_)))
      ((span_singleton_le_iff_mem _ _).mpr (mem_perp_hull.mpr ?_))
    · rintro _ rfl;exact by_contra fun h₀ => hC.inside_j (h.outer_seen h₀)
    · rintro _ rfl;exact by_contra fun h₀ => hj (Eq.symm (hA.single.le ⟨h₀,hC.inside_j⟩))
    rintro _ rfl;exact by_contra fun h₀ => hk (Eq.symm (hB.single.le ⟨h₀,hC.inside_j⟩))
  exact fun he => he (mem_perp_hull.mp (hl hU) _ rfl)

end AtQuart

section

open AtPort

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem positive (hi : (seen b X).ncard ≠ 9) :
    1 ≤ rate (perp (hull c (seen b X))) A ∧ 1 ≤ rate (perp (hull c (seen b X))) B ∧ 1 ≤ rate (perp (hull c (seen b X))) C := by
  rcases h.choices with ⟨he,_⟩|⟨he,_⟩|⟨he,_⟩
  · have := h.first.quota;have := h.second.quota;have := h.third.quota
    have := (h.five he).2.1;omega
  · have := h.seven he;omega
  contradiction

theorem outer_inj (hi : (seen b X).ncard ≠ 9) : Bg ⊓ perp (hull b (Sg \ seen b X)) ≤ F₃ ∙ X := by
  obtain ⟨hj,hk,hl⟩ := h.distinct
  have hn := h.names
  obtain ⟨ha,hb,hc⟩ := h.positive hi
  rw [← h.span_x]
  rintro Y ⟨hy,hY⟩
  refine ⟨hy,mem_perp_hull.mpr ?_⟩
  rw [hn]
  rintro _ (rfl|rfl|rfl)
  · exact not_not.mp (h.last_missing h.second h.third h.first (by grind) hj.symm hk.symm
      (by rw [← sup_assoc,h.full]) ha hy hY)
  · exact not_not.mp (h.last_missing h.first h.third h.second (by grind) hj hl.symm
      (by rw [sup_left_comm,← sup_assoc,h.full]) hb hy hY)
  exact not_not.mp (h.last_missing h.first h.second h.third hn hk hl
    (by rw [sup_comm,h.full]) hc hy hY)

theorem outer_cost (hi : (seen b X).ncard ≠ 9) : 3 ≤ readWidth b Bg (Sg \ seen b X) := by
  have := (finrank_mono (h.outer_inj hi)).trans (dim_line_le X)
  have := read_sum b Bg (Sg \ seen b X);have := h.dim
  omega

end AtPorts

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem cost3 : 3 ≤ readWidth b Bg (Sg \ seen b X) := by
  obtain ⟨_,_,_,_,_,_,ht⟩ := h.ports
  exact ht.outer_cost ht.no_nine

end AtQuart

end

structure AtSeven (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) : Prop
    extends AtQuart a b c Z₀ i P s u T g X where
  size : (seen b X).ncard = 7

structure AtPick (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X : M F₃) (j : I) (Y : M F₃) : Prop
    extends AtSeven a b c Z₀ i P s u T g X where
  pos : j ∈ ((s \ (u \ g)) \ seen b X)
  local_y : Y ∈ (perp (hull b (u \ g)))
  at_j : trace (b j * Y) = 1
  off : ∀ k ∈ ((s \ (u \ g)) \ seen b X), k ≠ j → trace (b k * Y) = 0

namespace AtSeven

variable (h : AtSeven a b c Z₀ i P s u T g X)
include h

theorem three : (Sg \ seen b X).ncard = 3 ∧ readWidth a (byCols P) (Sg \ seen b X) = 3 := by
  obtain ⟨_,_,_,_,_,_,hp⟩ := h.ports
  exact (hp.seven h.size).2.2.2

theorem four : finrank F₃ (perp (hull c (seen b X))) = 4 := by
  have := h.size;have := h.choices;have := h.w_dim;omega

theorem read_top : (Bg).map (words b (Sg \ seen b X)) = ⊤ := by
  exact eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by
    rw [finrank_pi,Set.fintypeCard_eq_ncard,h.three.1];exact h.cost3))

theorem pick (hj : j ∈ (Sg \ seen b X)) : ∃ Y, AtPick a b c Z₀ i P s u T g X j Y := by
  let f : ↥(Sg \ seen b X) → F₃ := fun k => if k.val = j then 1 else 0
  obtain ⟨Y,hy,hf⟩ : f ∈ (Bg).map (words b (Sg \ seen b X)) := by rw [h.read_top];trivial
  exact ⟨_,h,hj,hy,(congrFun hf ⟨_,hj⟩).trans (ite_eq_left rfl),
    fun k hk hn => (congrFun hf ⟨k,hk⟩).trans (ite_eq_right hn)⟩

theorem outer_inj : Bg ⊓ perp (hull b (Sg \ seen b X)) ≤ F₃ ∙ X := by
  obtain ⟨_,_,_,_,_,_,hp⟩ := h.ports
  exact hp.outer_inj hp.no_nine

end AtSeven

section

open AtPort

namespace AtSeven

variable (h : AtSeven a b c Z₀ i P s u T g X)
include h

theorem all_picks {R : Family F₃} (hx : X ∈ R)
    (hy : ∀ j ∈ (Sg \ seen b X), ∃ Y, AtPick a b c Z₀ i P s u T g X j Y ∧ Y ∈ R) :
    Bg ≤ R := by
  let V := Bg ⊓ R
  have hh : V.map (words b (Sg \ seen b X)) = ⊤ := by
    refine top_unique ?_
    intro w _
    have hl : ∀ j : ↥(Sg \ seen b X), Pi.single j (1 : F₃) ∈ V.map (words b (Sg \ seen b X)) := by
      intro j
      obtain ⟨Y,hY,hy⟩ := hy _ j.property
      refine ⟨_,⟨hY.local_y,hy⟩,funext fun k => ?_⟩
      by_cases he : k = j
      · subst k;rw [Pi.single_eq_same];exact hY.at_j
      rw [Pi.single_eq_of_ne he]
      exact hY.off _ k.property (fun hv => he (Subtype.ext hv))
    have he : w = ∑ j : ↥(Sg \ seen b X), w j • Pi.single j 1 := by
      ext k
      rw [Finset.sum_apply,Finset.sum_eq_single k]
      · simp
      · intro j _ hj;simp [Pi.single_eq_of_ne (Ne.symm hj)]
      simp
    rw [he];exact Submodule.sum_mem _ fun j _ => smul_mem _ _ (hl j)
  have hk : F₃ ∙ X ≤ V ⊓ perp (hull b (Sg \ seen b X)) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨⟨h.here,hx⟩,mem_perp_hull.mpr
      fun _ hk => by_contra fun hn => hk.2 hn⟩
  have ht := finrank_mono hk
  rw [finrank_span_singleton (show X ≠ 0 from by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)] at ht
  have hu := read_sum b V (Sg \ seen b X)
  rw [readWidth,hh,finrank_top,finrank_pi,Set.fintypeCard_eq_ncard,h.three.1] at hu
  refine le_trans (eq_of_le_of_finrank_le (show V ≤ Bg from inf_le_left) ?_).ge inf_le_right
  rw [h.dim];omega

end AtSeven

namespace AtPick

variable (h : AtPick a b c Z₀ i P s u T g X j Y)
include h

theorem hits : j ∈ seen b Y := show trace (b j * Y) ≠ 0 by rw [h.at_j];exact one_ne_zero

theorem zone_y : seen b Y ⊆ sᶜ ∪ insert j (seen b X) := by
  intro k hk
  exact ((seen_active b h.local_y).trans h.scope4 hk).imp_right fun hg =>
    or_iff_not_imp_left.mpr fun hn => by_contra fun ht => hk (h.off _ ⟨hg,ht⟩ hn)

theorem nonzero : Y * Z₀ ≠ 0 := by
  intro he
  have hh : Y ∈ perp (hull b sᶜ) := by
    refine mem_perp_hull.mpr fun k hk => by_contra fun hn => ?_
    have ht := h.formula.cycle.inter_relation (Set.inter_subset_right.trans h.seen_eq.le)
      ⟨hn,h.seen_eq.ge hk⟩ he
    exact ht.ne h.inner_free
  have hs : Y ∈ F₃ ∙ X := h.span_x.le ⟨h.local_y,hh⟩
  exact h.pos.2 (by rw [← active_line];exact seen_active _ hs h.hits)

theorem image : send (perp (hull c (seen b X))) Y ≤ hull a (sᶜ ∪ {j}) := by
  rintro _ ⟨Z,hZ,rfl⟩
  have he := (seen_active c hZ).trans AtQuart.on_rest
  exact hull_mono _ (show (sᶜ ∪ insert j (seen b X)) ∩ (seen b X)ᶜ ⊆ sᶜ ∪ {j} from by grind)
    (h.formula.cycle.inter_product h.zone_y he)

theorem in_image : send (perp (hull c (seen b X))) Y ≤ byCols ((normal (rPart X)).map Y.mulVecLin) := by
  rintro _ ⟨Z,hz,rfl⟩
  apply cPart_le.mp
  rintro _ ⟨p,rfl⟩
  rw [LinearMap.mulLeft_apply,mulVecLin_apply,← mulVec_mulVec]
  exact ⟨_,column_value (h.w_sub hz) p,rfl⟩

theorem thin : finrank F₃ ((normal (rPart X)).map Y.mulVecLin) = 1 := by
  have hm := dim_map Y.mulVecLin (normal (rPart X))
  rw [h.plane_x] at hm
  have hn := rank_nonzero h.nonzero
  have hk := finrank_mono (cPart_le.mpr (h.in_image ⟨Z₀,h.base,rfl⟩))
  rw [LinearMap.mulLeft_apply,cPart_dim] at hk
  by_contra hne
  have he : (normal (rPart X)) ⊓ Y.mulVecLin.ker = ⊥ := by
    have hp : finrank F₃ ((normal (rPart X)).map Y.mulVecLin) = 2 := by omega
    rw [hp] at hm
    exact Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (show 2 + _ = 2 + 0 from hm))
  have ht : (perp (hull c (seen b X))) ⊓ (LinearMap.mulLeft F₃ Y).ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro Z ⟨hz,hz'⟩
    have hu : cPart Z ≤ ⊥ := he ▸ le_inf (cPart_le.mpr (h.w_sub hz))
      (mul_zero_columns.mp (show Y * Z = 0 from hz'))
    have hd := finrank_mono hu
    rw [cPart_dim,finrank_bot] at hd
    exact by_contra fun hh => (rank_nonzero hh).not_ge hd
  have hu := dim_map (LinearMap.mulLeft F₃ Y) (perp (hull c (seen b X)))
  rw [ht,finrank_bot,h.four] at hu
  have ha := width_union a sᶜ {j}
  have := h.inner_free;have := h.inside;have := (width_le a {j}).trans (Set.ncard_singleton _).le
  have hh : send (perp (hull c (seen b X))) Y = hull a (sᶜ ∪ {j}) :=
    eq_of_le_of_finrank_le h.image (by rw [← width];unfold send;omega)
  have hl := (hull_mono a (Set.subset_union_left (t := {j}) (s := sᶜ))).trans
    (hh.ge.trans h.in_image)
  rw [h.inner,perp_cols] at hl
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim h.line.ge
  have hb : (normal (rPart X)).map Y.mulVecLin = ⊤ :=
    top_unique fun _ _ => (dy_cols_iff hp0).mp (hl (dy_rows hp _))
  rw [hb,finrank_top,dimV] at hm
  omega

theorem line : finrank F₃ (coreLine X Y) = 1 := by
  have hh := dim_map Y.mulVecLin (normal (rPart X))
  rw [h.thin,h.plane_x,AtPort.ker_eq] at hh
  exact Nat.add_left_cancel (show 1 + _ = 1 + 1 from hh)

theorem y_cols : cPart (Y * Z₀) = (normal (rPart X)).map Y.mulVecLin :=
  eq_of_le_of_finrank_le (cPart_le.mpr (h.in_image ⟨_,h.base,rfl⟩))
    (h.thin.le.trans (rank_nonzero h.nonzero))

theorem active_j : j ∈ active c (perp (hull c (seen b X))) := by
  by_contra hn
  have hl : send (perp (hull c (seen b X))) Y ≤ rectangle ((normal (rPart X)).map Y.mulVecLin) (normal P) := by
    refine le_inf h.in_image ?_
    rintro _ ⟨Z,hZ,rfl⟩
    rw [← perp_cols,← h.inner]
    have hs := (seen_active c hZ).trans AtQuart.on_rest
    refine hull_mono a ?_ (h.formula.cycle.inter_product h.zone_y (Set.Subset.refl _))
    exact fun m hm => hm.1.resolve_right (by
      rintro (rfl|hi)
      · exact hn (seen_active c hZ hm.2)
      exact hs hm.2 hi)
  have ht := finrank_mono hl
  rw [line_rect h.thin,h.toAtFrame.line] at ht
  have hm := dim_map (LinearMap.mulLeft F₃ Y) (perp (hull c (seen b X)))
  rw [h.four] at hm
  have hh : (perp (hull c (seen b X))) ⊓ (LinearMap.mulLeft F₃ Y).ker ≤ byCols (coreLine X Y) := by
    rintro Z ⟨hz,hz'⟩
    exact cPart_le.mp (le_inf (cPart_le.mpr (h.w_sub hz)) (cPart_le.mpr (at_zero_cols
      (show Y * Z = 0 from hz'))))
  have hk := eq_of_le_of_finrank_le hh (by rw [cols_dim,h.line];unfold send at ht;omega)
  have hu : hull c (seen b X) ≤ byRows (normal (coreLine X Y)) := by
    rw [← perp_cols]
    simpa only [perp_perp] using perp_anti (hk.ge.trans inf_le_left)
  have hv : hull c (insert j (seen b X)) ≤ byRows (normal (coreLine X Y)) := by
    refine hull_le.mpr ?_
    rintro m (rfl|hi)
    · apply hu
      simpa only [perp_perp] using inactive.mp hn
    exact hu (mem_hull c hi)
  have hh' := h.caps.physical h.formula.cycle.cycle (plane_normal h.line) hv
  rw [Set.ncard_insert_of_notMem h.pos.2,h.size] at hh'
  omega

end AtPick

end

namespace AtQuart

variable (h : AtQuart a b c Z₀ i P s u T g X)
include h

theorem image_z : byRows (normal P) ≤ (Bg).map (LinearMap.mulRight F₃ Z₀) := by
  rw [← perp_cols,← h.inner]
  refine hull_le.mpr fun k hk => ?_
  obtain ⟨Y,hY⟩ := h.port hk
  exact ⟨_,hY.local_y,hY.answer⟩

theorem hits_z (hA : A ≠ 0) : ∃ Y ∈ Bg, A * (Y * Z₀) ≠ 0 := by
  by_contra! hh
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.line.ge
  refine hA (Matrix.ext_of_mulVec_single fun k => ?_)
  obtain ⟨Y,hy,he⟩ := h.image_z (dy_rows hq (Pi.single k 1))
  have hz := hh Y hy
  rw [LinearMap.mulRight_apply] at he
  rw [he,dy,mul_vecMulVec] at hz
  rw [zero_mulVec]
  exact by_contra fun hn => dy_ne hn hq0 hz

theorem aligned : ∃ Y ∈ Bg, Y * Z₀ ≠ 0 ∧ Y * Z₀ ∈ byCols (cPart X) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim ((cPart_dim _).trans h.short_rank).ge
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.line.ge
  obtain ⟨Y,hy,he⟩ := h.image_z (dy_rows hq p)
  rw [LinearMap.mulRight_apply] at he
  exact ⟨_,hy,he.symm ▸ dy_ne hp0 hq0,he.symm ▸ dy_cols hp q⟩

theorem one_term (hA : A ∈ byCols P) (hA' : seen a A ∩ Sg ⊆ {j}) (hy : Y ∈ Bg) :
    A * Y = (trace (a j * A) * trace (b j * Y)) • c j := by
  rw [h.formula.output,Finset.sum_eq_single j]
  · intro k _ hne
    by_cases hn : k ∈ seen a A
    · have he : trace (b k * Y) = 0 := by
        refine by_contra fun hk => hne (hA' ⟨hn,?_⟩)
        exact ((seen_active b hy).trans h.scope4 hk).resolve_left fun ht =>
          ht (h.outer.le (seen_active a hA hn))
      rw [he,mul_zero,zero_smul]
    rw [show trace (a k * A) = 0 from not_not.mp hn,zero_mul,zero_smul]
  simp

end AtQuart

section

open AtPort

namespace AtSeven

variable (h : AtSeven a b c Z₀ i P s u T g X)
include h

theorem solo (hA : A ∈ byCols P) (hs : seen a A ∩ Sg ⊆ {j})
    (hx : A * X = 0) (hn : A ≠ 0)
    (hy : Y ∈ Bg) (hj : j ∈ seen b Y) (hz : Y * Z₀ ∈ byCols (cPart X)) :
    False := by
  obtain ⟨B,hB,hB'⟩ := h.hits_z hn
  have he : A * (Y * Z₀) = 0 := mul_zero_columns.mpr
    ((cPart_le.mpr hz).trans (mul_zero_columns.mp hx))
  rw [← Matrix.mul_assoc,h.one_term hA hs hy,Matrix.smul_mul] at he
  rw [← Matrix.mul_assoc,h.one_term hA hs hB,Matrix.smul_mul] at hB'
  exact hB' ((smul_eq_zero.mp he).elim (fun ha => by
    rw [(mul_eq_zero.mp ha).resolve_right hj,zero_mul,zero_smul]) (fun hz => by rw [hz,smul_zero]))

theorem rank_i : readWidth a (byCols P) (seen b X) = 4 := by
  have hh : readWidth a (byCols P) (seen b X) ≤ 4 := by
    have := h.choices;have := h.size;have := h.a_seen;omega
  by_contra hn
  let V := byCols P ⊓ perp (hull a (seen b X))
  have he : V.map (words a (Sg \ seen b X)) = ⊤ := by
    apply eq_top_of_finrank_eq
    rw [finrank_pi,Set.fintypeCard_eq_ncard,h.three.1]
    have := read_drop a (byCols P) Sg (seen b X)
    have := h.a_width;have := (read_le a V (Sg \ seen b X)).trans h.three.1.le
    change readWidth a V (Sg \ seen b X) = 3
    unfold V at *;omega
  obtain ⟨Y,hy,hz,hY⟩ := h.aligned
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ (Sg \ seen b X), j ∈ seen b Y := by
    by_contra! hmiss
    have ht := h.outer_inj ⟨hy,mem_perp_hull.mpr fun k hk => not_not.mp (hmiss k hk)⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    exact hz (by rw [Matrix.smul_mul,h.killed,smul_zero])
  let f : ↥(Sg \ seen b X) → F₃ := fun k => if k.val = j then 1 else 0
  obtain ⟨A,hA,hf⟩ : f ∈ V.map (words a (Sg \ seen b X)) := by rw [he];trivial
  have ht : seen a A ∩ Sg ⊆ {j} := by
    rintro k ⟨hk,hk'⟩
    have ho : k ∈ (Sg \ seen b X) := ⟨hk',fun hi => hk (mem_perp_hull.mp hA.2 _ hi)⟩
    exact by_contra fun hn => hk ((congrFun hf ⟨_,ho⟩).trans (ite_eq_right hn))
  have hx : A * X = 0 := h.formula.product_disjoint
    (show seen a A ⊆ (seen b X)ᶜ from fun k hk hi => hk (mem_perp_hull.mp hA.2 _ hi))
    (by rw [compl_compl])
  have hu : trace (a j * A) = 1 := (congrFun hf ⟨_,hj⟩).trans (ite_eq_left rfl)
  exact h.solo hA.1 ht hx (by intro he;rw [he,mul_zero,trace_zero] at hu;exact zero_ne_one hu)
    hy hj' hY

end AtSeven

namespace AtPick

variable (h : AtPick a b c Z₀ i P s u T g X j Y)
include h

theorem entry (ha : A ∈ byCols P) (hz : Z ∈ (perp (hull c (seen b X)))) :
    trace (A * Y * Z) = trace (a j * A) * trace (c j * Z) := by
  rw [h.formula,Finset.sum_eq_single j,h.at_j,mul_one]
  · intro k _ hne
    by_cases hn : k ∈ seen b Y
    · rcases h.zone_y hn with hi|hi
      · rw [show trace (a k * A) = 0 from by_contra fun hh =>
          hi (h.outer.le (seen_active a ha hh)),zero_mul,zero_mul]
      rw [mem_perp_hull.mp hz _ (hi.resolve_left hne),mul_zero]
    rw [show trace (b k * Y) = 0 from not_not.mp hn,mul_zero,zero_mul]
  simp

theorem kills (ha : A ∈ byCols P) (hz : A * (Y * Z₀) = 0) : trace (a j * A) = 0 := by
  obtain ⟨Z,hZ,hz'⟩ := h.active_j
  have he : Y * Z ∈ byCols (cPart (Y * Z₀)) := by
    rw [h.y_cols];exact h.in_image ⟨_,hZ,rfl⟩
  have hh := h.entry ha hZ
  rw [Matrix.mul_assoc,mul_zero_columns.mpr ((cPart_le.mpr he).trans (mul_zero_columns.mp hz)),
    trace_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_right hz'

theorem restricted (ha : rectangle P (normal L) ≤ perp (F₃ ∙ a j)) :
    Y * Z₀ ∈ byCols L := by
  by_contra hn
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ normal L, q ∉ normal (cPart (Y * Z₀)) := by
    by_contra! hh
    apply hn
    rw [← normal_normal L]
    exact cPart_le.mp (fun _ hx _ hy => (dotProduct_comm _ _).trans (hh _ hy _ hx))
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim ((h.y_cols ▸ h.thin : finrank F₃ (cPart (Y * Z₀)) = 1).ge)
  have he : cPart (Y * Z₀) = F₃ ∙ p :=
    (eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp) (by
      rw [finrank_span_singleton hp0,h.y_cols,h.thin])).symm
  have hqp : q ⬝ᵥ p ≠ 0 := by
    intro hz;apply hq';rw [he]
    intro r hr
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hr
    rw [dotProduct_smul,hz,smul_zero]
  obtain ⟨Z,hZ,hz⟩ := h.active_j
  have hl : Y * Z ∈ byCols (F₃ ∙ p) := by rw [← he,h.y_cols];exact h.in_image ⟨_,hZ,rfl⟩
  rw [← fan_image] at hl
  obtain ⟨v,hv⟩ := hl
  change dy p v = Y * Z at hv
  obtain ⟨B,hB,hb⟩ := h.outer.ge h.pos.1.1
  have hm (r : V F₃) (hr : r ∈ P) : trace (a j * dy r q) = 0 :=
    (trace_mul_comm _ _).trans (mem_perp.mp (ha ⟨dy_cols hr q,dy_rows hq r⟩) _ (mem_span_singleton_self _))
  have hk : ∀ r ∈ P, trace (dy r q * dy p v) = 0 := by
    intro r hr
    rw [hv,← Matrix.mul_assoc,h.entry (dy_cols hr _) hZ,hm _ hr,zero_mul]
  have hu : v ∈ normal P := by
    intro r hr
    have hh := hk r hr
    rw [dy,dy,mul_vecMulVec,vecMulVec_mulVec,trace_vecMulVec,smul_dotProduct] at hh
    change (r ⬝ᵥ v) * (q ⬝ᵥ p) = 0 at hh
    exact (dotProduct_comm _ _).trans ((mul_eq_zero.mp hh).resolve_right hqp)
  have hz' := h.entry hB hZ
  rw [Matrix.mul_assoc,← hv,trace_mul_comm,perp_cols_mul (by rw [perp_cols];exact dy_rows hu p) hB,
    trace_zero] at hz'
  exact mul_ne_zero hb hz hz'.symm

end AtPick

namespace AtSeven

variable (h : AtSeven a b c Z₀ i P s u T g X)
include h

theorem no_rectangle (hl : finrank F₃ L ≤ 2)
    (ht : rectangle P (normal L) ≤ perp (hull a (Sg \ seen b X))) : False := by
  have hh : Bg ≤ (byCols L).comap (LinearMap.mulRight F₃ Z₀) := by
    refine h.all_picks ?_ fun j hj => ?_
    · rw [Submodule.mem_comap,LinearMap.mulRight_apply,h.killed];exact zero_mem _
    obtain ⟨Y,hY⟩ := h.pick hj
    exact ⟨_,hY,hY.restricted (ht.trans (perp_anti ((span_singleton_le_iff_mem _ _).mpr
      (mem_hull a hj))))⟩
  have he : byRows (normal P) ≤ byCols L := by
    refine h.image_z.trans ?_
    rintro _ ⟨Y,hY,rfl⟩;exact hh hY
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim h.line.ge
  have ht : L = ⊤ := top_unique fun _ _ => (dy_cols_iff hp0).mp (he (dy_rows hp _))
  rw [ht,finrank_top,dimV] at hl;omega

theorem no_two (ho : (Sg \ seen b X) ⊆ (s \ u)) : finrank F₃ (perp (hull b u)) ≤ 1 := by
  by_contra! hbig
  have hp := h.private_two
  have hk : AtZeroPair a b c Z₀ i P s u T := ⟨h.toAtAxis,by omega⟩
  let L := Near.dirs (perp (hull b u))
  have hd : finrank F₃ L = 2 := by
    have := h.column_dim
    have := Near.columns_bound (t := u) h.formula h.plane h.outer.le
    have := hk.five;unfold L;omega
  have he : byCols P ⊓ perp (hull a (s \ u)) ≤ rectangle P (normal L) := by
    rintro A ⟨hA,hA'⟩
    refine ⟨hA,Near.rows_of_zero fun Y hy => ?_⟩
    exact h.formula.product_disjoint (s := u) (fun k hh => by_contra fun hn =>
      hh (mem_perp_hull.mp hA' _ ⟨h.outer.le (seen_active a hA hh),hn⟩))
      (fun k hh hu => hh (mem_perp_hull.mp hy _ hu))
  apply h.no_rectangle hd.le
  refine le_trans (eq_of_le_of_finrank_eq he ?_).ge (inf_le_right.trans (perp_anti (hull_mono a ho)))
  rw [rect_dim h.plane,normal_line hd]
  have := read_sum a (byCols P) (s \ u)
  have := h.six;have := hk.five
  omega

theorem separate (hy : Y ∈ Bg) (hj : j ∈ (Sg \ seen b X)) (hj' : j ∈ seen b Y) :
    ∃ L : Lines F₃, finrank F₃ L ≤ 2 ∧ Y * Z₀ ∉ byCols L ∧
      ∀ Z ∈ Bg, j ∉ seen b Z → Z * Z₀ ∈ byCols L := by
  obtain ⟨p,q,hp,hq,he⟩ := as_dy h.rank
  let V := Bg ⊓ perp (hull b {j})
  let L := V.map (evalColumn p)
  have he' (B : M F₃) : B * Z₀ ∈ byCols L ↔ B *ᵥ p ∈ L := by
    rw [he,dy,mul_vecMulVec]
    exact dy_cols_iff hq
  have hh : V < Bg := lt_of_le_not_ge inf_le_left
    (fun hn => hj' (mem_perp_hull.mp (hn hy).2 _ rfl))
  have hs : F₃ ∙ X ≤ V ⊓ (evalColumn p).ker := by
    refine (span_singleton_le_iff_mem _ _).mpr ⟨⟨h.here,mem_perp_hull.mpr ?_⟩,?_⟩
    · rintro _ rfl;exact not_not.mp hj.2
    have := h.killed
    rw [he,dy,mul_vecMulVec] at this
    exact show X *ᵥ p = 0 from by_contra fun hn => dy_ne hn hq this
  refine ⟨L,?_,?_,?_⟩
  · have ht := finrank_mono hs
    rw [finrank_span_singleton (show X ≠ 0 from by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega)] at ht
    have := finrank_lt_finrank_of_lt hh;have := h.dim
    have := dim_map (evalColumn p) V;unfold L;omega
  · rw [he']
    rintro ⟨Z,hZ,hz⟩
    have hn : (Y - Z) * Z₀ = 0 := by
      rw [he,dy,mul_vecMulVec,sub_mulVec,show Z *ᵥ p = Y *ᵥ p from hz,sub_self,zero_vecMulVec]
    have hm : Y - Z ∈ perp (hull b sᶜ) := by
      refine mem_perp_hull.mpr fun k hk => by_contra fun hh => ?_
      exact (h.formula.cycle.inter_relation (Set.inter_subset_right.trans h.seen_eq.le)
        ⟨hh,h.seen_eq.ge hk⟩ hn).ne h.inner_free
    have hx := h.span_x.le ⟨sub_mem hy hZ.1,hm⟩
    have ht : Y - Z ∈ perp (hull b {j}) := (hs hx).1.2
    have hv := add_mem ht hZ.2
    rw [sub_add_cancel] at hv
    exact hj' (mem_perp_hull.mp hv j (Set.mem_singleton j))
  intro Z hZ hn
  exact (he' Z).mpr ⟨Z,⟨hZ,mem_perp_hull.mpr (by rintro _ rfl;exact not_not.mp hn)⟩,rfl⟩

theorem visible (hy : Y ∈ Bg) (hne : Y * Z₀ ≠ 0) :
    ∃ A ∈ byCols P, A ∈ perp (hull a (Sg \ seen b X)) ∧ A * (Y * Z₀) ≠ 0 := by
  obtain ⟨j,hj,hj'⟩ : ∃ j ∈ (Sg \ seen b X), j ∈ seen b Y := by
    by_contra! hmiss
    have ht := h.outer_inj ⟨hy,mem_perp_hull.mpr fun k hk => not_not.mp (hmiss k hk)⟩
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp ht
    exact hne (by rw [Matrix.smul_mul,h.killed,smul_zero])
  obtain ⟨L,_,hl,hL⟩ := h.separate hy hj hj'
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ normal L, q ∉ normal (cPart (Y * Z₀)) := by
    by_contra! hh
    apply hl
    rw [← normal_normal L]
    exact cPart_le.mp (fun _ hx _ hy => (dotProduct_comm _ _).trans (hh _ hy _ hx))
  have hq0 : q ≠ 0 := fun he => hq' (he.symm ▸ zero_mem _)
  let R := rectangle P (F₃ ∙ q)
  have he : finrank F₃ R = 2 := by rw [show R = rectangle P (F₃ ∙ q) from rfl,rect_dim h.plane,
    finrank_span_singleton hq0]
  have hh := read_sum a R {j}
  have := (read_le a R {j}).trans (Set.ncard_singleton _).le
  obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := R ⊓ perp (hull a {j})) (by omega)
  refine ⟨A,hA.1.1,mem_perp_hull.mpr ?_,?_⟩
  · intro k hk
    by_cases hkj : j = k
    · subst k;exact mem_perp_hull.mp hA.2 _ rfl
    obtain ⟨Z,hZ⟩ := h.pick hk
    have hZ' := hL _ hZ.local_y (fun h => h (hZ.off _ hj hkj))
    exact hZ.kills hA.1.1 (perp_cols_mul (by
      rw [perp_cols];exact rows_sub ((span_singleton_le_iff_mem _ _).mpr hq) hA.1.2) hZ')
  intro hz
  have ht := at_zero_cols hz
  have hr : rPart A = F₃ ∙ q := eq_of_le_of_finrank_le (rPart_le.mpr hA.1.2) (by
    rw [finrank_span_singleton hq0,rPart_dim];exact rank_nonzero hA')
  rw [hr] at ht
  exact hq' (fun _ hx => (dotProduct_comm _ _).trans
    ((cPart_le.mpr ht) hx _ (mem_span_singleton_self _)))

theorem quiet (ho : (Sg \ seen b X) ⊆ (s \ u)) :
    1 ≤ finrank F₃ (perp (hull b u)) ∧ (seen b X) ∩ (s \ u) ⊆ (active c (byCols (normal (rPart X))))ᶜ := by
  let V := byCols P ⊓ perp (hull a g)
  have he : active b (F₃ ∙ X) ∩ active c (byCols (normal (rPart X))) ∩ active a V ⊆ (seen b X) ∩ (s \ u) := by
    rw [active_line]
    refine fun k hk => ⟨hk.1.1,(h.on_group hk.1.1).1,fun hu => ?_⟩
    obtain ⟨A,hA,hk'⟩ := hk.2
    exact hk' (mem_perp_hull.mp hA.2 _ (by_contra fun hn => (h.on_group hk.1.1).2 ⟨hu,hn⟩))
  have hh := AtRead.triple h.formula.cycle he (by rw [active_line];exact Set.inter_subset_left) (by
    intro Y hy Z hz A _
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hy
    rw [Matrix.smul_mul,perp_cols_mul (by rw [perp_cols,normal_normal];exact row_space _) hz,
      smul_zero,zero_mul,trace_zero])
  have hd := read_drop a (byCols P) (seen b X) g
  rw [show (seen b X) \ g = (seen b X) ∩ (s \ u) from by have := h.toAtGroup.small;have := h.on_group;grind] at hd
  have ht := Set.ncard_sdiff_add_ncard_of_subset ho
  rw [show (s \ u) \ (Sg \ seen b X) = (seen b X) ∩ (s \ u) from by grind] at ht
  have := h.group_rank;have := h.rank_i;have := h.zone;have := h.dim
  have := h.no_two ho;have := h.three
  unfold V at *
  exact ⟨by omega,(read_zero _ _ _).mp (by omega)⟩

theorem in_group : ∃ j ∈ (Sg \ seen b X), j ∈ g := by
  by_contra! hmiss
  have ho : (Sg \ seen b X) ⊆ (s \ u) := fun k hk => ⟨hk.1.1,fun hu => hk.1.2 ⟨hu,hmiss _ hk⟩⟩
  obtain ⟨hh,hz⟩ := h.quiet ho
  obtain ⟨Y,hy,hY⟩ := nonzero_of_dim hh
  obtain ⟨A,hA,hA',ha⟩ := h.visible (perp_anti (hull_mono b Set.sdiff_subset) hy)
    (fun he => hY (h.force hy he))
  apply ha
  have he : A * Y ∈ perp (byCols (normal (rPart X))) := by
    refine mem_perp.mpr fun Z hZ => ?_
    rw [h.formula];refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ seen a A
    · have hs := h.outer.le (seen_active a hA hk)
      by_cases hb : k ∈ u
      · rw [mem_perp_hull.mp hy _ hb,mul_zero,zero_mul]
      have ht : k ∈ (seen b X) := by_contra fun hn => hk (mem_perp_hull.mp hA' _ ⟨⟨hs,fun hh => hb hh.1⟩,hn⟩)
      rw [show trace (c k * Z) = 0 from by_contra fun hn =>
        hz ⟨ht,hs,hb⟩ (seen_active c hZ hn),mul_zero]
    rw [show trace (a k * A) = 0 from not_not.mp hk,zero_mul,zero_mul]
  rw [← Matrix.mul_assoc]
  exact perp_cols_mul he (h.w_sub h.base)

end AtSeven

namespace AtPick

variable (h : AtPick a b c Z₀ i P s u T g X j Y)
include h

theorem product (hA : A ∈ byCols P) (hh : A ∈ perp (hull a (seen b X))) :
    A * Y ∈ F₃ ∙ c j := by
  have he : seen a A ∩ seen b Y ⊆ {j} := fun k hk =>
    ((h.zone_y hk.2).resolve_left (fun hn => hn (h.outer.le (seen_active a hA hk.1)))).resolve_right
      fun ht => hk.1 (mem_perp_hull.mp hh _ ht)
  have hl : hull c {j} ≤ F₃ ∙ c j := hull_le.mpr (by rintro _ rfl;exact mem_span_singleton_self _)
  exact hl (hull_mono c he (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _)))

theorem kill (hj : j ∈ g) (hA : A ∈ byCols P) (hh : A ∈ perp (hull a (seen b X))) :
    A * Y = 0 := by
  obtain ⟨r,he⟩ := mem_span_singleton.mp (h.product hA hh)
  have ht := cols_sends (le_refl (byCols P)) hA Y
  rw [← he] at ht ⊢
  by_cases hn : r = 0
  · rw [hn,zero_smul]
  exact ((h.on_zero (h.out hj)).mpr ((smul_mem_iff _ hn).mp ht) (h.toAtGroup.small hj)).elim

theorem ruling (hj : j ∈ g) : Y ∈ byCols (cPart X) := by
  by_contra hn
  let L := cPart X ⊔ cPart Y
  have hl : 2 ≤ finrank F₃ L := by
    have hh := finrank_lt_finrank_of_lt (show cPart X < L from
      lt_of_le_not_ge le_sup_left (fun he => hn (cPart_le.mp (le_sup_right.trans he))))
    rw [cPart_dim,h.short_rank] at hh;exact hh
  have hu : Bg ≤ byCols L := by
    refine h.all_picks (cPart_le.mp le_sup_left) fun k hk => ?_
    obtain ⟨Z,hZ⟩ := h.pick hk
    let V := byCols P ⊓ perp (hull a (seen b X))
    have hv : finrank F₃ V = 2 := by
      have := read_sum a (byCols P) (seen b X)
      have := h.six;have := h.rank_i;unfold V;omega
    have := read_sum a V {k};have := read_le a V {k};have := Set.ncard_singleton k
    obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := V ⊓ perp (hull a {k})) (by omega)
    have ha : L ≤ A.mulVecLin.ker := sup_le
      (mul_zero_columns.mp (h.formula.product_disjoint
        (show seen a A ⊆ (seen b X)ᶜ from fun m hm h => hm (mem_perp_hull.mp hA.1.2 _ h)) (by rw [compl_compl])))
      (mul_zero_columns.mp (h.kill hj hA.1.1 hA.1.2))
    have ht : L = A.mulVecLin.ker := eq_of_le_of_finrank_le ha (by
      have := normal_dim (rPart A)
      rw [rPart_dim] at this
      have := rank_nonzero hA'
      rw [AtPort.ker_eq];exact le_trans (show finrank F₃ (normal (rPart A)) ≤ 2 by omega) hl)
    refine ⟨_,hZ,?_⟩
    rw [ht,← cPart_le,← mul_zero_columns]
    exact h.formula.product_disjoint (s := (sᶜ ∪ insert k (seen b X))ᶜ) (fun m hm => by
      rintro (hh|rfl|hi)
      · exact hh (h.outer.le (seen_active a hA.1.1 hm))
      · exact hm (mem_perp_hull.mp hA.2 _ rfl)
      exact hm (mem_perp_hull.mp hA.1.2 _ hi)) (by rw [compl_compl];exact hZ.zone_y)
  have htop : L = ⊤ := top_unique (h.left ▸ left_min.mpr hu)
  have := read_sum a (byCols P) (seen b X)
  have := h.six;have := h.rank_i
  obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := byCols P ⊓ perp (hull a (seen b X))) (by omega)
  have ha : L ≤ A.mulVecLin.ker := sup_le
    (mul_zero_columns.mp (h.formula.product_disjoint
      (show seen a A ⊆ (seen b X)ᶜ from fun m hm h => hm (mem_perp_hull.mp hA.2 _ h)) (by rw [compl_compl])))
    (mul_zero_columns.mp (h.kill hj hA.1 hA.2))
  rw [htop] at ha
  exact hA' (Matrix.ext_of_mulVec_single fun k => by rw [zero_mulVec];exact ha (Submodule.mem_top : Pi.single k (1 : F₃) ∈ (⊤ : Lines F₃)))

theorem line_eq (hA : AtPort a b c Z₀ i P s u T g X k A)
    (hk : k ∈ seen b Y) : coreLine X A = coreLine X Y := by
  refine (eq_of_le_of_finrank_eq ?_ (h.line.trans hA.line_dim.symm)).symm
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim h.toAtFrame.line.ge
  intro p hp
  have hz : dy p q ∈ rectangle (normal (rPart X)) (normal P) := ⟨dy_cols hp.1 _,dy_rows hq _⟩
  have hs := (seen_active c hz).trans h.killed_zone
  have he : Y * dy p q = 0 := perp_cols_mul
    (by rw [perp_cols,normal_normal];exact row_space _) (dy_cols hp.2 _)
  have ht : k ∉ seen c (dy p q) := by
    intro hn
    refine (h.formula.cycle.inter_relation ?_ ⟨hk,hn⟩ he).ne h.inner_free
    exact fun _ hh => ((seen_active b h.local_y).trans h.scope4 hh.1).resolve_right (hs hh.2)
  have ha : A * dy p q = 0 := by
    refine h.formula.cycle.product_disjoint (Set.Subset.refl _) ?_
    intro m hm hm'
    have hm'' := ((seen_active b hA.local_y).trans h.scope4 hm').resolve_right (hs hm)
    have hmk : m = k := hA.single.le ⟨hm',hm''⟩
    exact ht (hmk ▸ hm)
  exact ⟨hp.1,(dy_cols_iff hq0).mp (at_zero_cols ha)⟩

theorem two_inner (hj : j ∈ g) : 2 ≤ (seen b Y ∩ sᶜ).ncard := by
  have hxy := apart_by_index (X := Y) (Y := X)
    (by intro he;have := h.short_rank;rw [he,rank_zero] at this;omega) h.hits h.pos.2
  have hh : F₃ ∙ Y ⊔ F₃ ∙ X ≤ byCols (cPart X) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (h.ruling hj))
      ((span_singleton_le_iff_mem _ _).mpr (columns _))
  have ht := (h.caps.pencil h.formula.cycle ((cPart_dim _).trans h.short_rank) hh hxy.dim.ge
    (hxy.seen_union hxy.dim (mem_sup_left (mem_span_singleton_self Y))
      (mem_sup_right (mem_span_singleton_self X)) b).symm).1
  have hs : seen b Y ∪ (seen b X) ⊆ (seen b Y ∩ sᶜ) ∪ insert j (seen b X) := by have := h.zone_y;grind
  have := (Set.ncard_mono hs).trans (Set.ncard_union_le _ _)
  have := Set.ncard_insert_le j (seen b X)
  have := h.size;omega

end AtPick

namespace AtPorts

variable (h : AtPorts a b c Z₀ i P s u T g X j k l A B C)
include h

theorem place {m : I} (hY : AtPick a b c Z₀ i P s u T g X m Y) (hm : m ∈ g) :
    coreLine X A = coreLine X B ∧ Y ∈ side Bg b l := by
  have hh := hY.two_inner hm
  have hs : ∀ k, ¬ seen b Y ∩ sᶜ ⊆ {k} := by
    intro k hk
    have := (Set.ncard_mono hk).trans (Set.ncard_singleton _).le;omega
  have hl : l ∉ seen b Y := by
    intro hl
    have hj : j ∉ seen b Y := fun hj => h.ac
      ((hY.line_eq h.first hj).trans (hY.line_eq h.third hl).symm)
    have hk : k ∉ seen b Y := fun hk => h.bc
      ((hY.line_eq h.second hk).trans (hY.line_eq h.third hl).symm)
    exact hs l (by have := h.names;grind)
  have hj : j ∈ seen b Y := by_contra fun hn => hs k (by have := h.names;grind)
  have hk : k ∈ seen b Y := by_contra fun hn => hs j (by have := h.names;grind)
  exact ⟨(hY.line_eq h.first hj).trans (hY.line_eq h.second hk).symm,
    hY.local_y,mem_perp_hull.mpr (by rintro _ rfl;exact not_not.mp hl)⟩

theorem short_side (hi : (seen b X).ncard = 7) (he : coreLine X A = coreLine X B) :
    (active b (side Bg b l)).ncard ≤ 11 := by
  let U := (perp (hull c (seen b X))) ⊓ byCols (coreLine X A)
  have hh := h.outside h.first.line_dim (show U ≤ (perp (hull c (seen b X))) from inf_le_left) inf_le_right
  have hd : finrank F₃ U = 2 := by
    have := h.first.loss
    have := (h.seven hi).1
    have := h.w_dim;have := h.choices
    unfold U;omega
  obtain ⟨m,hm,Z,hZ,hz⟩ : ∃ m ∈ (Sg \ seen b X), m ∈ active c U := by
    by_contra! hn
    have := (read_zero c U (Sg \ seen b X)).mpr hn;omega
  have hn : m ∉ active b (side Bg b l) := by
    rintro ⟨Y,hY,hy⟩
    have ht : Y * Z = 0 := perp_cols_mul (by rw [perp_cols];exact h.side_sub he hY) hZ.2
    have hl : seen b Y ∩ seen c Z ⊆ sᶜ ∪ (Sg \ seen b X) := by
      have h₁ := (seen_active b hY.1).trans h.scope4
      have h₂ := (seen_active c hZ.1).trans AtQuart.on_rest
      grind
    have := h.formula.cycle.inter_relation hl ⟨hy,hz⟩ ht
    rw [h.add_inner] at this
    have hv := (h.seven hi).2.2.2
    have := Set.ncard_union_le sᶜ (Sg \ seen b X);have := h.inside;omega
  have hs : active b (side Bg b l) ⊆ (sᶜ \ {l}) ∪ (Sg \ {m}) := by
    have := h.side_seen;grind
  have ht := (Set.ncard_mono hs).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_sdiff_singleton_of_mem h.third.inside_j,h.inside,
    Set.ncard_sdiff_singleton_of_mem hm.1,h.full_size] at ht
  exact ht

end AtPorts

end

namespace AtCaps

theorem no_nested (h : AtCaps I) (hf : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (hq : finrank F₃ Q = 2)
    (hs : S ≤ byRows Q) (hr : rectangle P Q ≤ S)
    (hd : 3 ≤ finrank F₃ S) (ht : (active a S).ncard ≤ 11)
    (hu : (active a (rectangle P Q)).ncard ≤ 10) : False := by
  obtain ⟨X,hX,hx,hw⟩ : ∃ X ∈ S, X.rank = 1 ∧ wt a X = 3 := by
    by_contra he
    have := h.heavy_twelve' hf hn hq hs hd (Set.Subset.refl _)
      (fun X hX hX' => Residual.any_weight hf hn hX' fun hm => he ⟨_,hX,hm⟩)
    omega
  have hh : finrank F₃ (rectangle P Q) = 2 := by
    rw [line_rect hp,hq]
  have hnot : X ∉ byCols P := by
    intro he
    have := ((h.pencil hf hp inf_le_left hh.ge rfl).2.2 X ⟨he,hs hX⟩ hw).1
    exact (by decide : ¬ 11 ≤ 10) (this.trans hu)
  obtain ⟨p,hp0,rfl⟩ := line_shape hp
  obtain ⟨x,q,hx0,hq0,rfl⟩ := as_dy hx
  have hpx : Apart F₃ p x := ⟨hp0,fun h => hnot (dy_cols h _)⟩
  have hq' := (dy_rows_iff hx0).mp (hs hX)
  obtain ⟨y,hy,hy'⟩ := outside (A := Q) (B := F₃ ∙ q) (by rw [hq,finrank_span_singleton hq0];decide)
  have hqy : Apart F₃ q y := ⟨hq0,hy'⟩
  have hm := hpx.dim
  have hp' : p ∈ F₃ ∙ p ⊔ F₃ ∙ x := mem_sup_left (mem_span_singleton_self _)
  have hx' : x ∈ F₃ ∙ p ⊔ F₃ ∙ x := mem_sup_right (mem_span_singleton_self _)
  have H : TriangleData a b c (dy p q) (dy x q) (dy p y) :=
    ⟨hf,hn,p,x,q,y,hpx,hqy,rfl,rfl,rfl⟩
  refine h.triangles.no_triangle H hm hq ⟨dy_cols hp' _,dy_rows hq' _⟩ ⟨dy_cols hx' _,hs hX⟩
    ⟨dy_cols hp' _,dy_rows hy _⟩ (le_trans (Set.ncard_mono ?_) ht)
  have h₀ (v : V F₃) (hv : v ∈ Q) := seen_active a (hr ⟨dy_cols (mem_span_singleton_self _) v,dy_rows hv p⟩)
  exact Set.union_subset (Set.union_subset (h₀ _ hq') (seen_active a hX))
    (Set.union_subset (h₀ _ hq') (h₀ _ hy))

end AtCaps

section

open AtPort

namespace AtSeven

variable (h : AtSeven a b c Z₀ i P s u T g X)
include h

open AtPorts

theorem impossible : False := by
  obtain ⟨j,hj,hj'⟩ := h.in_group
  obtain ⟨Y,hY⟩ := h.pick hj
  obtain ⟨m,k,l,A,B,C,hp⟩ := h.ports
  obtain ⟨he,hy⟩ := hp.place hY hj'
  let Q := normal (coreLine X A)
  have hq : finrank F₃ Q = 2 := plane_normal hp.first.line_dim
  have hx : X ∈ side Bg b l := ⟨h.here,mem_perp_hull.mpr (by
    rintro _ rfl;exact by_contra fun hn => hp.third.inside_j (h.outer_seen hn))⟩
  have hxy := apart_by_index (X := Y) (Y := X)
    (by intro ht;have := h.short_rank;rw [ht,rank_zero] at this;omega) hY.hits hj.2
  have hS : side Bg b l ≤ byRows Q := hp.side_sub he
  have hcol : finrank F₃ (cPart X) = 1 := (cPart_dim _).trans h.short_rank
  have hr : F₃ ∙ Y ⊔ F₃ ∙ X = rectangle (cPart X) Q := by
    refine eq_of_le_of_finrank_eq (sup_le ((span_singleton_le_iff_mem _ _).mpr
      ⟨hY.ruling hj',hS hy⟩) ((span_singleton_le_iff_mem _ _).mpr ⟨columns _,hS hx⟩)) ?_
    rw [line_rect hcol,hq,hxy.dim]
  refine h.caps.no_nested h.formula.cycle h.length hcol hq hS ?_ hp.side_dim
    (hp.short_side h.size he) ?_
  · rw [← hr]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr hy) ((span_singleton_le_iff_mem _ _).mpr hx)
  rw [← hr,← hxy.seen_union hxy.dim (mem_sup_left (mem_span_singleton_self Y))
    (mem_sup_right (mem_span_singleton_self X)) b]
  have hs : seen b Y ∪ (seen b X) ⊆ (sᶜ \ {l}) ∪ insert j (seen b X) := by
    have := hY.zone_y
    have : l ∉ seen b Y := fun hn => hn (mem_perp_hull.mp hy.2 _ rfl)
    grind
  have ht := (Set.ncard_mono hs).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_sdiff_singleton_of_mem hp.third.inside_j,h.inside,
    Set.ncard_insert_of_notMem hj.2,h.size] at ht
  exact ht

end AtSeven

theorem AtQuart.five_only (h : AtQuart a b c Z₀ i P s u T g X) :
    (seen b X).ncard = 5 ∧ (Sg \ seen b X).ncard = 5 ∧ ∃ Y ∈ Bg, AtStar a b c Z₀ i P s u Y := by
  obtain ⟨_,_,_,_,_,_,hp⟩ := h.ports
  rcases h.choices with ⟨hi,_⟩|⟨hi,_⟩|⟨hi,_⟩
  · obtain ⟨ho,_,Y,hy,hr,hw⟩ := hp.five hi
    exact ⟨hi,ho,_,hy,h.toAtFrame,hr,hw⟩
  · exact (AtSeven.impossible ⟨h,hi⟩).elim
  exact (hp.no_nine hi).elim

structure AtStarZone (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) : Prop
    extends AtQuart a b c Z₀ i P s u T g X where
  size : (seen b X).ncard = 5
  star : AtStar a b c Z₀ i P s u Y
  line_dim : finrank F₃ L = 1
  physical : hull c (seen b X) ≤ byRows (normal L)
  star_in : Y ∈ byRows (normal L)

theorem AtQuart.star_zone (h : AtQuart a b c Z₀ i P s u T g X) :
    ∃ Y L, AtStarZone a b c Z₀ i P s u T g X Y L := by
  obtain ⟨j,k,l,A,B,C,hp⟩ := h.ports
  have hi := h.five_only.1
  have ht := h.choices
  have hd := h.w_dim
  obtain ⟨ho,hh,_⟩ := hp.five hi
  rcases hh with ⟨ha,_,_,he,_⟩|⟨hs,hr⟩
  · obtain ⟨_,_,Y,_,hy,hY,hY'⟩ := hp.repeated hi he ha
    exact ⟨_,_,h,hi,⟨h.toAtFrame,hY,hY'⟩,hp.first.line_dim,hp.first.physical (by omega),hy⟩
  have hl : ∃ m X', AtPort a b c Z₀ i P s u T g X m X' ∧ rate (perp (hull c (seen b X))) X' = 1 := by
    have := hp.first.quota;have := hp.second.quota;have := hp.third.quota
    by_cases ha : rate (perp (hull c (seen b X))) A = 1
    · exact ⟨_,_,hp.first,ha⟩
    by_cases hb : rate (perp (hull c (seen b X))) B = 1
    · exact ⟨_,_,hp.second,hb⟩
    exact ⟨_,_,hp.third,by omega⟩
  obtain ⟨m,X',hx,hx'⟩ := hl
  obtain ⟨Y,_,hy,hY,hY'⟩ := hp.lone hi hx hx' hr.ge
  exact ⟨_,_,h,hi,⟨h.toAtFrame,hY,hY'⟩,hx.line_dim,hx.physical (by omega),hy⟩

namespace AtStarZone

variable (h : AtStarZone a b c Z₀ i P s u T g X Y L)
include h

theorem y_here : Y ∈ Bg := perp_anti (hull_mono b Set.sdiff_subset) h.star.confined

theorem x_in : X ∈ byRows (normal L) := by
  obtain ⟨p,hp⟩ : ∃ p : V F₃, p ≠ 0 := ⟨Pi.single 0 1,by simp⟩
  exact rPart_le.mp fun q hq => (dy_rows_iff hp).mp (h.physical (h.c_seen (dy_rows hq p)))

theorem y_physical : hull c (seen b Y) ≤ byRows (normal L) := by
  rw [h.star.c_rows];exact rows_sub (rPart_le.mpr h.star_in)

theorem total : ((seen b X) ∪ seen b Y).ncard ≤ 7 := by
  apply h.caps.physical h.formula.cycle.cycle (plane_normal h.line_dim)
  exact hull_le.mpr fun _ hj => hj.elim (fun hi => h.physical (mem_hull c hi))
    (fun hi => h.y_physical (mem_hull c hi))

theorem overlap : ∃ k ∈ (s \ u), k ∈ (seen b X) ∩ seen b Y := by
  have hh : ¬ Disjoint (seen b X) (seen b Y) := by
    intro hd
    have := h.total;rw [Set.ncard_union_eq hd] at this
    have := h.size;have := h.star.weight_y;unfold wt at *;omega
  obtain ⟨k,hk,hk'⟩ := Set.not_disjoint_iff.mp hh
  exact ⟨k,⟨h.outer_seen hk,fun hu => hk' (mem_perp_hull.mp h.star.confined _ hu)⟩,hk,hk'⟩

theorem outside : ∃ j ∈ (s \ u), j ∈ (Sg \ seen b X) ∩ seen b Y := by
  obtain ⟨_,_,_,_,_,_,hp⟩ := h.ports
  by_contra! hmiss
  have hh : Y ∈ perp (hull b (Sg \ seen b X)) := by
    refine mem_perp_hull.mpr fun k hk => by_contra fun hn => ?_
    exact hmiss _ ⟨hk.1.1,fun hu => hn (mem_perp_hull.mp h.star.confined _ hu)⟩ ⟨hk,hn⟩
  have hm := hp.outer_inj hp.no_nine ⟨h.y_here,hh⟩
  have he := seen_active b hm h.star.hits
  rw [active_line] at he
  exact h.pin (h.outer_seen he)

end AtStarZone

end

structure AtDuet (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) (j k : I) : Prop
    extends AtStarZone a b c Z₀ i P s u T g X Y L where
  outer_j : j ∈ ((s \ (u \ g)) \ seen b X)
  inner_k : k ∈ (seen b X)
  pair_j : j ∈ (s \ u)
  pair_k : k ∈ (s \ u)
  used : seen b Y = {i,j,k}

theorem AtQuart.duet (h : AtQuart a b c Z₀ i P s u T g X) :
    ∃ Y L j k, AtDuet a b c Z₀ i P s u T g X Y L j k := by
  obtain ⟨Y,L,hh⟩ := h.star_zone
  obtain ⟨k,hk,hk',hk''⟩ := hh.overlap
  obtain ⟨j,hj,hj',hj''⟩ := hh.outside
  refine ⟨_,_,_,_,hh,hj',hk',hj,hk,?_⟩
  apply Eq.symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ (rfl|rfl|rfl)
    · exact hh.star.hits
    · exact hj''
    exact hk''
  have h₁ : i ∉ ({j,k} : Set I) := by
    rintro (rfl|rfl)
    · exact h.pin hj.1
    exact h.pin hk.1
  have h₂ : j ∉ ({k} : Set I) := by rintro rfl;exact hj'.2 hk'
  rw [Set.ncard_insert_of_notMem h₁,Set.ncard_insert_of_notMem h₂,Set.ncard_singleton]
  exact hh.star.weight_y.le

section

open AtPort AtPorts

namespace AtDuet

variable (h : AtDuet a b c Z₀ i P s u T g X Y L j k)
include h

theorem four : ((Sg \ seen b X) \ {j}).ncard = 4 := by
  rw [Set.ncard_sdiff_singleton_of_mem h.outer_j,h.five_only.2.1]

theorem on_j : j ∈ seen b Y := h.used.ge (by simp)

theorem star_outer : seen b Y ∩ (Sg \ seen b X) = {j} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨h.on_j,h.outer_j⟩)
  have := h.pin;have := h.inner_k;have := h.used
  grind

theorem no_j {m : I} (hm : m ∈ ((Sg \ seen b X) \ {j})) : m ∉ seen b Y :=
  fun hn => hm.2 (h.star_outer.le ⟨hn,hm.1⟩)

theorem together : ((seen b X) ∪ seen b Y).ncard = 7 := by
  have he : (seen b X) ∪ seen b Y = insert i (insert j (seen b X)) := by
    have := h.used;have := h.inner_k;grind
  have hn : i ∉ insert j (seen b X) := by
    rintro (rfl|hi)
    · exact h.pin h.pair_j.1
    exact h.pin (h.outer_seen hi)
  rw [he,Set.ncard_insert_of_notMem hn,Set.ncard_insert_of_notMem h.outer_j.2,h.size]

theorem nonphysical : ((Sg \ seen b X) \ {j}) ⊆ active c (byCols L) := by
  intro m hm
  by_contra hn
  have ht : hull c (insert m ((seen b X) ∪ seen b Y)) ≤ byRows (normal L) := by
    refine hull_le.mpr ?_
    rintro _ (rfl|hi|hi)
    · rw [← perp_cols];exact inactive.mp hn
    · exact h.physical (mem_hull c hi)
    exact h.y_physical (mem_hull c hi)
  have hh := h.caps.physical h.formula.cycle.cycle (plane_normal h.line_dim) ht
  rw [Set.ncard_insert_of_notMem (fun hi => hi.elim hm.1.2 (h.no_j hm)),h.together] at hh
  omega

theorem additional : byCols L ≤ (perp (hull c (seen b X))) := by
  have hh := perp_anti h.physical
  rwa [perp_rows,normal_normal] at hh

theorem three : 3 ≤ readWidth a (byCols P) ((Sg \ seen b X) \ {j}) := by
  have := read_drop a (byCols P) (Sg \ seen b X) {j}
  have := read_subspace a ((Sg \ seen b X) \ {j}) (show byCols P ⊓ perp (hull a {j}) ≤ byCols P from inf_le_left)
  have := (read_le a (byCols P) {j}).trans (Set.ncard_singleton _).le
  obtain ⟨_,_,_,_,_,_,hp⟩ := h.ports
  have := (hp.five h.size).2.1
  omega

theorem normalized : ∃ A, AtDuet a b c Z₀ i P s u T g X A L j k ∧
    AtPort a b c Z₀ i P s u T g X i A := by
  let r := trace (b i * Y) * trace (c i * Z₀)
  have hr : r ≠ 0 := mul_ne_zero h.star.hits (h.seen_eq.ge h.pin)
  have he : Y * Z₀ = r • a i := by
    rw [h.formula.cycle.output,Finset.sum_eq_single i]
    · intro m _ hn
      have hh : trace (b m * Y) * trace (c m * Z₀) = 0 := by
        by_contra ht
        obtain ⟨hl,hh⟩ := mul_ne_zero_iff.mp ht
        exact hn (h.star.single.le ⟨hl,h.seen_eq.le hh⟩)
      rw [hh,zero_smul]
    simp
  let A := r⁻¹ • Y
  have ha : seen b A = seen b Y := by
    ext m
    change trace (b m * r⁻¹ • Y) ≠ 0 ↔ trace (b m * Y) ≠ 0
    rw [Matrix.mul_smul,trace_smul,smul_eq_mul,mul_ne_zero_iff]
    exact and_iff_right (inv_ne_zero hr)
  have hn : A.rank = 1 := by
    have hu := rank_le_rows (show A ∈ byRows (rPart Y) from smul_mem _ _ (row_space _))
    rw [rPart_dim,h.star.rank_y] at hu
    exact hu.antisymm (rank_nonzero (fun hz => ha.ge h.star.hits (by rw [hz,mul_zero,trace_zero])))
  have hs : AtStar a b c Z₀ i P s u A :=
    ⟨h.toAtFrame,hn,by rw [wt,ha];exact h.star.weight_y⟩
  have ht : AtStarZone a b c Z₀ i P s u T g X A L :=
    ⟨h.toAtQuart,h.size,hs,h.line_dim,h.physical,smul_mem _ _ h.star_in⟩
  exact ⟨A,⟨ht,h.outer_j,h.inner_k,h.pair_j,h.pair_k,ha.trans h.used⟩,
    h.toAtQuart,h.pin,ht.y_here,hs.single,by unfold A;rw [Matrix.smul_mul,he,inv_smul_smul₀ hr]⟩

theorem principal (hY : AtPort a b c Z₀ i P s u T g X i Y) :
    coreLine X Y = L ∧ rate (perp (hull c (seen b X))) Y = 1 := by
  have hl : coreLine X Y = L := by
    refine (eq_of_le_of_finrank_eq ?_ (h.line_dim.trans hY.line_dim.symm)).symm
    exact le_inf (fun _ hx _ hy => (dotProduct_comm _ _).trans ((rPart_le.mpr h.x_in) hy _ hx))
      (fun _ hx _ hy => (dotProduct_comm _ _).trans ((rPart_le.mpr h.star_in) hy _ hx))
  have hs : (perp (hull c (seen b X))) ⊓ byCols (coreLine X Y) = byCols L := by rw [hl,inf_eq_right.mpr h.additional]
  have ht := hY.loss
  rw [hs,cols_dim,h.line_dim] at ht
  have := h.choices;have := h.w_dim;have := h.size
  exact ⟨hl,by omega⟩

end AtDuet

end

section

open AtPort

variable {m n : I}

structure AtStage (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) (j k m n : I)
    (B C : M F₃) : Prop extends AtDuet a b c Z₀ i P s u T g X Y L j k where
  first : AtPort a b c Z₀ i P s u T g X i Y
  second : AtPort a b c Z₀ i P s u T g X m B
  third : AtPort a b c Z₀ i P s u T g X n C
  names : sᶜ = {i,m,n}
  different : coreLine X C ≠ L

theorem AtQuart.stage (h : AtQuart a b c Z₀ i P s u T g X) :
    ∃ Y L j k m n B C, AtStage a b c Z₀ i P s u T g X Y L j k m n B C := by
  obtain ⟨_,L,j,k,h₀⟩ := h.duet
  obtain ⟨Y,hy,hY⟩ := h₀.normalized
  obtain ⟨m,n,hmn,he⟩ := Set.ncard_eq_two.mp (show (sᶜ \ {i}).ncard = 2 by
    rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside])
  have hs : sᶜ = {i,m,n} := by have := h.pin;grind
  obtain ⟨B,hB⟩ := h.port (show m ∈ sᶜ by rw [hs];simp)
  obtain ⟨C,hC⟩ := h.port (show n ∈ sᶜ by rw [hs];simp)
  by_cases hc : coreLine X C = L
  · have hb : coreLine X B ≠ L := by
      intro hb
      refine h.two_lines hY ?_
      intro l hl
      rw [hs] at hl
      rcases hl with rfl|rfl|rfl
      · exact ⟨_,hY,rfl⟩
      · exact ⟨_,hB,hb.trans (hy.principal hY).1.symm⟩
      exact ⟨_,hC,hc.trans (hy.principal hY).1.symm⟩
    exact ⟨_,_,_,_,_,_,_,_,hy,hY,hC,hB,by grind,hb⟩
  exact ⟨_,_,_,_,_,_,_,_,hy,hY,hB,hC,hs,hc⟩

end

section

open AtPort AtPorts

variable {m n o : I}

namespace AtStage

variable (h : AtStage a b c Z₀ i P s u T g X Y L j k m n B C)
include h

theorem first_line : coreLine X Y = L := (h.principal h.first).1

theorem on_j_zero : j ∉ active c (byCols L) := by
  rintro ⟨Z,hZ,hz⟩
  have ht := h.y_physical (mem_hull c h.on_j)
  rw [← perp_cols] at ht
  exact hz (mem_perp.mp ht _ hZ)

theorem from_line (hA : AtPort a b c Z₀ i P s u T g X o A) (hn : coreLine X A ≠ L) :
    byCols (cPart (a o)) ≤ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) := by
  have he : byCols L ⊓ (LinearMap.mulLeft F₃ A).ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro Z ⟨hz,hz'⟩
    exact (line_disjoint hA.line_dim h.line_dim hn).eq_bot.le ⟨cPart_le.mp
      (le_inf (cPart_le.mpr (h.w_sub (h.additional hz))) (cPart_le.mpr
      (at_zero_cols (show A * Z = 0 from hz')))),hz⟩
  have ht : send (byCols L) A = byCols (cPart (a o)) := by
    refine eq_of_le_of_finrank_eq ((Submodule.map_mono h.additional).trans hA.span) ?_
    have hh := dim_map (LinearMap.mulLeft F₃ A) (byCols L)
    rw [he,finrank_bot,cols_dim,h.line_dim] at hh
    rw [cols_dim,hA.atom_line];exact (Nat.add_zero _).symm.trans hh
  rw [← ht]
  rintro _ ⟨Z,hZ,rfl⟩
  have ha := (seen_active b hA.local_y).trans h.scope4
  have hs := (seen_active c (h.additional hZ)).trans AtQuart.on_rest
  refine hull_mono _ ?_ (h.formula.cycle.inter_product ha (Set.Subset.refl _))
  exact fun _ hh => hh.1.imp_right fun hg => ⟨⟨hg,hs hh.2⟩,by rintro rfl;exact h.on_j_zero (seen_active c hZ hh.2)⟩

theorem twice (he : coreLine X B = L) :
    AtPorts a b c Z₀ i P s u T g X i m n Y B C :=
  ⟨h.toAtQuart,h.first,h.second,h.third,h.names,
    fun ht => h.different (ht.symm.trans h.first_line),fun ht => h.different (ht.symm.trans he)⟩

theorem once (he : coreLine X B ≠ L) :
    AtPorts a b c Z₀ i P s u T g X m n i B C Y :=
  ⟨h.toAtQuart,h.second,h.third,h.first,by have := h.names;grind,
    fun ht => he (ht.trans h.first_line),fun ht => h.different (ht.trans h.first_line)⟩

theorem ranks (he : coreLine X B = L) :
    readWidth a (byCols P) (Sg \ seen b X) = 4 ∧ readWidth a (byCols P) ((Sg \ seen b X) \ {j}) = 3 := by
  have hp := h.twice he
  have hl := h.first_line.trans he.symm
  have hu := hp.side_sub hl
  rw [h.first_line] at hu
  have ht := (hp.repeated h.size hl (h.principal h.first).2).1
  have h₀ : readWidth b (side Bg b n) ((Sg \ seen b X) \ {j}) ≠ 0 := by
    intro hz
    have ht := read_drop b (side Bg b n) (Sg \ seen b X) {j}
    have := read_subspace b ((Sg \ seen b X) \ {j})
      (show side Bg b n ⊓ perp (hull b {j}) ≤ side Bg b n from inf_le_left)
    have := (read_le b (side Bg b n) {j}).trans (Set.ncard_singleton _).le
    have := read_sum b (side Bg b n) (Sg \ seen b X)
    have := hp.side_dim
    have := (finrank_mono ((inf_le_inf_right (perp (hull b (Sg \ seen b X))) (side_le Bg b n)).trans
      (hp.outer_inj hp.no_nine))).trans (dim_line_le X)
    omega
  have := h.four;have := h.three
  have hu' := AtRead.triple h.formula.cycle.cycle (S := byCols L) (W := byCols P)
    (T := side Bg b n) (t := ((Sg \ seen b X) \ {j})) (by
      rw [h.outer]
      intro k hk
      have hh := ((active_mono _ (side_le _ _ _)).trans h.scope4 hk.2).resolve_left (fun hn => hn hk.1.2)
      exact ⟨⟨hh,(AtQuart.on_rest (active_mono c h.additional hk.1.1))⟩,
        by rintro rfl;exact h.on_j_zero hk.1.1⟩)
    h.nonphysical (by
      intro Z hZ A _ Y hY
      rw [trace_mul_cycle,perp_cols_mul (by rw [perp_cols];exact hu hY) hZ,zero_mul,trace_zero])
  exact ⟨ht,by omega⟩

theorem spare : ¬ send (perp (hull c (seen b X))) Y ≤ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) := by
  intro hl
  by_cases he : coreLine X B = L
  · have hh := h.ranks he
    have hu : hull a (sᶜ ∪ (Sg \ seen b X)) ≤ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) := by
      have hm : send (perp (hull c (seen b X))) Y = hull a {i,j} := by
        refine eq_of_le_of_finrank_le ?_ ?_
        · rintro _ ⟨Z,hZ,rfl⟩
          refine hull_mono _ ?_ (h.formula.cycle.inter_product h.used.le
            ((seen_active c hZ).trans AtQuart.on_rest))
          have := h.inner_k;grind
        rw [← width,h.first.quota.1,(h.principal h.first).2]
        have := width_le a {i,j};have := Set.ncard_insert_le i {j}
        have := Set.ncard_singleton j;omega
      rw [hm] at hl
      refine hull_le.mpr fun k hk => ?_
      by_cases hj : k = j
      · exact hl (mem_hull a (by simp [hj]))
      exact mem_hull a (hk.imp_right fun ht => ⟨ht,hj⟩)
    have ht := finrank_mono hu
    rw [← width,← width,h.add_inner,h.add_inner] at ht
    omega
  have hp := h.once he
  let V := byCols (cPart (a m)) ⊔ byCols (cPart (a n))
  have hs : V ≤ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) :=
    sup_le (h.from_line h.second he) (h.from_line h.third h.different)
  have ht := AtPorts.grow h.first.span V
  rw [sup_comm,show V ⊔ byCols (cPart (a i)) = ⊤ from hp.full,finrank_top,dimM,
    cols_dim,h.first.atom_line,h.first.quota.1,(h.principal h.first).2] at ht
  have hv := finrank_mono (sup_le hl hs)
  rw [← width,h.add_inner] at hv
  have := read_le a (byCols P) ((Sg \ seen b X) \ {j});have := h.four;omega

theorem misses (hA : AtPort a b c Z₀ i P s u T g X o A) (hn : coreLine X A ≠ L) :
    j ∉ seen b A := by
  intro hj
  let r := trace (b j * A) / trace (b j * Y)
  have hr : r ≠ 0 := div_ne_zero hj h.on_j
  have hk : A - r • Y ∈ Bg := sub_mem hA.local_y (smul_mem _ _ h.y_here)
  have he : j ∉ seen b (A - r • Y) := by
    refine fun ht => ht ?_
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,show r = _ / _ from rfl,div_mul_cancel₀ _ h.on_j,sub_self]
  apply h.spare
  rintro _ ⟨Z,hZ,rfl⟩
  have hy : (A - r • Y) * Z ∈ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) := by
    refine hull_mono _ ?_ (h.formula.cycle.inter_product (Set.Subset.refl _)
      ((seen_active c hZ).trans AtQuart.on_rest))
    intro l hl
    exact (h.scope4 (seen_active b hk hl.1)).imp_right fun hg =>
      ⟨⟨hg,hl.2⟩,by rintro rfl;exact he hl.1⟩
  rw [sub_mul,Matrix.smul_mul] at hy
  have hh := sub_mem (h.from_line hA hn (hA.span ⟨Z,hZ,rfl⟩)) hy
  rw [LinearMap.mulLeft_apply,sub_sub_cancel] at hh
  exact (smul_mem_iff _ hr).mp hh

end AtStage

structure AtOne (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) (j k m n : I)
    (B C : M F₃) : Prop extends AtStage a b c Z₀ i P s u T g X Y L j k m n B C where
  other : coreLine X B ≠ L

namespace AtOne

variable (h : AtOne a b c Z₀ i P s u T g X Y L j k m n B C)
include h

theorem plane_h : finrank F₃ ((cPart (a m) ⊔ cPart (a n)) : Lines F₃) = 2 := by
  have hh := (h.once h.other).full
  rw [← cols_sup] at hh
  have ht := dim_join (byCols (cPart (a m) ⊔ cPart (a n))) (byCols (cPart (a i)))
  rw [hh,finrank_top,dimM,cols_dim,cols_dim,h.first.atom_line] at ht
  have hu := dim_join (cPart (a m)) (cPart (a n))
  rw [h.second.atom_line,h.third.atom_line] at hu
  have h₁ : 2 ≤ finrank F₃ (cPart (a m) ⊔ cPart (a n) : Lines F₃) := by omega
  exact hu.antisymm h₁

theorem dim_r : finrank F₃ (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) = 2 := by rw [rect_dim h.plane,normal_line h.plane_h]

theorem wide : byCols (cPart (a m) ⊔ cPart (a n)) ≤ hull a (sᶜ ∪ ((Sg \ seen b X) \ {j})) := by
  rw [cols_sup];exact sup_le (h.from_line h.second h.other) (h.from_line h.third h.different)

theorem eq_r : byCols P ⊓ perp (hull a ((Sg \ seen b X) \ {j})) = (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) := by
  have hh : byCols P ⊓ perp (hull a ((Sg \ seen b X) \ {j})) ≤ (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) := by
    refine le_inf inf_le_left ?_
    rw [← perp_cols]
    refine le_trans ?_ (perp_anti h.wide)
    rintro A ⟨hA,hB⟩
    refine mem_perp_hull.mpr ?_
    rintro k (hk|hk)
    · exact mem_perp.mp (h.inner.le (mem_hull a hk)) _ hA
    exact mem_perp_hull.mp hB k hk
  apply eq_of_le_of_finrank_le hh
  rw [h.dim_r]
  have := read_sum a (byCols P) ((Sg \ seen b X) \ {j})
  have := (read_le a (byCols P) ((Sg \ seen b X) \ {j})).trans h.four.le
  have := h.six;omega

theorem rank_j : readWidth a (byCols P) ((Sg \ seen b X) \ {j}) = 4 := by
  have ht := read_sum a (byCols P) ((Sg \ seen b X) \ {j})
  rw [h.eq_r,h.dim_r,h.six] at ht;omega

theorem dim_v : 3 ≤ finrank F₃ ((F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) : Family F₃) := by
  have hh := finrank_mono (h.covers_rest h.second h.third h.first (h.once h.other).names)
  rw [h.dim] at hh
  have := dim_join (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) (F₃ ∙ Y);have := dim_line_le (K := F₃) Y
  exact Nat.le_of_succ_le_succ (by omega)

theorem v_sub : (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ≤ Bg :=
  sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr h.here)
    ((span_singleton_le_iff_mem _ _).mpr h.second.local_y))
      ((span_singleton_le_iff_mem _ _).mpr h.third.local_y)

theorem v_seen : active b (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊆ (sᶜ \ {i}) ∪ ((seen b X) ∪ ((Sg \ seen b X) \ {j})) := by
  have hm : i ∉ seen b B := fun hi =>
    (h.once h.other).distinct.2.1 (Eq.symm (h.second.single.le ⟨hi,h.pin⟩))
  have hn : i ∉ seen b C := fun hi =>
    (h.once h.other).distinct.2.2 (Eq.symm (h.third.single.le ⟨hi,h.pin⟩))
  have hj : j ∉ seen b B := h.misses h.second h.other
  have hk : j ∉ seen b C := h.misses h.third h.different
  have hv : active b (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊆ ((seen b X) ∪ seen b B) ∪ seen b C := by
    refine (active_join b _ _).trans (Set.union_subset_union ?_ (active_line _ _).le)
    simpa only [active_line] using active_join b (F₃ ∙ X) (F₃ ∙ B)
  have := (active_mono _ h.v_sub).trans h.scope4
  have := h.outer_seen;have := h.pin
  grind

theorem v_heavy : ∀ Z ∈ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C), Z ≠ 0 → 5 ≤ wt b Z :=
  fun Z hz hn => h.missed Z hn fun hi => (h.v_seen (seen_active b hz hi)).elim
    (fun hh => hh.2 rfl) (fun hh => h.pin (hh.elim (fun h₀ => h.outer_seen h₀) fun h₀ => h₀.1.1.1))

theorem full_v : leftDirs (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) = ⊤ := by
  apply eq_top_of_finrank_eq
  by_contra hn
  have hh := Submodule.finrank_le (leftDirs (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C))
  rw [dimV] at hn hh
  obtain ⟨Q,hq,hl⟩ := AtCaps.in_plane (show finrank F₃ (leftDirs (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C)) ≤ 2 by omega)
  have := h.caps.heavy_twelve h.formula.cycle h.length hq (left_min.mp hl)
    h.dim_v h.v_seen h.v_heavy
  have ht := Set.ncard_union_le (sᶜ \ {i}) ((seen b X) ∪ ((Sg \ seen b X) \ {j}))
  rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside] at ht
  have := Set.ncard_union_le (seen b X) ((Sg \ seen b X) \ {j});have := h.four;have := h.size;omega

theorem r_in : active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) ⊆ s \ ((Sg \ seen b X) \ {j}) := by
  rw [← h.eq_r]
  exact h.shortened _

theorem r_free : (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) ⊓ perp (hull a (seen b X)) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro A ⟨hA,hA'⟩
  have hh : leftDirs (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ≤ A.mulVecLin.ker := by
    refine left_min.mpr fun Z hZ => cPart_le.mp (mul_zero_columns.mp ?_)
    apply h.formula.product_disjoint (s := (s \ ((Sg \ seen b X) \ {j})) \ (seen b X))
    · exact fun m hm => ⟨h.r_in (seen_active a hA hm),fun hn => hm (mem_perp_hull.mp hA' _ hn)⟩
    exact fun m hm hn => (h.v_seen (seen_active b hZ hm)).elim (fun hd => hd.1 hn.1.1)
      (fun hh => hh.elim hn.2 hn.1.2)
  rw [h.full_v] at hh
  exact Matrix.ext_of_mulVec_single fun k => by rw [zero_mulVec];exact hh (Submodule.mem_top : Pi.single k (1 : F₃) ∈ (⊤ : Lines F₃))

theorem r_read : readWidth a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) (seen b X) = 2 := by
  have hh := read_sum a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) (seen b X)
  rw [h.r_free,finrank_bot,h.dim_r] at hh;omega

theorem v_cols (hZ : Z ∈ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C)) (hp : p ∈ (normal (rPart X))) :
    Z *ᵥ p ∈ (cPart (a m) ⊔ cPart (a n)) := by
  have ht : (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ≤ (cPart (a m) ⊔ cPart (a n)).comap (evalColumn p) := by
    refine sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr ?_)
      ((span_singleton_le_iff_mem _ _).mpr ?_)) ((span_singleton_le_iff_mem _ _).mpr ?_)
    · rw [← ker_eq] at hp
      change X *ᵥ p ∈ (cPart (a m) ⊔ cPart (a n))
      rw [show X *ᵥ p = 0 from hp];exact zero_mem _
    · exact mem_sup_left (h.second.maps ⟨_,hp,rfl⟩)
    exact mem_sup_right (h.third.maps ⟨_,hp,rfl⟩)
  exact ht hZ

theorem pair_big : 2 ≤ finrank F₃ ((F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊓ byCols (cPart (a m) ⊔ cPart (a n)) : Family F₃) := by
  obtain ⟨p,hp,hp0⟩ := nonzero_of_dim (normal_line h.plane_h).ge
  obtain ⟨q,hq,hq0⟩ := nonzero_of_dim (A := normal (rPart X)) (by rw [h.plane_x];decide)
  let f := LinearMap.mulLeft F₃ (dy q p)
  have he : (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C).map f ≤ rectangle (F₃ ∙ q) (rPart X) := by
    rintro _ ⟨Z,hZ,rfl⟩
    refine ⟨cols_sends le_rfl (dy_cols (mem_span_singleton_self q) p) Z,?_⟩
    have hl : (normal (rPart X)) ≤ (dy q p * Z).mulVecLin.ker := by
      intro v hv
      rw [LinearMap.mem_ker,mulVecLin_apply,← mulVec_mulVec,dy,vecMulVec_mulVec,
        normal_mem.mp hp _ (h.v_cols hZ hv),MulOpposite.op_zero,zero_smul]
    exact mem_rows.mpr fun k => (normal_normal (rPart X)).le (fun v hv =>
      congrFun (show (dy q p * Z) *ᵥ v = 0 from hl hv) k)
  have hl : (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊓ f.ker ≤ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊓ byCols (cPart (a m) ⊔ cPart (a n)) := by
    rintro Z ⟨hZ,hz⟩
    have ht := at_zero_cols (show dy q p * Z = 0 from hz)
    rw [rPart_dy hq0,eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hp)
      ((finrank_span_singleton hp0).trans (normal_line h.plane_h).symm),normal_normal] at ht
    exact ⟨hZ,ht⟩
  have hh := finrank_mono he
  have hsize : finrank F₃ (rectangle (F₃ ∙ q) (rPart X)) = 1 := by rw [line_rect (finrank_span_singleton hq0),h.line_x]
  rw [hsize] at hh
  have ht := dim_map f (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C)
  have := h.dim_v
  exact le_trans (by omega) (finrank_mono hl)

theorem n_read : readWidth a (rectangle P (normal (cPart X))) (seen b X) ≤ 1 := by
  have hh : active b (F₃ ∙ X) ∩ active c (⊤ : Family F₃) ∩ active a (rectangle P (normal (cPart X))) ⊆ (seen b X) := by
    rw [active_line];exact Set.inter_subset_left.trans Set.inter_subset_left
  have := AtRead.triple h.formula.cycle hh (by rw [active_line]) (by
    intro Z hZ A _ B hB
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hZ
    rw [trace_mul_cycle,Matrix.mul_smul,perp_cols_mul (X := X) (by rw [perp_cols];exact hB.2)
      (columns _),smul_zero,zero_mul,trace_zero])
  rw [Lemmata.MatmulRank23.Ternary.read_top] at this
  have := h.choices;have := h.size;omega

theorem not_in : ¬ cPart X ≤ (cPart (a m) ⊔ cPart (a n)) := by
  intro hl
  have hs : (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) ≤ (rectangle P (normal (cPart X))) := inf_le_inf_left _ (rows_sub (fun _ hx _ hy => hx _ (hl hy)))
  have := read_subspace a (seen b X) hs
  have := h.r_read;have := h.n_read;omega

theorem together_full : (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) ⊔ (rectangle P (normal (cPart X))) = byCols P := by
  have he : (cPart (a m) ⊔ cPart (a n)) ⊔ cPart X = ⊤ := by
    have hh := finrank_lt_finrank_of_lt (show (cPart (a m) ⊔ cPart (a n)) < (cPart (a m) ⊔ cPart (a n)) ⊔ cPart X from
      lt_of_le_not_ge le_sup_left (fun hn => h.not_in (le_sup_right.trans hn)))
    rw [h.plane_h] at hh
    exact eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by rw [dimV];exact hh))
  have hl : Disjoint (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) (rectangle P (normal (cPart X))) := by
    refine Submodule.disjoint_def.mpr fun A hA hB => ?_
    have ht : (cPart (a m) ⊔ cPart (a n)) ⊔ cPart X ≤ A.mulVecLin.ker := by
      refine sup_le ?_ ?_
      · exact fun v hv => show A *ᵥ v = 0 from funext fun i => mem_rows.mp hA.2 i v hv
      · exact fun v hv => show A *ᵥ v = 0 from funext fun i => mem_rows.mp hB.2 i v hv
    rw [he] at ht
    exact Matrix.ext_of_mulVec_single fun k => by rw [zero_mulVec];exact ht (Submodule.mem_top : Pi.single k (1 : F₃) ∈ (⊤ : Lines F₃))
  apply eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
  have hh := finrank_sup_add_finrank_inf_eq (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) (rectangle P (normal (cPart X)))
  rw [hl.eq_bot,finrank_bot,h.dim_r,rect_dim h.plane,plane_normal ((cPart_dim _).trans h.short_rank)] at hh
  rw [h.six];omega

theorem cover : (seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) ⊆ active a (rectangle P (normal (cPart X))) := by
  intro m hm
  have hh := h.outer.ge (h.outer_seen hm.1)
  rw [← h.together_full] at hh
  exact (active_join _ _ _ hh).resolve_left hm.2

theorem small_loss : ((seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))).ncard ≤ 2 := by
  let t := (seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))
  have ht : (byCols P).map (words a t) ≤ (rectangle P (normal (cPart X))).map (words a t) := by
    rw [← h.together_full,Submodule.map_sup]
    refine sup_le ?_ le_rfl
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨0,zero_mem _,?_⟩
    rw [map_zero];exact funext fun k => Eq.symm (by_contra fun hn =>
      k.property.2 (seen_active a hA hn))
  have hh : readWidth a (byCols P) t ≤ 1 :=
    (finrank_mono ht).trans ((read_mono a (rectangle P (normal (cPart X))) Set.sdiff_subset).trans h.n_read)
  have := (h.reads (show t ⊆ s from Set.sdiff_subset.trans h.outer_seen)).2.1
  unfold t at *;omega

theorem independent (ht : t ⊆ (seen b X)) (hm : o ∈ (seen b X) \ t) (ha : o ∉ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) :
    width c t = t.ncard := by
  obtain ⟨A,hA,ho⟩ := h.cover ⟨hm.1,ha⟩
  have hu : hull c (seen b X) ≤ hull c ((seen b X) \ {o}) := by
    suffices he : perp (hull c ((seen b X) \ {o})) ≤ perp (hull c (seen b X)) from by
      simpa only [perp_perp] using perp_anti he
    intro Z hZ
    refine mem_perp_hull.mpr fun k hk => ?_
    by_cases hn : k = o
    · subst k
      have hh := h.formula A X Z
      rw [perp_cols_mul (by rw [perp_cols];exact hA.2) (columns X),zero_mul,trace_zero,
        Finset.sum_eq_single o] at hh
      · exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero ho hm.1)
      · intro k _ hne
        by_cases hi : k ∈ (seen b X)
        · rw [mem_perp_hull.mp hZ _ ⟨hi,hne⟩,mul_zero]
        rw [show trace (b k * X) = 0 from not_not.mp hi,mul_zero,zero_mul]
      simp
    exact mem_perp_hull.mp hZ _ ⟨hk,hn⟩
  have hh := width_drop c (show t ⊆ (seen b X) \ {o} from fun k hk => ⟨ht hk,by rintro rfl;exact hm.2 hk⟩)
  have := width_le c t
  have hv := finrank_mono hu;rw [← width,← width] at hv
  rw [Set.ncard_sdiff_singleton_of_mem hm.1] at hh
  have := h.choices;have := h.size;omega

theorem orth (hS : S ≤ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C)) (hS' : S ≤ byCols (cPart (a m) ⊔ cPart (a n))) :
    readWidth b S ((seen b X) ∩ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) + width c ((seen b X) ∩ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) ≤
      ((seen b X) ∩ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))).ncard := by
  rw [← Lemmata.MatmulRank23.Ternary.read_top]
  refine AtRead.triple h.formula (S := (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) ?_ Set.inter_subset_right ?_
  · rintro l ⟨⟨hl,hh⟩,_⟩
    exact ⟨(h.v_seen (active_mono _ hS hh)).elim
      (fun hh => (hh.1 (h.r_in hl).1).elim)
      (fun hh => hh.resolve_right (h.r_in hl).2),hl⟩
  intro A hA Z hZ _ _
  rw [perp_cols_mul (by rw [perp_cols];exact hA.2) (hS' hZ),zero_mul,trace_zero]

theorem blank : ∃ Z ∈ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C), Z ≠ 0 ∧ Z ∈ perp (hull b (seen b X)) := by
  obtain ⟨Z,hZ,F,hF,ha⟩ := some_pair h.pair_big
  let R := F₃ ∙ Z ⊔ F₃ ∙ F
  have hh : R ≤ (F₃ ∙ X ⊔ F₃ ∙ B ⊔ F₃ ∙ C) ⊓ byCols (cPart (a m) ⊔ cPart (a n)) := sup_le ((span_singleton_le_iff_mem _ _).mpr hZ)
    ((span_singleton_le_iff_mem _ _).mpr hF)
  have hl := hh.trans inf_le_left
  have he := h.orth hl (hh.trans inf_le_right)
  have hs : (seen b X) ∩ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))) = (seen b X) := by
    refine Set.inter_eq_self_of_subset_left ?_
    intro o ho
    by_contra hn
    have hu := h.independent Set.inter_subset_left ⟨ho,fun ht => hn ht.2⟩ hn
    have ht := (read_zero b R ((seen b X) ∩ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n)))))).mp (by omega)
    have hv : active b R ⊆ (sᶜ \ {i}) ∪ (((seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) ∪ ((Sg \ seen b X) \ {j})) := by
      intro q hq
      exact (h.v_seen (active_mono b hl hq)).imp_right fun hh => hh.imp_left fun hi =>
        ⟨hi,fun hh => ht ⟨hi,hh⟩ hq⟩
    have := h.caps.heavy_nine h.formula.cycle h.length ha.dim hv
      (fun _ hx => h.v_heavy _ (hl hx))
    have ht' := Set.ncard_union_le (sᶜ \ {i}) (((seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) ∪ ((Sg \ seen b X) \ {j}))
    rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside] at ht'
    have := Set.ncard_union_le ((seen b X) \ active a (rectangle P (normal (cPart (a m) ⊔ cPart (a n))))) ((Sg \ seen b X) \ {j})
    have := h.four;have := h.small_loss;omega
  rw [hs] at he
  have := h.size;have := h.choices
  have := read_sum b R (seen b X)
  have : finrank F₃ R = 2 := ha.dim
  obtain ⟨A,hA,hA'⟩ := nonzero_of_dim (A := R ⊓ perp (hull b (seen b X))) (by omega)
  exact ⟨_,hl hA.1,hA',hA.2⟩

theorem impossible : False := by
  obtain ⟨Z,hZ,hz,he⟩ := h.blank
  have hh : seen b Z ⊆ (sᶜ \ {i}) ∪ ((Sg \ seen b X) \ {j}) := fun k hk =>
    (h.v_seen (seen_active b hZ hk)).imp_right fun hh =>
      hh.resolve_left fun hi => hk (mem_perp_hull.mp he _ hi)
  obtain ⟨_,_,_,_,_,A,hA,hg⟩ := h.covered
  let t := seen b Z ∩ ((Sg \ seen b X) \ {j})
  have ht : active b (F₃ ∙ Z) ∩ active c (F₃ ∙ A) ∩ active a (byCols P) ⊆ t := by
    rw [active_line,h.outer]
    exact fun k hk => ⟨hk.1.1,(hh hk.1.1).resolve_left (fun hn => hn.1 hk.2)⟩
  have hu := AtRead.triple h.formula.cycle ht (by rw [active_line];exact Set.inter_subset_left) (by
    intro Y _ W hW B hB
    rw [trace_mul_cycle]
    exact mem_perp'.mp ((span_singleton_le_iff_mem _ _).mpr (h.annihilator hA) hW) _
      (cols_sends (le_refl (byCols P)) hB Y))
  have hs : readWidth a (byCols P) t = t.ncard := by
    have := read_drop a (byCols P) ((Sg \ seen b X) \ {j}) t
    have := read_le a (byCols P ⊓ perp (hull a t)) (((Sg \ seen b X) \ {j}) \ t)
    have := Set.ncard_sdiff_add_ncard_of_subset (show t ⊆ ((Sg \ seen b X) \ {j}) from Set.inter_subset_right)
    have := read_le a (byCols P) t
    have := h.four;have := h.rank_j;omega
  have hn := (read_zero c (F₃ ∙ A) t).mp (by omega)
  rw [active_line] at hn
  have hl : t ⊆ (s \ u) \ {j,k} := by
    rintro o ⟨ho,ho'⟩
    refine ⟨⟨ho'.1.1.1,fun hu => hn ⟨ho,ho'⟩ (hg (by_contra fun h => ho'.1.1.2 ⟨hu,h⟩))⟩,?_⟩
    rintro (rfl|rfl)
    · exact ho'.2 rfl
    exact ho'.1.2 h.inner_k
  have hm := Set.ncard_mono hl
  have hkj : k ∈ (s \ u) \ {j} := ⟨h.pair_k,by rintro rfl;exact h.outer_j.2 h.inner_k⟩
  rw [show (s \ u) \ {j,k} = ((s \ u) \ {j}) \ {k} from by grind,Set.ncard_sdiff_singleton_of_mem hkj,
    Set.ncard_sdiff_singleton_of_mem h.pair_j] at hm
  have hv := Set.ncard_mono (show seen b Z ⊆ (sᶜ \ {i}) ∪ t from
    fun _ hj => (hh hj).imp_right fun ht => ⟨hj,ht⟩)
  have hc := Set.ncard_union_le (sᶜ \ {i}) t
  rw [Set.ncard_sdiff_singleton_of_mem h.pin,h.inside] at hc
  have := h.zeros
  have := h.v_heavy _ hZ hz
  have := h.formula.cycle.weight Z
  have := rank_nonzero hz
  have := h.deficiency (show ((Sg \ seen b X) \ {j}) ⊆ s from fun _ hi => hi.1.1.1)
    (hh.trans (Set.union_subset_union Set.sdiff_subset (Set.Subset.refl _)))
  have := h.four;have := h.rank_j
  have hr : Z.rank = 1 := by unfold wt at *;omega
  have := h.caps.dyad_width h.formula.cycle h.length hr
  unfold wt at *;omega

end AtOne

structure AtRepeat (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) (j k m n : I)
    (B C : M F₃) : Prop extends AtStage a b c Z₀ i P s u T g X Y L j k m n B C where
  same : coreLine X B = L

theorem AtStage.repeat_dir (h : AtStage a b c Z₀ i P s u T g X Y L j k m n B C) :
    AtRepeat a b c Z₀ i P s u T g X Y L j k m n B C :=
  ⟨h,by_contra fun hn => AtOne.impossible ⟨h,hn⟩⟩

namespace AtRepeat

variable (h : AtRepeat a b c Z₀ i P s u T g X Y L j k m n B C)
include h

theorem ports3 : AtPorts a b c Z₀ i P s u T g X i m n Y B C := h.twice h.same

theorem block_side : side Bg b n ≤ byRows (normal L) := by
  have hh := h.ports3.side_sub (h.first_line.trans h.same.symm)
  rw [h.first_line] at hh
  exact hh

theorem q3 : readWidth a (byCols P) ((Sg \ seen b X) \ {j}) = 3 := (h.ranks h.same).2

theorem c_extra : 2 ≤ readWidth c (byCols L) ((Sg \ seen b X) \ {j}) := by
  have ht := h.toAtQuart.outside h.line_dim h.additional le_rfl
  have hl : readWidth c (byCols L) {j} = 0 := (read_zero _ _ _).mpr
    (Set.singleton_subset_iff.mpr h.on_j_zero)
  have := read_drop c (byCols L) (Sg \ seen b X) {j}
  have := read_subspace c ((Sg \ seen b X) \ {j}) (show byCols L ⊓ perp (hull c {j}) ≤ byCols L from inf_le_left)
  rw [cols_dim,h.line_dim] at ht
  omega

end AtRepeat

structure AtMark (a b c : I → M F₃) (Z₀ : M F₃) (i : I) (P : Lines F₃)
    (s u : Set I) (T : Family F₃) (g : Set I) (X Y : M F₃) (L : Lines F₃) (j k m n : I)
    (B C A : M F₃) : Prop extends AtRepeat a b c Z₀ i P s u T g X Y L j k m n B C where
  adjust : ∃ r : F₃, A = B - r • Y
  miss : j ∉ seen b A

theorem AtRepeat.mark (h : AtRepeat a b c Z₀ i P s u T g X Y L j k m n B C) :
    ∃ A, AtMark a b c Z₀ i P s u T g X Y L j k m n B C A := by
  let r := trace (b j * B) / trace (b j * Y)
  refine ⟨B - r • Y,h,⟨r,rfl⟩,fun ht => ht ?_⟩
  unfold r
  rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ h.on_j,sub_self]

namespace AtMark

variable (h : AtMark a b c Z₀ i P s u T g X Y L j k m n B C A)
include h

theorem in_side : A ∈ side Bg b n := by
  obtain ⟨r,rfl⟩ := h.adjust
  refine ⟨sub_mem h.second.local_y (smul_mem _ _ h.y_here),mem_perp_hull.mpr ?_⟩
  intro o ho; change o = n at ho; subst o
  have h₁ : trace (b n * B) = 0 := by_contra fun hn =>
    h.ports3.distinct.2.2 (Eq.symm (h.second.single.le ⟨hn,h.third.inside_j⟩))
  have h₂ : trace (b n * Y) = 0 := by_contra fun hn =>
    h.ports3.distinct.2.1 (Eq.symm (h.first.single.le ⟨hn,h.third.inside_j⟩))
  rw [mul_sub,Matrix.mul_smul,trace_sub,h₁,trace_smul,h₂,smul_zero,sub_zero]

theorem local_a : A ∈ Bg := h.in_side.1

theorem same_j (hl : o ∈ ((Sg \ seen b X) \ {j})) : trace (b o * B) = trace (b o * A) := by
  obtain ⟨r,rfl⟩ := h.adjust
  rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
    show trace (b o * Y) = 0 from not_not.mp (h.no_j hl),smul_zero,sub_zero]

theorem plane_a : A ∈ byRows (normal L) := h.block_side h.in_side

theorem joined : F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ B ≤ side Bg b n := by
  have hn := h.third.inside_j
  have hh {V : M F₃} (hv : V ∈ Bg) (hm : n ∉ seen b V) : F₃ ∙ V ≤ side Bg b n := by
    refine (span_singleton_le_iff_mem _ _).mpr ⟨hv,mem_perp_hull.mpr ?_⟩
    rintro _ rfl;exact not_not.mp hm
  exact sup_le (sup_le (hh h.here fun hi => hn (h.outer_seen hi))
    (hh h.y_here fun hi => h.ports3.distinct.2.1 (Eq.symm (h.first.single.le ⟨hi,hn⟩))))
    (hh h.second.local_y fun hi => h.ports3.distinct.2.2 (Eq.symm (h.second.single.le ⟨hi,hn⟩)))

theorem many : 3 ≤ (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard := by
  let V := F₃ ∙ X ⊔ F₃ ∙ Y ⊔ F₃ ∙ B
  have hv : active b V ⊆ ((seen b X) ∪ seen b Y) ∪ seen b B := by
    refine (active_join b _ _).trans (Set.union_subset_union ?_ (active_line _ _).le)
    simpa only [active_line] using active_join b (F₃ ∙ X) (F₃ ∙ Y)
  have ht : active b V ⊆ (sᶜ \ {n}) ∪ insert j ((seen b X) ∪ (((Sg \ seen b X) \ {j}) ∩ seen b A)) := by
    intro o ho
    refine (h.ports3.side_seen (active_mono b h.joined ho)).imp_right fun hh => ?_
    by_cases hj : o = j
    · exact .inl hj
    by_cases hx : o ∈ (seen b X)
    · exact .inr (.inl hx)
    have hl : o ∈ ((Sg \ seen b X) \ {j}) := ⟨⟨hh,hx⟩,hj⟩
    refine .inr (.inr ⟨hl,?_⟩)
    have ha := (hv ho).resolve_left (fun H => H.elim hx (h.no_j hl))
    change trace (b o * A) ≠ 0
    rw [← h.same_j hl];exact ha
  have hd : 3 ≤ finrank F₃ V := by
    have hh := finrank_mono (h.covers_rest h.first h.second h.third h.ports3.names)
    rw [h.dim] at hh
    have := dim_join V (F₃ ∙ C);have := dim_line_le (K := F₃) C
    unfold V at *;omega
  have hw := (h.caps.block' h.formula.cycle (plane_normal h.line_dim)
    (h.joined.trans h.block_side) ht).1 hd
  have hm := Set.ncard_union_le (sᶜ \ {n}) (insert j ((seen b X) ∪ (((Sg \ seen b X) \ {j}) ∩ seen b A)))
  rw [Set.ncard_sdiff_singleton_of_mem h.third.inside_j,h.inside] at hm
  have := Set.ncard_insert_le j ((seen b X) ∪ (((Sg \ seen b X) \ {j}) ∩ seen b A))
  have := Set.ncard_union_le (seen b X) (((Sg \ seen b X) \ {j}) ∩ seen b A);have := h.size;omega

theorem counts : (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard = 3 ∧ readWidth a (byCols P) (((Sg \ seen b X) \ {j}) ∩ seen b A) = 2 ∧ readWidth c (byCols L) (((Sg \ seen b X) \ {j}) ∩ seen b A) = 1 := by
  have ht := show (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ ((Sg \ seen b X) \ {j}) from Set.inter_subset_left
  have hh : active b (F₃ ∙ A) ∩ active c (byCols L) ∩ active a (byCols P) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A) := by
    rw [active_line,h.outer]
    rintro o ⟨⟨hb,hc⟩,ha⟩
    exact ⟨⟨⟨(h.scope4 (seen_active b h.local_a hb)).resolve_left (fun H => H ha),
      AtQuart.on_rest (active_mono _ h.additional hc)⟩,by rintro rfl;exact h.miss hb⟩,hb⟩
  have hw := AtRead.triple h.formula.cycle hh (by rw [active_line];exact Set.inter_subset_right)
    (fun V hv Z hz U _ => by
      have he := Panel.rows_zero ((span_singleton_le_iff_mem _ _).mpr h.plane_a hv)
        (show Z ∈ byCols (normal (normal L)) by rwa [normal_normal])
      rw [he,zero_mul,trace_zero])
  have hc : (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard ≤ 3 := by
    by_contra! hbig
    rw [Set.eq_of_subset_of_ncard_le ht (by rw [h.four];exact hbig),h.q3,h.four] at hw
    have := h.c_extra;omega
  have := h.many
  have := (h.reads (show (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ s from fun _ hi => hi.1.1.1.1)).2.1 h.many
  have hz : readWidth c (byCols L) (((Sg \ seen b X) \ {j}) ∩ seen b A) ≠ 0 := by
    obtain ⟨o,ho⟩ := Set.nonempty_of_ncard_ne_zero (show (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard ≠ 0 by omega)
    exact fun he => (read_zero _ _ _).mp he ho (h.nonphysical ho.1)
  omega

theorem single : ∃ o, ((Sg \ seen b X) \ {j}) \ (((Sg \ seen b X) \ {j}) ∩ seen b A) = {o} := by
  have := Set.ncard_sdiff_add_ncard_of_subset (show (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ ((Sg \ seen b X) \ {j}) from Set.inter_subset_left)
  rw [h.four,h.counts.1] at this
  exact Set.ncard_eq_one.mp (by omega)

theorem independent : Apart F₃ X Y := by
  refine ⟨fun he => ?_,fun hy => h.pin (h.outer_seen ?_)⟩
  · have := h.short_rank;rw [he,rank_zero] at this;omega
  have hh := seen_active b hy h.star.hits
  rwa [active_line] at hh

theorem plane_xy : finrank F₃ ((cPart X ⊔ cPart Y) : Lines F₃) = 2 := by
  have hx := (cPart_dim _).trans h.short_rank
  have hy := (cPart_dim _).trans h.star.rank_y
  have ht : cPart X < ((cPart X ⊔ cPart Y) : Lines F₃) := by
    refine lt_of_le_not_ge le_sup_left fun hh => ?_
    have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr (columns X))
      ((span_singleton_le_iff_mem _ _).mpr (cPart_le.mp (le_sup_right.trans hh)))
    have hh := (h.caps.pencil h.formula.cycle hx hl h.independent.dim.ge
      (h.independent.seen_union h.independent.dim (mem_sup_left (mem_span_singleton_self _))
        (mem_sup_right (mem_span_singleton_self _)) b).symm).1
    rw [h.together] at hh;omega
  have hh := finrank_lt_finrank_of_lt ht;rw [hx] at hh
  have hu := dim_join (cPart X) (cPart Y);rw [hx,hy] at hu
  exact hu.antisymm hh

theorem p_dim : 2 ≤ finrank F₃ ((byCols P ⊓ perp (hull a (insert j (seen b X)))) : Family F₃) := by
  have hh := read_drop a (byCols P) (insert j (seen b X)) (seen b X)
  have hu := read_le a (byCols P ⊓ perp (hull a (seen b X))) (insert j (seen b X) \ (seen b X))
  have := (Set.ncard_mono (show insert j (seen b X) \ (seen b X) ⊆ {j} by grind)).trans (Set.ncard_singleton _).le
  have := h.a_seen;have := h.size;have := h.choices
  have := read_sum a (byCols P) (insert j (seen b X));have := h.six;omega

theorem p_ker (hZ : Z ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) : (cPart X ⊔ cPart Y) ≤ Z.mulVecLin.ker := by
  have hh : seen a Z ⊆ s \ insert j (seen b X) :=
    fun m hm => ⟨h.outer.le (seen_active a hZ.1 hm),fun hn => hm (mem_perp_hull.mp hZ.2 _ hn)⟩
  refine sup_le (mul_zero_columns.mp (h.formula.product_disjoint hh ?_))
    (mul_zero_columns.mp (h.formula.product_disjoint hh ?_))
  · exact fun _ h h' => h'.2 (.inr h)
  rw [h.used];have := h.pin;have := h.inner_k;grind

theorem split_p : ((byCols P ⊓ perp (hull a (insert j (seen b X)))) : Family F₃) ⊓ (byCols P ⊓ perp (hull a ((Sg \ seen b X) \ {j}))) = ⊥ := by
  have he : byCols P ⊓ perp (hull a Sg) = ⊥ :=
    finrank_eq_zero.mp (by have := read_sum a (byCols P) Sg;have := h.six;have := h.a_width;omega)
  refine eq_bot_iff.mpr fun Z hZ => he.le ⟨hZ.1.1,mem_perp_hull.mpr ?_⟩
  intro o ho
  by_cases hn : o ∈ insert j (seen b X)
  · exact mem_perp_hull.mp hZ.1.2 _ hn
  exact mem_perp_hull.mp hZ.2.2 _ ⟨⟨ho,fun hi => hn (.inr hi)⟩,fun hj => hn (.inl hj)⟩

theorem cut_n : (byCols P ⊓ perp (hull a ((Sg \ seen b X) \ {j}))) ≤ rectangle P (normal (cPart (a n))) := by
  refine le_inf inf_le_left ?_
  rw [← perp_cols]
  refine le_trans ?_ (perp_anti (h.from_line h.third h.different))
  rintro Z ⟨hZ,hZ'⟩
  refine mem_perp_hull.mpr ?_
  rintro l (hl|hl)
  · exact mem_perp.mp (h.inner.le (mem_hull a hl)) _ hZ
  exact mem_perp_hull.mp hZ' l hl

theorem outside_n : ¬ cPart (a n) ≤ (cPart X ⊔ cPart Y) := by
  intro hn
  have hh : (byCols P ⊓ perp (hull a (insert j (seen b X)))) ≤ rectangle P (normal (cPart (a n))) := by
    refine le_inf inf_le_left fun Z hz => mem_rows.mpr fun m p hp => ?_
    exact congrFun (show Z *ᵥ p = 0 from h.p_ker hz (hn hp)) m
  have ht := finrank_mono (sup_le hh h.cut_n)
  rw [rect_dim h.plane,plane_normal h.third.atom_line] at ht
  have hv := finrank_sup_add_finrank_inf_eq ((byCols P ⊓ perp (hull a (insert j (seen b X)))) : Family F₃) (byCols P ⊓ perp (hull a ((Sg \ seen b X) \ {j})))
  rw [h.split_p,finrank_bot] at hv
  have hu := read_sum a (byCols P) ((Sg \ seen b X) \ {j})
  rw [h.q3,h.six] at hu
  have := h.p_dim;omega

theorem zero_p (hZ : Z ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (hn : Z ∈ perp (byCols (cPart (a n)))) : Z = 0 := by
  have ht : ((cPart X ⊔ cPart Y) : Lines F₃) ⊔ cPart (a n) = ⊤ := by
    apply eq_top_of_finrank_eq
    have hh := finrank_lt_finrank_of_lt
      (show ((cPart X ⊔ cPart Y) : Lines F₃) < (cPart X ⊔ cPart Y) ⊔ cPart (a n) from
        lt_of_le_not_ge le_sup_left (fun le => h.outside_n (le_sup_right.trans le)))
    rw [h.plane_xy] at hh
    exact (Submodule.finrank_le _).antisymm (by rw [dimV];exact hh)
  have he := sup_le (h.p_ker hZ) (mul_zero_columns.mp (perp_cols_mul hn (columns _)))
  rw [ht] at he
  exact Matrix.ext_of_mulVec_single fun k => by rw [zero_mulVec];exact he (Submodule.mem_top : Pi.single k (1 : F₃) ∈ (⊤ : Lines F₃))

theorem image : send (byCols L) C = (byCols (cPart (a n))) := by
  have he : byCols L ⊓ (LinearMap.mulLeft F₃ C).ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro Z ⟨hz,hz'⟩
    exact (line_disjoint h.third.line_dim h.line_dim h.different).eq_bot.le ⟨cPart_le.mp
      (le_inf (cPart_le.mpr (h.w_sub (h.additional hz))) (cPart_le.mpr
      (at_zero_cols (show C * Z = 0 from hz')))),hz⟩
  refine eq_of_le_of_finrank_eq ((Submodule.map_mono h.additional).trans h.third.span) ?_
  have hh := dim_map (LinearMap.mulLeft F₃ C) (byCols L)
  rw [he,finrank_bot,cols_dim,h.line_dim] at hh
  rw [cols_dim,h.third.atom_line];exact (Nat.add_zero _).symm.trans hh

theorem price : 5 ≤ finrank F₃ ((byCols (cPart (a n))) ⊔ hull a sᶜ : Family F₃) := by
  have hi := AtPorts.grow ((span_singleton_le_iff_mem _ _).mpr (columns (a i))) ((byCols (cPart (a m))) ⊔ (byCols (cPart (a n))))
  rw [← sup_assoc,h.ports3.full,finrank_top,dimM,cols_dim,h.first.atom_line,
    finrank_span_singleton (h.formula.live22 h.length _)] at hi
  have hm := AtPorts.grow ((span_singleton_le_iff_mem _ _).mpr (columns (a m))) (F₃ ∙ a i ⊔ (byCols (cPart (a n))))
  rw [sup_left_comm,cols_dim,h.second.atom_line,
    finrank_span_singleton (h.formula.live22 h.length _)] at hm
  have he : F₃ ∙ a m ⊔ (F₃ ∙ a i ⊔ (byCols (cPart (a n)))) ≤ (byCols (cPart (a n))) ⊔ hull a sᶜ :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right (mem_hull a h.second.inside_j)))
      (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_sup_right (mem_hull a h.pin))) le_sup_left)
  have := finrank_mono he;omega

theorem beyond : ¬ send (perp (hull c (seen b X))) A ≤ (byCols (cPart (a n))) ⊔ hull a sᶜ := by
  intro hl
  have ht := dim_join (byCols (cPart (a i))) (byCols (cPart (a n)))
  rw [cols_dim,cols_dim,h.first.atom_line,h.third.atom_line] at ht
  have hv : (byCols (cPart (a m))) ⊔ ((byCols (cPart (a i))) ⊔ (byCols (cPart (a n)))) = ⊤ := by rw [sup_left_comm,← sup_assoc,h.ports3.full]
  apply AtQuart.hit_cost h.second ht hv (h.ports3.positive h.ports3.no_nine).2.1
  have hd : hull a sᶜ ≤ (byCols (cPart (a i))) ⊔ (byCols (cPart (a n))) ⊔ F₃ ∙ a m := by
    rw [h.names]
    refine hull_le.mpr ?_
    rintro _ (rfl|rfl|rfl)
    · exact mem_sup_left (mem_sup_left (columns _))
    · exact mem_sup_right (mem_span_singleton_self _)
    exact mem_sup_left (mem_sup_right (columns _))
  rintro _ ⟨Z,hZ,rfl⟩
  have ha := (sup_le (le_sup_right.trans le_sup_left) hd) (hl ⟨Z,hZ,rfl⟩)
  obtain ⟨r,rfl⟩ := h.adjust
  rw [LinearMap.mulLeft_apply,sub_mul,Matrix.smul_mul] at ha
  have hh := add_mem ha (smul_mem _ r (mem_sup_left (mem_sup_left (h.first.span ⟨Z,hZ,rfl⟩))))
  rw [LinearMap.mulLeft_apply,sub_add_cancel] at hh
  exact hh

section

variable (r : F₃)

theorem local_d : (C - r • A) ∈ Bg := sub_mem h.third.local_y (smul_mem _ _ h.local_a)

theorem miss_d : j ∉ seen b (C - r • A) := by
  intro hn
  have hc : trace (b j * C) = 0 := not_not.mp (h.misses h.third h.different)
  have ha : trace (b j * A) = 0 := not_not.mp h.miss
  exact hn (by rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,hc,ha,smul_zero,sub_zero])

theorem restrict_d : send (perp (hull c (seen b X))) (C - r • A) ≤ hull a (sᶜ ∪ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A))) := by
  rintro _ ⟨Z,hZ,rfl⟩
  refine hull_mono _ ?_ (h.formula.cycle.inter_product (Set.Subset.refl (seen b (C - r • A)))
    ((seen_active c hZ).trans AtQuart.on_rest))
  intro l hl
  exact (h.scope4 (seen_active b (h.local_d r) hl.1)).imp_right fun hg =>
    ⟨⟨⟨hg,hl.2⟩,by rintro rfl;exact h.miss_d r hl.1⟩,hl.1⟩

theorem on_l (hz : Z ∈ byCols L) : (C - r • A) * Z = C * Z := by
  rw [sub_mul,Matrix.smul_mul,perp_cols_mul (Z := A) (by rw [perp_cols];exact h.plane_a) hz,smul_zero,sub_zero]

theorem nonzero_d (hr : r ≠ 0) : 3 ≤ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A)).ncard := by
  have hh : (byCols (cPart (a n))) ⊔ hull a sᶜ ≤ hull a (sᶜ ∪ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A))) := by
    refine sup_le ?_ (hull_mono _ Set.subset_union_left)
    rw [← h.image]
    rintro _ ⟨Z,hZ,rfl⟩
    exact h.restrict_d r ⟨Z,h.additional hZ,h.on_l r hZ⟩
  by_contra! hsmall
  have he := eq_of_le_of_finrank_le hh (by
    rw [← width]
    have := width_le a (sᶜ ∪ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A)))
    have ht := Set.ncard_union_le sᶜ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A))
    rw [h.inside] at ht
    have := h.price;omega)
  apply h.beyond
  rintro _ ⟨Z,hZ,rfl⟩
  have ht := sub_mem (mem_sup_left (h.third.span ⟨Z,hZ,rfl⟩)) (he.ge (h.restrict_d r ⟨Z,hZ,rfl⟩))
  rw [LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,sub_mul,Matrix.smul_mul,sub_sub_cancel] at ht
  exact (smul_mem_iff _ hr).mp ht

end

theorem c_long : 3 ≤ (((Sg \ seen b X) \ {j}) ∩ seen b C).ncard := by
  have hn := h.third.inside_j
  have hnc : n ∈ seen b C := (h.third.single.ge (Set.mem_singleton n)).1
  have ha : Apart F₃ X C := by
    refine ⟨h.independent.1,fun hc => hn (h.outer_seen ?_)⟩
    have hh := seen_active b hc hnc
    rwa [active_line] at hh
  have he : active b (F₃ ∙ X ⊔ F₃ ∙ C) ⊆ insert n ((seen b X) ∪ (((Sg \ seen b X) \ {j}) ∩ seen b C)) := by
    rw [← ha.seen_union ha.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) b]
    rintro o (ho|ho)
    · exact .inr (.inl ho)
    by_cases hu : o ∈ (seen b X)
    · exact .inr (.inl hu)
    rcases h.scope4 (seen_active b h.third.local_y ho) with ht|ht
    · exact .inl (h.third.single.le ⟨ho,ht⟩)
    exact .inr (.inr ⟨⟨⟨ht,hu⟩,by rintro rfl;exact h.misses h.third h.different ho⟩,ho⟩)
  have ht := h.caps.heavy_nine h.formula.cycle h.length ha.dim he (by
    intro V hv hv'
    exact h.missed V hv' fun hi => (he (seen_active b hv hi)).elim h.ports3.distinct.2.1
      (fun hh => h.pin (hh.elim (fun hp => h.outer_seen hp) fun h => h.1.1.1.1)))
  have := Set.ncard_insert_le n ((seen b X) ∪ (((Sg \ seen b X) \ {j}) ∩ seen b C))
  have := Set.ncard_union_le (seen b X) (((Sg \ seen b X) \ {j}) ∩ seen b C)
  have := h.size;omega

theorem long_d (r : F₃) : 3 ≤ (((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A)).ncard := by
  by_cases hr : r = 0
  · rw [hr,zero_smul,sub_zero];exact h.c_long
  exact h.nonzero_d r hr

theorem omit_d (ho : o ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) : ∃ r : F₃, ((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A) = ((Sg \ seen b X) \ {j}) \ {o} := by
  let r := trace (b o * C) / trace (b o * A)
  have hz : o ∉ seen b (C - r • A) := by
    refine fun h => h ?_
    unfold r
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ ho.2,sub_self]
  refine ⟨r,Set.eq_of_subset_of_ncard_le (fun l hl => ⟨hl.1,by rintro rfl;exact hz hl.2⟩) ?_⟩
  rw [Set.ncard_sdiff_singleton_of_mem ho.1,h.four];exact h.long_d r

theorem zeros_rank : readWidth a (byCols P) (s \ u) ≤ 4 := by
  by_cases hz : (s \ u).ncard = 5
  · have hg := h.zone.1
    rw [h.full_size,hz] at hg
    have := (h.reads h.out).2.2.1 (by omega)
    have := h.group_rank;have := h.dim;have := h.private_two
    exact (show AtZeroPair a b c Z₀ i P s u T from ⟨h.toAtAxis,by omega⟩).five.2.le
  have := h.zeros
  exact (read_le _ _ _).trans (by omega)

theorem missing_one (ho : o ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) (hs : ((Sg \ seen b X) \ {j}) \ {o} ⊆ (s \ u)) : False := by
  let V := hull a (sᶜ ∪ (s \ u))
  obtain ⟨Z,hZ,hz⟩ := h.nonphysical ho.1
  have ha : a o ∈ V := by
    refine h.formula.cycle.force_term ho.2 hz ?_ ?_
    · rw [perp_cols_mul (by rw [perp_cols];exact h.plane_a) hZ];exact zero_mem _
    intro l hl hn
    refine mem_hull _ ((h.scope4 (seen_active b h.local_a hl.1)).imp_right fun hg => hs ?_)
    exact ⟨⟨⟨hg,AtQuart.on_rest (seen_active c (h.additional hZ) hl.2)⟩,
      by rintro rfl;exact h.miss hl.1⟩,hn⟩
  have hh : hull a (sᶜ ∪ (Sg \ seen b X)) ≤ V := by
    refine hull_le.mpr fun l hl => ?_
    by_cases he : l = o
    · rwa [he]
    refine mem_hull _ (hl.imp_right fun ht => ?_)
    by_cases he' : l = j
    · rw [he'];exact h.pair_j
    exact hs ⟨⟨ht,he'⟩,he⟩
  have hi : (byCols (cPart (a i))) ≤ V := by
    have ht := cPart_le.mpr (h.star.a_cols.le (mem_hull a h.star.hits))
    rw [eq_of_le_of_finrank_eq ht (by rw [h.first.atom_line,cPart_dim,h.star.rank_y]),← h.star.a_cols]
    exact hull_mono a (by rw [h.used];have := h.pin;have := h.pair_j;have := h.pair_k;grind)
  have hn : (byCols (cPart (a n))) ≤ V := (h.from_line h.third h.different).trans
    ((hull_mono _ (Set.union_subset_union (Set.Subset.refl _) Set.sdiff_subset)).trans hh)
  have hm := AtPorts.grow h.second.span ((byCols (cPart (a i))) ⊔ (byCols (cPart (a n))))
  rw [sup_left_comm,← sup_assoc,h.ports3.full,finrank_top,dimM,cols_dim,h.second.atom_line,
    h.second.quota.1] at hm
  have := finrank_mono (sup_le (h.second.remaining.trans hh) (sup_le hi hn))
  have hl : finrank F₃ V ≤ 7 := by
    unfold V;rw [← width,h.add_inner];have := h.zeros_rank;omega
  have := h.ports3.positive h.ports3.no_nine;omega

theorem active_d {U : M F₃} (hu : U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (r : F₃) :
    seen a U ∩ seen b (C - r • A) ⊆ ((Sg \ seen b X) \ {j}) ∩ seen b (C - r • A) := by
  rintro l ⟨hl,hl'⟩
  have hh : l ∉ insert j (seen b X) := fun hn => hl (mem_perp_hull.mp hu.2 _ hn)
  have he := (h.scope4 (seen_active b (h.local_d r) hl')).resolve_left
    (fun hx => hx (h.outer.le (seen_active a hu.1 hl)))
  exact ⟨⟨⟨he,fun hi => hh (.inr hi)⟩,fun hj => hh (.inl hj)⟩,hl'⟩

theorem seen_d {U : M F₃} (hu : U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (hu' : U ≠ 0) (r : F₃) :
    U * (C - r • A) ∉ perp (byCols L) := by
  intro hn
  refine hu' (h.zero_p hu ?_)
  rw [← h.image]
  apply mem_perp.mpr
  rintro _ ⟨Z,hZ,rfl⟩
  rw [LinearMap.mulLeft_apply,← h.on_l r hZ,← Matrix.mul_assoc]
  exact mem_perp.mp hn _ hZ

theorem test {U : M F₃} (hu : U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (hu' : U ≠ 0) {r : F₃}
    (ht : seen a U ∩ seen b (C - r • A) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A)) (hz : Z ∈ byCols L) (hp : o ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) (hz' : o ∈ seen c Z) :
    trace (U * (C - r • A) * Z) ≠ 0 := by
  intro he
  let V := byCols L ⊓ perp (hull c (((Sg \ seen b X) \ {j}) ∩ seen b A))
  have hh : Z ∉ V := fun hv => hz' (mem_perp_hull.mp hv.2 _ hp)
  have hl : V ⊔ F₃ ∙ Z = byCols L := by
    refine eq_of_le_of_finrank_eq (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr hz)) ?_
    rw [dim_extend hh,add_comm,← h.counts.2.2];exact read_sum _ _ _
  apply h.seen_d hu hu' r
  have hy : byCols L ≤ perp (F₃ ∙ (U * (C - r • A))) := by
    rw [← hl]
    refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr (mem_perp'.mpr ?_))
    exact le_trans inf_le_right (perp_anti ((span_singleton_le_iff_mem _ _).mpr
      (hull_mono c ht (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _)))))
    rintro _ ht;obtain ⟨v,rfl⟩ := mem_span_singleton.mp ht
    rw [Matrix.smul_mul,trace_smul,he,smul_zero]
  exact (perp_anti hy) (by rw [perp_perp];exact mem_span_singleton_self _)

theorem read_fourth (ho : ((Sg \ seen b X) \ {j}) \ (((Sg \ seen b X) \ {j}) ∩ seen b A) = {o}) : o ∈ active a (byCols P ⊓ perp (hull a (insert j (seen b X)))) := by
  obtain ⟨l,hl⟩ := Set.nonempty_of_ncard_ne_zero (show (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard ≠ 0 by rw [h.counts.1];decide)
  obtain ⟨Z,hZ,hz⟩ := h.nonphysical hl.1
  let f := fun _ : Unit => C * Z
  have hh := read_sum f (byCols P ⊓ perp (hull a (insert j (seen b X)))) {()}
  have := (read_le f (byCols P ⊓ perp (hull a (insert j (seen b X)))) {()}).trans (Set.ncard_singleton _).le
  have := h.p_dim
  obtain ⟨U,hu,hU⟩ := nonzero_of_dim (A := (byCols P ⊓ perp (hull a (insert j (seen b X)))) ⊓ perp (hull f {()})) (by omega)
  by_contra hn
  apply h.test hu.1 hU (r := 0) _ hZ hl hz
  · rw [zero_smul,sub_zero,Matrix.mul_assoc,trace_mul_comm]
    exact mem_perp_hull.mp hu.2 () rfl
  intro l' ht
  by_contra he
  have hl' : l' = o := ho.le ⟨(h.active_d hu.1 0 ht).1,he⟩
  subst l'
  exact hn (seen_active a hu.1 ht.1)

theorem several (hl : l ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) : ∃ k ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A), k ≠ l ∧ k ∈ g := by
  obtain ⟨o,ho⟩ := h.single
  have hx : o ∈ ((Sg \ seen b X) \ {j}) \ (((Sg \ seen b X) \ {j}) ∩ seen b A) := ho.ge rfl
  have hne : o ≠ l := fun he => hx.2 (he.symm ▸ hl)
  obtain ⟨r,hr⟩ := h.omit_d hl
  have he : o ∈ seen b (C - r • A) := (hr.ge ⟨hx.1,hne⟩).2
  by_contra! hn
  apply h.missing_one hl
  rintro m' ⟨hm,hm'⟩
  have hq : m' ∈ g → m' = o := by
    intro hg
    by_contra hmo
    exact hn m' (by_contra fun hp => hmo (ho.le ⟨hm,hp⟩)) hm' hg
  refine ⟨hm.1.1.1,fun hu => ?_⟩
  have hg : m' ∈ g := by_contra fun hf => hm.1.1.2 ⟨hu,hf⟩
  obtain rfl : m' = o := hq hg
  obtain ⟨U,hU,hu⟩ := h.read_fourth ho
  have hh := h.formula.force_term hu he (S := byCols P)
    (cols_sends le_rfl hU.1 (C - r • A)) (by
      intro q ht hne
      have hh := hr.le (h.active_d hU r ht)
      exact (h.on_zero hh.1.1.1.1).mp (fun h => hne (ho.le ⟨hh.1,fun hp => hn q hp hh.2 (by_contra fun hn =>
        hh.1.1.1.2 ⟨h,hn⟩)⟩)))
  exact (h.on_zero (h.out hg)).mpr hh (h.toAtGroup.small hg)

section

variable {U : M F₃}

theorem avoid : ∃ U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X)))), U ≠ 0 ∧ seen a U ∩ ((Sg \ seen b X) \ {j}) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A) := by
  obtain ⟨o,ho⟩ := h.single
  have := read_sum a (byCols P ⊓ perp (hull a (insert j (seen b X)))) {o}
  have := (read_le a (byCols P ⊓ perp (hull a (insert j (seen b X)))) {o}).trans (Set.ncard_singleton _).le
  have := h.p_dim
  obtain ⟨U,hu,hU⟩ := nonzero_of_dim (A := (byCols P ⊓ perp (hull a (insert j (seen b X)))) ⊓ perp (hull a {o})) (by omega)
  exact ⟨U,hu.1,hU,fun l hl => by_contra fun hn =>
    hl.1 (mem_perp_hull.mp hu.2 _ (ho.le ⟨hl.2,hn⟩))⟩

theorem another (hu : U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (hU : U ≠ 0) (hs : seen a U ∩ ((Sg \ seen b X) \ {j}) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A)) (hl : l ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) :
    ∃ k ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A), k ≠ l ∧ k ∈ seen a U := by
  obtain ⟨r,hr⟩ := h.omit_d hl
  by_contra! hh
  apply h.seen_d hu hU r
  have he : U * (C - r • A) = 0 := by
    refine h.formula.product_disjoint (Set.Subset.refl _) ?_
    intro x hx hx'
    have ht := hr.le (h.active_d hu r ⟨hx',hx⟩)
    exact hh x (hs ⟨hx',ht.1⟩) ht.2 hx'
  rw [he];exact zero_mem _

omit h in
theorem third_of_pair {x y : I} (ht : t.ncard = 3) (hx : x ∈ t) (hy : y ∈ t) (he : x ≠ y) :
    ∃ z ∈ t, z ≠ x ∧ t \ {z} ⊆ {x,y} := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset (show ({x,y} : Set I) ⊆ t by grind)
  rw [Set.ncard_insert_of_notMem (show x ∉ ({y} : Set I) from he),Set.ncard_singleton,ht] at hh
  obtain ⟨z,hz⟩ := Set.ncard_eq_one.mp (show (t \ {x,y}).ncard = 1 by omega)
  have := hz.ge (Set.mem_singleton z)
  exact ⟨z,this.1,by grind,fun q hq => by_contra fun hn => hq.2 (hz.le ⟨hq.1,hn⟩)⟩

omit h [Fintype I] in
theorem common (ht : t.ncard = 3)
    (hu : ∀ l ∈ t, ∃ k ∈ t, k ≠ l ∧ k ∈ u) (hg : ∀ l ∈ t, ∃ k ∈ t, k ≠ l ∧ k ∈ g) :
    ∃ x ∈ t, x ∈ g ∩ u := by
  obtain ⟨x,y,z,_,_,_,he⟩ := Set.ncard_eq_three.mp ht
  grind

theorem every (hu : U ∈ (byCols P ⊓ perp (hull a (insert j (seen b X))))) (hU : U ≠ 0) (hs : seen a U ∩ ((Sg \ seen b X) \ {j}) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A)) :
    (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ g ∩ seen a U := by
  obtain ⟨x,hx,hg,ha⟩ := common (u := seen a U) (g := g) h.counts.1
    (fun _ hl => h.another hu hU hs hl) (fun _ hl => h.several hl)
  intro y hy
  by_cases he : x = y
  · rw [← he];exact ⟨hg,ha⟩
  have hz := third_of_pair h.counts.1 hx hy he
  obtain ⟨z,hz,hne,hpair⟩ := hz
  obtain ⟨r,hr⟩ := h.omit_d hz
  have hb := (hr.ge ⟨hx.1,Ne.symm hne⟩).2
  by_contra hn
  have hh := h.formula.force_term ha hb (S := byCols P)
    (cols_sends le_rfl hu.1 (C - r • A)) (by
      intro q ht hne
      have hh := hr.le (h.active_d hu r ht)
      have he : q = y := Or.resolve_left (hpair ⟨hs ⟨ht.1,hh.1⟩,hh.2⟩) hne
      subst q
      exact (h.on_zero hh.1.1.1.1).mp (fun h => hn ⟨by_contra fun hf => hh.1.1.1.2 ⟨h,hf⟩,ht.1⟩))
  exact (h.on_zero (h.out hg)).mpr hh (h.toAtGroup.small hg)

end

theorem uniform (hz : Z ∈ byCols L) (hp : o ∈ (((Sg \ seen b X) \ {j}) ∩ seen b A)) (hz' : o ∈ seen c Z) :
    (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ seen c Z := by
  intro l hl
  have hh : readWidth c (byCols L) {l} ≠ 0 := fun he =>
    (read_zero _ _ _).mp he (Set.mem_singleton _) (h.nonphysical hl.1)
  have he : byCols L ⊓ perp (hull c (((Sg \ seen b X) \ {j}) ∩ seen b A)) = byCols L ⊓ perp (hull c {l}) := by
    refine eq_of_le_of_finrank_le (inf_le_inf_left _ (perp_anti (hull_mono c (Set.singleton_subset_iff.mpr hl)))) ?_
    have := read_sum c (byCols L) (((Sg \ seen b X) \ {j}) ∩ seen b A)
    have := read_sum c (byCols L) {l}
    have := h.counts.2.2;omega
  by_contra hn
  exact hz' (mem_perp_hull.mp (he.ge ⟨hz,mem_perp_hull.mpr (by rintro _ rfl;exact not_not.mp hn)⟩).2 _ hp)

theorem impossible : False := by
  obtain ⟨U,hu,hU,hs⟩ := h.avoid
  obtain ⟨o,ho⟩ := Set.nonempty_of_ncard_ne_zero (show (((Sg \ seen b X) \ {j}) ∩ seen b A).ncard ≠ 0 by rw [h.counts.1];decide)
  obtain ⟨Z,hZ,hz⟩ := h.nonphysical ho.1
  obtain ⟨_,_,_,_,_,V,hV,hv⟩ := h.covered
  have hh : (((Sg \ seen b X) \ {j}) ∩ seen b A) ⊆ seen c V := (h.every hu hU hs).trans (Set.inter_subset_left.trans hv)
  let f := fun l => trace (c l * Z) / trace (c l * V)
  have hf : Set.InjOn f (((Sg \ seen b X) \ {j}) ∩ seen b A) := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨l,hl,_,hxy⟩ := third_of_pair h.counts.1 hx hy hn
    obtain ⟨r,hr⟩ := h.omit_d hl
    have ht : seen a U ∩ seen b (C - r • A) ⊆ (((Sg \ seen b X) \ {j}) ∩ seen b A) \ {l} := by
      intro q hq
      have ha := hr.le (h.active_d hu r hq)
      exact ⟨hs ⟨hq.1,ha.1⟩,ha.2⟩
    have hd : Z - f x • V ∈ perp (hull c ((((Sg \ seen b X) \ {j}) ∩ seen b A) \ {l})) := by
      refine mem_perp_hull.mpr fun w hw => ?_
      have hw' : f x = f w := by rcases hxy hw with rfl|rfl;exact rfl;exact he
      rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,hw',show f w = _ / _ from rfl,
        div_mul_cancel₀ _ (hh hw.1),sub_self]
    have ha := mem_perp'.mp hd _ (hull_mono c ht
      (h.formula.inter_product (Set.Subset.refl _) (Set.Subset.refl _)))
    rw [mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
      mem_perp'.mp (h.annihilator hV) _ (cols_sends le_rfl hu.1 (C - r • A)),smul_zero,sub_zero] at ha
    exact h.test hu hU (ht.trans Set.sdiff_subset) hZ ho hz ha
  have ht := Set.ncard_le_ncard_of_injOn (t := Set.univ \ {0}) f
    (fun l hl => ⟨Set.mem_univ _,div_ne_zero (h.uniform hZ ho hz hl) (hh hl)⟩) hf
  rw [h.counts.1,Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _),
    Set.ncard_univ,Nat.card_eq_fintype_card,ZMod.card] at ht
  omega

end AtMark

end

theorem AtQuart.impossible (h : AtQuart a b c Z₀ i P s u T g X) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := h.stage
  obtain ⟨_,ht⟩ := hc.repeat_dir.mark
  exact ht.impossible

theorem AtGroup.at_most_three (h : AtGroup a b c Z₀ i P s u T g) :
    finrank F₃ Bg ≤ 3 := by
  by_contra! hbig
  obtain ⟨_,hc⟩ := h.quart (h.estimate.2.2.2.1.antisymm hbig)
  exact hc.impossible

theorem AtAxis.at_most_four (h : AtAxis a b c Z₀ i P s u T) : (s \ u).ncard ≤ 4 := by
  by_contra! hbig
  obtain ⟨_,hg,hd,_⟩ := h.five_first (h.fewer.antisymm hbig)
  have := hg.at_most_three;omega

theorem AtAxis.at_most_one (h : AtAxis a b c Z₀ i P s u T) :
    finrank F₃ (perp (hull b u)) ≤ 1 := h.four_zeros h.at_most_four

end

end Lemmata.MatmulRank23.Ternary
