module

public import Lemmata.MatmulRank23.Ternary.PhysicalSpaces1

/-!
# Weights and the spaces of opposite labels (2 of 2)
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

/-- Dimension of the evaluation words on the indicated positions. -/
def readWidth (a : I → M K) (S : Family K) (s : Set I) :=
  finrank K (S.map (words a s))

omit [Fintype I] in
theorem read_sum (a : I → M K) (S : Family K) (s : Set I) :
    readWidth a S s + finrank K (S ⊓ perp (hull a s) : Family K) = finrank K S := by
  rw [← read_ker]; exact dim_map _ _

omit [Fintype I] in
theorem read_top (a : I → M K) (s : Set I) :
    readWidth a ⊤ s = width a s := by
  rw [readWidth,Submodule.map_top];exact read_rank _ _

omit [Fintype I] in
theorem read_mono (a : I → M K) (S : Family K) (hst : s ⊆ t) :
    readWidth a S s ≤ readWidth a S t := by
  have := finrank_mono (inf_le_inf (le_refl S) (perp_anti (hull_mono a hst)))
  have := read_sum a S s
  have := read_sum a S t
  omega

omit [Fintype I] in
theorem read_drop (a : I → M K) (S : Family K) (s t : Set I) :
    readWidth a S s ≤ readWidth a (S ⊓ perp (hull a t)) (s \ t) + readWidth a S t := by
  have hl : (S ⊓ perp (hull a t)) ⊓ perp (hull a (s \ t)) ≤ S ⊓ perp (hull a s) := by
    rintro X ⟨⟨hx,ht⟩,hu⟩
    refine ⟨hx,mem_perp_hull.mpr fun i hi => ?_⟩
    by_cases h : i ∈ t
    · exact mem_perp_hull.mp ht _ h
    exact mem_perp_hull.mp hu _ ⟨hi,h⟩
  have := finrank_mono hl
  have := read_sum a S s
  have := read_sum a S t
  have := read_sum a (S ⊓ perp (hull a t)) (s \ t)
  omega

omit [Fintype I] in
theorem read_subspace (a : I → M K) (s : Set I) (h : S ≤ T) :
    readWidth a S s ≤ readWidth a T s := finrank_mono (map_mono h)

omit [Fintype I] in
theorem read_union (a : I → M K) (S : Family K) (s t : Set I) :
    readWidth a S (s ∪ t) ≤ readWidth a S s + readWidth a S t := by
  refine (read_drop _ _ _ t).trans (Nat.add_le_add_right ?_ _)
  exact (read_subspace _ _ inf_le_left).trans
    (read_mono _ _ fun _ hi => hi.1.resolve_right hi.2)

omit [Fintype I] in
theorem read_zero (a : I → M K) (S : Family K) (s : Set I) :
    readWidth a S s = 0 ↔ s ⊆ (active a S)ᶜ := by
  rw [readWidth,Submodule.finrank_eq_zero]
  constructor
  · intro h i hi
    rintro ⟨X,hx,hxi⟩
    have hh : words a s X ∈ S.map (words a s) := ⟨X,hx,rfl⟩
    rw [h,mem_bot] at hh
    exact hxi (congrFun hh ⟨i,hi⟩)
  intro h
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨X,hx,rfl⟩
  exact (funext fun i => by_contra fun he => h i.property ⟨X,hx,he⟩)

theorem read_le (a : I → M K) (S : Family K) (s : Set I) :
    readWidth a S s ≤ s.ncard :=
  (read_subspace a s le_top).trans ((read_top a _).le.trans (width_le _ _))

/-- The extra output dimensions give independent linear relations
on the input labels for any full active set. -/
theorem Formula.active_read (h : Formula a b c) (hl : SendsTo S L) :
    width b (active a S) + readWidth c (perp L) (active a S) ≤ (active a S).ncard := by
  let s := active a S
  have hc := h.computes (Set.Subset.refl s)
  have he : SendsTo S (L ⊓ hull c s) := by
    intro X hx Y
    refine ⟨hl hx Y,?_⟩
    rw [(hc hx).out]
    exact sum_mem fun i hi => smul_mem _ _ (mem_hull c (Set.mem_toFinset.mp hi))
  obtain ⟨t,c',_,_,hh,_,hu⟩ := hc.project he (.refl _)
  have hv := width_le b t
  rw [width,hh] at hv
  have hj : perp (L ⊔ hull c s) = perp L ⊓ perp (hull c s) := by
    refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) ?_
    exact le_perp.mp (sup_le (le_perp.mp inf_le_left) (le_perp.mp inf_le_right))
  have hr := read_sum c (perp L) s
  rw [← hj] at hr
  have := perp_dim (L ⊔ hull c s)
  have := perp_dim L
  have := finrank_sup_add_finrank_inf_eq L (hull c s)
  change width b s ≤ t.ncard at hv
  change width b s + readWidth c (perp L) s ≤ s.ncard
  unfold width at *
  omega

/-- Products only require the positions seen by all three tests. -/
theorem Formula.projected_trace (h : Formula a b c) (hs : seen a X ∩ seen b Y ∩ seen c Z ⊆ s) :
    trace (X * Y * Z) = (words a s X * words b s Y) ⬝ᵥ words c s Z := by
  rw [h X Y Z]
  let f (i : I) := trace (a i * X) * trace (b i * Y) * trace (c i * Z)
  have he : ∑ i ∈ s.toFinset, f i = ∑ i, f i := by
    refine Fintype.sum_subset fun i hi => Set.mem_toFinset.mpr (hs ?_)
    exact ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hi),right_ne_zero_of_mul
      (left_ne_zero_of_mul hi)⟩,right_ne_zero_of_mul hi⟩
  exact he.symm.trans (sum_subtype (p := (· ∈ s)) s.toFinset (fun i => Set.mem_toFinset) f)

theorem Formula.orth_on (h : Formula a b c) (ht : t ⊆ seen a X)
    {B C : Family K} (hz : ∀ Y ∈ B, ∀ Z ∈ C, trace (X * Y * Z) = 0)
    (hs : ∀ Y ∈ B, ∀ Z ∈ C, seen a X ∩ seen b Y ∩ seen c Z ⊆ t) :
    readWidth b B t + readWidth c C t ≤ t.ncard := by
  have hf : ∀ i : t, words a t X i ≠ 0 := fun i => ht i.property
  unfold readWidth
  rw [← dim_inj (B.map (words b t)) _ (scale_inj hf),← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨_,⟨Y,hy,rfl⟩,rfl⟩ _ ⟨Z,hz',rfl⟩
  exact (h.projected_trace (hs Y hy Z hz')).symm.trans (hz Y hy Z hz')

theorem Formula.read_orth (h : Formula a b c) (hx : X ∈ S) (hl : SendsTo S L)
    (hs : seen a X ⊆ s) (ht : s \ t ⊆ seen a X) {B C : Family K} (hc : C ≤ perp L)
    (hh : ∀ Y ∈ B, ∀ Z ∈ C, ∀ i ∈ t, trace (b i * Y) * trace (c i * Z) = 0) :
    readWidth b B (s \ t) + readWidth c C (s \ t) ≤ (s \ t).ncard := by
  refine h.orth_on ht (fun Y _ Z hz => mem_perp'.mp (hc hz) _ (hl hx Y)) ?_
  rintro Y hy Z hz i ⟨⟨ha,hb⟩,hc⟩
  exact ⟨hs ha,fun hi => mul_ne_zero hb hc (hh Y hy Z hz i hi)⟩

omit [Fintype I] in
theorem dim_cut (a : I → M K) (S : Family K) (hi : i ∈ active a S) :
    finrank K (S ⊓ (pairing (a i)).ker : Family K) + 1 = finrank K S := by
  obtain ⟨X,hx,hxi⟩ := hi
  have he : S ⊓ (pairing (a i)).ker < S :=
    lt_of_le_not_ge inf_le_left (fun h => hxi (h hx).2)
  have := finrank_lt_finrank_of_lt he
  have := dim_map (pairing (a i)) S
  have hl := (S.map (pairing (a i))).finrank_le
  rw [finrank_self] at hl
  omega

section

variable [Fintype K] (hK : Fintype.card K = 3)
include hK

theorem point_pencil (hs : finrank K S = 2) (ha : (active a S).ncard ≤ 9)
    (hm : ∀ X ∈ S, X ≠ 0 → 6 ≤ wt a X)
    (hi : i ∈ active a S) (hl : ∀ X ∈ S, i ∈ seen a X → 7 ≤ wt a X)
    (hx : X ∈ S) : wt a X ≤ 7 := by
  by_contra! h
  have hh : ∑ Y : S, ((if Y ≠ 0 then 1 else 0 : ℕ) * 6 +
      (if trace (a i * Y.val) ≠ 0 then 1 else 0)) < ∑ Y : S, wt a Y.val := by
    apply Finset.sum_lt_sum
    · intro Y _
      by_cases h0 : Y = 0
      · simp [h0]
      have := hm _ Y.property (fun e => h0 (Subtype.ext e))
      split
      · split
        · next h' => exact hl _ Y.property h'
        omega
      contradiction
    refine ⟨⟨X,hx⟩,mem_univ _,?_⟩
    change (if (⟨X,hx⟩ : S) ≠ 0 then 1 else 0 : ℕ) * 6 +
      (if trace (a i * X) ≠ 0 then 1 else 0) < wt a X
    split <;> split <;> omega
  rw [sum_add_distrib,← sum_mul,nz_size hK,hs] at hh
  have hc := term_sum hK a S i
  rw [ite_eq_left hi,hs] at hc
  have ht := total_weight hK a S
  rw [hs] at ht
  omega

omit hK [Fintype I] in
theorem sum_hyperplane (a : I → M K) (S : Family K) (i : I) (f : M K → ℕ) :
    ∑ X : (S ⊓ (pairing (a i)).ker : Family K), f X.val =
      ∑ X : S, if trace (a i * X.val) = 0 then f X.val else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun X _ => ⟨X.val,X.property.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun X _ => mem_filter.mpr ⟨mem_univ _,X.property.2⟩
  · exact fun X _ Y _ h => Subtype.ext (congrArg (fun Z : S => Z.val) h)
  intro Y hy
  exact ⟨⟨Y.val,Y.property,(mem_filter.mp hy).2⟩,mem_univ _,rfl⟩

end

theorem Formula.split_count (h : Formula a b c) (hl : SendsTo S L)
    (hs : active a S = s) (ht : active a T = t) (hst : T ≤ S)
    (he : width b s + readWidth c (perp L) s = s.ncard)
    (hx : X ∈ S) (hu : s \ t ⊆ seen a X) :
    width b (s \ t) + readWidth c (perp L) (s \ t) = (s \ t).ncard ∧
    width b t + readWidth c (perp L) t = t.ncard ∧
    width b s = width b (s \ t) + width b t ∧
    readWidth c (perp L) s = readWidth c (perp L) (s \ t) + readWidth c (perp L) t := by
  have ha := h.active_read (S := T) (L := L) fun _ hx => hl (hst hx)
  rw [ht] at ha
  have ht' : t ⊆ s := by rw [← hs,← ht]; exact active_mono _ hst
  have h₀ : seen a X ⊆ s := (seen_active a hx).trans hs.le
  have h₁ := h.read_orth hx hl h₀ hu (le_refl (perp L)) (B := perp (hull b t))
    (fun Y hy Z _ i hi => by rw [mem_perp_hull.mp hy i hi,zero_mul])
  have h₂ := h.read_orth hx hl h₀ hu (inf_le_left (b := perp (hull c t))) (B := ⊤)
    (fun Y _ Z hz i hi => by rw [mem_perp_hull.mp hz.2 i hi,mul_zero])
  rw [read_top] at h₂
  have h₃ := read_drop b ⊤ s t
  rw [read_top,top_inf_eq,read_top] at h₃
  have h₄ := read_drop c (perp L) s t
  have h₅ := read_subspace c (s \ t) (inf_le_left (a := perp L) (b := perp (hull c t)))
  have h₆ := read_subspace b (s \ t) (le_top (a := perp (hull b t)))
  rw [read_top] at h₆
  have := Set.ncard_sdiff_add_ncard_of_subset ht'
  omega

def cut (a : I → M K) (S : Family K) (i : I) := S ⊓ (pairing (a i)).ker
def cell (a : I → M K) (S : Family K) (i : I) := active a S \ active a (cut a S i)

omit [Fintype I] in
theorem in_cell (hi : i ∈ active a S) : i ∈ cell a S i := by
  refine ⟨hi,?_⟩
  rintro ⟨X,hx,hxi⟩
  exact hxi hx.2

omit [Fintype I] in
theorem cut_le : cut a S i ≤ S := inf_le_left

omit [Fintype I] in
theorem cell_sub (hj : j ∈ cell a S i) : cut a S i ≤ cut a S j :=
  fun _ hx => ⟨hx.1,by_contra fun hn => hj.2 ⟨_,hx,hn⟩⟩

omit [Fintype I] in
theorem cell_eq (hj : j ∈ cell a S i) : cell a S i = cell a S j := by
  have hi : i ∈ active a S := by
    by_contra hn
    obtain ⟨X,hx,hxj⟩ := hj.1
    exact hj.2 ⟨_,⟨hx,by_contra fun hu => hn ⟨_,hx,hu⟩⟩,hxj⟩
  have hh : cut a S i = cut a S j := by
    apply Submodule.eq_of_le_of_finrank_le (cell_sub hj)
    unfold cut
    have := dim_cut a S hi
    have := dim_cut a S hj.1
    omega
  rw [cell,cell,hh]

omit [Fintype I] in
theorem cell_seen (hx : X ∈ S) (hi : i ∈ seen a X) : cell a S i ⊆ seen a X := by
  intro j hj
  by_contra hn
  have h : i ∈ cell a S j := (cell_eq hj).le (in_cell ⟨X,hx,hi⟩)
  exact h.2 ⟨X,⟨hx,not_not.mp hn⟩,hi⟩

/-- Change the two other lists when two entries of b are proportional. -/
theorem Formula.pair_move (h : Formula a b c) (hij : i ≠ j) {d : K} (hb : b i = d • b j)
    (t : K) :
    Formula (fun k => if k = i then a i - t • a j else a k) b
      (fun k => if k = j then c j + (t*d) • c i else c k) := by
  intro X Y Z
  let r := t*d*trace (a j*X)*trace (b j*Y)*trace (c i*Z)
  rw [h]
  refine Eq.trans (b := ∑ k, (trace (a k*X)*trace (b k*Y)*trace (c k*Z) -
      (if k = i then r else 0) + (if k = j then r else 0))) ?_ ?_
  · simp [sum_add_distrib,sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hi : k = i
  · subst k
    simp [hij,hb,r,Matrix.sub_mul]
    ring
  by_cases hj : k = j
  · subst k
    simp [hi,r,Matrix.add_mul]
    ring
  simp [hi,hj]

theorem Formula.erase_zero (h : Formula a b c) (hb : b i = 0) :
    Formula (fun k => if k = i then 0 else a k) b c := by
  intro X Y Z
  rw [h]
  apply sum_congr rfl
  intro k _
  by_cases he : k = i
  · subst k; simp [hb]
  simp [he]

omit [Fintype I] in
theorem cell_ratio (hi : i ∈ active a S) (hj : j ∈ cell a S i) :
    ∃ t : K, ∀ X ∈ S, trace ((a i - t • a j) * X) = 0 := by
  obtain ⟨Y,hy,hyj⟩ := hj.1
  refine ⟨trace (a i * Y) / trace (a j * Y),fun X hx => ?_⟩
  let d := trace (a j * X) / trace (a j * Y)
  have ht : trace (a j * Y) ≠ 0 := hyj
  have hh : X - d • Y ∈ cut a S j := by
    refine ⟨sub_mem hx (smul_mem _ _ hy),?_⟩
    change trace (a j * (X - d • Y)) = 0
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]
  have hw : trace (a i * (X - d • Y)) = 0 :=
    (cell_sub (show i ∈ cell a S j from (cell_eq hj).le (in_cell hi)) hh).2
  rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at hw
  rw [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul]
  dsimp only [d] at hw
  rw [sub_eq_zero.mp hw,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (trace (a j * X)),sub_self]

def LeastSupport (a : I → M K) (S : Family K) :=
  ∀ ⦃a' b' c' : I → M K⦄, Formula a' b' c' → (active a S).ncard ≤ (active a' S).ncard

theorem LeastSupport.nonzero (hl : LeastSupport a S) (h : Formula a b c)
    (hi : i ∈ active a S) : b i ≠ 0 := by
  intro hb
  have he := hl (h.erase_zero hb)
  have ht : active (fun k => if k = i then 0 else a k) S ⊆ active a S \ {i} := by
    rintro k ⟨X,hx,hk⟩
    change trace ((if k = i then 0 else a k) * X) ≠ 0 at hk
    by_cases hki : k = i
    · simp [hki] at hk
    exact ⟨⟨X,hx,by rwa [ite_eq_right hki] at hk⟩,hki⟩
  have := he.trans (Set.ncard_mono ht)
  have := delete_size hi
  omega

theorem LeastSupport.apart (hl : LeastSupport a S) (h : Formula a b c)
    (hi : i ∈ active a S) (hj : j ∈ cell a S i) (hij : i ≠ j) : Apart K (b j) (b i) := by
  refine ⟨hl.nonzero h hj.1,?_⟩
  intro hb
  obtain ⟨d,hd⟩ := mem_span_singleton.mp hb
  obtain ⟨t,ht⟩ := cell_ratio hi hj
  have he := hl (h.pair_move hij hd.symm t)
  have hu : active (fun k => if k = i then a i - t • a j else a k) S ⊆ active a S \ {i} := by
    rintro k ⟨X,hx,hk⟩
    change trace ((if k = i then a i - t • a j else a k) * X) ≠ 0 at hk
    by_cases hki : k = i
    · simp [hki,ht _ hx] at hk
    exact ⟨⟨X,hx,by rwa [ite_eq_right hki] at hk⟩,hki⟩
  have := he.trans (Set.ncard_mono hu)
  have := delete_size hi
  omega

theorem LeastSupport.cell_cost (hl : LeastSupport a S) (h : Formula a b c)
    (hi : i ∈ active a S) (hs : 1 ≤ readWidth c (perp L) (cell a S i))
    (ht : width b (cell a S i) + readWidth c (perp L) (cell a S i) = (cell a S i).ncard) :
    2 + readWidth c (perp L) (cell a S i) ≤ (cell a S i).ncard := by
  have h₁ := hl.nonzero h hi
  have hb : K ∙ b i ≤ hull b (cell a S i) :=
    (span_singleton_le_iff_mem _ _).mpr (mem_hull b (in_cell hi))
  have hm := finrank_mono hb
  rw [finrank_span_singleton h₁] at hm
  change 1 ≤ width b (cell a S i) at hm
  obtain ⟨j,hj,hij⟩ : ∃ j ∈ cell a S i, i ≠ j := by
    by_contra! hsmall
    have := Set.ncard_mono (show cell a S i ⊆ {i} from fun j hj => (hsmall j hj).symm)
    rw [Set.ncard_singleton] at this
    omega
  have hu : K ∙ b j ⊔ K ∙ b i ≤ hull b (cell a S i) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj)) hb
  have := finrank_mono hu
  rw [(hl.apart h hi hj hij).dim] at this
  change 2 ≤ width b (cell a S i) at this
  omega

omit [Fintype I] in
theorem cell_sub_active : cell a S i ⊆ active a S := Set.sdiff_subset

omit [Fintype I] in
theorem distinct_cells (hj : j ∉ cell a S i) :
    Disjoint (cell a S i) (cell a S j) := by
  refine Set.disjoint_left.mpr fun k hi hk => hj ?_
  have h := (cell_eq hi).trans (cell_eq hk).symm
  have hj' : j ∈ active a S := by
    obtain ⟨X,hx,hxi⟩ := hk.1
    refine ⟨X,hx,?_⟩
    exact fun h0 => hk.2 ⟨X,⟨hx,h0⟩,hxi⟩
  rw [h];exact in_cell hj'

omit [Fintype I] in
theorem new_cell (hw : readWidth c L t < readWidth c L (active a S)) :
    ∃ i ∈ active a S, i ∉ t ∧ 1 ≤ readWidth c L (cell a S i) := by
  by_contra! h
  have he : readWidth c L (active a S \ t) = 0 := by
    refine (read_zero _ _ _).mpr ?_
    rintro i ⟨hi,hit⟩
    exact (read_zero _ _ _).mp (Nat.lt_one_iff.mp (h i hi hit)) (in_cell hi)
  have := read_drop c L (active a S) t
  have := read_subspace c (active a S \ t) (inf_le_left (a := L) (b := perp (hull c t)))
  omega

theorem LeastSupport.cell_bound (hl : LeastSupport a S) (h : Formula a b c)
    (ht : SendsTo S L) (hs : active a S = s)
    (he : width b s + readWidth c (perp L) s = s.ncard)
    (hi : i ∈ active a S) (hw : 1 ≤ readWidth c (perp L) (cell a S i)) :
    2 + readWidth c (perp L) (cell a S i) ≤ (cell a S i).ncard := by
  subst s
  obtain ⟨X,hx,hxi⟩ := hi
  exact hl.cell_cost h ⟨X,hx,hxi⟩ hw
    (h.split_count ht rfl rfl (cut_le (i := i)) he hx (cell_seen hx hxi)).1

omit [Fintype I] in
theorem avoids_cell (hx : X ∈ S) (hi : i ∉ seen a X) :
    cell a S i ⊆ active a S \ seen a X :=
  fun _ hk => ⟨hk.1,fun h => hk.2 ⟨_,⟨hx,not_not.mp hi⟩,h⟩⟩

omit [Fintype I] in
theorem all_if_one (ha : t ⊆ active a S) (ht : readWidth a S t ≤ 1) (hi : i ∈ t) (hx : X ∈ S) (hx' : i ∈ seen a X) :
    t ⊆ seen a X := by
  intro j hj
  by_contra hn
  have hj' := ha hj
  · have he : S ⊓ perp (hull a t) = cut a S j := by
      refine Submodule.eq_of_le_of_finrank_le
        (fun _ hx => ⟨hx.1,mem_perp_hull.mp hx.2 _ hj⟩) ?_
      have := dim_cut a S hj'
      have := read_sum a S t
      unfold cut;omega
    exact hx' (mem_perp_hull.mp (he.ge ⟨hx,not_not.mp hn⟩).2 i hi)

omit [Fintype I] in
theorem union_two_seen (h : Apart K X Y) (hd : finrank K S = 2)
    (hx : X ∈ S) (hy : Y ∈ S) : active a S ⊆ seen a X ∪ seen a Y := by
  rintro i ⟨Z,hz,hi⟩
  by_contra! hn
  obtain ⟨t,u,rfl⟩ := h.expand hd hx hy hz
  change ¬(_ ∨ _) at hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  apply hi
  rw [Matrix.mul_add,trace_add,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul,
    not_not.mp h₁,not_not.mp h₂,smul_zero,smul_zero,zero_add]

theorem pair_hidden (a : I → M K) (S : Family K) (hd : finrank K S = 3)
    (hne : i ≠ j) : ∃ X ∈ S, X ≠ 0 ∧ i ∉ seen a X ∧ j ∉ seen a X := by
  let T := perp (hull a {i,j})
  have he := dim_inter S T
  rw [dimM] at he
  have hh : width a {i,j} + finrank K T = 9 := perp_dim _
  have hk := width_le a {i,j}
  rw [Set.ncard_pair hne] at hk
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim (A := S ⊓ T) (by omega)
  exact ⟨X,hx.1,hx0,fun h => h (mem_perp_hull.mp hx.2 _ (by simp)),
    fun h => h (mem_perp_hull.mp hx.2 _ (by simp))⟩

theorem two_outside (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hs : 6 ≤ s.ncard) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ a i ∉ byCols P ∧ a j ∉ byCols P := by
  let t := {i ∈ s | a i ∈ byCols P}
  have ht : t ⊆ s := fun _ h => h.1
  have hu := h.ruling_capacity' hn hp (s := t) (hull_le.mpr fun _ h => h.2)
  have := ncard_parts t
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  obtain ⟨i,hi,j,hj,hij⟩ := (Set.one_lt_ncard (s := s \ t)).mp (by omega)
  exact ⟨i,hi.1,j,hj.1,hij,fun h => hi.2 ⟨hi.1,h⟩,fun h => hj.2 ⟨hj.1,h⟩⟩

section

variable {a b c : I → M F₃} {P : Lines F₃} {S : Family F₃}

theorem Heavy.separate_nine (h : Heavy a 9) (hp : Pure S) (hd : finrank F₃ S = 3)
    (hi : i ∈ active a S) (hj : j ∈ active a S) (hne : i ≠ j)
    (hs : (active a S).ncard ≤ 13) :
    ∃ X ∈ S, i ∈ seen a X ∧ j ∉ seen a X := by
  by_contra! hh
  let T := S ⊓ perp (hull a {j})
  have hdim : finrank F₃ T = 2 := by
    have hu := dim_inter S (perp (hull a {j}))
    rw [dimM] at hu
    have := dim_perp_hull a {j}
    have hl := width_le a {j}
    rw [Set.ncard_singleton] at hl
    obtain ⟨X,hx,hxj⟩ := hj
    have ht : T < S := lt_of_le_not_ge inf_le_left
      (fun he => hxj (mem_perp_hull.mp (he hx).2 j rfl))
    have := finrank_lt_finrank_of_lt ht
    unfold T at *
    omega
  have hsub : active a T ⊆ active a S \ {i,j} := by
    rintro k ⟨X,hx,hk⟩
    have hu : j ∉ seen a X := fun he => he (mem_perp_hull.mp hx.2 j rfl)
    exact ⟨⟨X,hx.1,hk⟩,fun he => by
      rcases Set.mem_insert_iff.mp he with he | he
      · subst k;exact hu (hh _ hx.1 hk)
      change k = j at he
      subst k;exact hu hk⟩
  have he := (h.counts (by decide) (S := T) (fun _ hx => hp _ hx.1) hsub).2.1 hdim
  have ht : ({i,j} : Set I) ⊆ active a S := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
  have hc := Set.ncard_sdiff_add_ncard_of_subset ht
  rw [Set.ncard_pair hne] at hc
  omega

/-- The extra labels at any two locations omitted by a word on
a thirteen-position ruling would use two independent relations.
The long width and the factorization leave at most one. -/
theorem MinBound.ruling_fourteen (h : MinBound a b c 9) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 1) (ha : active a (byCols P) ⊆ s) : 14 ≤ s.ncard := by
  let t := active a (byCols P)
  have he := h.formula.computes (Set.Subset.refl t)
  have hb := (he.ruling_width hp).2.1
  have ht := width_le b t
  have hs : t.ncard ≤ s.ncard := Set.ncard_mono ha
  by_contra! hsmall
  obtain ⟨i,hi,j,hj,hij,hci,hcj⟩ := two_outside (s := t) h.formula.cycle.cycle hn hp (by omega)
  have hd : finrank F₃ (byCols P) = 3 := by rw [cols_dim,hp]
  have hu := pure_cols hp le_rfl
  obtain ⟨X,hx,hxi,hxj⟩ := h.fst.separate_nine hu hd hi hj hij (by change t.ncard ≤ 13;omega)
  obtain ⟨Y,hy,hyj⟩ := hj
  obtain ⟨Z,hz,h0,hzi,hzj⟩ := pair_hidden a _ hd hij
  have hx' := hu _ hz h0
  have hl := h.formula.lost_pair (Set.Subset.refl t) (t := seen a Z)
    ⟨hi,hzi⟩ ⟨seen_active a hy hyj,hzj⟩ hci hcj hx hxi hxj hy hyj
  have := (h.nine_width hn hx').2
  have hh := h.formula.factor_rank Z
  rw [hx'] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset (show seen a Z ⊆ t from seen_active a hz)
  unfold wt at *
  omega

theorem MinBound.physical_fourteen (h : MinBound a b c 9) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byRows P) : 14 ≤ sᶜ.ncard := by
  apply h.ruling_fourteen hn (normal_line hp)
  rw [← perp_rows]
  exact (active_mono _ (perp_anti ha)).trans (perp_scope _ _)

theorem MinBound.physical_fourteen' (h : MinBound a b c 9) (hn : Fintype.card I ≤ 22)
    (hp : finrank F₃ P = 2) (ha : hull a s ≤ byCols P) : 14 ≤ sᶜ.ncard := by
  apply h.flip.physical_fourteen hn hp
  rw [turn_hull,← turn_cols]
  exact flip_subset ha

end

omit [Fintype I] in
theorem same_kernel (hq : finrank K Q = 2) (hx : X ∈ byRows Q) (hx' : X.rank = 2) :
    X.mulVecLin.ker = normal Q := by
  have he : normal Q ≤ X.mulVecLin.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    ext i
    exact (dotProduct_comm _ _).trans (hv _ (mem_rows.mp hx i))
  refine (Submodule.eq_of_le_of_finrank_le he ?_).symm
  have ht := X.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at ht
  change finrank K X.mulVecLin.range = 2 at hx'
  rw [hx'] at ht
  rw [normal_line hq];exact Nat.le_of_add_le_add_left (show 2 + finrank K X.mulVecLin.ker ≤ 2 + 1 from ht.le)

/- A projective pencil in a square meets the rank-one quadric
over an algebraically closed field. -/
omit [Fintype I] in
theorem pencil_meets [IsAlgClosed K] (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank K S = 2) :
    ∃ Z ∈ S, Z.rank = 1 := by
  by_contra! hno
  have hr {X} (hx : X ∈ S) (hx0 : X ≠ 0) : X.rank = 2 := by
    have := rank_nonzero hx0
    have := rank_le_cols (hl hx).1
    have := hno X hx
    omega
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd.ge
  have he : cPart X = P := Submodule.eq_of_le_of_finrank_eq (cPart_le.mpr (hl hx).1)
    ((cPart_dim _).trans ((hr hx hxy.1).trans hp.symm))
  let f := X.mulVecLin.rangeRestrict
  let g := Y.mulVecLin.codRestrict (cPart X) (fun v =>
    (he.symm ▸ (cPart_le.mpr (hl hy).1) : cPart Y ≤ cPart X) ⟨v,rfl⟩)
  have : Nontrivial ↥(cPart X) := Module.nontrivial_of_finrank_pos (show 0 < finrank K (cPart X) by rw [he,hp];decide)
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective f
    (LinearMap.range_eq_top.mpr X.mulVecLin.surjective_rangeRestrict)
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue (g.comp s)
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  have hh : f (s v) = v := DFunLike.congr_fun hs v
  have hv' : Y *ᵥ s v = t • (X *ᵥ s v) :=
    congrArg Subtype.val (show g (s v) = t • f (s v) by rw [hh];exact hv.apply_eq_smul)
  have hz : Y - t • X ∈ S := sub_mem hy (smul_mem _ _ hx)
  have h0 : Y - t • X ≠ 0 := fun h =>
    hxy.2 (mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp h).symm⟩)
  have hk : s v ∈ (Y - t • X).mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,smul_mulVec,hv',sub_self]
  rw [same_kernel hq (hl hz).2 (hr hz h0),← same_kernel hq (hl hx).2 (hr hx hxy.1)] at hk
  exact hv.2 (hh.symm.trans (Subtype.ext (LinearMap.mem_ker.mp hk)))

omit [Fintype I] in
theorem descend_support {E : Type} [Field E] (f : K →+* E)
    {Z : M E} (hz : Z ∈ spread f S) (hz0 : Z ≠ 0) (ha : seen (upList f a) Z ⊆ s) :
    ∃ X ∈ S, X ≠ 0 ∧ seen a X ⊆ s := by
  have he : Z ∈ spread f (S ⊓ confined a s) := by
    rw [spread_inf,confined,spread_ann,← up_hull]
    exact ⟨hz,mem_confined.mpr ha⟩
  have ht := finrank_span_singleton (K := E) hz0
  have hh := finrank_mono ((span_singleton_le_iff_mem _ _).mpr he)
  rw [ht,spread_dim] at hh
  obtain ⟨X,hx,hx0⟩ := nonzero_of_dim hh
  exact ⟨X,hx.1,hx0,mem_confined.mp hx.2⟩

/-- A square pencil with no rational dyad needs nine terms. A dyad
over the closure still sees the two full rational image spaces. -/
theorem Formula.nonsplit (h : Formula a b c) (hp : finrank K P = 2)
    (hq : finrank K Q = 2) (hl : S ≤ rectangle P Q) (hd : finrank K S = 2)
    (ha : active a S ⊆ s) (hr : ∀ X ∈ S, X ≠ 0 → X.rank = 2) : 9 ≤ s.ncard := by
  let f := extension K
  have hc : spread f S ≤ rectangle (grow f P) (grow f Q) := by
    rw [← spread_rectangle]; exact spread_mono _ hl
  obtain ⟨Z,hz,hrz⟩ := pencil_meets ((grow_dim f _).trans hp) ((grow_dim f _).trans hq)
    hc ((spread_dim f _).trans hd)
  let t := seen (upList f a) Z
  obtain ⟨X,hx,hx0,ht⟩ := descend_support f hz
    (by intro h0;rw [h0,rank_zero] at hrz;contradiction) (Set.Subset.refl t)
  have he := h.gives ht
  have h₁ := plane_width ((cPart_dim _).trans (hr _ hx hx0)) he.left_space
  have h₂ := plane_width' ((rPart_dim _).trans (hr _ hx hx0)) he.right_space
  have hu : t ⊆ s := by
    apply mem_confined.mp
    rw [Lemmata.MatmulRank23.Ternary.confined,up_hull,← spread_ann]
    exact spread_mono f (active_confined.mp ha) hz
  have hh : Formula (upList f a) (upList f b) (upList f c) := h.baseChange f
  have hw := hh.factor_rank Z
  rw [hrz,up_width,up_width] at hw
  change width b t + width c t ≤ 3 * 1 + t.ncard at hw
  have := Set.ncard_mono hu
  omega

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

theorem MinBound.distance_seven (h : MinBound a b c 7) (hx : X ≠ 0) : 6 ≤ wt a X := by
  by_cases hr : X.rank = 1
  · have := h.fst X hr;omega
  have := rank_nonzero hx
  have := h.formula.weight X
  omega

theorem MinBound.seven_pencil (h : MinBound a b c 7)
    (hp : finrank F₃ P = 2) (hl : S ≤ byCols P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 9 ≤ s.ncard := by
  obtain ⟨X,hx,Y,hy,hxy⟩ := some_pair hd
  let T := F₃ ∙ X ⊔ F₃ ∙ Y
  have ht : T ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have he := (active_mono a ht).trans ha
  by_contra! hsmall
  have hr (Z) (hz : Z ∈ T) (hz0 : Z ≠ 0) : Z.rank = 2 := by
    have := pencil_tight (by decide) hxy.dim ((Set.ncard_mono he).trans (by omega))
      (fun Z _ => h.distance_seven) hz
    have := rank_nonzero hz0
    have := h.fst Z
    have := rank_le_cols (hl (ht hz))
    omega
  have hq : finrank F₃ (rightDirs T) = 2 := by
    have hv := (h.formula.computes he).right_dim.trans (width_le _ _)
    have hx' : X ∈ T := mem_sup_left (mem_span_singleton_self X)
    have hw := finrank_mono (rPart_le.mpr ((right_min.mp le_rfl) hx'))
    rw [rPart_dim,hr _ hx' hxy.1] at hw
    omega
  exact hsmall.not_ge (h.formula.nonsplit hp hq
    (le_inf (ht.trans hl) (right_min.mp le_rfl)) hxy.dim he hr)

theorem MinBound.seven_pencil' (h : MinBound a b c 7)
    (hp : finrank F₃ P = 2) (hl : S ≤ byRows P) (hd : 2 ≤ finrank F₃ S)
    (ha : active a S ⊆ s) : 9 ≤ s.ncard := by
  apply h.flip.seven_pencil hp (S := turn S)
  · exact flip_subset hl
  · rwa [turn_dim]
  rwa [flip_active]

end

/-- A bound for the ratio of dimensions to positions passes from
each projective class to any union of such classes. -/
theorem cell_average_on (a c : I → M K) (S L : Family K) {d e : ℕ}
    (h : ∀ i ∈ active a S,
      d * readWidth c L (cell a S i) ≤ e * (cell a S i).ncard)
    (s : Set I) (hs : s ⊆ active a S) (hu : ∀ i ∈ s, cell a S i ⊆ s) :
    d * readWidth c L s ≤ e * s.ncard := by
  induction s using WellFounded.induction (measure (fun t : Set I => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · simp [h0,(read_zero c L ∅).mpr (Set.empty_subset _)]
    have he := Set.ncard_sdiff_add_ncard_of_subset (hu i hi)
    have hpos := (Set.ncard_pos (s := cell a S i)).mpr ⟨i,in_cell (hs hi)⟩
    have hh := ih (s \ cell a S i) (show (s \ cell a S i).ncard < s.ncard by omega)
      (Set.sdiff_subset.trans hs) (fun j hj k hk =>
        ⟨hu j hj.1 hk,Set.disjoint_right.mp (distinct_cells hj.2) hk⟩)
    have hr := read_union c L (s \ cell a S i) (cell a S i)
    rw [Set.sdiff_union_of_subset (hu i hi)] at hr
    exact (Nat.mul_le_mul_left d hr).trans
      (by rw [Nat.mul_add,← he,Nat.mul_add];exact Nat.add_le_add hh (h _ (hs hi)))

theorem cell_average (a c : I → M K) (S L : Family K) {d e : ℕ}
    (h : ∀ i ∈ active a S,
      d * readWidth c L (cell a S i) ≤ e * (cell a S i).ncard) :
    d * readWidth c L (active a S) ≤ e * (active a S).ncard :=
  cell_average_on a c S L h _ (.refl _) fun _ _ => cell_sub_active

def Uniform (I : Type) [Fintype I] (d : ℕ) :=
  ∀ ⦃a b c : I → M F₃⦄, Formula a b c → MinBound a b c d

omit [Fintype I] in
theorem dyad_sum (hx : X.rank = 1) (hy : Y.rank = 1) (hz : (X + Y).rank = 1) :
    (∃ P : Lines K, finrank K P = 1 ∧ X ∈ byCols P ∧ Y ∈ byCols P) ∨
    (∃ Q : Lines K, finrank K Q = 1 ∧ X ∈ byRows Q ∧ Y ∈ byRows Q) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := as_dy hx
  obtain ⟨x,y,hx',hy',rfl⟩ := as_dy hy
  by_cases he : x ∈ K ∙ p
  · exact Or.inl ⟨_,finrank_span_singleton hp,dy_cols (mem_span_singleton_self _) _,dy_cols he _⟩
  let R := rPart (dy p q + dy x y)
  have hap : Apart K p x := ⟨hp,he⟩
  obtain ⟨u,hu,hu'⟩ := hap.dual_first
  obtain ⟨v,hv,hv'⟩ := hap.symm.dual_first
  have ha : q ∈ R := by
    refine ⟨u,?_⟩
    rw [vecMulLinear_apply,vecMul_add,dy,dy,vecMul_vecMulVec,vecMul_vecMulVec,
      dotProduct_comm u p,dotProduct_comm u x,hu,hu',one_smul,zero_smul,add_zero]
  have hb : y ∈ R := by
    refine ⟨v,?_⟩
    rw [vecMulLinear_apply,vecMul_add,dy,dy,vecMul_vecMulVec,vecMul_vecMulVec,
      dotProduct_comm v p,dotProduct_comm v x,hv,hv',one_smul,zero_smul,zero_add]
  exact Or.inr ⟨R,(rPart_dim _).trans hz,dy_rows ha _,dy_rows hb _⟩

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

omit [Fintype I] in
theorem dyad_third (hx : X.rank = 1) (hp : (X + Y).rank = 1) (hm : (X - Y).rank = 1)
    (hy : Y ≠ 0) : Y.rank = 1 := by
  have he : X + (X + Y) = -(X - Y) := by
    have hh : X + X = -X := by
      ext i j
      simp only [Matrix.add_apply,Matrix.neg_apply]
      exact (by decide : ∀ t : F₃, t + t = -t) (X i j)
    rw [← add_assoc,hh,neg_sub,sub_eq_neg_add]
  have hh : (X + (X + Y)).rank = 1 := by
    rw [he]
    have ht := rank_le_cols (neg_mem (columns (X-Y)))
    rw [cPart_dim,hm] at ht
    have hn : -(X-Y) ≠ 0 := neg_ne_zero.mpr (by intro h0; rw [h0,rank_zero] at hm; contradiction)
    exact le_antisymm ht (rank_nonzero hn)
  have := rank_nonzero hy
  rcases dyad_sum hx hp hh with ⟨P,hP,h₁,h₂⟩ | ⟨Q,hQ,h₁,h₂⟩
  · have hl : Y ∈ byCols P := by simpa using sub_mem h₂ h₁
    have := rank_le_cols hl; omega
  have hl : Y ∈ byRows Q := by simpa using sub_mem h₂ h₁
  have := rank_le_rows hl; omega

end

def maskList (a : I → M K) (s : Set I) := fun i => if i ∈ s then a i else 0

omit [Fintype I] in
theorem mask_seen (a : I → M K) (s : Set I) (X : M K) :
    seen (maskList a s) X = s ∩ seen a X := by
  ext i
  by_cases hi : i ∈ s <;> simp [hi,seen,maskList]

omit [Fintype I] in
theorem mask_sub (a : I → M K) (s : Set I) (S : Family K) :
    active (maskList a s) S ⊆ s := by
  rintro i ⟨X,hx,hi⟩
  rw [mask_seen] at hi
  exact hi.1

theorem union_mask (a : I → M K) (_hx : X ∈ S) (hy : Y ∈ S) :
    (seen a X ∪ seen a Y).ncard = wt a X + wt (maskList a (active a S \ seen a X)) Y := by
  rw [wt,wt,mask_seen]
  let t := (active a S \ seen a X) ∩ seen a Y
  have he : seen a X ∪ seen a Y = seen a X ∪ t := by
    refine Set.Subset.antisymm ?_ (Set.union_subset_union (.refl _) Set.inter_subset_right)
    rintro i (hi|hi)
    · exact Or.inl hi
    by_cases h : i ∈ seen a X
    · exact Or.inl h
    exact Or.inr ⟨⟨seen_active a hy hi,h⟩,hi⟩
  rw [he,Set.ncard_union_eq (show Disjoint (seen a X) t from
    Set.disjoint_left.mpr fun _ h h' => h'.1.2 h)]

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}

structure ElevenCode (a : I → M F₃) (S : Family F₃) : Prop where
  dim : finrank F₃ S = 3
  size : (active a S).ncard ≤ 11
  detects : ∀ X ∈ S, X ≠ 0 → ∃ i, i ∈ seen a X
  pencils : ∀ ⦃T⦄, T ≤ S → finrank F₃ T = 2 → 10 ≤ (active a T).ncard

namespace ElevenCode

theorem lower (h : ElevenCode a S) (hx : X ∈ S) (h0 : X ≠ 0) : 7 ≤ wt a X := by
  obtain ⟨i,hi⟩ : ∃ i, i ∈ seen a X := h.detects _ hx h0
  let T := cut a S i
  have hd : finrank F₃ T = 2 := by
    have := dim_cut a S (seen_active a hx hi)
    have := h.dim
    unfold T cut
    omega
  let s := active a S \ seen a X
  have hh (Y) (hy : Y ∈ T) (hy0 : Y ≠ 0) : 10 - wt a X ≤ wt (maskList a s) Y := by
    have hap : Apart F₃ Y X := by
      refine ⟨hy0,fun h => hi ?_⟩
      obtain ⟨t,rfl⟩ := mem_span_singleton.mp h
      rw [Matrix.mul_smul,trace_smul,show trace (a i * Y) = 0 from hy.2,smul_zero]
    have he := h.pencils (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy.1)) hap.symm.dim
    have := he.trans (Set.ncard_mono (union_two_seen hap.symm hap.symm.dim
      (mem_sup_left (mem_span_singleton_self X)) (mem_sup_right (mem_span_singleton_self Y))))
    rw [union_mask _ hx hy.1] at this
    exact Nat.sub_le_iff_le_add'.mpr this
  have := (counts (by decide) (mask_sub a s T) hh).2.1 hd
  have := Set.ncard_sdiff_add_ncard_of_subset (seen_active a hx)
  have := h.size
  unfold s wt at *
  omega

theorem size_eq (h : ElevenCode a S) : (active a S).ncard = 11 := by
  have hh := (counts (by decide) (Set.Subset.refl (active a S))
    fun _ hx => h.lower hx).2.2 h.dim
  have := h.size
  omega

theorem at_point (h : ElevenCode a S) (hi : i ∈ active a S) :
    finrank F₃ (cut a S i) = 2 ∧ (active a (cut a S i)).ncard = 10 ∧ cell a S i = {i} := by
  have hd : finrank F₃ (cut a S i) = 2 := by
    have := dim_cut a S hi
    have := h.dim
    unfold cut; omega
  have hs : {i} ⊆ cell a S i := Set.singleton_subset_iff.mpr (in_cell hi)
  have he := Set.ncard_sdiff_add_ncard_of_subset (active_mono a (cut_le (a := a) (S := S) (i := i)))
  rw [h.size_eq] at he
  have hw := Set.ncard_mono hs
  rw [Set.ncard_singleton] at hw
  have := h.pencils cut_le hd
  refine ⟨hd,?_,(Set.eq_of_subset_of_ncard_le hs ?_).symm⟩
  · unfold cell at hw;omega
  rw [Set.ncard_singleton];unfold cell;omega

theorem moment (h : ElevenCode a S) :
    ∑ X : S, (11 - wt a X.val) * wt a X.val = 660 := by
  let t := active a S
  have hv (X : S) :
      (11 - wt a X.val) * wt a X.val =
      ∑ i ∈ t.toFinset, if trace (a i * X.val) = 0 then wt a X.val else 0 := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (seen_active a X.property)
    rw [h.size_eq] at hh
    have he : 11 - wt a X.val = (t \ seen a X.val).ncard := by
      unfold t wt;omega
    rw [he,← sum_filter,sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']
    congr 2
    ext i
    rw [Set.mem_toFinset];simp [seen]
  have hi (i : I) (hi : i ∈ t.toFinset) :
      (∑ X : S, if trace (a i * X.val) = 0 then wt a X.val else 0) = 60 := by
    obtain ⟨hd,he,_⟩ := h.at_point (Set.mem_toFinset.mp hi)
    have ht := total_weight (by decide) a (cut a S i)
    rw [hd,he] at ht
    refine Eq.trans ?_ (show ∑ X : cut a S i, wt a X.val = 60 by omega)
    convert (sum_hyperplane a S i (wt a)).symm using 1 <;> congr!
  simp_rw [hv]
  rw [sum_comm,sum_congr rfl hi,sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',h.size_eq]

end ElevenCode

/-- The two moments leave a total deficit of four. A word of weight
ten or more would alone use at least six. A word of weight nine is
needed to account for a nonzero deficit. -/
theorem ElevenCode.extreme (h : ElevenCode a S) :
    (∃ X ∈ S, wt a X = 9) ∧ ∀ X ∈ S, wt a X ≤ 9 := by
  let f (X : S) := (if X ≠ 0 then 1 else 0 : ℕ) * 56
  let g (X : S) := (11 - wt a X.val) * wt a X.val + 4 * wt a X.val
  have he : ∑ X, f X = (∑ X, g X) + 4 := by
    have := total_weight (by decide) a S
    rw [h.dim,h.size_eq] at this
    unfold f g
    rw [← sum_mul,sum_boole,Nat.cast_id,← Fintype.card_subtype,
      Fintype.card_subtype_compl (fun X => X = 0),Fintype.card_subtype_eq,
      Module.card_eq_pow_finrank (K := F₃),h.dim,sum_add_distrib,h.moment,← Finset.mul_sum]
    rw [show Fintype.card F₃ = 3 by decide]
    omega
  have hr (X : S) : g X ≤ f X ∧ (f X ≤ g X + 4 →
      wt a X.val ≤ 9 ∧ (wt a X.val ≠ 9 → f X = g X)) := by
    by_cases h0 : X = 0
    · simp [h0,f,g,wt,seen]
    have hl := h.lower X.property (fun e => h0 (Subtype.ext e))
    have hu : wt a X.val ≤ 11 := (Set.ncard_mono (seen_active a X.property)).trans h.size
    unfold f g
    rw [ite_eq_left h0]
    interval_cases wt a X.val <;> decide
  have bound (X : S) : f X ≤ g X + 4 := by
    by_contra! hx
    have hh : ∑ Y, (g Y + if Y = X then 5 else 0) ≤ ∑ Y, f Y := by
      refine sum_le_sum fun Y _ => ?_
      split
      · next h => subst Y;omega
      rw [add_zero]
      exact (hr _).1
    rw [sum_add_distrib] at hh
    simp only [sum_ite_eq',mem_univ,ite_true] at hh
    omega
  refine ⟨?_,fun X hx => ((hr ⟨X,hx⟩).2 (bound _)).1⟩
  by_contra! hno
  have hh : ∑ X, f X = ∑ X, g X :=
    sum_congr rfl fun X _ => ((hr X).2 (bound X)).2 (hno _ X.property)
  omega

theorem ElevenCode.nine (h : ElevenCode a S) : ∃ X ∈ S, wt a X = 9 := h.extreme.1

theorem ElevenCode.upper (h : ElevenCode a S) (hx : X ∈ S) : wt a X ≤ 9 :=
  h.extreme.2 X hx

theorem triples_at_nine (hX : wt a X = 9)
    (hd : finrank F₃ S = 2) (hs : (active a S).ncard = 10)
    (hx : X ∈ S) (hy : Y ∈ S) (hxy : Apart F₃ X Y)
    (hl : ∀ Z ∈ S, Z ≠ 0 → 7 ≤ wt a Z) :
    wt a Y = 7 ∧ wt a (X+Y) = 7 ∧ wt a (X-Y) = 7 := by
  have hh := four_weights a X Y
  rw [hxy.seen_union hd hx hy,hs] at hh
  have := hl Y hy hxy.ne
  have := hl _ (add_mem hx hy) hxy.add_nonzero
  have := hl _ (sub_mem hx hy) hxy.sub_nonzero
  omega

theorem ElevenCode.together (hc : ElevenCode a S) (hi : i ∈ active a S)
    (hj : j ∈ active a S) (hne : i ≠ j) : cut a S i ⊔ cut a S j = S := by
  obtain ⟨hd,_,he⟩ := hc.at_point hi
  have hji : j ∈ active a (cut a S i) := by
    by_contra hn
    exact hne (Set.mem_singleton_iff.mp (he.le ⟨hj,hn⟩)).symm
  obtain ⟨X,hx,hxj⟩ := hji
  have hu : cut a S j < cut a S i ⊔ cut a S j :=
    lt_of_le_not_ge le_sup_right fun h => hxj (h (mem_sup_left hx)).2
  have hv := finrank_lt_finrank_of_lt hu
  rw [(hc.at_point hj).1] at hv
  exact Submodule.eq_of_le_of_finrank_le (sup_le cut_le cut_le) (by rw [hc.dim];exact hv)

end

omit [Fintype I] in
theorem active_line (a : I → M K) (X : M K) : active a (K ∙ X) = seen a X := by
  refine Set.Subset.antisymm ?_ (seen_active a (mem_span_singleton_self X))
  rintro i ⟨Y,hy,hi⟩
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
  intro h;apply hi
  rw [Matrix.mul_smul,trace_smul,h,smul_zero]

theorem LeastSupport.cell_pair (hl : LeastSupport a S) (h : Formula a b c)
    (ht : t ⊆ cell a S i) (ht' : 2 ≤ t.ncard) : 2 ≤ width b t := by
  obtain ⟨j,hj,k,hk,hjk⟩ := (Set.one_lt_ncard (s := t)).mp ht'
  have hu : K ∙ b k ⊔ K ∙ b j ≤ hull b t := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hk))
    ((span_singleton_le_iff_mem _ _).mpr (mem_hull b hj))
  have he := finrank_mono hu
  rw [(hl.apart h (ht hj).1 ((cell_eq (ht hj)).le (ht hk)) hjk).dim] at he
  exact he

theorem LeastSupport.isolate_three (hl : LeastSupport a S) (h : Formula a b c)
    (hs : active a S = s) (ht : active a (cut a S i) = t) (hi : i ∈ s)
    (hd : (s \ t).ncard = 3) (hm : SendsTo S L) (hh : L ≤ hull c t)
    (hw : width c t < width c s) :
    ∃ Z ∈ perp L, i ∈ seen c Z ∧ seen c Z ∩ s ⊆ cell a S i := by
  have hh' : cell a S i = s \ t := by rw [cell,ht,hs]
  have hi' := in_cell (hs.ge hi)
  have he : c i ∉ hull c t := by
    intro hci
    let u := t ∪ {i}
    have hu : s \ u = cell a S i \ {i} := by rw [hh'];exact Set.sdiff_sdiff.symm
    have hu' : (s \ u).ncard = 2 := by rw [hu];have := delete_size hi';rw [← hh'] at hd;omega
    obtain ⟨X,hx,hxi⟩ := hs.ge hi
    have hc := h.read_orth hx hm ((seen_active _ hx).trans hs.le)
      (show s \ u ⊆ seen a X by rw [hu];exact Set.sdiff_subset.trans (cell_seen hx hxi))
      (B := ⊤) (perp_anti hh) (fun _ _ W hw' k hk => by
        have hkt : c k ∈ hull c t := by
          rcases hk with hk | hk
          · exact mem_hull _ hk
          change k = i at hk; rwa [hk]
        rw [mem_perp'.mp hw' _ hkt,mul_zero])
    rw [read_top] at hc
    have hb := hl.cell_pair h (show s \ u ⊆ cell a S i by rw [hu];exact Set.sdiff_subset) hu'.ge
    have hzero := (read_zero c (perp (hull c t)) (s \ u)).mp (by omega)
    apply hw.not_ge
    refine finrank_mono (hull_le.mpr fun k hk => ?_)
    by_cases hku : k ∈ u
    · rcases hku with he|he
      · exact mem_hull _ he
      change k = i at he; rwa [he]
    rw [← perp_perp (hull c t)]
    exact inactive.mp (hzero ⟨hk,hku⟩)
  obtain ⟨Z,hz,hzi⟩ := separator he
  exact ⟨Z,perp_anti hh hz,hzi,fun j hj => hh'.ge
    ⟨hj.2,fun hjt => hj.1 (mem_perp_hull.mp hz j hjt)⟩⟩

omit [Fintype I] in
theorem turn_cut (a : I → M K) (S : Family K) (i : I) :
    cut (flipList a) (turn S) i = turn (cut a S i) := by
  ext X
  change Xᵀ ∈ S ∧ trace ((a i)ᵀ * X) = 0 ↔ Xᵀ ∈ S ∧ trace (a i * Xᵀ) = 0
  rw [read_flip]

omit [Fintype I] in
theorem turn_cell (a : I → M K) (S : Family K) (i : I) :
    cell (flipList a) (turn S) i = cell a S i := by
  rw [cell,turn_cut,flip_active,flip_active,cell]

omit [Fintype I] in
theorem cell_inter (hx : X ∈ S) (hx' : X ∈ T) (hi : i ∈ seen a X) :
    cell a S i ∩ cell a T i ⊆ cell a (S ⊔ T) i := by
  rintro k ⟨hk,hk'⟩
  refine ⟨active_mono a le_sup_left hk.1,?_⟩
  rintro ⟨W,hw,hwk⟩
  obtain ⟨U,hu,V,hv,rfl⟩ := mem_sup.mp hw.1
  let d := trace (a i * U) / trace (a i * X)
  have he : U - d • X ∈ cut a S i := by
    refine ⟨sub_mem hu (smul_mem _ _ hx),?_⟩
    change trace (a i * (U - d • X)) = 0
    rw [Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self]
  have hv' : (U+V) - (U - d • X) ∈ cut a T i := by
    refine ⟨?_,sub_mem hw.2 he.2⟩
    rw [sub_sub_eq_add_sub,add_assoc,add_sub_cancel_left]
    exact add_mem hv (smul_mem _ _ hx')
  have hz : trace (a k * (U - d • X)) = 0 := by_contra fun hn => hk.2 ⟨_,he,hn⟩
  apply hk'.2
  refine ⟨_,hv',?_⟩
  intro hn
  rw [Matrix.mul_sub,trace_sub,hz,sub_zero] at hn
  exact hwk hn

theorem Formula.projected_relations (h : Formula a b c) (hl : SendsTo S L)
    (hs : active a S ⊆ s) (hz : Z ∈ perp L) (hu : u ⊆ seen c Z)
    (ht : s ∩ seen c Z ⊆ u ∪ t) (hu' : u ⊆ s) :
    readWidth b (perp (hull b t)) u + readWidth a S u ≤ u.ncard := by
  have hf : ∀ i : u, words c u Z i ≠ 0 := fun i => hu i.property
  unfold readWidth
  rw [← dim_inj (S.map (words a u)) _ (scale_inj hf),← Set.fintypeCard_eq_ncard]
  apply code_orth
  rintro _ ⟨Y,hy,rfl⟩ _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
  change words b u Y ⬝ᵥ (words c u Z * words a u X) = 0
  rw [mul_comm]
  have he := (h.gives ((seen_active a hx).trans hs)).words_dot Y Z
  rw [mem_perp'.mp hz _ (hl hx Y)] at he
  rw [← he,dotProduct,dotProduct]
  let g := fun i => trace (b i * Y) * (trace (a i * X) * trace (c i * Z))
  change (∑ i : u, g i.val) = ∑ i : s, g i.val
  rw [← sum_subtype (p := (· ∈ u)) u.toFinset (fun _ => Set.mem_toFinset) g,
    ← sum_subtype (p := (· ∈ s)) s.toFinset (fun _ => Set.mem_toFinset) g]
  apply sum_subset (idx_sub hu')
  intro i hi' hiu'
  have hi := Set.mem_toFinset.mp hi'
  have hiu : i ∉ u := fun h => hiu' (Set.mem_toFinset.mpr h)
  dsimp only [g]
  by_cases hiz : i ∈ seen c Z
  · rw [mem_perp_hull.mp hy i ((ht ⟨hi,hiz⟩).resolve_left hiu),zero_mul]
  rw [not_not.mp hiz,mul_zero,mul_zero]

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary.Edge

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {S T : Family K}
    {X Y Z : M K} {P Q L : Lines K} {p q : V K} {s t u : Set I} {i j : I}

omit [Fintype I] in
theorem hull_add (a : I → M K) (s t : Set I) :
    hull a (s ∪ t) = hull a s ⊔ hull a t := by
  refine le_antisymm (hull_le.mpr ?_) (sup_le (hull_mono _ Set.subset_union_left)
    (hull_mono _ Set.subset_union_right))
  rintro i (hi|hi)
  · exact mem_sup_left (mem_hull _ hi)
  exact mem_sup_right (mem_hull _ hi)

omit [Fintype I] in
theorem shared_width (a : I → M K) (ht : t ⊆ s) (hS : S ≤ hull a t)
    (hT : S ≤ hull a (s \ t)) :
    width a s + finrank K S ≤ width a t + width a (s \ t) := by
  have he := finrank_sup_add_finrank_inf_eq (hull a t) (hull a (s \ t))
  rw [← hull_add,Set.union_sdiff_cancel ht] at he
  exact (Nat.add_le_add_left (Submodule.finrank_mono (le_inf hS hT)) _).trans he.le

theorem scalar_extension {E : Type} [Field E] (f : K →+* E)
    (h : Formula a b c) : Formula (upList f a) (upList f b) (upList f c) := by
  have hc := (h.computes (Set.subset_univ (active a ⊤))).extend f
  have he : spread f (⊤ : Family K) = ⊤ := by
    refine Submodule.eq_of_le_of_finrank_eq le_top ?_
    rw [spread_dim,finrank_top,finrank_top,dimM,dimM]
  rw [he] at hc
  intro X Y Z
  simpa using hc (mem_top (x := X)) Y Z

theorem one_read (h : Formula a b c) (hp : finrank K P = 2)
    (hs : active a (byCols P) ⊆ s) (ht : t ⊆ s) (hm : readWidth a (byCols P) t ≤ 1) :
    byCols P ≤ hull c (s \ t) ∧ t.ncard + 8 + width c (s \ t) ≤ s.ncard := by
  let S := byCols P ⊓ perp (hull a t)
  have he : active a S ⊆ s \ t := by
    rintro i ⟨X,hx,hxi⟩
    exact ⟨hs (seen_active a hx.1 hxi),fun hi => hxi (mem_perp_hull.mp hx.2 _ hi)⟩
  have hd : 5 ≤ finrank K S := by
    have hu := read_sum a (byCols P) t
    rw [cols_dim,hp] at hu
    unfold S
    omega
  have hh := (five_lb I hp inf_le_left hd).output (h.computes he)
    (cols_sends (show S ≤ byCols P from inf_le_left))
  rw [cols_dim,hp] at hh
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  exact ⟨(h.computes he).has_plane hp inf_le_left (by omega),by omega⟩

omit [Fintype I] in
theorem one_read_of_one_form (hf : oneForm a P t) :
    readWidth a (byCols P) t ≤ 1 := by
  obtain ⟨X,hX⟩ := hf
  let U := byCols P ⊓ (pairing X).ker
  have hl : U ≤ byCols P ⊓ perp (hull a t) := by
    intro Y hY
    refine ⟨hY.1,mem_perp_hull.mpr ?_⟩
    intro i hi
    obtain ⟨d,hd⟩ := hX i hi
    have hZ : ∀ v ∈ P, (a i - d • X) *ᵥ v = 0 := by
      intro v hv
      rw [sub_mulVec,smul_mulVec,hd v hv,sub_self]
    have he : pairing (a i - d • X) Y = 0 := form_pairing hZ hY.1
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      show pairing X Y = 0 from hY.2,smul_zero,sub_zero] at he
    exact he
  have hh := dim_map (pairing X) (byCols P)
  have hm := ((byCols P).map (pairing X)).finrank_le
  rw [finrank_self] at hm
  have := read_sum a (byCols P) t
  have := Submodule.finrank_mono hl
  unfold U at *
  omega

/-- In a block, delete all terms whose first forms have columns in a
fixed line. Charge each missing long direction twice, using the
short labels on the deleted set. -/
theorem one_image (h : Computes a b c s (byCols P)) (hp : finrank K P = 2)
    (hl : finrank K L = 1) (ht : t ⊆ s)
    (hf : ∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L)
    (hu : s \ t ⊆ active a (rectangle P (normal L))) :
    byCols P ≤ hull c (s \ t) ∧
      t.ncard + 16 + width c s + width c (s \ t) ≤ 2 * s.ncard := by
  have hc := h.common_cut hp hf
  have hn := plane_normal hl
  have hm := hc.has_plane hp inf_le_left (by rw [rect_dim hp,hn])
  have he := (square_lb I hp hn).joint hc hu inf_le_left inf_le_right
  rw [hp,hn] at he
  have hd := perp_hull_le_cols (hc.rect_rows hp)
  rw [normal_normal] at hd
  have hh := column_ruling_dim hl hd
  have hw := shared_width c ht (h.supported_rect hp t) (inf_le_left.trans hm)
  rw [rect_dim hp] at hw
  have hx : width c s + 2 * finrank K (perp (hull b (s \ t))) ≤
      width c t + width c (s \ t) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) _).trans hw
  have := perp_dim (hull b (s \ t))
  have := width_le c t
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  unfold width at *
  exact ⟨hm,by omega⟩

omit [Fintype I] in
theorem rectangle_active (hi : ∃ p ∈ P, a i *ᵥ p ∉ L) :
    i ∈ active a (rectangle P (normal L)) := by
  obtain ⟨p,hp,h⟩ := hi
  rw [← normal_normal L,normal_mem] at h
  push Not at h
  obtain ⟨q,hq,hq'⟩ := h
  refine ⟨_,dy_rect hp hq,?_⟩
  change trace (a i * dy p q) ≠ 0
  rwa [dy,mul_vecMulVec,trace_vecMulVec]

theorem shape (h : Formula a b c) (hp : finrank K P = 2)
    (hs : active a (byCols P) ⊆ s)
    (ht : t ⊆ s) (hf : oneImage a P t)
    (hu : ∀ L : Lines K, finrank K L = 1 → (∀ i ∈ t, ∀ v ∈ P, a i *ᵥ v ∈ L) →
      ∀ i ∈ s, (∀ v ∈ P, a i *ᵥ v ∈ L) → i ∉ t → i ∉ active c (perp (byCols P))) :
    byCols P ≤ hull c (s \ t) ∧ t.ncard + 16 + width c s + width c (s \ t) ≤ 2 * s.ncard := by
  obtain ⟨L,hL,hf⟩ := hf
  let u := {i ∈ s | ∀ v ∈ P, a i *ᵥ v ∈ L}
  have hus : u ⊆ s := fun _ h => h.1
  have htu : t ⊆ u := fun i hi => ⟨ht hi,hf i hi⟩
  have ha : s \ u ⊆ active a (rectangle P (normal L)) := by
    intro i hi
    apply rectangle_active
    by_contra! hno
    exact hi.2 ⟨hi.1,hno⟩
  obtain ⟨hh,hsize⟩ := one_image (h.computes hs) hp hL hus (fun _ hi => hi.2) ha
  have hl : hull c (s \ t) ≤ hull c (s \ u) := by
    refine hull_le.mpr fun i hi => ?_
    by_cases h : i ∈ u
    · apply hh
      rw [← perp_perp (byCols P),← inactive]
      exact hu L hL hf i hi.1 h.2 hi.2
    exact mem_hull _ ⟨hi.1,h⟩
  have he : width c (s \ t) ≤ width c (s \ u) := Submodule.finrank_mono hl
  have := Set.ncard_mono htu
  exact ⟨hh.trans (hull_mono c (Set.sdiff_subset_sdiff (Set.Subset.refl _) htu)),by omega⟩

/-- A stable space separates an audible position from all positions
in other projective multiplier directions. -/
theorem separate {m : V K →ₗ[K] (I → K)} {A : Space K I}
    (h : MultStable A m q) (hq : ∀ i, m q i ≠ 0)
    (hm : ∀ i v, m v i = (a i *ᵥ p) ⬝ᵥ v)
    (ht : ∀ i ∈ t, a j *ᵥ p ∉ K ∙ (a i *ᵥ p))
    (hj : ∃ w ∈ A, w j ≠ 0) : ∃ w ∈ A, w j ≠ 0 ∧ ∀ i ∈ t, w i = 0 := by
  induction t, Set.toFinite t using Set.Finite.induction_on generalizing A with
  | empty => simpa
  | @insert i t _ _ ih =>
    obtain ⟨w,hw,hj,he⟩ := ih (h.at_zero hq i) (fun k hk => ht k (Set.mem_insert_of_mem _ hk))
      (h.at_other hq hm (ht i (Set.mem_insert _ _)) hj)
    exact ⟨w,hw.1,hj,fun k hk => by
      rcases Set.mem_insert_iff.mp hk with rfl|hk
      · exact hw.2
      exact he k hk⟩

abbrev point (a : I → M K) (p : V K) (i : I) := K ∙ (a i *ᵥ p)

def group (a c : I → M K) (s : Set I) (P : Lines K) (p : V K) (i : I) :=
  {j ∈ s | j ∈ active c (perp (byCols P)) ∧ point a p j = point a p i}

structure Grid (a b c : I → M K) (P : Lines K) (s : Set I) (p q : V K) : Prop where
  formula : Formula a b c
  plane : finrank K P = 2
  scope : active a (byCols P) = s
  atP : p ∈ P
  visible : ∀ i ∈ s, a i *ᵥ p ≠ 0
  shape : ∀ t ⊆ s, atLine a p t → oneImage a P t ∨ oneForm a P t
  multiplier : ∀ i, exteriorFan a s p q i ≠ 0
  stable : MultStable (exteriorTests c s P) (exteriorFan a s p) q

namespace Grid

theorem line (h : Grid a b c P s p q) (hi : i ∈ s) :
    finrank K (point a p i) = 1 := finrank_span_singleton (h.visible i hi)

theorem agree (h : Grid a b c P s p q) (hi : i ∈ s) (hL : finrank K L = 1)
    (he : a i *ᵥ p ∈ L) : point a p i = L :=
  Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr he)
    ((h.line hi).trans hL.symm)

theorem isolate (h : Grid a b c P s p q) (hj : j ∈ group a c s P p i) :
    j ∈ active c (perp (byCols P) ⊓ perp (hull c (s \ group a c s P p i))) := by
  let t : Set s := {k | point a p k.val ≠ point a p j}
  let l : s := ⟨j,hj.1⟩
  have hh : ∃ w ∈ exteriorTests c s P, w l ≠ 0 := by
    obtain ⟨X,hx,hxj⟩ := hj.2.1
    exact ⟨_,⟨X,hx,rfl⟩,hxj⟩
  have ht : ∀ k ∈ t, onSet a s l *ᵥ p ∉ K ∙ (onSet a s k *ᵥ p) :=
    fun k hk he => hk (h.agree hj.1 (h.line k.property) he).symm
  obtain ⟨_,⟨Z,hz,rfl⟩,hZ,he⟩ := separate h.stable h.multiplier
    (fun i v => exteriorFan_at a s p v i) ht hh
  refine ⟨Z,⟨hz,mem_perp_hull.mpr ?_⟩,hZ⟩
  intro k hk
  by_contra hn
  have hke : point a p k ≠ point a p j :=
    fun he => hk.2 ⟨hk.1,⟨Z,hz,hn⟩,he.trans hj.2.2⟩
  exact hn (he ⟨k,hk.1⟩ hke)

theorem support [Infinite K] (h : Grid a b c P s p q) (i : I) :
    ∃ Z ∈ perp (byCols P), s ∩ seen c Z = group a c s P p i := by
  obtain ⟨Z,hz,he⟩ := generic c (perp (byCols P) ⊓ perp (hull c (s \ group a c s P p i)))
  refine ⟨Z,hz.1,Set.Subset.antisymm ?_ (fun _ hj => ⟨hj.1,he.ge (h.isolate hj)⟩)⟩
  rintro j ⟨hj,hj'⟩
  by_contra hh
  exact hj' (mem_perp_hull.mp hz.2 j ⟨hj,hh⟩)

abbrev rate (P : Lines K) (c : I → M K) (t : Set I) :=
  finrank K ↥(byCols P ⊔ hull c t)

omit [Fintype I] in
theorem rate_eq (ht : byCols P ≤ hull c t) : rate P c t = width c t := by
  rw [rate,sup_eq_right.mpr ht]

/-- A direction of the extra code cannot use more long dimensions
than the number of short dimensions lost upon its deletion. -/
theorem charge [Infinite K] (h : Grid a b c P s p q) (hn : s.ncard = 9 + width c s)
    (hi : i ∈ s ∩ active c (perp (byCols P))) :
    width b (group a c s P p i) + rate P c (s \ group a c s P p i) ≤ width c s := by
  let t := group a c s P p i
  have ht : t ⊆ s := fun _ h => h.1
  have hit : i ∈ t := ⟨hi.1,hi.2,rfl⟩
  have ha : atLine a p t :=
    ⟨point a p i,h.line hi.1,fun j hj => hj.2.2.le (mem_span_singleton_self _)⟩
  obtain ⟨Z,hz,he⟩ := h.support i
  have hw : width b t + readWidth a (byCols P) t ≤ t.ncard := by
    have hh := h.formula.projected_relations (cols_sends le_rfl) h.scope.le hz
      (he.ge.trans Set.inter_subset_right) (he.le.trans (Set.subset_union_left (t := ∅)))
      (he.ge.trans Set.inter_subset_left)
    have h0 : perp (hull b ∅) = ⊤ := by simp [hull,perp]
    rwa [h0,read_top] at hh
  have hr : 1 ≤ readWidth a (byCols P) t := by
    by_contra! hsmall
    have hd := read_sum a (byCols P) t
    have hh : byCols P ⊓ perp (hull a t) = byCols P :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    obtain ⟨X,hx,hxi⟩ := h.scope.ge hi.1
    exact hxi (mem_perp_hull.mp (hh.ge hx).2 i hit)
  change width b t + rate P c (s \ t) ≤ width c s
  by_cases hh : readWidth a (byCols P) t ≤ 1
  · obtain ⟨hl,hu⟩ := one_read h.formula h.plane h.scope.le ht hh
    rw [rate_eq hl]
    omega
  have him := (h.shape t ht ha).resolve_right (fun hf => hh (one_read_of_one_form hf))
  have hu : ∀ L : Lines K, finrank K L = 1 → (∀ j ∈ t, ∀ v ∈ P, a j *ᵥ v ∈ L) →
      ∀ j ∈ s, (∀ v ∈ P, a j *ᵥ v ∈ L) → j ∉ t → j ∉ active c (perp (byCols P)) := by
    intro L hL he j hj hj' hn hact
    exact hn ⟨hj,hact,(h.agree hj hL (hj' p h.atP)).trans
      (h.agree hi.1 hL (he i hit p h.atP)).symm⟩
  obtain ⟨hl,hm⟩ := Edge.shape h.formula h.plane h.scope.le ht him hu
  rw [rate_eq hl]
  omega

omit [Fintype I] in
theorem split (a : I → M K) (P : Lines K) (htu : t ⊆ u) (hus : u ⊆ s) :
    width a s + rate P a (s \ u) ≤ rate P a (s \ t) + rate P a (s \ (u \ t)) := by
  have hu : s \ t ∪ s \ (u \ t) = s := by grind
  have ht : byCols P ⊔ hull a (s \ u) ≤
      (byCols P ⊔ hull a (s \ t)) ⊓ (byCols P ⊔ hull a (s \ (u \ t))) :=
    le_inf (sup_le_sup_left (hull_mono _ (by grind)) _) (sup_le_sup_left (hull_mono _ (by grind)) _)
  have hl : hull a s ≤ (byCols P ⊔ hull a (s \ t)) ⊔ (byCols P ⊔ hull a (s \ (u \ t))) :=
    calc
      _ = hull a (s \ t) ⊔ hull a (s \ (u \ t)) := by rw [← hull_add,hu]
      _ ≤ _ := sup_le_sup le_sup_right le_sup_right
  exact (Nat.add_le_add (Submodule.finrank_mono hl) (Submodule.finrank_mono ht)).trans
    (finrank_sup_add_finrank_inf_eq _ _).le

theorem cover [Infinite K] (h : Grid a b c P s p q) (hn : s.ncard = 9 + width c s)
    (hs : u ⊆ s ∩ active c (perp (byCols P))) (hu : ∀ i ∈ u, group a c s P p i ⊆ u) :
    width b u + rate P c (s \ u) ≤ width c s := by
  induction u using WellFounded.induction (measure (fun u : Set I => u.ncard)).wf with
  | h u ih =>
    rcases u.eq_empty_or_nonempty with h0|⟨i,hi⟩
    · rw [h0,Set.sdiff_empty,show width b ∅ = 0 by simp [width,hull],zero_add]
      have he := (h.formula.computes h.scope.le).has_plane h.plane le_rfl (by rw [cols_dim,h.plane];decide)
      rw [rate_eq he]
    let t := group a c s P p i
    have htu : t ⊆ u := hu i hi
    have hit : i ∈ t := ⟨(hs hi).1,(hs hi).2,rfl⟩
    have hlt : (u \ t).ncard < u.ncard := by
      have := Set.ncard_sdiff_add_ncard_of_subset htu
      have := (Set.ncard_pos).mpr (Set.nonempty_of_mem hit)
      omega
    have hrest := ih (u \ t) hlt (Set.sdiff_subset.trans hs) (by
      intro j hj k hk
      refine ⟨hu j hj.1 hk,fun h => hj.2 ?_⟩
      exact ⟨(hs hj.1).1,(hs hj.1).2,hk.2.2.symm.trans h.2.2⟩)
    have hsum : width b u ≤ width b t + width b (u \ t) := by
      simpa only [Set.union_sdiff_cancel htu] using width_union b t (u \ t)
    have hc : width b t + rate P c (s \ t) ≤ width c s := h.charge hn (hs hi)
    have := split c P htu (hs.trans Set.inter_subset_left)
    omega

end Grid

theorem Grid.short [Infinite K] (h : Grid a b c P s p q) (hn : s.ncard = 9 + width c s)
    (hl : Fintype.card I ≤ 22) : False := by
  let R := perp (byCols P)
  let t := s ∩ active c R
  have he := h.cover hn (u := t) (Set.Subset.refl _)
    (fun _ _ _ hj => ⟨hj.1,hj.2.1⟩)
  have hc : finrank K (byCols P) ≤ Grid.rate P c (s \ t) := Submodule.finrank_mono le_sup_left
  rw [cols_dim,h.plane] at hc
  have hr : R ≤ byRows (normal P) := (perp_cols _).le
  have hw := h.formula.cycle.cycle.width_row_outside (normal_line h.plane) hr s
  rw [width_on,active_on] at hw
  change 3 * finrank K R ≤ width b t + sᶜ.ncard at hw
  have hd : finrank K R = 3 := by unfold R; rw [perp_cols,rows_dim,normal_line h.plane]
  have := ncard_parts s
  omega

theorem short_closed [IsAlgClosed K] (h : Formula a b c) (hl : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hs : active a (byCols P) = s) (hn : s.ncard = 9 + width c s) :
    False := by
  have hc := h.computes hs.le
  obtain ⟨p,hp',hp0,hv,hg,hshape⟩ := generic_direction a c hp hs.ge
  obtain ⟨q,_,hq⟩ := hc.exterior_generic hp' hp0 hv
  have he := hc.exterior_equality hp hp' hp0 hv hg hn
  exact Grid.short (a := a) (b := b) (c := c) (s := s) (P := P) (p := p) (q := q)
    ⟨h,hp,hs,hp',hv,hshape,hq,stable_of_dim hq he.le⟩ hn hl

/-- Cost plus excess cannot be sharp on a full block of a length-22 formula. -/
theorem short (h : Formula a b c) (hl : Fintype.card I ≤ 22)
    (hp : finrank K P = 2) (hs : active a (byCols P) = s) :
    10 + width c s ≤ s.ncard := by
  have hw := (block_lb I hp).output (h.computes hs.le) (cols_sends le_rfl)
  rw [cols_dim,hp] at hw
  by_contra! hsmall
  let f := extension K
  have ha : active (upList f a) (byCols (grow f P)) = s := by
    rwa [← spread_cols,active_up]
  exact short_closed (scalar_extension f h) hl ((grow_dim f _).trans hp) ha
    (by rw [up_width];omega)

end

end Lemmata.MatmulRank23.Ternary.Edge

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {P : Lines K} {s : Set I}

theorem Formula.ruling_short (h : Formula a b c) (hn : Fintype.card I ≤ 22)
    (hp : finrank K P = 1) (hs : hull a s ≤ byRows P) (hd : 4 ≤ s.ncard) :
    ∃ Z ∈ byRows P, Z.rank = 1 ∧ seen c Z ⊆ s := by
  have ht := ncard_parts s
  have ha : active a (byCols (normal P)) ⊆ sᶜ := by
    rw [← perp_rows]
    exact (active_mono _ (perp_anti hs)).trans (perp_scope _ _)
  have he : active a (byCols (normal P)) = sᶜ := by
    have := h.block_support hn (plane_normal hp) (Set.Subset.refl _)
    exact Set.eq_of_subset_of_ncard_le ha (by omega)
  have hc := Edge.short h hn (plane_normal hp) he
  have hw : width c sᶜ + finrank K (perp (hull c sᶜ)) = 9 := perp_dim _
  obtain ⟨Z,hz,hz0⟩ := nonzero_of_dim (A := perp (hull c sᶜ)) (by omega)
  have hl := (h.computes ha).has_plane (plane_normal hp) le_rfl (by rw [cols_dim,plane_normal hp];decide)
  have hr := perp_anti hl
  rw [perp_cols,normal_normal] at hr
  exact ⟨Z,hr hz,pure_rows hp le_rfl _ (hr hz) hz0,mem_confined.mp hz⟩

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T : Family K} {P Q L : Lines K} {p x z q y u v r : V K}
    {s t w : Set I} {i j k l e : I}

/-- Retain a basis among the labels. -/
theorem width_basis (b : I → M K) (s : Set I) :
    ∃ t ⊆ s, hull b t = hull b s ∧ t.ncard = width b s := by
  obtain ⟨κ,f,hf,he,hi⟩ := exists_linearIndependent' K (onSet b s)
  let : Fintype κ := Fintype.ofInjective f hf
  let g : κ → I := Subtype.val ∘ f
  have hh : hull b (Set.range g) = hull b s := by
    rw [hull,hull,← Set.range_comp,Set.image_eq_range b s]
    exact he
  refine ⟨Set.range g,?_,hh,?_⟩
  · rintro _ ⟨i,rfl⟩;exact (f i).property
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  rw [Set.ncard_range_of_injective hg,Nat.card_eq_fintype_card,
    ← finrank_span_eq_card hi,he]
  rw [width,hull,Set.image_eq_range]

/-- Kill one exceptional coefficient by a nonzero left multiplier. -/
theorem annihilator (hp : finrank K P = 2) (ha : X ∈ byRows P) :
    ∃ L : M K, L ≠ 0 ∧ L * X = 0 := by
  have hd := X.vecMulLinear.finrank_range_add_finrank_ker
  have hl := finrank_mono (rPart_le.mpr ha)
  rw [dimV] at hd
  rw [rPart,hp] at hl
  obtain ⟨x,hx,hx'⟩ := nonzero_of_dim (A := X.vecMulLinear.ker) (by omega)
  refine ⟨dy x x, dy_ne hx' hx',?_⟩
  rw [dy,vecMulVec_mul,show x ᵥ* X = 0 from hx]
  simp

/-- Compress ten labels to nine while recording a common annihilator. -/
theorem projected_basis (hs : s.ncard ≤ 10) (hb : width b s = 9)
    (hp : finrank K P = 2) (ha : hull a s ≤ byRows P) :
    ∃ t ⊆ s, Function.Surjective (words b t) ∧ ∃ L : M K, L ≠ 0 ∧ ∀ i ∈ s \ t, L * a i = 0 := by
  obtain ⟨t,ht,he,hw⟩ := width_basis b s
  rw [hb] at hw
  refine ⟨t,ht,matrix_reads (by rw [width,he];exact hb) hw.le,?_⟩
  have := Set.ncard_sdiff_add_ncard_of_subset ht
  rcases (s \ t).eq_empty_or_nonempty with h|⟨j,hj⟩
  · exact ⟨1,one_ne_zero,by simp [h]⟩
  obtain ⟨L,hL,hj'⟩ := annihilator hp (ha (mem_hull _ hj.1))
  refine ⟨L,hL,fun i hi => ?_⟩
  rwa [(Set.ncard_le_one (s := s \ t)).mp (by omega) i hi j hj]

omit [Fintype I] in
theorem matrix_sandwich (hl : Y ≠ 0) (hx : X ≠ 0) : ∃ Z, Y * Z * X ≠ 0 := by
  obtain ⟨p,hp⟩ : ∃ p, Y *ᵥ p ≠ 0 := by
    by_contra! h
    exact hl (Matrix.ext_of_mulVec_single fun j => by rw [h,zero_mulVec])
  obtain ⟨q,hq⟩ : ∃ q, q ᵥ* X ≠ 0 := by
    by_contra! h
    apply hx
    refine Matrix.ext fun i j => ?_
    simpa using congrFun (h (Pi.single i 1)) j
  refine ⟨dy p q,?_⟩
  rw [dy,mul_vecMulVec,vecMulVec_mul]
  exact dy_ne hp hq

/-- After projecting away the extra label, each useful evaluation on
the tests is read by one left multiplier. -/
theorem Computes.projected_label (h : Computes c a b s S) (hs : s.ncard ≤ 10)
    (hb : width b s = 9) (hp : finrank K P = 2) (ha : hull a s ≤ byRows P)
    (hx : X ∈ S) (hx' : X ≠ 0) :
    ∃ i ∈ seen c X, ∃ Y : M K, Y * X ≠ 0 ∧
      ∀ Z ∈ S, trace (c i * Z) = 0 → Y * Z = 0 := by
  obtain ⟨t,ht,hr,L,hL,hz⟩ := projected_basis hs hb hp ha
  obtain ⟨U,hu⟩ := matrix_sandwich hL hx'
  have he := (h hx).right U
  obtain ⟨i,hi,hi',ha'⟩ : ∃ i ∈ t, i ∈ seen c X ∧ L * a i ≠ 0 := by
    by_contra! h0
    rw [Matrix.mul_assoc,he,Finset.mul_sum] at hu
    apply hu; refine Finset.sum_eq_zero fun j hj => ?_
    rw [Matrix.mul_smul]
    by_cases hjt : j ∈ t
    · by_cases hb' : trace (c j * X) = 0
      · rw [hb',zero_mul,zero_smul]
      rw [h0 j hjt hb',smul_zero]
    rw [hz j ⟨Set.mem_toFinset.mp hj,hjt⟩,smul_zero]
  let k : t := ⟨i,hi⟩
  obtain ⟨W,hw⟩ := hr (Pi.single k 1)
  have he' : ∀ Z ∈ S, L * W * Z = trace (c i * Z) • (L * a i) := by
    intro Z hZ
    rw [Matrix.mul_assoc,(h hZ).right,Finset.mul_sum,
      Finset.sum_eq_single_of_mem i (Set.mem_toFinset.mpr (ht hi))]
    · have hwi : trace (b i * W) = 1 := (congrFun hw k).trans (Pi.single_eq_same _ _)
      rw [hwi,mul_one,Matrix.mul_smul]
    intro j hj hji
    by_cases hjt : j ∈ t
    · have hwi : trace (b j * W) = 0 := (congrFun hw ⟨j,hjt⟩).trans
        (Pi.single_eq_of_ne (fun he => hji (congrArg Subtype.val he)) _)
      rw [hwi,mul_zero,zero_smul,Matrix.mul_zero]
    rw [Matrix.mul_smul,hz j ⟨Set.mem_toFinset.mp hj,hjt⟩,smul_zero]
  refine ⟨i,hi',L * W,?_,fun Z hZ he => ?_⟩
  · rw [he' _ hx];exact smul_ne_zero hi' ha'
  rw [he' _ hZ,he,zero_smul]

omit [Fintype I] in
theorem columns_killed : X * Y = 0 ↔ cPart Y ≤ X.mulVecLin.ker := by
  constructor
  · rintro _h _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,_h,zero_mulVec]
  intro hl
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec,zero_mulVec]
  exact hl ⟨_,rfl⟩

omit [Fintype I] in
theorem rank_of_two_annihilators {U : M K} (hy : Y ≠ 0) (hz : Z ≠ 0)
    (hyx : Y * X = 0) (hux : U * X ≠ 0) (hyz : Y * Z = 0) (huz : U * Z = 0) :
    Z.rank = 1 := by
  have hh : cPart Z < Y.mulVecLin.ker := lt_of_le_not_ge (columns_killed.mp hyz)
    (fun he => hux (columns_killed.mpr ((columns_killed.mp hyx).trans
      (he.trans (columns_killed.mp huz)))))
  have he := finrank_lt_finrank_of_lt hh
  rw [cPart_dim] at he
  have hk := Y.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at hk
  change Y.rank + _ = 3 at hk
  have := rank_nonzero hy
  have := rank_nonzero hz
  omega

/-- Two independent evaluations separate any hyperplane. Their common
zero is a dyad because both evaluations arise from left multiplication. -/
theorem Computes.projected_dyad (h : Computes c a b s S) (hs : s.ncard ≤ 10)
    (hb : width b s = 9) (hp : finrank K P = 2) (ha : hull a s ≤ byRows P)
    (hd : finrank K S = 3) (ht : T ≤ S) (ht' : finrank K T = 2) :
    ∃ Z ∈ S, Z ∉ T ∧ Z.rank = 1 := by
  obtain ⟨V,hV,hv⟩ := nonzero_of_dim (A := T) (by rw [ht'];decide)
  obtain ⟨i,hi,Y,hY,hy⟩ := h.projected_label hs hb hp ha (ht hV) hv
  let R := T ⊓ perp (hull c {i})
  have hR : R < T := lt_of_le_not_ge inf_le_left
    (fun he => hi (mem_perp_hull.mp (he hV).2 i rfl))
  have hd' : finrank K R = 1 := by
    have := finrank_lt_finrank_of_lt hR
    have hd := dim_inter T (perp (hull c {i}))
    rw [dimM] at hd
    have := dim_perp_hull c {i}
    have hl := width_le c {i}
    rw [Set.ncard_singleton] at hl
    unfold R at *;omega
  obtain ⟨X,hX,hx⟩ := nonzero_of_dim (A := R) (by rw [hd'];decide)
  obtain ⟨j,hj,U,hU,hu⟩ := h.projected_label hs hb hp ha (ht hX.1) hx
  have hxi := mem_perp_hull.mp hX.2 i rfl
  have hne : i ≠ j := by rintro rfl;exact hj hxi
  obtain ⟨Z,hz,hz0,hzi,hzj⟩ := pair_hidden c S hd hne
  refine ⟨Z,hz,?_,rank_of_two_annihilators (X := X) (Y := Y)
    (fun he => hY (by rw [he,Matrix.zero_mul])) hz0 (hy _ (ht hX.1) hxi) hU
    (hy _ hz (not_not.mp hzi)) (hu _ hz (not_not.mp hzj))⟩
  intro hzt
  have he : K ∙ Z = R := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr ⟨hzt,mem_perp_hull.mpr (by
      intro k hk;rw [show k = i from hk];exact not_not.mp hzi)⟩)
    ((finrank_span_singleton hz0).trans hd'.symm)
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp (he.ge hX)
  apply hj;rw [Matrix.mul_smul,trace_smul,not_not.mp hzj,smul_zero]

omit [Fintype I] in
theorem plane_through (hd : finrank K S = 3) (hx : X ∈ S) (hx' : X ≠ 0) :
    ∃ T ≤ S, finrank K T = 2 ∧ X ∈ T := by
  obtain ⟨Y,hy,hy'⟩ := outside (A := S) (B := K ∙ X)
    (by rw [hd,finrank_span_singleton hx'];decide)
  exact ⟨(K ∙ X ⊔ K ∙ Y),sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy),
    by rw [finrank_sup_span_singleton hy',finrank_span_singleton hx'],
    (show K ∙ X ≤ K ∙ X ⊔ K ∙ Y from le_sup_left) (mem_span_singleton_self _)⟩

/-- A three-dimensional block at long width nine on at most ten labels
has a dyadic test basis when the short labels lie in a physical plane.
This holds over every field, including finite fields. -/
theorem Computes.dyadic_triple (h : Computes c a b s S) (hs : s.ncard ≤ 10)
    (hb : width b s = 9) (hp : finrank K P = 2) (ha : hull a s ≤ byRows P)
    (hd : finrank K S = 3) :
    ∃ X Y Z : M K, X.rank = 1 ∧ Y.rank = 1 ∧ Z.rank = 1 ∧
      S = K ∙ X ⊔ K ∙ Y ⊔ K ∙ Z := by
  obtain ⟨W,hw,hw'⟩ := nonzero_of_dim (A := S) (by rw [hd];decide)
  obtain ⟨T,ht,ht',_⟩ := plane_through hd hw hw'
  obtain ⟨X,hx,hx',hr⟩ := h.projected_dyad hs hb hp ha hd ht ht'
  have hn : X ≠ 0 := by rintro rfl;exact hx' (zero_mem _)
  obtain ⟨R,hR,hR',hR''⟩ := plane_through hd hx hn
  obtain ⟨Y,hy,hy',hr'⟩ := h.projected_dyad hs hb hp ha hd hR hR'
  have hl : K ∙ X ⊔ K ∙ Y ≤ S := sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
    ((span_singleton_le_iff_mem _ _).mpr hy)
  have he : finrank K ↥(K ∙ X ⊔ K ∙ Y) = 2 := by
    have hu : Y ∉ K ∙ X := fun he => hy' ((span_singleton_le_iff_mem _ _).mpr hR'' he)
    rw [finrank_sup_span_singleton hu,finrank_span_singleton hn]
  obtain ⟨Z,hz,hz',hr''⟩ := h.projected_dyad hs hb hp ha hd hl he
  refine ⟨X,Y,Z,hr,hr',hr'',(Submodule.eq_of_le_of_finrank_eq
    (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hz)) ?_).symm⟩
  rw [finrank_sup_span_singleton hz',he,hd]

end

section

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T L : Family K} {P Q : Lines K} {p q r : V K}
    {s t u : Set I} {i j : I}

def alongRow (q : V K) : M K →ₗ[K] V K where
  toFun X := q ᵥ* X
  map_add' _ _ := vecMul_add _ _ _
  map_smul' _ _ := vecMul_smul _ _ _

theorem corner_bound (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (hn : normal P ≤ Q) (hs : S ≤ byCols P)
    (h : ∀ X ∈ S, ∀ Z ∈ byRows Q, Z * X ∈ L) :
    3 * finrank K S ≤ finrank K L + 3 * finrank K (S ⊓ byCols (normal Q) : Family K) := by
  obtain ⟨q,hq',hu⟩ := outside (A := Q) (B := normal P) (by rw [hq,normal_line hp];decide)
  have he : normal P ⊔ K ∙ q = Q := Submodule.eq_of_le_of_finrank_eq
    (sup_le hn ((span_singleton_le_iff_mem _ _).mpr hq')) (by rw [dim_extend hu,normal_line hp,hq])
  have hk : S ⊓ (alongRow q).ker ≤ S ⊓ byCols (normal Q) := by
    rintro X ⟨hx,h0⟩
    refine ⟨hx,fun i => ?_⟩
    rw [← he]
    rintro y hy
    obtain ⟨p,hp',z,hz,rfl⟩ := mem_sup.mp hy
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hz
    have hh : q ⬝ᵥ Xᵀ i = 0 := congrFun (show q ᵥ* X = 0 from h0) i
    change Xᵀ i ⬝ᵥ (p + t • q) = 0
    rw [dotProduct_comm,add_dotProduct,smul_dotProduct,hh,
      normal_mem.mp hp' _ (mem_cols.mp (hs hx) i),smul_zero,add_zero]
  have hl : byRows (S.map (alongRow q)) ≤ L := by
    apply rows_le_iff.mpr
    rintro _ ⟨X,hx,rfl⟩ p
    have hh := h _ hx _ (dy_rows hq' p)
    unfold dy at hh
    rwa [vecMulVec_mul] at hh
  have hd := finrank_mono hl
  rw [rows_dim] at hd
  have := finrank_mono hk
  have := dim_map (alongRow q) S
  omega

theorem Formula.pair_image (h : Formula a b c) (hs : seen c Z ∩ seen a X ⊆ s) :
    Z * X ∈ hull b s := by
  rw [h.cycle.cycle.output]
  refine sum_mem fun i hi => ?_
  by_cases h0 : i ∈ seen c Z ∩ seen a X
  · exact smul_mem _ _ (mem_hull b (hs h0))
  rcases not_and_or.mp h0 with he|he
  · rw [not_not.mp he,zero_mul,zero_smul];exact zero_mem _
  rw [not_not.mp he,mul_zero,zero_smul];exact zero_mem _

section

variable {a b c : I → M F₃} {P Q : Lines F₃} {X Y Z : M F₃} {S T : Family F₃}
variable {d e : Set I}

omit [Fintype I] in
theorem turn_read (a : I → M K) (S : Family K) (s : Set I) :
    readWidth (flipList a) (turn S) s = readWidth a S s := by
  have he := read_sum (flipList a) (turn S) s
  rw [turn_hull,← turn_perp,show turn S ⊓ turn (perp (hull a s)) =
    turn (S ⊓ perp (hull a s)) from rfl,turn_dim,turn_dim] at he
  exact Nat.add_right_cancel (he.trans (read_sum a S s).symm)

end

theorem normal_product (hx : X ∈ byCols P) (hz : Z ∈ byRows (normal P)) : Z * X = 0 := by
  ext i j
  exact normal_mem.mp (mem_rows.mp hz i) _ (mem_cols.mp hx j)

end

variable {K I : Type} [Field K] [Fintype I] {a b c : I → M K} {X Y Z : M K}
    {S T : Family K} {P Q L : Lines K} {p x z q y u v r : V K}
    {s t w : Set I} {i j k l e : I}

/- If no two dyads generate a square pencil, it costs nine terms.
First treat a pencil with no rational dyad by passing to the closure. -/
variable (I) in
theorem nonsplit_cost (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank K S = 2)
    (hr : ∀ X ∈ S, X ≠ 0 → X.rank = 2) : Cost I S 9 := by
  intro a b c s h
  let f := extension K
  have hc : spread f S ≤ rectangle (grow f P) (grow f Q) := by
    rw [← spread_rectangle];exact spread_mono _ hl
  obtain ⟨Z,hz,hrz⟩ := pencil_meets ((grow_dim f _).trans hp) ((grow_dim f _).trans hq)
    hc ((spread_dim f _).trans hd)
  let t := s ∩ seen (upList f a) Z
  obtain ⟨X,hx,hx0,ht⟩ := descend_support (a := a) f hz
    (by intro h0;rw [h0,rank_zero] at hrz;contradiction) (Set.Subset.refl _)
  have he := (h hx).shrink (show t ⊆ s from Set.inter_subset_left)
    (Set.inter_subset_inter_right _ ht)
  have h₁ := plane_width ((cPart_dim _).trans (hr _ hx hx0)) he.left_space
  have h₂ := plane_width' ((rPart_dim _).trans (hr _ hx hx0)) he.right_space
  have hh := ((h.extend f hz).shrink (show t ⊆ s from Set.inter_subset_left) (.refl _))
  have hw := hh.factor_rank Set.inter_subset_right
  rw [hrz,up_width,up_width] at hw
  have := Set.ncard_mono (show t ⊆ s from Set.inter_subset_left)
  omega

omit [Fintype I] in
theorem tangent_values (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (hl : S ≤ rectangle P Q) (hx : X ∈ S) (hr : X.rank = 1)
    (hy : Y ∈ S) (hy' : Y ∉ K ∙ X)
    (h₂ : ∀ Z ∈ S, Z ∉ K ∙ X → Z.rank = 2) :
    ∃ u v : V K, X *ᵥ u = 0 ∧ X *ᵥ v = Y *ᵥ u ∧ Y *ᵥ u ≠ 0 := by
  have he := X.mulVecLin.finrank_range_add_finrank_ker
  rw [dimV] at he
  change X.rank + _ = 3 at he
  obtain ⟨u,hu,hu'⟩ := outside (A := X.mulVecLin.ker) (B := normal Q)
    (by rw [normal_line hq];omega)
  have hyu : Y *ᵥ u ≠ 0 := fun h => hu' (by rwa [← same_kernel hq (hl hy).2 (h₂ _ hy hy')])
  obtain ⟨v,hv⟩ : ∃ v, X *ᵥ v ≠ 0 := by
    by_contra! hh
    have hz : X = 0 := Matrix.ext_of_mulVec_single fun j => by rw [hh,zero_mulVec]
    simp [hz] at hr
  by_cases hv' : Y *ᵥ u ∈ K ∙ (X *ᵥ v)
  · obtain ⟨r,hv'⟩ := mem_span_singleton.mp hv'
    exact ⟨u,r • v,hu,by rw [mulVec_smul,hv'],hyu⟩
  have ha : Apart K (X *ᵥ v) (Y *ᵥ u) := ⟨hv,hv'⟩
  have hpx : cPart X ≤ P := cPart_le.mpr (hl hx).1
  have hpy : cPart Y ≤ P := cPart_le.mpr (hl hy).1
  obtain ⟨r,t,ht⟩ := ha.expand hp (hpx ⟨v,rfl⟩) (hpy ⟨u,rfl⟩)
    (show Y *ᵥ v ∈ P from hpy ⟨v,rfl⟩)
  have hz : Y - r • X ∈ S := sub_mem hy (smul_mem _ _ hx)
  have hz' : Y - r • X ∉ K ∙ X := fun hh => hy' (by
    simpa using add_mem hh (smul_mem _ r (mem_span_singleton_self X)))
  have hb : v - t • u ∈ (Y - r • X).mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,smul_mulVec,
      mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,
      show X *ᵥ u = 0 from hu,ht,smul_zero,sub_zero,add_sub_cancel_right,sub_self]
  rw [same_kernel hq (hl hz).2 (h₂ _ hz hz')] at hb
  have hh : X *ᵥ (v - t • u) = 0 := funext fun i =>
    (dotProduct_comm _ _).trans (hb _ (mem_rows.mp (hl hx).2 i))
  rw [mulVec_sub,mulVec_smul,show X *ᵥ u = 0 from hu,smul_zero,sub_zero] at hh
  exact (hv hh).elim

variable (I) in
theorem nonsecant_cost (hp : finrank K P = 2) (hq : finrank K Q = 2)
    (hl : S ≤ rectangle P Q) (hd : finrank K S = 2)
    (hr : ∀ X ∈ S, X.rank = 1 → ∀ Y ∈ S, Y.rank = 1 → Y ∈ K ∙ X) :
    Cost I S 9 := by
  by_cases he : ∃ X ∈ S, X.rank = 1
  · obtain ⟨X,hx,hx'⟩ := he
    have hx0 : X ≠ 0 := by rintro rfl;simp at hx'
    have h₂ (Y) (hy : Y ∈ S) (hy' : Y ∉ K ∙ X) : Y.rank = 2 := by
      have := rank_nonzero (show Y ≠ 0 by rintro rfl;exact hy' (zero_mem _))
      have := rank_le_cols (hl hy).1
      have := mt (hr _ hx hx' _ hy) hy'
      omega
    obtain ⟨Y,hy,hy'⟩ := outside (A := S) (B := K ∙ X)
      (by rw [hd,finrank_span_singleton hx0];decide)
    obtain ⟨u,v,hu,hv,hyu⟩ := tangent_values hp hq hl hx hx' hy hy' h₂
    intro a b c s h
    have hh := corner_relations (h hy) (h hx) rfl hu hv hyu
    have he := (h hy).c_width
    rw [h₂ _ hy hy'] at he
    have := synth_dim c s
    omega
  apply nonsplit_cost I hp hq hl hd
  intro X hx hx'
  have := rank_nonzero hx'
  have := rank_le_cols (hl hx).1
  have hh : X.rank ≠ 1 := fun h => he ⟨X,hx,h⟩
  omega

end

end Lemmata.MatmulRank23.Ternary

namespace Lemmata.MatmulRank23.Ternary

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

variable {K I : Type} [Field K] {a b c : I → M K} {P Q L : Lines K}
    {X Y Z : M K} {i j : I} {s t : Set I}

theorem read_width_union (a : I → M K) (s t : Set I) :
    readWidth a (perp (hull a s)) t + width a s = width a (s ∪ t) := by
  have hh : perp (hull a s) ⊓ perp (hull a t) = perp (hull a (s ∪ t)) := by
    refine le_antisymm ?_ (le_inf (perp_anti (hull_mono _ Set.subset_union_left))
      (perp_anti (hull_mono _ Set.subset_union_right)))
    exact fun _ h => mem_perp_hull.mpr fun i hi => hi.elim
      (mem_perp_hull.mp h.1 i) (mem_perp_hull.mp h.2 i)
  have := read_sum a (perp (hull a s)) t
  rw [hh] at this
  have := dim_perp_hull a s;have := dim_perp_hull a (s ∪ t)
  omega

theorem Formula.single_test [Fintype I] (hf : Formula a b c) (h : seen a X ∩ seen b Y ⊆ {i}) :
    X * Y = (trace (a i * X) * trace (b i * Y)) • c i := by
  rw [hf.output]
  refine Fintype.sum_eq_single i fun j hj => ?_
  by_cases hz : trace (a j * X) = 0
  · rw [hz,zero_mul,zero_smul]
  rw [show trace (b j * Y) = 0 from by_contra (fun he => hj (h ⟨hz,he⟩)),mul_zero,zero_smul]

theorem dy_project (z x y : V K) : dy z x *ᵥ y = (x ⬝ᵥ y) • z := by
  rw [dy,vecMulVec_mulVec,op_smul_eq_smul]

theorem rank_kernel (X : M K) : X.rank + finrank K (X.mulVecLin.ker) = 3 := by
  have := X.mulVecLin.finrank_range_add_finrank_ker
  exact this.trans dimV

theorem turn_box : turn (rectangle P Q) = rectangle Q P := by
  ext X
  rw [turn_mem,rectangle,Submodule.mem_inf,← turn_mem,← turn_mem,turn_cols,turn_rows,rectangle,Submodule.mem_inf,and_comm]

theorem line_rect (hl : finrank K L = 1) (P : Lines K) :
    finrank K (rectangle L P) = finrank K P := by
  obtain ⟨p,hp',he⟩ := line_shape hl
  rw [he,ray_rectangle _ hp',dim_inj _ _ (dy_inj hp')]

theorem rect_line (L : Lines K) (hp : finrank K P = 1) :
    finrank K (rectangle L P) = finrank K L := by
  rw [← turn_dim,turn_box,line_rect hp]

theorem apart_lines (hp : finrank K P = 1) (hq : finrank K Q = 1) (hne : P ≠ Q) :
    Disjoint P Q := by
  refine Submodule.disjoint_def.mpr fun x hx hy => ?_
  by_contra hn
  have he := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
    ((finrank_span_singleton hn).trans hp.symm)
  exact hne (he.symm.trans (Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hy) ((finrank_span_singleton hn).trans hq.symm)))

theorem apart_columns (ha : Disjoint P Q) : Disjoint (byCols P) (byCols Q) := by
  refine Submodule.disjoint_def.mpr fun X hx hy => Matrix.ext fun i j => ?_
  exact congrFun (Submodule.disjoint_def.mp ha _ (mem_cols.mp hx j) (mem_cols.mp hy j)) i

end

end Lemmata.MatmulRank23.Ternary
