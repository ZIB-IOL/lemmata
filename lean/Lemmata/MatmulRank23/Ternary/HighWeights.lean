module

public import Lemmata.MatmulRank23.Ternary.RulingCapacity

/-!
# Exclusion of a minimum weight of eleven or more
-/

@[expose] public section

namespace Lemmata.MatmulRank23.Ternary.High

open Matrix Module Submodule Finset
open scoped Classical

noncomputable section

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

theorem card3 : Fintype.card F₃ = 3 := ZMod.card 3

def iso (a : I → M F₃) : Prop := ∀ X, readout a X ⬝ᵥ readout a X = 0

theorem dot_wt (x : I → F₃) : x ⬝ᵥ x = (({i | x i ≠ 0}.ncard : ℕ) : F₃) := by
  rw [← ncardSum,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have h : ∀ t : F₃, t * t = if t ≠ 0 then 1 else 0 := by decide
  simp [h]

theorem dot_seen (a : I → M F₃) (X : M F₃) :
    readout a X ⬝ᵥ readout a X = (wt a X : F₃) := dot_wt _

theorem dot_both (a b : I → M F₃) (X Y : M F₃) :
    (readout a X * readout b Y) ⬝ᵥ (readout a X * readout b Y) =
      ((seen a X ∩ seen b Y).ncard : F₃) := by
  rw [dot_wt]
  congr 2
  ext i
  simp [seen]

theorem iso.div (h : iso a) (X : M F₃) : 3 ∣ wt a X :=
  (ZMod.natCast_eq_zero_iff _ _).mp ((dot_seen a X).symm.trans (h X))

theorem iso.polar (h : iso a) (X Y : M F₃) : readout a X ⬝ᵥ readout a Y = 0 := by
  have hh := h (X+Y)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,
    dotProduct_comm (readout a Y),zero_add,add_zero] at hh
  exact (show ∀ x : F₃, x+x = 0 → x = 0 by decide) _ hh

theorem inter_parts (s t : Set I) :
    (s ∩ t).ncard + (s ∩ tᶜ).ncard = s.ncard := by
  rw [← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h h' => h'.2 h.2),
    ← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]

theorem inter_lb (s t : Set I) : s.ncard + t.ncard ≤ (s ∩ t).ncard + Fintype.card I := by
  have hh := Set.ncard_mono (Set.subset_univ (s ∪ t))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hh
  rw [← Set.ncard_inter_add_ncard_union s t]
  exact Nat.add_le_add_left hh _

omit [Fintype I] in
theorem nz_sum (S : Family F₃) :
    ∑ X : S, (if X ≠ 0 then 1 else 0 : ℕ) = 3 ^ finrank F₃ S - 1 := by
  rw [← nz_size card3 S]
  apply sum_congr rfl
  intro X _
  split <;> simp_all

theorem part_total (a : I → M F₃) (S : Family F₃) (s : Set I) :
    3 * ∑ X : S, (seen a X.val ∩ s).ncard =
      2 * 3 ^ finrank F₃ S * (active a S ∩ s).ncard := by
  simp only [← ncardSum]
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [Set.mem_inter_iff,hi,and_true]
    rw [← term_sum card3 a S i]
    congr 1
    apply sum_congr rfl
    intro X _
    split <;> simp_all [seen]
  simp [hi]

/-- Shorten the test space at one coordinate. -/
def cut (a : I → M F₃) (S : Family F₃) (i : I) := S ⊓ (pairing (a i)).ker

omit [Fintype I] in
theorem in_cut : X ∈ cut a S i ↔ X ∈ S ∧ i ∉ seen a X :=
  and_congr_right' (not_not.symm)

omit [Fintype I] in
theorem cut_ne : i ∉ active a (cut a S i) :=
  fun ⟨_,hx,hi⟩ => (in_cut.mp hx).2 hi

omit [Fintype I] in
theorem cut_exact (hi : i ∈ active a S) :
    finrank F₃ (cut a S i) + 1 = finrank F₃ S := by
  have hl : cut a S i < S := by
    obtain ⟨X,hx,hxi⟩ := hi
    exact lt_of_le_not_ge inf_le_left fun h => (in_cut.mp (h hx)).2 hxi
  have := finrank_lt_finrank_of_lt hl
  have hh := dim_map (pairing (a i)) S
  have ht := (S.map (pairing (a i))).finrank_le
  rw [finrank_self] at ht
  change _ + finrank F₃ (cut a S i) = _ at hh
  omega

/-- All 22 coordinates must occur on a ruling of minimum weight 15. -/
theorem full (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3) : active a S = Set.univ := by
  apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,hn]
  have := (ha.counts card3 hp (Set.Subset.refl _)).2.2 hd
  omega

theorem cut_full (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3) (i : I) :
    finrank F₃ (cut a S i) = 2 ∧ 20 ≤ (active a (cut a S i)).ncard := by
  have he := cut_exact (show i ∈ active a S by rw [full hn ha hp hd];trivial)
  have he' : finrank F₃ (cut a S i) = 2 := by omega
  have hc : Pure (cut a S i) := fun X hx => hp X hx.1
  have := (ha.counts card3 hc (Set.Subset.refl _)).2.1 he'
  exact ⟨he',by omega⟩

omit [Fintype I] in
theorem sum_cut (a : I → M F₃) (S : Family F₃) (i : I) (f : M F₃ → ℕ) :
    ∑ X : cut a S i, f X.val = ∑ X : S, if i ∉ seen a X.val then f X.val else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun X _ => ⟨X.val,X.property.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun X _ => mem_filter.mpr ⟨mem_univ _,(in_cut.mp X.property).2⟩
  · exact fun X _ Y _ h => Subtype.ext (congrArg (fun Z : S => Z.val) h)
  intro Y hy
  exact ⟨⟨Y.val,in_cut.mpr ⟨Y.property,(mem_filter.mp hy).2⟩⟩,mem_univ _,rfl⟩

theorem sum_over_cuts (a : I → M F₃) (S : Family F₃) (s : Set I) (f : M F₃ → ℕ) :
    (∑ i ∈ s.toFinset, ∑ X : cut a S i, f X.val) =
      ∑ X : S, ((seen a X.val)ᶜ ∩ s).ncard * f X.val := by
  simp only [sum_cut]
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [← sum_filter,sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']
  congr 2
  ext i
  simp [and_comm]

section

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)
    (hdiv : ∀ X ∈ S, 3 ∣ (seen a X ∩ s).ncard)
include hn ha hp hd hdiv

/-- In a divisible restriction of size four or seven there are no repeated
points. Shortening at one position removes just that position. -/
theorem cut_large (hs : s.ncard = 4 ∨ s.ncard = 7) (i : I) :
    s.ncard ≤ (active a (cut a S i) ∩ s).ncard + 1 := by
  obtain ⟨he,hc⟩ := cut_full hn ha hp hd i
  let T := cut a S i
  have hh := inter_lb (active a T) s
  change 20 ≤ (active a T).ncard at hc
  by_contra! hsmall
  change (active a T ∩ s).ncard + 1 < s.ncard at hsmall
  have hu : ∑ X : T, (seen a X.val ∩ s).ncard ≤ ∑ _X : T, (s.ncard - 4) := by
    apply sum_le_sum
    intro X _
    have hj : seen a X.val ∩ s ⊆ active a T ∩ s := fun _ h => ⟨seen_active a X.property h.1,h.2⟩
    have := Set.ncard_mono hj
    have := hdiv _ X.property.1
    omega
  change finrank F₃ T = 2 at he
  rw [sum_const,card_univ,Module.card_eq_pow_finrank (K := F₃),card3,he,smul_eq_mul] at hu
  have ht := part_total a T s
  rw [he] at ht
  omega

/-- A divisible restriction of size seven cannot occur. On that set write u
for the weight, so 6-u is nonnegative. It sums to 36 on the 27 vectors.
On each shortened plane it sums to at most 18. But each nonzero contribution
is seen by at least four of these planes. -/
theorem no_seven (hs : s.ncard = 7) : False := by
  let f := fun X => 6 - (seen a X ∩ s).ncard
  have hw (X) (hx : X ∈ S) : (seen a X ∩ s).ncard ≤ 6 := by
    have := Set.ncard_mono (Set.inter_subset_right (s := seen a X) (t := s))
    have := hdiv X hx
    omega
  have he (T : Family F₃) (ht : T ≤ S) :
      ∑ X : T, f X.val = 3 ^ finrank F₃ T * 6 - ∑ X : T, (seen a X.val ∩ s).ncard := by
    unfold f
    rw [sum_tsub_distrib _ (fun X _ => hw X.val (ht X.property)),sum_const,card_univ,
      Module.card_eq_pow_finrank (K := F₃),card3,smul_eq_mul]
  have hfull : ∑ X : S, f X.val = 36 := by
    rw [he _ le_rfl,hd]
    have := part_total a S s
    rw [hd,full hn ha hp hd,Set.univ_inter,hs] at this
    omega
  have hcut (i : I) : ∑ X : cut a S i, f X.val ≤ 18 := by
    have hh := (cut_full hn ha hp hd i).1
    rw [he (cut a S i) inf_le_left,hh]
    have ht := part_total a (cut a S i) s
    rw [hh] at ht
    have := cut_large hn ha hp hd hdiv (Or.inr hs) i
    omega
  have hu := sum_le_sum (s := s.toFinset) (fun i _ => hcut i)
  rw [sum_over_cuts,sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card',hs] at hu
  have hl : ∑ X : S, 4 * f X.val ≤ ∑ X : S, ((seen a X.val)ᶜ ∩ s).ncard * f X.val := by
    apply sum_le_sum
    intro X _
    by_cases hz : f X.val = 0
    · simp [hz]
    apply Nat.mul_le_mul_right
    have hh := inter_parts s (seen a X.val)
    rw [Set.inter_comm,Set.inter_comm s] at hh
    have := hdiv _ X.property
    unfold f at hz
    omega
  rw [← mul_sum,hfull] at hl
  omega

theorem no_one (hs : s.ncard = 1) : False := by
  have hh := part_total a S s
  rw [hd,full hn ha hp hd,Set.univ_inter,hs] at hh
  have hz : ∑ X : S, (seen a X.val ∩ s).ncard = 0 := by
    apply sum_eq_zero
    intro X _
    have := hdiv _ X.property
    have := Set.ncard_mono (Set.inter_subset_right (s := seen a X.val) (t := s))
    omega
  omega

theorem line_four (hs : s.ncard = 4) :
    ∃ X ∈ S, X ≠ 0 ∧ s ⊆ (seen a X)ᶜ := by
  by_contra! h
  have hh := part_total a S s
  rw [hd,full hn ha hp hd,Set.univ_inter,hs] at hh
  have ht : ∑ X : S, (if X ≠ 0 then 1 else 0 : ℕ) * 3 ≤
      ∑ X : S, (seen a X.val ∩ s).ncard := by
    apply sum_le_sum
    intro X _
    split
    next hx =>
      obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp (h X X.property fun e => hx (Subtype.ext e))
      have hu := (Set.ncard_pos (Set.toFinite (seen a X.val ∩ s))).mpr
        ⟨i,not_not.mp hi',hi⟩
      have := hdiv X X.property
      omega
    next => simp
  rw [← sum_mul,nz_sum,hd] at ht
  omega

end

/- A nonzero word whose products with the whole ruling are isotropic has
weight twelve or eighteen, provided its weight is at least twelve. -/

section

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)

include hn ha hp hd in
theorem two_weights (hoa : iso a) (hob : iso b)
    (hy : 12 ≤ wt b Y)
    (hu : ∀ X ∈ S, (readout a X * readout b Y) ⬝ᵥ (readout a X * readout b Y) = 0) :
    (wt b Y = 12 ∨ wt b Y = 18) ∧
      ∀ X ∈ S, 3 ∣ (seen a X ∩ (seen b Y)ᶜ).ncard := by
  have hh (X) (hx : X ∈ S) : 3 ∣ (seen a X ∩ (seen b Y)ᶜ).ncard := by
    have := (ZMod.natCast_eq_zero_iff _ _).mp ((dot_both a b X Y).symm.trans (hu X hx))
    have := inter_parts (seen a X) (seen b Y)
    have := hoa.div X
    unfold wt at this
    omega
  have h₁ : (seen b Y)ᶜ.ncard ≠ 1 := no_one hn ha hp hd hh
  have h₇ : (seen b Y)ᶜ.ncard ≠ 7 := no_seven hn ha hp hd hh
  have := ncard_parts (seen b Y)
  have := hob.div Y
  unfold wt at *
  refine ⟨?_,hh⟩
  omega

omit [Fintype I] in
theorem seen_le_span (a : I → M F₃) (hx : X ∈ F₃ ∙ Y) : seen a X ⊆ seen a Y := by
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
  intro i hi h
  exact hi (by simp [h])

include hn ha hp hd in
theorem two_points (hdiv : ∀ X ∈ S, 3 ∣ (seen a X ∩ s).ncard)
    (hs : s.ncard = 4) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    finrank F₃ (cut a (cut a S i) j) = 1 := by
  have hact : j ∈ active a (cut a S i) := by
    by_contra hn'
    have hsub : active a (cut a S i) ∩ s ⊆ (s \ {i}) \ {j} :=
      fun l hl => ⟨⟨hl.2,fun e => cut_ne (show i ∈ active a (cut a S i) from e ▸ hl.1)⟩,
        fun e => hn' (e ▸ hl.1)⟩
    have := Set.ncard_mono hsub
    have := delete_size hi
    have := delete_size (show j ∈ s \ {i} from ⟨hj,Ne.symm hij⟩)
    have := cut_large hn ha hp hd hdiv (Or.inl hs) i
    omega
  have := (cut_full hn ha hp hd i).1
  have := cut_exact hact
  omega

/- All four-point zero sets sharing a fixed pair lie in the zeros of a
single nonzero ruling test. -/
include hn ha hp hd in
theorem through_pair (hdiv : ∀ Y ∈ T, wt b Y = 18 →
      ∀ X ∈ S, 3 ∣ (seen a X ∩ (seen b Y)ᶜ).ncard)
    (ht : (active b T).ncard = 20) :
    ∃ t : Set I, t.ncard ≤ 7 ∧ ∀ Y ∈ T, wt b Y = 18 → (seen b Y)ᶜ ⊆ t := by
  have he := ncard_parts (active b T)
  obtain ⟨i,j,hij,he⟩ := Set.ncard_eq_two.mp (show (active b T)ᶜ.ncard = 2 by omega)
  have hi : i ∉ active b T := show i ∈ (active b T)ᶜ by rw [he];simp
  have hj : j ∉ active b T := show j ∈ (active b T)ᶜ by rw [he];simp
  by_cases hx : ∃ Y ∈ T, wt b Y = 18
  · obtain ⟨Y,hy,hw⟩ := hx
    have hs : (seen b Y)ᶜ.ncard = 4 := by
      have := ncard_parts (seen b Y)
      unfold wt at hw;omega
    let L := cut a (cut a S i) j
    have hl : finrank F₃ L = 1 := two_points hn ha hp hd (hdiv Y hy hw) hs
      (fun h => hi (seen_active b hy h)) (fun h => hj (seen_active b hy h)) hij
    obtain ⟨X,hx,h0⟩ := nonzero_of_dim (A := L) (by omega)
    have hh := ha X (hp X hx.1.1 h0)
    refine ⟨(seen a X)ᶜ,by have := ncard_parts (seen a X);unfold wt at hh;omega,?_⟩
    intro Z hz hw'
    have hs' : (seen b Z)ᶜ.ncard = 4 := by
      have := ncard_parts (seen b Z)
      unfold wt at hw';omega
    obtain ⟨U,hu,hu',hv⟩ := line_four hn ha hp hd (hdiv Z hz hw') hs'
    have huL : U ∈ L := in_cut.mpr
      ⟨in_cut.mpr ⟨hu,hv (fun h => hi (seen_active b hz h))⟩,
        hv (fun h => hj (seen_active b hz h))⟩
    have heq : F₃ ∙ U = L := Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem _ _).mpr huL) ((finrank_span_singleton hu').trans hl.symm)
    exact hv.trans (Set.compl_subset_compl.mpr (seen_le_span _ (heq.symm ▸ hx)))
  exact ⟨∅,by simp,fun Y hy hw => (hx ⟨Y,hy,hw⟩).elim⟩

end

/-- Count vectors, with both signs included. -/
def eighteens (b : I → M F₃) (T : Family F₃) : ℕ :=
  ∑ Y : T, if wt b Y.val = 18 then 1 else 0

def twoWeights (b : I → M F₃) (T : Family F₃) : Prop :=
  ∀ Y ∈ T, Y ≠ 0 → wt b Y = 12 ∨ wt b Y = 18

omit [Fintype I] in
theorem test_eq_zero_of_neg {T : Family F₃} (Y : T) (h : -Y = Y) : Y = 0 := by
  apply Subtype.ext
  ext i j
  exact (show ∀ x : F₃, -x = x → x = 0 by decide) _
    (congrArg (fun X : T => X.val i j) h)

omit [Fintype I] in
theorem even_eighteens (b : I → M F₃) (T : Family F₃) : 2 ∣ eighteens b T := by
  rw [← ZMod.natCast_eq_zero_iff,eighteens,Nat.cast_sum]
  refine sum_involution (fun Y _ => -Y) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => neg_neg _)
  · intro Y _
    have he : seen b (-Y).val = seen b Y.val := by ext i;simp [seen]
    rw [wt,wt,he]
    split <;> decide
  intro Y _ hn he
  rw [test_eq_zero_of_neg Y he] at hn
  simp [wt,seen] at hn

omit [Fintype I] in
theorem twoWeights.sub (h : twoWeights b T) (hle : S ≤ T) : twoWeights b S :=
  fun Y hy => h Y (hle hy)

theorem twoWeights.count (h : twoWeights b T) :
    3 * ((3 ^ finrank F₃ T - 1) * 12 + eighteens b T * 6) =
      2 * 3 ^ finrank F₃ T * (active b T).ncard := by
  rw [← total_weight card3,← nz_sum,eighteens,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro Y _
  by_cases hy : Y = 0
  · subst Y;simp [wt,seen]
  have hw := h Y Y.property fun he => hy (Subtype.ext he)
  rw [ite_eq_left hy]
  split <;> omega

/-- Count incidences of maximum-weight words with a subset s of the active
positions. Through each position at most two such vectors occur. -/
theorem incidence (hk : ∀ i ∈ active b T, eighteens b (cut b T i) ≤ 2)
    (hs : s ⊆ active b T) (d : ℕ)
    (hm : ∀ Y ∈ T, wt b Y = 18 → d ≤ ((seen b Y)ᶜ ∩ s).ncard) :
    d * eighteens b T ≤ s.ncard * 2 := by
  have hh := sum_le_sum (s := s.toFinset) (fun i hi => hk i (hs (Set.mem_toFinset.mp hi)))
  let f := fun Y => if wt b Y = 18 then 1 else 0
  change (∑ i ∈ s.toFinset, ∑ Y : cut b T i, f Y.val) ≤ ∑ _ ∈ s.toFinset, 2 at hh
  rw [sum_over_cuts,sum_const,smul_eq_mul,← Set.ncard_eq_toFinset_card'] at hh
  apply le_trans _ hh
  rw [eighteens,Finset.mul_sum]
  apply sum_le_sum
  intro Y _
  unfold f
  split
  next hy => exact Nat.mul_le_mul_right _ (hm Y Y.property hy)
  next => simp

theorem twoWeights.support (h : twoWeights b T) (hd : finrank F₃ T = 3) :
    18 ≤ (active b T).ncard := by
  have he := h.count
  rw [hd] at he
  omega

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)
    (hdiv : ∀ Y ∈ T, wt b Y = 18 →
      ∀ X ∈ S, 3 ∣ (seen a X ∩ (seen b Y)ᶜ).ncard)
include hn ha hp hd hdiv

theorem few_at_twenty (hk : ∀ i ∈ active b T, eighteens b (cut b T i) ≤ 2)
    (ht : (active b T).ncard = 20) : eighteens b T ≤ 7 := by
  obtain ⟨t,ht',hall⟩ := through_pair hn ha hp hd hdiv ht
  have he := incidence hk (s := t ∩ active b T) Set.inter_subset_right 2 (by
    intro Y hy hw
    have hu := hall Y hy hw
    rw [← Set.inter_assoc,Set.inter_eq_left.mpr hu]
    have := inter_lb (seen b Y)ᶜ (active b T)
    have := ncard_parts (seen b Y)
    unfold wt at hw
    omega)
  have := Set.ncard_mono (Set.inter_subset_left (s := t) (t := active b T))
  omega

theorem triple (h : twoWeights b T)
    (ht : finrank F₃ T = 3) (hu : (active b T).ncard ≤ 21) :
    eighteens b T ≤ 2 := by
  have he := h.count
  rw [ht] at he
  have := even_eighteens b T
  by_contra! hlarge
  have hh : (active b T).ncard = 20 := by omega
  have hk (i : I) (hi : i ∈ active b T) : eighteens b (cut b T i) ≤ 2 := by
    have hc := (h.sub (show cut b T i ≤ T from inf_le_left)).count
    have hd' := cut_exact hi
    rw [show finrank F₃ (cut b T i) = 2 by omega] at hc
    have hl := Set.ncard_mono (show active b (cut b T i) ⊆ active b T \ {i} from
      fun _ h => ⟨active_mono b (show cut b T i ≤ T from inf_le_left) h,fun e => cut_ne (e ▸ h)⟩)
    have := delete_size hi
    have := even_eighteens b (cut b T i)
    omega
  have := few_at_twenty hn ha hp hd hdiv hk hh
  omega

theorem no_four (h : twoWeights b T) (ht : finrank F₃ T = 4) : False := by
  have he := h.count
  rw [ht] at he
  have := even_eighteens b T
  have hu := ncard_parts (active b T)
  have hk (i : I) (hi : i ∈ active b T) : eighteens b (cut b T i) ≤ 2 := by
    have hk' := cut_exact hi
    apply triple hn ha hp hd (T := cut b T i) (fun Y hy => hdiv Y hy.1) (h.sub inf_le_left)
      (by omega)
    have := ncard_parts (active b (cut b T i))
    have hc := (Set.ncard_pos (Set.toFinite (active b (cut b T i))ᶜ)).mpr
      ⟨i,cut_ne⟩
    omega
  have hact : 19 ≤ (active b T).ncard := by
    obtain ⟨i,hi⟩ := (Set.ncard_pos (Set.toFinite (active b T))).mp (by omega)
    have hd' := cut_exact hi
    have := (h.sub (show cut b T i ≤ T from inf_le_left)).support (by omega)
    have := Set.ncard_mono (show active b (cut b T i) ⊆ active b T \ {i} from
      fun _ h => ⟨active_mono b (show cut b T i ≤ T from inf_le_left) h,fun e => cut_ne (e ▸ h)⟩)
    have := delete_size hi
    omega
  by_cases hh : (active b T).ncard = 20
  · have := few_at_twenty hn ha hp hd hdiv hk hh
    omega
  have he' := incidence hk (Set.Subset.refl _) 3 (by
    intro Y hy hw
    have := inter_lb (seen b Y)ᶜ (active b T)
    have := ncard_parts (seen b Y)
    unfold wt at hw
    omega)
  omega

end

section

variable {K D W I : Type} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype I] {A : D →ₗ[K] W →ₗ[K] (I → K)} {N : Space K I}

/-- The pairing identity from coordinate multiplication. Use preimages in
the original word space for all spaces modulo N. -/
structure PairingData (A : D →ₗ[K] W →ₗ[K] (I → K)) (N : Space K I) : Prop where
  length : Fintype.card I = 22
  param : finrank K D = 3
  source : finrank K W = 6
  target : finrank K N = 9
  iso : N ≤ ann N
  orth : ∀ x w, A x w ∈ ann N
  sym : ∀ x y v w, A x v ⬝ᵥ A y w = A y v ⬝ᵥ A x w
  common : ∀ C : Submodule K W, (∀ v ∈ C, ∀ x, A x v ∈ N) → finrank K C ≤ 1

abbrev imageMod (A : D →ₗ[K] W →ₗ[K] (I → K)) (N : Space K I) (x : D) :=
  (A x).range ⊔ N

abbrev kerMod (A : D →ₗ[K] W →ₗ[K] (I → K)) (N : Space K I) (x : D) :=
  N.comap (A x)

namespace PairingData

variable (h : PairingData A N)
include h

theorem dimension (x : D) :
    finrank K (imageMod A N x) + finrank K (kerMod A N x) = 15 := by
  rw [imageMod,kerMod,mod_dim_full,h.source,h.target]

omit [FiniteDimensional K W] in
theorem bound (x : D) : imageMod A N x ≤ ann N :=
  sup_le (by rintro _ ⟨w,rfl⟩;exact h.orth x w) h.iso

omit [FiniteDimensional K W] in
theorem cross {v : W} {x : D} (hv : v ∈ kerMod A N x) (y : D) :
    A y v ∈ ann (imageMod A N x) := by
  apply mem_ann.mpr
  intro u hu
  obtain ⟨_,⟨w,rfl⟩,z,hz,rfl⟩ := mem_sup.mp hu
  rw [dotProduct_add,mem_ann.mp (h.orth y v) _ hz,add_zero,h.sym,dotProduct_comm]
  exact mem_ann.mp (h.orth y w) _ hv

omit [FiniteDimensional K W] in
theorem cross_le (x y : D) :
    (kerMod A N x).map (A y) ⊔ N ≤ ann (imageMod A N x) :=
  sup_le (by rintro _ ⟨w,hw,rfl⟩;exact h.cross hw y) (ann_le.mp (h.bound x))

theorem image_le_twelve (x : D) : finrank K (imageMod A N x) ≤ 12 := by
  have he := h.dimension x
  have hu := ann_dim (imageMod A N x)
  rw [h.length] at hu
  have hl := ann_le.mp (h.bound x)
  have := finrank_mono hl
  have := h.target
  by_contra! hbig
  have heq : N = ann (imageMod A N x) := Submodule.eq_of_le_of_finrank_eq hl (by omega)
  have := h.common (kerMod A N x) (fun w hw y => heq.symm ▸ h.cross hw y)
  omega

/-- If one rank modulo N is three then every image is perpendicular to
the same line modulo N. Intersect two kernels and apply a third map. -/
theorem rank_three {x : D} (hx : finrank K (imageMod A N x) = 12) (y : D) :
    imageMod A N y ≤ ann (ann (imageMod A N x)) := by
  let U := ann (imageMod A N x)
  have he := h.dimension x
  have hu : finrank K U = 10 := by
    have := ann_dim (imageMod A N x)
    rw [h.length] at this
    unfold U;omega
  let C := kerMod A N x ⊓ kerMod A N y
  have hc : 2 ≤ finrank K C := by
    have ht := finrank_mono (h.cross_le x y)
    change _ ≤ finrank K U at ht
    have hm := mod_dim N (A y) (kerMod A N x)
    rw [h.target] at hm
    change _ + finrank K C = _ at hm
    omega
  obtain ⟨w,hw,z,hz⟩ : ∃ w ∈ C, ∃ z, A z w ∉ N := by
    by_contra! hn
    have := h.common _ hn
    omega
  have hspan : U = N ⊔ K ∙ A z w :=
    span_dim (ann_le.mp (h.bound x)) (by rw [hu,h.target]) (h.cross hw.1 z) hz
  apply ann_le.mpr
  change U ≤ _
  rw [hspan]
  exact sup_le (ann_le.mp (h.bound y))
    ((span_singleton_le_iff_mem _ _).mpr (h.cross hw.2 z))

theorem rank_three_subspace {x : D} (hx : finrank K (imageMod A N x) = 12) :
    ∃ C : Submodule K W, finrank K C = 4 ∧ ∀ w ∈ C, ∀ y, A y w ⬝ᵥ A y w = 0 := by
  let U := ann (imageMod A N x)
  have hu : finrank K U = 10 := by
    have := ann_dim (imageMod A N x)
    rw [h.length] at this
    unfold U;omega
  have hu' : U ≤ imageMod A N x := by
    have hh := h.dimension x
    obtain ⟨w,hw,z,hz⟩ : ∃ w ∈ kerMod A N x, ∃ z, A z w ∉ N := by
      by_contra! hn
      have := h.common _ hn
      omega
    have hspan : U = N ⊔ K ∙ A z w :=
      span_dim (ann_le.mp (h.bound x)) (by rw [hu,h.target]) (h.cross hw z) hz
    rw [hspan]
    have hl := h.rank_three hx z
    rw [ann_ann] at hl
    exact sup_le le_sup_right
      ((span_singleton_le_iff_mem _ _).mpr (hl (mem_sup_left (LinearMap.mem_range_self _ _))))
  refine ⟨U.comap (A x),?_,?_⟩
  · have hsup : (A x).range ⊔ U = imageMod A N x := le_antisymm (sup_le le_sup_left hu')
      (sup_le le_sup_left (le_sup_of_le_right (ann_le.mp (h.bound x))))
    have he := mod_dim_full U (A x)
    rw [h.source,hsup,hx,hu] at he
    omega
  intro w hw y
  have hz : A y w ∈ ann U :=
    h.rank_three hx y (mem_sup_left (LinearMap.mem_range_self _ _))
  apply mem_ann.mp hz
  apply mem_ann.mpr
  intro u hu
  obtain ⟨_,⟨v,rfl⟩,z,hz,rfl⟩ := mem_sup.mp hu
  rw [dotProduct_add,mem_ann.mp (h.orth y w) z hz,add_zero,h.sym,dotProduct_comm]
  exact mem_ann.mp (h.rank_three hx y (mem_sup_left (LinearMap.mem_range_self _ _))) _ hw

end PairingData

end

section

variable {K D W I : Type} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup W] [Module K W] [FiniteDimensional K D] [FiniteDimensional K W]
    [Fintype I] {A : D →ₗ[K] W →ₗ[K] (I → K)} {N : Space K I}

namespace PairingData

variable (h : PairingData A N)
include h

omit [FiniteDimensional K W] in
theorem two_complements {x : D} (hx : x ≠ 0) :
    ∃ y z : D, ∀ U : Submodule K D, x ∈ U → y ∈ U → z ∈ U → U = ⊤ := by
  obtain ⟨y,_,ha⟩ := pair_inside (A := (⊤ : Submodule K D)) (by rw [finrank_top,h.param];decide) mem_top hx
  obtain ⟨z,_,hz⟩ := outside (A := ⊤) (B := K ∙ x ⊔ K ∙ y)
    (by rw [finrank_top,h.param,ha.dim];decide)
  refine ⟨y,z,fun U hx hy hz' => ?_⟩
  have he := finrank_mono (show K ∙ x ⊔ K ∙ y ⊔ K ∙ z ≤ U from
    sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy)) ((span_singleton_le_iff_mem _ _).mpr hz'))
  rw [dim_extend hz,ha.dim] at he
  exact eq_top_of_finrank_eq (le_antisymm U.finrank_le (by rw [h.param];exact he))

/-- The losses to two further maps on the kernel of one must add up to
at least the dimension of that kernel minus one. -/
theorem two_losses {x : D} (hx : x ≠ 0) :
    ∃ y z : D, 17 + finrank K (kerMod A N x) ≤
      finrank K ((kerMod A N x).map (A y) ⊔ N : Space K I) +
      finrank K ((kerMod A N x).map (A z) ⊔ N : Space K I) := by
  obtain ⟨y,z,hbasis⟩ := h.two_complements hx
  let L := kerMod A N x
  let B := L ⊓ kerMod A N y
  let C := L ⊓ kerMod A N z
  have he : finrank K (B ⊓ C : Submodule K W) ≤ 1 := by
    apply h.common
    intro w hw v
    have hu := hbasis (N.comap (A.flip w)) hw.1.1 hw.1.2 hw.2.2
    exact (show v ∈ N.comap (A.flip w) by rw [hu];trivial)
  have ht := finrank_sup_add_finrank_inf_eq B C
  have := finrank_mono (show B ⊔ C ≤ L from sup_le inf_le_left inf_le_left)
  have hy := mod_dim N (A y) L
  have hz := mod_dim N (A z) L
  rw [h.target] at hy hz
  change _ + finrank K B = _ at hy
  change _ + finrank K C = _ at hz
  refine ⟨y,z,?_⟩
  change 17 + finrank K L ≤ finrank K (L.map (A y) ⊔ N : Space K I) +
      finrank K (L.map (A z) ⊔ N : Space K I)
  omega

theorem some_image : ∃ x, 11 ≤ finrank K (imageMod A N x) := by
  by_contra! hsmall
  obtain ⟨x,_,hx⟩ := nonzero_of_dim (A := (⊤ : Submodule K D))
    (by rw [finrank_top,h.param];decide)
  obtain ⟨y,z,he⟩ := h.two_losses hx
  have hl (u : D) : (kerMod A N x).map (A u) ⊔ N ≤ imageMod A N u :=
    sup_le_sup_right (LinearMap.map_le_range) _
  have := (finrank_mono (hl y)).trans_lt (hsmall y)
  have := (finrank_mono (hl z)).trans_lt (hsmall z)
  have := h.dimension x
  have := hsmall x
  omega

theorem rank_two_partner {x : D} (hx : finrank K (imageMod A N x) = 11) :
    ∃ y, (kerMod A N x).map (A y) ⊔ N = ann (imageMod A N x) := by
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz,imageMod,map_zero,LinearMap.range_zero,bot_sup_eq,h.target] at hx
    contradiction
  obtain ⟨y,z,he⟩ := h.two_losses hx0
  have hh := h.dimension x
  have ht := ann_dim (imageMod A N x)
  rw [h.length] at ht
  by_contra! hn
  have hl (u : D) := finrank_lt_finrank_of_lt (lt_of_le_of_ne (h.cross_le x u) (hn u))
  have := hl y
  have := hl z
  omega

/-- If two is the maximum rank modulo N, take a map of rank two.
On its kernel some other map already reaches rank two. Therefore this
second map and the sum have the same image, precisely the orthogonal of
the original image. -/
theorem rank_two_subspace (hs : ∀ x, finrank K (imageMod A N x) ≤ 11)
    {x : D} (hx : finrank K (imageMod A N x) = 11) :
    ∃ C : Submodule K W, finrank K C = 4 ∧ ∀ w ∈ C, ∀ y, A y w ⬝ᵥ A y w = 0 := by
  obtain ⟨y,hy⟩ := h.rank_two_partner hx
  let U := ann (imageMod A N x)
  have hu : finrank K U = 11 := by
    have := ann_dim (imageMod A N x)
    rw [h.length,hx] at this
    unfold U;omega
  have hsub {z : D} (hz : ∀ w ∈ kerMod A N x, A y w ∈ imageMod A N z) :
      imageMod A N z = U := by
    have hl : U ≤ imageMod A N z := by
      change ann (imageMod A N x) ≤ _
      rw [← hy]
      refine sup_le ?_ le_sup_right
      rintro _ ⟨w,hw,rfl⟩
      exact hz w hw
    exact (Submodule.eq_of_le_of_finrank_eq hl
      (le_antisymm (finrank_mono hl) ((hs z).trans hu.ge))).symm
  have hh := hsub (z := y) (fun w _ => mem_sup_left (LinearMap.mem_range_self _ _))
  have he : imageMod A N (x+y) = U := by
    apply hsub
    intro w hw
    have hz : A (x+y) w ∈ imageMod A N (x+y) := mem_sup_left (LinearMap.mem_range_self _ _)
    rw [map_add,LinearMap.add_apply] at hz
    exact (Submodule.add_mem_iff_right _ (mem_sup_right (show A x w ∈ N from hw))).mp hz
  have hl : imageMod A N x ≤ U := by
    refine sup_le ?_ (ann_le.mp (h.bound x))
    rintro _ ⟨w,rfl⟩
    have h₁ : A (x+y) w ∈ U := he ▸ mem_sup_left (LinearMap.mem_range_self _ _)
    have h₂ : A y w ∈ U := hh ▸ mem_sup_left (LinearMap.mem_range_self _ _)
    rw [map_add,LinearMap.add_apply] at h₁
    exact (U.add_mem_iff_left h₂).mp h₁
  have heq : imageMod A N x = U := Submodule.eq_of_le_of_finrank_eq hl (hx.trans hu.symm)
  refine ⟨kerMod A N x,by have := h.dimension x;omega,?_⟩
  intro w hw z
  have hm := h.cross hw z
  exact mem_ann.mp hm _ (heq.symm ▸ (show A z w ∈ U from hm))

theorem four_subspace :
    ∃ C : Submodule K W, finrank K C = 4 ∧ ∀ w ∈ C, ∀ y, A y w ⬝ᵥ A y w = 0 := by
  by_cases hs : ∀ x, finrank K (imageMod A N x) ≤ 11
  · obtain ⟨x,hx⟩ := h.some_image
    exact h.rank_two_subspace hs (le_antisymm (hs x) hx)
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  exact h.rank_three_subspace (le_antisymm (h.image_le_twelve x) hx)

end PairingData

end

section

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

theorem twelve (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (hx : X ≠ 0) (hr : X.rank ≤ 2) : 12 ≤ wt a X := by
  by_cases hr' : X.rank = 1
  · exact (by decide : 12 ≤ 15).trans (h.fst X hr')
  have hp := rank_nonzero hx
  have he : X.rank = 2 := by omega
  have hc := h.formula.gives (Set.Subset.refl (seen a X))
  have := h.snd.plane' card3 ((rPart_dim X).trans he) hc.right_space
  have := h.trd.plane card3 ((cPart_dim X).trans he) hc.left_space
  have hf := h.formula.factor_rank X
  have := h.formula.weight X
  have := ncard_parts (seen a X)
  unfold wt at *
  omega

theorem nine (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (hx : X ≠ 0) : 9 ≤ wt a X := by
  by_cases hr : X.rank ≤ 2
  · exact (by decide : 9 ≤ 12).trans (twelve hn h hx hr)
  have := h.formula.weight X
  omega

def productMap (a b : I → M F₃) (S T : Family F₃) :
    S →ₗ[F₃] T →ₗ[F₃] (I → F₃) where
  toFun X := (scale (readout a X.val)).comp ((readout b).domRestrict T)
  map_add' X Z := by
    ext Y i
    change readout a (X.val + Z.val) i * readout b Y.val i =
      readout a X.val i * readout b Y.val i + readout a Z.val i * readout b Y.val i
    rw [map_add,Pi.add_apply,add_mul]
  map_smul' t X := by
    ext Y i
    change readout a (t • X.val) i * readout b Y.val i =
      t • (readout a X.val i * readout b Y.val i)
    rw [map_smul,Pi.smul_apply,smul_mul_assoc]

omit [Fintype I] in
theorem productMap_apply (a b : I → M F₃) (X : S) (Y : T) :
    productMap a b S T X Y = readout a X.val * readout b Y.val := rfl

theorem productMap_sym (a b : I → M F₃) (X Z : S) (Y U : T) :
    productMap a b S T X Y ⬝ᵥ productMap a b S T Z U =
      productMap a b S T Z Y ⬝ᵥ productMap a b S T X U := by
  simp only [productMap_apply,dot_move]
  rw [mul_left_comm]

theorem productMap_orth (h : Formula a b c) (hz : ∀ X ∈ S, ∀ Y ∈ T, X * Y = 0)
    (X : S) (Y : T) : productMap a b S T X Y ∈ ann (readout c).range := by
  apply mem_ann.mpr
  rintro _ ⟨Z,rfl⟩
  have he := h X.val Y.val Z
  rw [hz _ X.property _ Y.property,Matrix.zero_mul,trace_zero] at he
  exact he.symm

section

variable (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)
    (hr : ∀ Y ∈ T, Y.rank ≤ 2)
    (hoa : iso a) (hob : iso b) (hoc : iso c)
include hn h hp hd hr hoa hob hoc

/-- A nonzero word in the common kernel gives only words of the third code
after multiplication. Their average weight excludes weight twelve. -/
theorem common_weight (hy : Y ∈ T) (hy0 : Y ≠ 0)
    (hm : ∀ X ∈ S, readout a X * readout b Y ∈ (readout c).range) :
    wt b Y = 18 := by
  have hy' := twelve hn h.cycle hy0 (hr Y hy)
  have hu (X) (hx : X ∈ S) :
      (readout a X * readout b Y) ⬝ᵥ (readout a X * readout b Y) = 0 := by
    obtain ⟨Z,hz⟩ := hm X hx
    rw [← hz,hoc]
  have hw := (two_weights hn h.fst hp hd hoa hob hy' hu).1
  have hi : ∑ X : S, (if X ≠ 0 then 1 else 0 : ℕ) * 9 ≤
      ∑ X : S, (seen a X.val ∩ seen b Y).ncard := by
    apply sum_le_sum
    intro X _
    split
    next hx =>
      have hxy := h.fst X (hp X X.property fun e => hx (Subtype.ext e))
      obtain ⟨Z,hz⟩ := hm X X.property
      have he : seen c Z = seen a X.val ∩ seen b Y := by
        ext i
        change readout c Z i ≠ 0 ↔ readout a X.val i ≠ 0 ∧ readout b Y i ≠ 0
        rw [hz,Pi.mul_apply,mul_ne_zero_iff]
      have h0 : Z ≠ 0 := by
        intro hz'
        have ht := inter_lb (seen a X.val) (seen b Y)
        rw [← he,hz',show seen c 0 = ∅ by ext;simp [seen],Set.ncard_empty] at ht
        unfold wt at *
        omega
      rw [← he,one_mul]
      exact nine hn h.cycle.cycle h0
    next => simp
  rw [← sum_mul,nz_sum,hd] at hi
  have ht := part_total a S (seen b Y)
  rw [hd,full hn h.fst hp hd,Set.univ_inter] at ht
  unfold wt at *
  omega

theorem common_dim (C : Submodule F₃ T)
    (hc : ∀ Y ∈ C, ∀ X, productMap a b S T X Y ∈ (readout c).range) :
    finrank F₃ C ≤ 1 := by
  have hw (Y) (hy : Y ∈ C.map T.subtype) (h0 : Y ≠ 0) : 18 ≤ wt b Y := by
    obtain ⟨Y,hy,rfl⟩ := hy
    exact (common_weight hn h hp hd hr hoa hob hoc Y.property h0
      (fun X hx => hc Y hy ⟨X,hx⟩)).ge
  by_contra! hbig
  obtain ⟨U,hu,V,hv,hA⟩ := some_pair (A := C.map T.subtype)
    (by rw [dim_inj _ _ T.subtype_injective];omega)
  have hl := sup_le ((span_singleton_le_iff_mem _ _).mpr hu)
    ((span_singleton_le_iff_mem _ _).mpr hv)
  have ht := (counts card3 (Set.subset_univ _) (fun X hx => hw X (hl hx))).2.1 hA.dim
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,hn] at ht
  contradiction

end

/-- A direct contradiction to three totally isotropic slots in the
extreme high-distance case. -/
theorem incompatible (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)
    (ht : finrank F₃ T = 6) (hr : ∀ Y ∈ T, Y.rank ≤ 2)
    (hz : ∀ X ∈ S, ∀ Y ∈ T, X * Y = 0)
    (hoa : iso a) (hob : iso b) (hoc : iso c) : False := by
  let A := productMap a b S T
  let N := (readout c).range
  have he : PairingData A N := by
    refine ⟨hn,hd,ht,?_,?_,productMap_orth h.formula hz,productMap_sym a b,
      common_dim hn h hp hd hr hoa hob hoc⟩
    · rw [show N = _ from rfl,LinearMap.finrank_range_of_inj h.formula.cycle.cycle.detect,dimM]
    rintro _ ⟨X,rfl⟩
    exact mem_ann.mpr (by rintro _ ⟨Y,rfl⟩;exact hoc.polar _ _)
  obtain ⟨C,hc,hu⟩ := he.four_subspace
  let L := C.map T.subtype
  have hl : finrank F₃ L = 4 := (dim_inj _ _ T.subtype_injective).trans hc
  have hw (Y) (hy : Y ∈ L) (hy0 : Y ≠ 0) :
      (wt b Y = 12 ∨ wt b Y = 18) ∧
        ∀ X ∈ S, 3 ∣ (seen a X ∩ (seen b Y)ᶜ).ncard := by
    obtain ⟨Y,hy,rfl⟩ := hy
    exact two_weights hn h.fst hp hd hoa hob (twelve hn h.cycle hy0 (hr Y Y.property))
      (fun X hx => hu _ hy ⟨X,hx⟩)
  apply no_four hn h.fst hp hd _ (fun Y hy h0 => (hw _ hy h0).1) hl
  intro Y hy he
  exact (hw Y hy (by rintro rfl;simp [wt,seen] at he)).2

theorem no_isotropic (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (hoa : iso a) (hob : iso b) (hoc : iso c) : False := by
  let p : V F₃ := fun _ => 1
  let P := F₃ ∙ p
  have hp : finrank F₃ P = 1 := finrank_span_singleton
    (by intro hp0;exact one_ne_zero (congrFun hp0 0))
  have hq := plane_normal hp
  refine incompatible hn h (pure_rows hp le_rfl) (by rw [rows_dim,hp])
    (T := byCols (normal P)) (by rw [cols_dim,hq]) (fun Y hy => (rank_le_cols hy).trans hq.le)
      ?_ hoa hob hoc
  intro X hx Y hy
  ext i j
  change X i ⬝ᵥ Yᵀ j = 0
  rw [dotProduct_comm]
  exact normal_mem.mp (mem_cols.mp hy j) _ (mem_rows.mp hx i)

def extra (a : I → M F₃) (X : M F₃) : ℕ := wt a X - 15

theorem extra_total (ha : Heavy a 15) (hp : Pure S) :
    3 * ((∑ X : S, extra a X.val) + (3 ^ finrank F₃ S - 1) * 15) =
      2 * 3 ^ finrank F₃ S * (active a S).ncard := by
  rw [← total_weight card3,← nz_sum,Finset.sum_mul,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro X _
  by_cases hx : X = 0
  · subst X;simp [extra,wt,seen]
  have := ha X (hp X X.property fun e => hx (Subtype.ext e))
  rw [ite_eq_left hx,one_mul]
  exact Nat.sub_add_cancel this

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hp : Pure S) (hd : finrank F₃ S = 3)
include hn ha hp hd

theorem extra_six : ∑ X : S, extra a X.val = 6 := by
  have he := extra_total ha hp
  rw [hd,full hn ha hp hd,Set.ncard_univ,Nat.card_eq_fintype_card,hn] at he
  omega

/-- If the weight form does not vanish at X, at least one of the three
translates of each Y by multiples of X has positive excess. The total
excess is only six on all 27 vectors. -/
theorem ruling_iso (hx : X ∈ S) : readout a X ⬝ᵥ readout a X = 0 := by
  by_contra hn'
  let u : S := ⟨X,hx⟩
  let f := fun Y : S => extra a Y.val
  have h0 (Y : S) (hy : f Y = 0) : readout a Y.val ⬝ᵥ readout a Y.val = 0 := by
    by_cases hz : Y.val = 0
    · simp [hz]
    have hh := ha _ (hp _ Y.property hz)
    change wt a Y.val - 15 = 0 at hy
    rw [dot_seen,show wt a Y.val = 15 by omega]
    decide
  have he : (∑ _Y : S, 1 : ℕ) ≤ ∑ Y : S, (f Y + f (Y+u) + f (Y-u)) := by
    apply sum_le_sum
    intro Y _
    by_contra! hsmall
    have h₀ := h0 Y (by omega)
    have h₁ := h0 (Y+u) (by omega)
    have h₂ := h0 (Y-u) (by omega)
    change readout a (Y.val + X) ⬝ᵥ readout a (Y.val + X) = 0 at h₁
    change readout a (Y.val - X) ⬝ᵥ readout a (Y.val - X) = 0 at h₂
    rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,h₀,
      dotProduct_comm (readout a X) (readout a Y.val)] at h₁
    rw [map_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,h₀,
      dotProduct_comm (readout a X) (readout a Y.val)] at h₂
    exact hn' ((show ∀ x y : F₃, 0+x+(x+y) = 0 → 0-x-(x-y) = 0 → y = 0 by decide) _ _ h₁ h₂)
  rw [sum_const,card_univ,Module.card_eq_pow_finrank (K := F₃),card3,hd,smul_eq_mul,
    sum_add_distrib,sum_add_distrib] at he
  have hv : ∑ Y : S, f (Y+u) = ∑ Y : S, f Y := Equiv.sum_comp (Equiv.addRight u) f
  have hw : ∑ Y : S, f (Y-u) = ∑ Y : S, f Y := (Equiv.subRight u).sum_comp f
  rw [hv,hw] at he
  have : ∑ Y : S, f Y = 6 := extra_six hn ha hp hd
  omega

end

/-- The four entries of a two-by-two matrix in row order. -/
abbrev Sq := F₃ × F₃ × F₃ × F₃

def determinant (x : Sq) := x.1 * x.2.2.2 - x.2.1 * x.2.2.1
def entry (p x : Sq) :=
  p.1*x.1 + p.2.1*x.2.1 + p.2.2.1*x.2.2.1 + p.2.2.2*x.2.2.2

section

variable {I : Type} [Fintype I] {F : Sq →ₗ[F₃] (I → F₃)} {r s l h : I → F₃}
    {k : F₃} {x : Sq}

def coeff (F : Sq →ₗ[F₃] (I → F₃)) (i : I) : Sq :=
  (F (1,0,0,0) i,F (0,1,0,0) i,F (0,0,1,0) i,F (0,0,0,1) i)

omit [Fintype I] in
theorem read_entry (F : Sq →ₗ[F₃] (I → F₃)) (i : I) (x : Sq) :
    F x i = entry (coeff F i) x := by
  obtain ⟨a,b,c,d⟩ := x
  have he : ((a,b,c,d) : Sq) = a • ((1,0,0,0) : Sq) + b • ((0,1,0,0) : Sq) +
      c • ((0,0,1,0) : Sq) + d • ((0,0,0,1) : Sq) := by ext <;> simp
  conv_lhs => rw [he]
  simp only [entry,coeff,map_add,map_smul,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

end

/-!
# A cubic inequality for a ternary block

For a word of length 22 and weight w write t = 44 - 3w. This is the sum
of character values, taking 2 at zero and -1 elsewhere. The average of
every product of such characters of linear forms is nonnegative.

On the six-dimensional block, sum t³ + 3t² - 24t - 176 in two ways.
The terms on the diagonal in the square and cube already give the
constant term. At weights 12 through 22 the cubic admits a better bound
on each residue class modulo three. If the weight form on the block
is a nonzero multiple of the determinant on a two-by-two square, these
bounds give a strictly negative sum.
-/

namespace Moment

variable {I : Type} [Fintype I]

/-- Sum of the two nontrivial additive characters of the ternary field. -/
def sign (x : F₃) : ℤ := if x = 0 then 2 else -1

variable {D : Type} [AddCommGroup D] [Fintype D]

theorem sign_mul (x y : F₃) :
    sign x * sign y = sign (x+y) + sign (x-y) := by
  revert x y
  decide

theorem cancels (f : D →+ F₃) {y : D} (hy : f y ≠ 0) : ∑ x, sign (f x) = 0 := by
  have he : (∑ x, sign (f x) * sign (f y)) =
      (∑ x, sign (f (x+y))) + ∑ x, sign (f (x-y)) := by
    simp only [map_add,map_sub,sign_mul,sum_add_distrib]
  rw [← sum_mul,show sign (f y) = -1 from ite_eq_right hy,
    show (∑ x, sign (f (x+y))) = ∑ x, sign (f x) from
      Equiv.sum_comp (Equiv.addRight y) (fun x => sign (f x)),
    show (∑ x, sign (f (x-y))) = ∑ x, sign (f x) from
      Equiv.sum_comp (Equiv.subRight y) (fun x => sign (f x))] at he
  omega

theorem positive (f : D →+ F₃) : 0 ≤ ∑ x, sign (f x) := by
  by_cases h : ∀ x, f x = 0
  · exact sum_nonneg fun x _ => by simp [h,sign]
  obtain ⟨y,hy⟩ := not_forall.mp h
  exact (cancels f hy).ge

theorem positive_two (f g : D →+ F₃) : 0 ≤ ∑ x, sign (f x) * sign (g x) := by
  simp only [sign_mul,sum_add_distrib]
  exact add_nonneg (positive (f+g)) (positive (f-g))

theorem positive_three (f g h : D →+ F₃) :
    0 ≤ ∑ x, sign (f x) * sign (g x) * sign (h x) := by
  simp only [sign_mul (f _) (g _),add_mul,sum_add_distrib]
  exact add_nonneg (positive_two (f+g) h) (positive_two (f-g) h)

def total (F : I → D →+ F₃) (x : D) : ℤ := ∑ i, sign (F i x)

/-- Keep just the terms with repeated index. All other terms have
nonnegative sum over the domain. -/
theorem square_lower (F : I → D →+ F₃) :
    (Fintype.card I : ℤ) * (2 * Fintype.card D) ≤ ∑ x, (total F x)^2 := by
  simp only [total,sq,mul_sum,sum_mul]
  rw [sum_comm]
  have hc : (Fintype.card I : ℤ) * (2 * Fintype.card D) =
      ∑ _i : I, 2 * (Fintype.card D : ℤ) := by simp
  rw [hc]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have he (z : F₃) : sign z * sign z = 2 + sign z := by revert z;decide
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ x, sign (F j x) * sign (F i x))
    (fun j _ => positive_two _ _) (mem_univ i))
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm (Fintype.card D : ℤ)]
  exact le_add_of_nonneg_right (positive _)

theorem cube_lower (F : I → D →+ F₃) :
    (Fintype.card I : ℤ) * (2 * Fintype.card D) ≤ ∑ x, (total F x)^3 := by
  simp only [total,show ∀ z : ℤ, z^3 = z*z*z from fun z => by ring,mul_sum,sum_mul]
  rw [sum_comm]
  have hc : (Fintype.card I : ℤ) * (2 * Fintype.card D) =
      ∑ _i : I, 2 * (Fintype.card D : ℤ) := by simp
  rw [hc]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  have hpos (j : I) : 0 ≤ ∑ x, ∑ k, sign (F k x) * sign (F j x) * sign (F i x) := by
    rw [sum_comm]
    exact sum_nonneg fun k _ => positive_three _ _ _
  refine le_trans ?_ (single_le_sum (fun j _ => hpos j) (mem_univ i))
  rw [sum_comm]
  refine le_trans ?_ (single_le_sum
    (f := fun k => ∑ x, sign (F k x) * sign (F i x) * sign (F i x))
    (fun k _ => positive_three _ _ _) (mem_univ i))
  have he (z : F₃) : sign z * sign z * sign z = 2 + 3 * sign z := by revert z;decide
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have := positive (F i)
  omega

/-- The cubic is bounded using just the weight and its residue class. -/
def cubic (t : ℤ) := t^3 + 3*t^2 - 24*t - 176

theorem at_weight (w : ℕ) (hw : 12 ≤ w) (hc : w ≤ 22) :
    let t : ℤ := 44 - 3*w
    cubic t ≤ -96 - 108 * (if (w : F₃) = 2 then 1 else 0) +
      54 * (if (w : F₃) = 0 then t else 0) := by
  have he : ∀ m : Fin 23, 12 ≤ m.val →
      let t : ℤ := 44 - 3*m.val
      cubic t ≤ -96 - 108 * (if (m.val : F₃) = 2 then 1 else 0) +
        54 * (if (m.val : F₃) = 0 then t else 0) := by decide +kernel
  exact he ⟨w,by omega⟩ hw

omit [Fintype D] in
theorem total_wt (F : I → D →+ F₃) (x : D) (hn : Fintype.card I = 22) :
    total F x = 44 - 3 * ({i | F i x ≠ 0}.ncard : ℤ) := by
  have he (z : F₃) : sign z = 2 - 3 * (if z ≠ 0 then 1 else 0) := by revert z;decide
  rw [← ncardSum,Nat.cast_sum]
  simp only [total,he,sum_sub_distrib,← mul_sum,Set.mem_ofPred_eq,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,sum_const,card_univ,nsmul_eq_mul,hn]
  norm_num

/-- Over 729 words the second and third moments contradict this distribution
of residues. The restricted sum is the sum over words of weight divisible by three. -/
theorem impossible (F : I → D →+ F₃) (q : D → F₃) (hn : Fintype.card I = 22)
    (hd : Fintype.card D = 729)
    (hw : ∀ x : D, x ≠ 0 → 12 ≤ {i | F i x ≠ 0}.ncard)
    (hq : ∀ x : D, ({i | F i x ≠ 0}.ncard : F₃) = q x)
    (hc : (∑ x, if q x = 2 then 1 else 0 : ℤ) = 216)
    (hr : ∀ i, (∑ x, if q x = 0 then sign (F i x) else 0) ≤ 0) : False := by
  have h₀ : q 0 = 0 := by simp [← hq]
  have htotal : ∑ x, total F x = 0 := by
    unfold total
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    by_cases h : ∀ x, F i x = 0
    · have hp : (if q 0 = 0 then sign (F i 0) else 0) ≤
          ∑ x, if q x = 0 then sign (F i x) else 0 :=
        single_le_sum (f := fun x => if q x = 0 then sign (F i x) else 0)
          (fun x _ => by simp [h,sign];split <;> decide) (mem_univ _)
      have := hp.trans (hr i)
      simp [sign,h₀] at this
    obtain ⟨y,hy⟩ := not_forall.mp h
    exact cancels _ hy
  have hres : (∑ x, if q x = 0 then total F x else 0) ≤ 0 := by
    simp only [total,ite_sum_zero]
    rw [sum_comm]
    exact sum_nonpos fun i _ => hr i
  have hbound (x : D) : cubic (total F x) ≤
      -96 - 108 * (if q x = 2 then 1 else 0) +
      54 * (if q x = 0 then total F x else 0) + (if x = 0 then 87480 else 0) := by
    rw [total_wt _ _ hn]
    by_cases h : x = 0
    · subst x
      simp [h₀,cubic]
      decide
    rw [ite_eq_right h,add_zero,← hq]
    apply at_weight _ (hw _ h)
    simpa [Nat.card_eq_fintype_card,hn] using Set.ncard_le_card {i | F i x ≠ 0}
  have hub := sum_le_sum (s := univ) (fun x _ => hbound x)
  simp only [cubic,sum_add_distrib,sum_sub_distrib,← mul_sum,htotal,hc,sum_ite_eq',
    mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,hd] at hub
  have hp := square_lower F
  have hp' := cube_lower F
  rw [hd,hn] at hp hp'
  omega

set_option maxRecDepth 8192 in
theorem num_two : ∀ k : F₃, k ≠ 0 →
    (∑ x : Sq, (if k * determinant x = 2 then 1 else 0 : ℤ)) = 24 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem det_sum : ∀ p : Sq, determinant p ≠ 0 →
    (∑ x : Sq, (if determinant x = 0 then sign (entry p x) else 0)) = -6 := by
  decide +kernel

abbrev Tests := Sq × F₃ × F₃

variable {F : Sq →ₗ[F₃] (I → F₃)} {r s : I → F₃} {k : F₃}

def form (F : Sq →ₗ[F₃] (I → F₃)) (r s : I → F₃) (i : I) : Tests →+ F₃ where
  toFun x := (F x.1 + (x.2.1 • r + x.2.2 • s)) i
  map_zero' := by simp
  map_add' x y := by simp;ring

theorem form_two (hk : k ≠ 0) :
    (∑ x : Tests, if k * determinant x.1 = 2 then 1 else 0 : ℤ) = 216 := by
  rw [Fintype.sum_prod_type]
  change (∑ x : Sq, ∑ _y : F₃ × F₃, if k * determinant x = 2 then 1 else 0 : ℤ) = 216
  rw [sum_comm]
  simp [num_two k hk]

omit [Fintype I] in
theorem cutoff (hk : k ≠ 0) (i : I)
    (hi : r i = 0 ∧ s i = 0 → determinant (coeff F i) ≠ 0) :
    (∑ x : Tests, if k * determinant x.1 = 0 then sign (form F r s i x) else 0) ≤ 0 := by
  rw [Fintype.sum_prod_type]
  by_cases he : r i = 0 ∧ s i = 0
  · simp only [mul_eq_zero,hk,false_or,form,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,he.1,he.2,mul_zero,add_zero,read_entry,
      sum_const,card_univ,nsmul_eq_mul,← mul_sum,det_sum _ (hi he)]
    simp
  refine sum_nonpos fun x _ => ?_
  by_cases h : k * determinant x = 0
  · simp only [h,ite_true,Fintype.sum_prod_type,form,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (show ∀ a b c : F₃, ¬ (b = 0 ∧ c = 0) →
      (∑ u : F₃, ∑ v : F₃, sign (a+(u*b+v*c))) ≤ 0 by decide +kernel) _ _ _ he
  simp [h]

theorem nonsingular
    (hk : k ≠ 0)
    (h : ∀ (x : Sq) (u v : F₃), (F x + (u • r + v • s)) ⬝ᵥ
      (F x + (u • r + v • s)) = k * determinant x)
    {x : Sq} {u v : F₃} (hw : F x + (u • r + v • s) = 0) : x = 0 := by
  have he (y : Sq) : determinant (y + x) = determinant y := by
    apply mul_left_cancel₀ hk
    have hu := h (y+x) u v
    rw [map_add,add_assoc,hw,add_zero] at hu
    simpa [← hu] using h y 0 0
  exact (show ∀ x : Sq, (∀ y : Sq, determinant (y+x) = determinant y) → x = 0
    by decide +kernel) x he

end Moment

variable {I : Type} [Fintype I] {a b c : I → M F₃} {S T : Family F₃}
    {X Y : M F₃} {s t : Set I} {i j : I}

section

variable {p q x y z : V F₃}

def evaluate (a : I → M F₃) (p : V F₃) := (readout a).comp (fan p)

omit [Fintype I] in
theorem evaluate_dy (a : I → M F₃) (p x : V F₃) :
    evaluate a p x = readout a (dy p x) := rfl

omit [Fintype I] in
theorem evaluate_smul (a : I → M F₃) (p q x : V F₃) (r s : F₃) :
    evaluate a (r • p + s • q) x = r • evaluate a p x + s • evaluate a q x := by
  simp only [evaluate_dy,dy,add_vecMulVec,smul_vecMulVec,map_add,map_smul]

section

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
include hn ha

theorem dyad_iso (p x : V F₃) : evaluate a p x ⬝ᵥ evaluate a p x = 0 := by
  by_cases hp : p = 0
  · simp [hp,evaluate_dy,dy]
  have hl := finrank_span_singleton (K := F₃) hp
  exact ruling_iso hn ha (pure_cols hl le_rfl) (by rw [cols_dim,hl])
    (dy_cols (mem_span_singleton_self p) x)

theorem same (p x y : V F₃) : evaluate a p x ⬝ᵥ evaluate a p y = 0 := by
  have he := dyad_iso hn ha p (x+y)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,dyad_iso hn ha,dyad_iso hn ha,
    dotProduct_comm (evaluate a p y),zero_add,add_zero] at he
  exact (show ∀ x : F₃, x+x = 0 → x = 0 by decide) _ he

theorem skew (p q x y : V F₃) :
    evaluate a q x ⬝ᵥ evaluate a p y = -(evaluate a p x ⬝ᵥ evaluate a q y) := by
  have he := same hn ha (p+q) x y
  have hh (u) : evaluate a (p+q) u = evaluate a p u + evaluate a q u := by
    simpa using evaluate_smul a p q u 1 1
  rw [hh,hh,add_dotProduct,dotProduct_add,dotProduct_add,same hn ha,same hn ha,
    zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_right he

theorem skew_self (p q x : V F₃) : evaluate a p x ⬝ᵥ evaluate a q x = 0 := by
  have he := skew hn ha p q x x
  rw [dotProduct_comm (evaluate a q x)] at he
  exact (show ∀ x : F₃, x = -x → x = 0 by decide) _ he

variable (hxy : evaluate a p x ⬝ᵥ evaluate a q y ≠ 0)
include hxy

theorem apart_left : Apart F₃ p q := by
  constructor
  · intro hp;exact hxy (by simp [hp,evaluate_dy,dy])
  intro hq
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hq
  apply hxy
  have he : evaluate a (t • p) y = t • evaluate a p y := by
    simp [evaluate_dy,dy,smul_vecMulVec]
  rw [he,dotProduct_smul,same hn ha,smul_zero]

theorem apart_right : Apart F₃ x y := by
  constructor
  · intro hx;exact hxy (by simp [hx])
  intro hy
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hy
  exact hxy (by rw [map_smul,dotProduct_smul,skew_self hn ha,smul_zero])

omit hn ha hxy in
theorem radical_vector :
    ∃ z : V F₃, z ≠ 0 ∧ evaluate a p x ⬝ᵥ evaluate a q z = 0 ∧
      evaluate a p y ⬝ᵥ evaluate a q z = 0 := by
  let f (u) := (dotProductBilin F₃ F₃ (evaluate a p u)).comp (evaluate a q)
  let g := (f x).prod (f y)
  have he := g.finrank_range_add_finrank_ker
  have ht := g.range.finrank_le
  rw [dimV] at he
  rw [finrank_prod,finrank_self] at ht
  obtain ⟨z,hz,hz'⟩ := nonzero_of_dim (A := g.ker) (by omega)
  exact ⟨z,hz',congrArg Prod.fst (LinearMap.mem_ker.mp hz),
    congrArg Prod.snd (LinearMap.mem_ker.mp hz)⟩

theorem basis_three (hz : z ≠ 0)
    (hx : evaluate a p x ⬝ᵥ evaluate a q z = 0)
    (hy : evaluate a p y ⬝ᵥ evaluate a q z = 0)
    (U : Lines F₃) (h1 : x ∈ U) (h2 : y ∈ U) (h3 : z ∈ U) : U = ⊤ := by
  have ha' := apart_right hn ha hxy
  let P := F₃ ∙ x ⊔ F₃ ∙ y
  have he : z ∉ P := by
    intro hz'
    obtain ⟨r,s,he⟩ := ha'.expand ha'.dim (mem_sup_left (mem_span_singleton_self _))
      (mem_sup_right (mem_span_singleton_self _)) hz'
    rw [he,map_add,map_smul,map_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,
      skew_self hn ha,smul_zero,zero_add,smul_eq_mul] at hx
    have hs := (mul_eq_zero.mp hx).resolve_right hxy
    rw [he,hs,zero_smul,add_zero,map_smul,dotProduct_smul,dotProduct_comm,
      skew hn ha,smul_eq_mul] at hy
    have hr := (mul_eq_zero.mp hy).resolve_right (neg_ne_zero.mpr hxy)
    exact hz (by rw [he,hr,hs,zero_smul,zero_smul,add_zero])
  have hl : P ⊔ F₃ ∙ z ≤ U := sup_le
    (sup_le ((span_singleton_le_iff_mem _ _).mpr h1)
      ((span_singleton_le_iff_mem _ _).mpr h2)) ((span_singleton_le_iff_mem _ _).mpr h3)
  have hd := finrank_mono hl
  rw [dim_extend he,show finrank F₃ P = 2 from ha'.dim] at hd
  exact eq_top_of_finrank_eq (le_antisymm U.finrank_le (by rw [dimV];exact hd))

end

def squareWords (a : I → M F₃) (p q x y : V F₃) : Sq →ₗ[F₃] (I → F₃) where
  toFun w := w.1 • evaluate a p x + w.2.1 • evaluate a q x +
    w.2.2.1 • evaluate a p y + w.2.2.2 • evaluate a q y
  map_add' u v := by
    funext i
    simp
    ring
  map_smul' t v := by
    funext i
    simp
    ring

def leftVec (x y z : V F₃) (w : Sq) (r : F₃) :=
  w.1 • x + w.2.2.1 • y + r • z

def rightVec (x y z : V F₃) (w : Sq) (s : F₃) :=
  w.2.1 • x + w.2.2.2 • y + s • z

omit [Fintype I] in
theorem square_comp (a : I → M F₃) (p q x y z : V F₃) (w : Sq) (r s : F₃) :
    squareWords a p q x y w + (r • evaluate a p z + s • evaluate a q z) =
      evaluate a p (leftVec x y z w r) + evaluate a q (rightVec x y z w s) := by
  simp [squareWords,leftVec,rightVec]
  abel

omit [Fintype I] in
theorem coeff_squareWords (a : I → M F₃) (p q x y : V F₃) (i : I) :
    coeff (squareWords a p q x y) i =
      (evaluate a p x i,evaluate a q x i,evaluate a p y i,evaluate a q y i) := by
  simp [squareWords,coeff]

set_option synthInstance.maxSize 4096 in
theorem det_failure : ∀ a b c d : F₃, a*d - b*c = 0 →
    ∃ r s : F₃, (r ≠ 0 ∨ s ≠ 0) ∧ r*a+s*b = 0 ∧ r*c+s*d = 0 := by decide

omit [Fintype I] in
theorem linear_nonzero (hap : Apart F₃ p q) {r s : F₃} (hne : r ≠ 0 ∨ s ≠ 0) :
    r • p + s • q ≠ 0 := by
  intro he
  obtain ⟨hr,hs⟩ := hap.cancel _ _ he
  exact hne.elim (fun h => h hr) (fun h => h hs)

variable (hn : Fintype.card I = 22) (ha : Heavy a 15)
    (hxy : evaluate a p x ⬝ᵥ evaluate a q y ≠ 0)
    (hz : z ≠ 0)
    (hx : evaluate a p x ⬝ᵥ evaluate a q z = 0)
    (hy : evaluate a p y ⬝ᵥ evaluate a q z = 0)

section

include hn ha

theorem eval_active (hp : p ≠ 0) (i : I) : ∃ w, evaluate a p w i ≠ 0 := by
  have he := finrank_span_singleton (K := F₃) hp
  have hh := full hn ha (pure_cols he le_rfl) (by rw [cols_dim,he])
  obtain ⟨X,hX,hi⟩ := (show i ∈ active a (byCols (F₃ ∙ p)) by rw [hh];trivial)
  rw [← fan_image] at hX
  obtain ⟨w,rfl⟩ := hX
  exact ⟨w,hi⟩

include hxy hz hx hy in
theorem special_regular (i : I) (hi : evaluate a p z i = 0 ∧ evaluate a q z i = 0) :
    determinant (coeff (squareWords a p q x y) i) ≠ 0 := by
  rw [coeff_squareWords]
  intro he
  obtain ⟨r,s,hrs,h₁,h₂⟩ := det_failure (evaluate a p x i) (evaluate a q x i)
    (evaluate a p y i) (evaluate a q y i) he
  let v := r • p + s • q
  let U := ((LinearMap.proj i : (I → F₃) →ₗ[F₃] F₃).comp (evaluate a v)).ker
  have hv (w : V F₃) : w ∈ U ↔ r * evaluate a p w i + s * evaluate a q w i = 0 := by
    change evaluate a (r • p + s • q) w i = 0 ↔ _
    rw [evaluate_smul];rfl
  have ht := basis_three hn ha hxy hz hx hy U ((hv _).mpr h₁) ((hv _).mpr h₂)
    ((hv _).mpr (by rw [hi.1,hi.2,mul_zero,mul_zero,zero_add]))
  obtain ⟨w,hw⟩ := eval_active hn ha (linear_nonzero (apart_left hn ha hxy) hrs) i
  exact hw (show w ∈ U by rw [ht];trivial)

end

include hn ha hx hy in
theorem mixed (u : Sq) (r s : F₃) :
    evaluate a p (leftVec x y z u r) ⬝ᵥ evaluate a q (rightVec x y z u s) =
      (evaluate a p x ⬝ᵥ evaluate a q y) * determinant u := by
  have hx' : evaluate a p z ⬝ᵥ evaluate a q x = 0 := by
    rw [dotProduct_comm,skew hn ha,hx,neg_zero]
  have hy' : evaluate a p z ⬝ᵥ evaluate a q y = 0 := by
    rw [dotProduct_comm,skew hn ha,hy,neg_zero]
  have hyx : evaluate a p y ⬝ᵥ evaluate a q x = -(evaluate a p x ⬝ᵥ evaluate a q y) := by
    rw [dotProduct_comm,skew hn ha]
  simp only [leftVec,rightVec,determinant,map_add,map_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hx,hy,hx',hy',hyx,skew_self hn ha]
  ring

include hn ha hx hy in
theorem square_form (u : Sq) (r s : F₃) :
    let w := squareWords a p q x y u + (r • evaluate a p z + s • evaluate a q z)
    w ⬝ᵥ w = 2 * (evaluate a p x ⬝ᵥ evaluate a q y) * determinant u := by
  dsimp only
  rw [square_comp,add_dotProduct,dotProduct_add,dotProduct_add,dyad_iso hn ha,dyad_iso hn ha,
    dotProduct_comm (evaluate a q _),mixed hn ha hx hy]
  ring

theorem all_cross_zero (hn : Fintype.card I = 22) (h : MinBound a b c 15)
    (p q x y : V F₃) : evaluate a p x ⬝ᵥ evaluate a q y = 0 := by
  by_contra hxy
  obtain ⟨z,hz,hx,hy⟩ := radical_vector (a := a) (p := p) (q := q) (x := x) (y := y)
  let F := squareWords a p q x y
  let r := evaluate a p z
  let s := evaluate a q z
  let k := 2 * (evaluate a p x ⬝ᵥ evaluate a q y)
  have hk : k ≠ 0 := mul_ne_zero (show (2 : F₃) ≠ 0 by decide) hxy
  have hm := square_form hn h.fst hx hy
  refine Moment.impossible (Moment.form F r s) (fun u => k * determinant u.1) hn
    (by simp [Moment.Tests,Sq]) ?_ ?_ (Moment.form_two hk)
    (fun i => Moment.cutoff hk i (special_regular hn h.fst hxy hz hx hy i))
  · rintro ⟨w,u,v⟩ hne
    let X := dy p (leftVec x y z w u) + dy q (rightVec x y z w v)
    have he : F w + (u • r + v • s) = readout a X := by
      unfold F r s
      rw [square_comp,evaluate_dy,evaluate_dy,← map_add]
    have hap := apart_left hn h.fst hxy
    have hX : X ≠ 0 := by
      intro hzero
      rw [hzero,map_zero] at he
      have hw : w = 0 := Moment.nonsingular hk hm he
      subst w
      have huu : u ≠ 0 ∨ v ≠ 0 := by
        by_contra! hsmall
        exact hne (by simp [hsmall.1,hsmall.2])
      apply dy_ne (linear_nonzero hap huu) hz
      simpa [X,leftVec,rightVec,dy,add_vecMulVec,smul_vecMulVec,vecMulVec_smul] using hzero
    have hc : X ∈ byCols (F₃ ∙ p ⊔ F₃ ∙ q) :=
      add_mem (dy_cols (mem_sup_left (mem_span_singleton_self _)) _)
        (dy_cols (mem_sup_right (mem_span_singleton_self _)) _)
    change 12 ≤ {i | (F w + (u • r + v • s)) i ≠ 0}.ncard
    rw [he]
    exact twelve hn h hX ((rank_le_cols hc).trans hap.dim.le)
  · rintro ⟨w,u,v⟩
    exact (dot_wt _).symm.trans (hm w u v)

theorem isotropic (hn : Fintype.card I = 22) (h : MinBound a b c 15) : iso a := by
  intro X
  have he : X = ∑ i, dy (Pi.single i 1) (X i) := by
    ext i j;simp [dy,Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [he,map_sum,sum_dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  rw [dotProduct_sum]
  exact sum_eq_zero fun j _ => all_cross_zero hn h _ _ _ _

theorem no_fifteen (hn : Fintype.card I = 22) (h : MinBound a b c 15) : False :=
  no_isotropic hn h (isotropic hn h) (isotropic hn h.cycle) (isotropic hn h.cycle.cycle)

end

section

variable {d : ℕ} {P : Lines F₃}

omit [Fintype I] in
theorem collision {J V : Type} [Fintype J] [Fintype V] [AddCommGroup V] [Module F₃ V]
    [FiniteDimensional F₃ V] (hd : finrank F₃ V = 3) (hn : 14 ≤ Fintype.card J)
    (g : J → Dual F₃ V) (hg : ∀ i, ∃ v, g i v ≠ 0) :
    ∃ i j : J, i ≠ j ∧ ∀ v, g i v = 0 ↔ g j v = 0 := by
  let f (z : J × F₃ˣ) : Dual F₃ V := (z.2 : F₃) • g z.1
  have hn' : ¬Function.Injective f := by
    intro hi
    let : Finite (Dual F₃ V) := Finite.of_injective (fun g : Dual F₃ V => (g : V → F₃))
      (fun _ _ h => DFunLike.ext' h)
    have hc := Nat.card_le_card_of_injective f hi
    rw [Nat.card_prod,Module.natCard_eq_pow_finrank (K := F₃) (V := Dual F₃ V),
      Subspace.dual_finrank_eq,hd,Nat.card_eq_fintype_card (α := F₃),card3,
      Nat.card_eq_fintype_card (α := F₃ˣ),Fintype.card_units,card3,Nat.card_eq_fintype_card] at hc
    omega
  unfold Function.Injective at hn'
  push Not at hn'
  obtain ⟨⟨i,s⟩,⟨j,t⟩,he,hij⟩ := hn'
  have hu (v : V) : (s : F₃) * g i v = (t : F₃) * g j v := DFunLike.congr_fun he v
  refine ⟨i,j,?_,fun v => ?_⟩
  · rintro rfl
    obtain ⟨v,hv⟩ := hg i
    exact hij (by rw [Units.ext (mul_right_cancel₀ hv (hu v))])
  rw [← mul_eq_zero_iff_left s.ne_zero,hu,mul_eq_zero_iff_left t.ne_zero]

theorem cut_twice (hi : i ∈ active a S) (hj : j ∈ active a S) (hij : i ≠ j)
    (hj' : j ∉ active a (cut a S i)) :
    (active a (cut a S i)).ncard + 2 ≤ (active a S).ncard := by
  have hl : active a (cut a S i) ⊆ (active a S \ {i}) \ {j} := by
    intro k hk
    exact ⟨⟨active_mono a (show cut a S i ≤ S from inf_le_left) hk,
      fun e => cut_ne (show i ∈ active a (cut a S i) from e ▸ hk)⟩,fun e => hj' (e ▸ hk)⟩
  have := delete_size hi
  have := delete_size (show j ∈ active a S \ {i} from ⟨hj,Ne.symm hij⟩)
  have := Set.ncard_mono hl
  omega

/-- Repeated projective evaluations on any active support larger than the
ternary projective plane. Use both signs for the pigeonhole argument. -/
theorem repeated (hd : finrank F₃ S = 3) (hn : 14 ≤ (active a S).ncard) :
    ∃ i ∈ active a S, ∃ j ∈ active a S, i ≠ j ∧ j ∉ active a (cut a S i) := by
  let g (i : active a S) := (pairing (a i.val)).domRestrict S
  have hg (i : active a S) : ∃ v, g i v ≠ 0 := by
    obtain ⟨X,hx,hxi⟩ := i.property
    exact ⟨⟨X,hx⟩,hxi⟩
  obtain ⟨i,j,hij,he⟩ := collision hd (by rwa [Set.fintypeCard_eq_ncard]) g hg
  refine ⟨i,i.property,j,j.property,fun h => hij (Subtype.ext h),?_⟩
  rintro ⟨X,hx,hj⟩
  exact hj ((he ⟨X,hx.1⟩).mp hx.2)

theorem high_ruling (ha : Heavy a d) (hp : Pure S) (hd : finrank F₃ S = 3)
    (h : 10 ≤ d) :
    4*d + 6 ≤ 3 * (active a S).ncard := by
  have := (ha.counts card3 hp (Set.Subset.refl _)).2.2 hd
  obtain ⟨i,hi,j,hj,hij,hj'⟩ := repeated (a := a) hd (by omega)
  have := cut_twice hi hj hij hj'
  have := cut_exact hi
  have hu : Pure (cut a S i) := fun X hx => hp X hx.1
  have := (ha.counts card3 hu (.refl _)).2.1 (by omega)
  omega

theorem high_plane (ha : Heavy a d) (hp : finrank F₃ P = 2)
    (hs : hull a s ≤ byCols P) (h : 10 ≤ d) : 4*d + 6 ≤ 3 * sᶜ.ncard := by
  have he := high_ruling ha (pure_rows (normal_line hp) le_rfl)
    (by rw [rows_dim,normal_line hp]) h
  have ht := (active_mono a (show byRows (normal P) ≤ perp (hull a s) by
      rw [← perp_cols];exact perp_anti hs)).trans (perp_scope a s)
  exact he.trans (Nat.mul_le_mul_left _ (Set.ncard_mono ht))

theorem high_plane' (ha : Heavy a d) (hp : finrank F₃ P = 2)
    (hs : hull a s ≤ byRows P) (h : 10 ≤ d) : 4*d + 6 ≤ 3 * sᶜ.ncard := by
  apply high_plane ha.flip hp _ h
  rw [turn_hull]
  exact flip_subset hs

theorem high_side (ha : Heavy a d) (hp : finrank F₃ P = 2)
    (hs : byCols P ≤ hull a s) (h : 10 ≤ d) :
    width a s = 6 → 4*d + 6 ≤ 3 * sᶜ.ncard := by
  intro hw
  have he := Submodule.eq_of_le_of_finrank_eq hs (by rw [cols_dim,hp];exact hw.symm)
  exact high_plane ha hp he.ge h

theorem high_side' (ha : Heavy a d) (hp : finrank F₃ P = 2)
    (hs : byRows P ≤ hull a s) (h : 10 ≤ d) :
    width a s = 6 → 4*d + 6 ≤ 3 * sᶜ.ncard := by
  intro hw
  have he := Submodule.eq_of_le_of_finrank_eq hs (by rw [rows_dim,hp];exact hw.symm)
  exact high_plane' ha hp he.ge h

end

section

variable (hn : Fintype.card I ≤ 22) (h : MinBound a b c 11)
include hn h

theorem at_ten (hx : X ≠ 0) (hr : X.rank ≤ 2) : 10 ≤ wt a X := by
  by_cases hr' : X.rank = 1
  · exact (by decide : 10 ≤ 11).trans (h.fst X hr')
  have hp := rank_nonzero hx
  have he : X.rank = 2 := by omega
  have hc := h.formula.gives (Set.Subset.refl (seen a X))
  have hb := (rPart_dim X).trans he
  have hd := (cPart_dim X).trans he
  have := h.snd.plane' card3 hb hc.right_space
  have := h.trd.plane card3 hd hc.left_space
  have := high_side' h.snd hb hc.right_space (by decide)
  have := high_side h.trd hd hc.left_space (by decide)
  have hf := h.formula.factor_rank X
  have := h.formula.weight X
  have := ncard_parts (seen a X)
  unfold wt at *
  omega

theorem at_eleven_side (hx : X.rank = 1) :
    8 ≤ width b (seen a X) ∧ (13 ≤ wt a X → 9 ≤ width b (seen a X)) := by
  let S := perp (hull b (seen a X))
  have hl := (h.formula.gives (Set.Subset.refl (seen a X))).right_space
  have hs : S ≤ byCols (normal (rPart X)) := perp_hull_le_cols hl
  have hm (Y) (hy : Y ∈ S) (hy' : Y ≠ 0) : 10 ≤ wt b Y :=
    at_ten hn h.cycle hy' ((rank_le_cols (hs hy)).trans (plane_normal ((rPart_dim X).trans hx)).le)
  have he : width b (seen a X) + finrank F₃ S = 9 := dim_perp_hull _ _
  have := ncard_parts (seen a X)
  have := h.fst X hx
  have ht := perp_scope b (seen a X)
  have hu : finrank F₃ S ≤ 1 := by
    by_contra! hbig
    obtain ⟨Y,hy,Z,hz,hA⟩ := some_pair hbig
    have hh := sup_le ((span_singleton_le_iff_mem _ _).mpr hy)
      ((span_singleton_le_iff_mem _ _).mpr hz)
    have := (counts card3 ((active_mono _ hh).trans ht) (fun U hu => hm U (hh hu))).2.1 hA.dim
    unfold wt at *;omega
  have := (counts card3 ht hm).1
  change finrank F₃ S = 1 → _ at this
  unfold wt at *
  omega

theorem fifteen : Heavy a 15 := by
  intro X hx
  have ht := at_eleven_side hn h.flip (X := Xᵀ) (by rwa [rank_transpose])
  rw [seen_transpose,flip_width,wt_transpose] at ht
  have := at_eleven_side hn h hx
  have := h.formula.factor_rank X
  omega

theorem no_eleven : False := by
  have hf : MinBound a b c 15 :=
    ⟨h.formula,fifteen hn h,fifteen hn h.cycle,fifteen hn h.cycle.cycle⟩
  have := hf.fst.max card3
  exact no_fifteen (by omega) hf

end

/- A projective ray in a ternary space contains two nonzero vectors. -/
omit [Fintype I] in
theorem ray_count (S : Family F₃) (h : finrank F₃ T ≤ 1) :
    ∑ X : S, (if X ≠ 0 ∧ X.val ∈ T then 1 else 0 : ℕ) ≤ 2 := by
  have he : ∑ X : S, ((if X ≠ 0 ∧ X.val ∈ T then 1 else 0 : ℕ) +
      (if X = 0 then 1 else 0 : ℕ)) = ∑ X : S, (if X.val ∈ T then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro X _
    by_cases h : X = 0 <;> simp [h]
  rw [sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (mem_univ _)] at he
  have := sub_size card3 S T
  have : 3 ^ finrank F₃ T ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) h
  omega

end

end Lemmata.MatmulRank23.Ternary.High
