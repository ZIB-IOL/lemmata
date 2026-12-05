module

public import Lemmata.AprileFacetHitting.Incidence
public import Lemmata.PlanarSteinerXC.Polyhedral
public import Lemmata.ZeroOnePSD.Main

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical
open AffineMap ExtendedFormulations

variable {J E : Type*} [Fintype J] [AddCommGroup E] [Module ℝ E]

/-- The generator indices at which an affine slack vanishes. -/
noncomputable def zeroRow (p : J → E) (f : E →ᵃ[ℝ] ℝ) : Finset J :=
  Finset.univ.filter fun j => f (p j) = 0

/-- A face of a finite hull, recorded by the generators on its supporting hyperplane. -/
def Supports (p : J → E) (R : Finset J) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, (∀ j, 0 ≤ f (p j)) ∧ R = zeroRow p f

/-- A facet is a maximal proper exposed row. Convex hulls of finite point sets have
only exposed faces, and each of these faces is spanned by its generators. -/
def FacetRow (p : J → E) (R : Finset J) : Prop :=
  Supports p R ∧ R ≠ Finset.univ ∧
    ∀ U, Supports p U → U ≠ Finset.univ → R ⊆ U → U ⊆ R

/-- A positive-dimensional finite hull has a facet missing any prescribed vertex.
Starting with a maximal zero set missing the point, rotate the supporting plane
by the minimum slack ratio. The argument applies even to redundant generators. -/
theorem missing_facet (p : J → E) (v : J) : ∃ R, FacetRow p R ∧ v ∉ R := by
  classical
  let cand := Finset.univ.filter fun R : Finset J => Supports p R ∧ v ∉ R
  have hem : (∅ : Finset J) ∈ cand := by
    simp only [cand,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨AffineMap.const ℝ E 1,by simp,by simp [zeroRow]⟩,by simp⟩
  obtain ⟨R,hr,hm⟩ := Finset.exists_max_image cand Finset.card ⟨∅,hem⟩
  have hR : Supports p R ∧ v ∉ R := (Finset.mem_filter.mp hr).2
  refine ⟨R,⟨hR.1,fun h => hR.2 (h ▸ Finset.mem_univ _),?_⟩,hR.2⟩
  intro U hU hprop hsub
  by_cases hv : v ∈ U
  · obtain ⟨f,hf,ef⟩ := hR.1
    obtain ⟨g,hg,eg⟩ := hU
    have rf (j : J) : j ∈ R ↔ f (p j) = 0 := by simp [ef,zeroRow]
    have ug (j : J) : j ∈ U ↔ g (p j) = 0 := by simp [eg,zeroRow]
    let B := Finset.univ.filter fun j => 0 < g (p j)
    have hb : B.Nonempty := by
      by_contra! he
      apply hprop
      apply Finset.eq_univ_of_forall
      intro j
      apply (ug j).2
      by_contra hn
      have hj : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne (hg j) (Ne.symm hn)⟩
      simp [he] at hj
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image B (fun j => f (p j)/g (p j)) hb
    let t := f (p k)/g (p k)
    let a := f - t • g
    have aval (j : J) : a (p j) = f (p j) - t*g (p j) := rfl
    have hkpos := (Finset.mem_filter.mp hk).2
    have hnn (j : J) : 0 ≤ a (p j) := by
      rw [aval]
      by_cases hj : 0 < g (p j)
      · exact sub_nonneg.mpr ((le_div_iff₀ hj).mp
          (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)))
      · have hg0 := le_antisymm (le_of_not_gt hj) (hg j)
        simpa [hg0] using hf j
    let A := zeroRow p a
    have ar (j : J) : j ∈ A ↔ a (p j) = 0 := by simp [A,zeroRow]
    have hRA : R ⊆ A := by
      intro j hj
      apply (ar j).2
      rw [aval,(rf j).1 hj,(ug j).1 (hsub hj)]
      ring
    have hvA : v ∉ A := by
      intro h
      have e := (ar v).1 h
      rw [aval,(ug v).1 hv,mul_zero,sub_zero] at e
      exact hR.2 ((rf v).2 e)
    have hkA : k ∈ A := by
      apply (ar k).2
      rw [aval,sub_eq_zero]
      exact (div_mul_cancel₀ _ hkpos.ne').symm
    have hstrict : R ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨hRA,fun he => hkpos.ne' ((ug k).1 (hsub (he ▸ hkA)))⟩
    exact False.elim ((Finset.card_lt_card hstrict).not_ge
      (hm A (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨a,hnn,rfl⟩,hvA⟩⟩)))
  · have hcard := hm U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU,hv⟩)
    exact (Finset.eq_of_subset_of_card_le hsub hcard).ge

def pyramidPoints (p : J → E) : Option J → E × ℝ
  | none => (0,1)
  | some j => (p j,0)

/-- Hitting by generator indices in the actual affine facet rows of the pyramid. -/
def PyramidHits (p : J → E) (C : Finset (Option J)) : Prop :=
  ∀ R, FacetRow (pyramidPoints p) R → ∃ j ∈ C, j ∈ R

/-- The apex together with any base generator hits all facets. Every hitting set
contains at least two indices, even if redundant generators are allowed. -/
theorem pyramid_two (p : J → E) (j : J) :
    PyramidHits p {none,some j} ∧ ∀ C, PyramidHits p C → 2 ≤ C.card := by
  classical
  constructor
  · intro R hR
    by_cases h : none ∈ R
    · exact ⟨none,by simp,h⟩
    let B := (Finset.univ : Finset (Option J)).erase none
    have hb : Supports (pyramidPoints p) B := by
      refine ⟨(LinearMap.snd ℝ E ℝ).toAffineMap,?_,?_⟩
      · intro x; cases x <;> simp [pyramidPoints]
      · ext x
        simp only [B,zeroRow,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_filter,true_and]
        cases x <;> simp [pyramidPoints]
    have hproper : B ≠ Finset.univ := by
      intro he
      have : none ∈ B := he ▸ Finset.mem_univ _
      simp [B] at this
    have hs : R ⊆ B := fun x hx => Finset.mem_erase.mpr
      ⟨fun e => h (e ▸ hx),Finset.mem_univ _⟩
    exact ⟨some j,by simp,hR.2.2 B hb hproper hs (by simp [B])⟩
  · intro C hc
    obtain ⟨R,hR,-⟩ := missing_facet (pyramidPoints p) none
    obtain ⟨v,hvc,-⟩ := hc R hR
    obtain ⟨U,hU,hvU⟩ := missing_facet (pyramidPoints p) v
    obtain ⟨w,hwc,hwU⟩ := hc U hU
    exact Finset.one_lt_card.mpr ⟨v,hvc,w,hwc,fun he => hvU (he ▸ hwU)⟩

omit [Fintype J] in
/-- Restriction to height zero and projection recover exactly the base hull. -/
theorem pyramid_xc (p : J → E) :
    xc (convexHull ℝ (Set.range p)) ≤ xc (convexHull ℝ (Set.range (pyramidPoints p))) := by
  let h := LinearMap.snd ℝ E ℝ
  let π := (LinearMap.fst ℝ E ℝ).toAffineMap
  have he (j : Option J) : 0 ≤ h (pyramidPoints p j) := by
    cases j <;> simp [pyramidPoints,h]
  have mono := xc_face_projection (convexHull ℝ (Set.range (pyramidPoints p))) h.toAffineMap π
  rw [show {x | h.toAffineMap x = 0} = {x | h x = 0} by rfl,
    PlanarSteinerXC.convexHull_inter_hyperplane_of_ge h 0 (by rintro _ ⟨j,rfl⟩; exact he j),
    π.image_convexHull] at mono
  have him : π '' (Set.range (pyramidPoints p) ∩ {x | h x = 0}) = Set.range p := by
    ext x
    constructor
    · rintro ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      cases j with
      | none => simp [h,pyramidPoints] at hj
      | some j => exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨⟨some j,rfl⟩,rfl⟩,rfl⟩
  rwa [him] at mono

/-- A geometric 0/1 pyramid with exact hitting number two and exponential LP extension
complexity. The numerical bound comes from the archive's counting theorem. -/
theorem hard_pyramids (n : ℕ) (hn : 1 ≤ n) (hn' : 64*n < 2^n) :
    ∃ (J : Type) (_ : Fintype J) (p : J → Fin n → ℝ) (j : J),
      Function.Injective p ∧ (∀ v i, p v i = 0 ∨ p v i = 1) ∧
      PyramidHits p {none,some j} ∧ (∀ C, PyramidHits p C → 2 ≤ C.card) ∧
      ∀ r : ℕ, 64*n*r^4 < 2^n →
        (r : ℕ∞) ≤ xc (convexHull ℝ (Set.range (pyramidPoints p))) := by
  classical
  obtain ⟨X,h01,hbig⟩ := ZeroOnePSD.zeroOne_polytopes_linear n hn
  have hnon : X.Nonempty := by
    by_contra! he
    have hsmall := xc_convexHull (fun j : Fin 0 => (j.elim0 : Fin n → ℝ))
    have hr := hbig 1 (by simpa using hn')
    simp [he] at hr
    have hz : xc (∅ : Set (Fin n → ℝ)) = 0 := by simpa using hsmall
    simp [hz] at hr
  let enc : X → Fin n → Bool := fun x i => decide (x.val i = 1)
  have inj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    funext i
    have eqi := congrFun hab i
    rcases h01 a a.2 i with ha | ha <;> rcases h01 b b.2 i with hb | hb <;> simp_all [enc]
  let : Fintype X := Fintype.ofInjective enc inj
  obtain ⟨x,hx⟩ := hnon
  let p : X → Fin n → ℝ := Subtype.val
  obtain ⟨hh,hl⟩ := pyramid_two p ⟨x,hx⟩
  refine ⟨X,inferInstance,p,⟨x,hx⟩,Subtype.val_injective,fun v i => h01 v v.2 i,hh,hl,?_⟩
  intro r hr
  have h := (pyramid_xc p)
  rw [show Set.range p = X from Subtype.range_coe] at h
  exact (hbig r hr).trans h

end Lemmata.AprileFacetHitting
