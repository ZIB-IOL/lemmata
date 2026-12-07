module

public import Lemmata.ThreeSpaceColorBounds.LocalMarker
public import Lemmata.ThreeSpaceColoring.Fifteen
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-! # Repeating a shell inside the stationary color model -/
@[expose] public section
namespace Lemmata.ThreeSpaceColorBounds.LocalTransfer
open Lemmata.ThreeSpaceColoring.Transfer.OAI
open HN3 PlaneFiveColor.Spectral PlaneFiveColor.InvariantMean EuclideanFiveColor MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

abbrev Physical := Lemmata.ThreeSpaceColoring.Space
abbrev coordinates := Lemmata.ThreeSpaceColoring.horizontalCoordinates

def location (a : V) : Physical := coordinates.symm (emb a)

theorem located_sq (a b : V) : dist (location a) (location b)^2 = HN3.sq (a-b) := by
  rw [← usq_emb_sub,Lemmata.ThreeSpaceColoring.coordinate_distance_sq]
  simp only [location,← show coordinates = Lemmata.ThreeSpaceColoring.horizontalCoordinates from rfl,
    LinearEquiv.apply_symm_apply]
  rfl

theorem location_add (a b : V) : location (a+b) = location a + location b := by simp [location,emb_add]

theorem location_sub (a b : V) : location (a-b) = location a - location b := by
  have h := location_add (a-b) b
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

theorem rotated_distance (b : K) (u v : V) : dist (location (rmap b u)) (location (rmap b v)) =
    dist (location u) (location v) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [located_sq,located_sq,sq_rmap_sub]

/-- A uniformly separated family of algebraic centers with bounded covering radius. -/
private theorem separated_centers : ∃ N : Set V,
    N.Pairwise (fun a b => (6:ℝ) < dist (location a) (location b)) ∧
    ∀ x, ∃ a ∈ N, dist (location x) (location a) ≤ 6 := by
  let S := {N : Set V | N.Pairwise (fun a b => (6:ℝ)<dist (location a) (location b))}
  obtain ⟨N,hN⟩ := zorn_subset S (fun c sub chain => ⟨⋃₀ c,
    (pairwise_sUnion chain.directedOn).mpr (fun u hu => sub hu),fun _ h => subset_sUnion_of_mem h⟩)
  refine ⟨N,hN.1,fun x => ?_⟩
  by_contra! h
  have ins : insert x N ∈ S := by
    have hh : N.Pairwise (fun a b => (6:ℝ) < dist (location a) (location b)) := hN.1
    exact hh.insert (fun y hy _ => ⟨h y hy,by simpa only [dist_comm] using h y hy⟩)
  have hx := hN.2 ins (subset_insert x N) (mem_insert x N)
  have hh := h x hx
  rw [dist_self] at hh
  linarith

def shellDomain (ε : ℝ) : Set Physical := {z | |‖z‖-1| < ε}

def firstFive (i : Fin 5) : Fin 20 := finSumFinEquiv (Sum.inl (β := Fin 15) i)
def permitted : Finset (Fin 20) := Finset.univ.image firstFive

/-- A state contains a whole shell of permitted labels at a center in a fixed ball. -/
def HasShell {k : ℕ} (s : Finset (Fin k)) (r : ℝ) (η : HN3.Space k) : Prop :=
  ∃ p ∈ closedBall (0:Physical) 6, ∀ a : V, |dist (location a) p-1| < r → η.val a ∈ s

private theorem closed_shell_event {k : ℕ} (s : Finset (Fin k)) (r : ℝ) : IsClosed {η | HasShell s r η} := by
  let B := closedBall (0:Physical) 6
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let C : Set (HN3.Space k × B) := {w | ∀ a : V, |dist (location a) w.2.val-1| < r → w.1.val a ∈ s}
  have hc : IsClosed C := by
    simp only [C,ofPred_forall,imp_iff_not_or,ofPred_or]
    apply isClosed_iInter
    intro a
    apply IsClosed.union
    · exact (isOpen_lt (((continuous_const.dist (continuous_subtype_val.comp continuous_snd)).sub continuous_const).abs)
        continuous_const).isClosed_compl
    · exact (isClosed_discrete (s : Set (Fin k))).preimage ((continuous_apply a).comp
        (continuous_subtype_val.comp continuous_fst))
  have eq : {η | HasShell s r η} = Prod.fst '' C := by
    ext η
    constructor
    · rintro ⟨p,hp,ha⟩; exact ⟨(η,⟨p,hp⟩),ha,rfl⟩
    · rintro ⟨⟨ω,p⟩,hp,rfl⟩; exact ⟨p,p.property,hp⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace C hc

/-- A closed condition holding throughout the translation and rotation orbit
has full measure in the stationary law used by the transfer. -/
theorem stationary_closed {k : ℕ} (ω : HN3.Space k) {F : Set (HN3.Space k)} (hf : IsClosed F)
    (orbit : ∀ (a : V) (b : K), rotate k b (trans k a ω) ∈ F) : ∀ᵐ η ∂measure k ω, η ∈ F := by
  let : TopologicalSpace.MetrizableSpace (HN3.Space k) := inferInstanceAs
    (TopologicalSpace.MetrizableSpace ({η : V → Fin k | HN3.Proper k η} : Set (V → Fin k)))
  let := TopologicalSpace.metrizableSpaceMetric (HN3.Space k)
  let f : C(HN3.Space k,ℝ) := ⟨fun η => infDist η F,continuous_infDist_pt F⟩
  have h0 (a : TV) (b : Rot) : f (ro k b (tr k a ω)) = 0 := infDist_zero_of_mem (orbit _ _)
  have hi (b : Rot) : StationaryMean.inner (tr k) (ro k) ω f b = 0 := by ext a; exact h0 a b
  have ho : StationaryMean.outer (tr k) (ro k) ω f = 0 := by
    ext b
    change mean (StationaryMean.inner (tr k) (ro k) ω f b) = 0
    rw [hi]; exact mean_const 0
  have int : ∫ η, f η ∂measure k ω = 0 := by
    rw [HN3.measure,StationaryMean.integral,StationaryMean.average,ho]
    exact mean_const 0
  have he := (integral_eq_zero_iff_of_nonneg (μ := measure k ω) (f := f) (fun _ => infDist_nonneg)
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))).mp int
  exact he.mono fun η h => (hf.mem_iff_infDist_zero ⟨_,orbit 0 1⟩).mpr h

/-- Repeat the given shell coloring at separated algebraic centers and complete
it with fifteen fresh ambient labels. The stationary model retains a shell. -/
theorem model_of_shell {ε : ℝ} (hε : 0 < ε) (c : shellDomain ε → Fin 5)
    (hc : Lemmata.ThreeSpaceColoring.Proper c) :
    ∃ (r : ℝ) (ω : HN3.Space 20), 0 < r ∧ ∀ᵐ η ∂measure 20 ω, HasShell permitted r η := by
  let r := min ε 1
  have hr : 0<r := lt_min hε zero_lt_one
  obtain ⟨N,apart,net⟩ := separated_centers
  obtain ⟨d,properD⟩ := Lemmata.ThreeSpaceColoring.ordinary_fifteen
  let near (a q : V) := |dist (location a) (location q)-1| < r
  let active (a : V) := ∃ q ∈ N, near a q
  have allowed {a q : V} (h : near a q) : location a-location q ∈ shellDomain ε := by
    change |‖location a-location q‖-1|<ε
    rw [← dist_eq_norm]
    exact h.trans_le (min_le_left ..)
  let label (a : V) : Fin 5 ⊕ Fin 15 := if h : active a then
    Sum.inl (c ⟨location a-location h.choose,allowed h.choose_spec.2⟩) else Sum.inr (d (location a))
  let ω : HN3.Space 20 := ⟨fun a => finSumFinEquiv (label a), by
    intro a b hab he
    have du : dist (location a) (location b)=1 := by
      have H := (located_sq a b).trans hab
      nlinarith [show 0≤dist (location a) (location b) from dist_nonneg]
    have he := finSumFinEquiv.injective he
    dsimp only [label] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · have eq : ha.choose = hb.choose := by
        by_contra hn
        have sep := apart ha.choose_spec.1 hb.choose_spec.1 hn
        have tri := dist_triangle4 (location ha.choose) (location a) (location b) (location hb.choose)
        have h₁ := (abs_lt.mp (ha.choose_spec.2 : near a _)).2
        have h₂ := (abs_lt.mp (hb.choose_spec.2 : near b _)).2
        linarith [show r≤1 from min_le_right .., dist_comm (location ha.choose) (location a),
          dist_comm (location hb.choose) (location b)]
      apply hc _ _ _ (Sum.inl.inj he)
      change dist (location a-location ha.choose) (location b-location hb.choose)=1
      rwa [eq,dist_sub_right]
    · contradiction
    · contradiction
    · exact properD _ _ du (Sum.inr.inj he)⟩
  have good (a q : V) (hq : q ∈ N) (hd : near a q) : ω.val a ∈ permitted := by
    have h : active a := ⟨q,hq,hd⟩
    refine Finset.mem_image.mpr ⟨c ⟨location a-location h.choose,allowed h.choose_spec.2⟩,Finset.mem_univ _,?_⟩
    simp only [ω,label,dite_eq_left h,firstFive]
  refine ⟨r,ω,hr,stationary_closed ω (closed_shell_event permitted r) (fun t b => ?_)⟩
  obtain ⟨q,hq,hd⟩ := net t
  let p := rmap b⁻¹ (q-t)
  have eq : rmap b p = q-t := by simp [p,rmap_mul,rmap_one]
  have iso (a : V) : dist (location a) (location p) = dist (location (rmap b a+t)) (location q) := by
    rw [← rotated_distance b a p,eq,location_sub,location_add,dist_eq_norm,dist_eq_norm]
    congr 1; abel
  refine ⟨location p,?_,fun a ha => good _ q hq (by simpa only [near,← iso a] using ha)⟩
  have zero : location (0:V)=0 := by simp [location,emb]
  have Z := iso 0
  rw [rmap_zero,zero_add,zero,dist_zero_left] at Z
  simpa [mem_closedBall_zero_iff,Z] using hd

end
end Lemmata.ThreeSpaceColorBounds.LocalTransfer
