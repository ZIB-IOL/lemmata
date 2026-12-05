module

public import Lemmata.ThreeSpaceNine.PairWindows

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Metric Filter Asymptotics
open scoped ENNReal NNReal Topology

/-- A point and its translate can be compared through any intermediate
point. A uniform lower bound on the measure of intermediates controls
the measure of the starting set by the two pair interactions. -/
private theorem two_leg_measure {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {H : Set (X × X)} (hH : MeasurableSet H)
    (Q : Set X) (c : ℝ≥0∞) (hc : ∀ᵐ x ∂μ.restrict Q,
      c ≤ μ {y | (x,y) ∈ H ∨ (T x,y) ∈ H}) : c * μ Q ≤ 2*(μ.prod μ) H := by
  let L := Prod.map T (id : X → X)
  let S := H ∪ L ⁻¹' H
  have hL : MeasurePreserving L (μ.prod μ) (μ.prod μ) := hT.prod (MeasurePreserving.id μ)
  have hS : MeasurableSet S := hH.union (hL.measurable hH)
  calc
    _ = ∫⁻ _ in Q, c ∂μ := (setLIntegral_const ..).symm
    _ ≤ ∫⁻ x in Q, μ (Prod.mk x ⁻¹' S) ∂μ := lintegral_mono_ae hc
    _ ≤ ∫⁻ x, μ (Prod.mk x ⁻¹' S) ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (μ.prod μ) S := (Measure.prod_apply hS).symm
    _ ≤ (μ.prod μ) H+(μ.prod μ) (L ⁻¹' H) := measure_union_le ..
    _ = _ := by rw [hL.measure_preimage hH.nullMeasurableSet,two_mul]

/-- Radial translation in slope coordinates. -/
def radialShift (h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1,x.2+h)

theorem radialShift_law (h : ℝ) : MeasurePreserving (radialShift h) volume volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_add_right volume h)

def jumpSet (A : Set (ℝ × ℝ)) (F : Set ℝ) (D : Set (ℝ × ℝ)) (h : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ D ∧ x.1 ∈ F ∧ ¬ (x ∈ A ↔ radialShift h x ∈ A)}

theorem measurableSet_jumpSet {A K : Set (ℝ × ℝ)} {F : Set ℝ} (hA : MeasurableSet A)
    (hF : MeasurableSet F) (hK : MeasurableSet K) (h : ℝ) : MeasurableSet (jumpSet A F K h) := by
  apply hK.inter
  apply (measurable_fst hF).inter
  exact (hA.iff ((radialShift_law h).measurable hA)).compl

def eitherPair {X : Type*} [PseudoMetricSpace X] (A C D : Set X) (r : ℝ) : Set (X × X) :=
  pairWindow A C D r ∪ pairWindow C A D r

private theorem covers_intermediate {X : Type*} [PseudoMetricSpace X] {A C D : Set X} {x x' y : X}
    (hx : x ∈ D) (hx' : x' ∈ D) (hy : y ∈ D) (hb : x ∈ A ∨ x ∈ C)
    (hb' : x' ∈ A ∨ x' ∈ C) (hyb : y ∈ A ∨ y ∈ C) (hdiff : ¬ (x ∈ A ↔ x' ∈ A))
    {r : ℝ} (hd : dist x y < r) (hd' : dist x' y < r) :
    (x,y) ∈ eitherPair A C D r ∨ (x',y) ∈ eitherPair A C D r := by
  rcases hyb with hya | hyc
  · rcases hb with ha | hc
    · exact Or.inr (Or.inr ⟨⟨⟨hx',hb'.resolve_left (fun h => hdiff (iff_of_true ha h))⟩,hy,hya⟩,hd'⟩)
    · exact Or.inl (Or.inr ⟨⟨⟨hx,hc⟩,hy,hya⟩,hd⟩)
  · by_cases ha : x ∈ A
    · exact Or.inl (Or.inl ⟨⟨⟨hx,ha⟩,hy,hyc⟩,hd⟩)
    · have ha' : x' ∈ A := by by_contra hn; exact hdiff (iff_of_false ha hn)
      exact Or.inr (Or.inl ⟨⟨⟨hx',ha'⟩,hy,hyc⟩,hd'⟩)

theorem radialShift_dist (h : ℝ) (x : ℝ × ℝ) : dist (radialShift h x) x = |h| := by
  simp [radialShift,Prod.dist_eq]

/-- In a binary family of rays, a radial jump costs a cross-label
interaction. Slopes in F must have at least h measure of eligible nearby
slopes at the scale under consideration. -/
theorem radial_jump_bound {A C D K : Set (ℝ × ℝ)} {E F : Set ℝ} {h : ℝ} (hh : 0 < h)
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hmK : MeasurableSet K) (hmF : MeasurableSet F) (hF : F ⊆ E) (hdens : ∀ s ∈ F, ENNReal.ofReal h ≤ volume (E ∩ closedBall s h))
    (hbuf : ∀ x ∈ K, closedBall x h ⊆ D)
    (hbin : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ D → x.1 ∈ E → x ∈ A ∨ x ∈ C) :
    ENNReal.ofReal (h^2)*volume (jumpSet A F K h) ≤
      2*(volume.prod volume) (eitherPair A C D (3*h)) := by
  let H := eitherPair A C D (3*h)
  have hH : MeasurableSet H := (measurableSet_pairWindow hA hC hD _).union (measurableSet_pairWindow hC hA hD _)
  let Q := jumpSet A F K h
  apply two_leg_measure (radialShift_law h) hH
  have hQ : MeasurableSet Q := measurableSet_jumpSet hA hmF hmK h
  filter_upwards [ae_restrict_mem (μ := volume) hQ,ae_restrict_of_ae hbin,
    ae_restrict_of_ae ((radialShift_law h).quasiMeasurePreserving.ae hbin)] with x hx hxbin hx'bin
  let M := (E ∩ closedBall x.1 h) ×ˢ closedBall x.2 h
  have hlower : ENNReal.ofReal (h^2) ≤ (volume : Measure (ℝ × ℝ)) M := by
    change _ ≤ ((volume : Measure ℝ).prod volume) _
    rw [Measure.prod_prod,Real.volume_closedBall,ENNReal.ofReal_pow hh.le,pow_two]
    exact mul_le_mul' (hdens _ hx.2.1) (ENNReal.ofReal_le_ofReal (by linarith))
  refine hlower.trans (measure_mono_ae ?_)
  filter_upwards [hbin] with y hy hym
  have hxy : dist x y ≤ h := by
    rw [dist_comm,Prod.dist_eq]
    exact max_le hym.1.2 hym.2
  have hxD := hbuf x hx.1 (mem_closedBall_self hh.le)
  have hxx : dist (radialShift h x) x ≤ h := (radialShift_dist h x).trans_le (abs_of_pos hh).le
  have hx'D := hbuf x hx.1 hxx
  have hyD := hbuf x hx.1 (by rwa [mem_closedBall,dist_comm])
  exact covers_intermediate hxD hx'D hyD (hxbin hxD (hF hx.2.1)) (hx'bin hx'D (hF hx.2.1))
    (hy hyD hym.1.1) hx.2.2 (by linarith) (by linarith [dist_triangle (radialShift h x) x y])

/-- A jump over n mesh steps forces a jump on one of those steps. The
intermediate translates must stay in the buffered region. -/
theorem telescope_radial_jumps {A K B : Set (ℝ × ℝ)} {F : Set ℝ}
    (hA : MeasurableSet A) (hF : MeasurableSet F) (hK : MeasurableSet K)
    (n : ℕ) (h : ℝ) (hc : ∀ x ∈ B, ∀ k : Fin n, radialShift ((k:ℕ)*h) x ∈ K) :
    volume (jumpSet A F B (n*h)) ≤ n*volume (jumpSet A F K h) := by
  classical
  let S := jumpSet A F K h
  let J (k : Fin n) := radialShift ((k:ℕ)*h) ⁻¹' S
  have he (k : ℕ) (x : ℝ × ℝ) : radialShift h (radialShift (k*h) x) = radialShift ((k+1:ℕ)*h) x := by
    ext <;> simp [radialShift,add_mul,add_assoc]
  have hsub : jumpSet A F B (n*h) ⊆ ⋃ k, J k := by
    intro x hx
    by_contra hn
    have H (k) : k ≤ n → (x ∈ A ↔ radialShift (k*h) x ∈ A) := by
      induction k with
      | zero => simp [radialShift]
      | succ k ih =>
        intro hk
        let l : Fin n := ⟨k,by omega⟩
        have hno : radialShift (k*h) x ∉ S := fun hy => hn (mem_iUnion.mpr ⟨l,hy⟩)
        have hstep : radialShift (k*h) x ∈ A ↔ radialShift h (radialShift (k*h) x) ∈ A := by
          by_contra hdiff
          exact hno ⟨hc x hx.1 l,hx.2.1,hdiff⟩
        exact (he k x) ▸ (ih (by omega)).trans hstep
    exact hx.2.2 (H n le_rfl)
  have hJ (k : Fin n) : volume (J k) = volume S :=
    (radialShift_law _).measure_preimage (measurableSet_jumpSet hA hF hK h).nullMeasurableSet
  exact (measure_mono hsub).trans ((measure_iUnion_fintype_le volume J).trans_eq (by simp [hJ,nsmul_eq_mul,S]))

end Lemmata.ThreeSpaceNine
