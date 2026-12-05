module

public import Lemmata.ThreeSpaceNine.AngularStates
public import Lemmata.ThreeSpaceNine.ArcCoordinates

@[expose] public section

namespace Lemmata.ThreeSpaceNine

open ThreeSpaceColoring Real Set MeasureTheory MeasureTheory.Measure Filter

/-- Order the two diagonals on opposite sides of the fifth-color state. -/
private def rankState (i : Fin 3) : Fin 3 := ![0,2,1] i

private def ordered (up : Bool) (i j : Fin 3) : Prop :=
  if up then rankState i < rankState j else rankState j < rankState i

private instance (up : Bool) (i j : Fin 3) : Decidable (ordered up i j) := by
  cases up
  · exact inferInstanceAs (Decidable (rankState j < rankState i))
  · exact inferInstanceAs (Decidable (rankState i < rankState j))

private def steps (D : AngularStates) (up : Bool) : Set AngularCircle :=
  {t | ∃ i j, ordered up i j ∧ t ∈ D.support i ∧
    t+(neighborAngle:AngularCircle) ∈ D.support j}

private theorem closed_steps (D : AngularStates) (up : Bool) : IsClosed (steps D up) := by
  unfold steps
  simp only [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  by_cases h : ordered up i j
  · simp only [h,true_and]
    exact (D.closedSupport i).inter ((D.closedSupport j).preimage (continuous_id.add continuous_const))
  · simp [h]

private theorem mixed_order : ∀ i j k l : Fin 3,
    ordered true i j → ordered false k l →
    ((0 ∈ ([i,k] : List _) ∧ 1 ∈ ([i,k] : List _)) ∨
     (0 ∈ ([j,l] : List _) ∧ 1 ∈ ([j,l] : List _)) ∨
     (0 ∈ ([i,k] : List _) ∧ 0 ∈ ([j,l] : List _)) ∨
     (1 ∈ ([i,k] : List _) ∧ 1 ∈ ([j,l] : List _))) := by
  intro i j k l
  simp only [ordered,ite_true,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false]
  revert i j k l
  decide +kernel

private theorem typical_step (D : AngularStates) : ∀ᵐ t ∂angleLaw, ∃ up : Bool, t ∈ steps D up ∧ ordered up (D.state t) (D.state (t+(neighborAngle:AngularCircle))) := by
  have hs := D.ownSupport
  have H : ∀ i j : Fin 3, i ≠ j → ∃ up : Bool, ordered up i j := by decide
  filter_upwards [hs,(eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr hs,D.proper] with t h₁ h₂ h₃
  obtain ⟨up,hu⟩ := H _ _ h₃
  exact ⟨up,⟨D.state t,D.state (t+(neighborAngle:AngularCircle)),hu,h₁,h₂⟩,hu⟩

private theorem step_cover (D : AngularStates) : ∀ t, t ∈ steps D true ∪ steps D false := by
  intro t
  by_contra h
  have hc := (closed_steps D true).union (closed_steps D false)
  have hm := hc.isOpen_compl.measure_pos angleLaw ⟨t,h⟩
  apply hm.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [typical_step D] with u ⟨b,hb,_⟩ hbad
  cases b
  · exact hbad (.inr hb)
  · exact hbad (.inl hb)

private theorem no_mixed_step (D : AngularStates) (t : AngularCircle)
    (h₁ : ¬ (t ∈ D.support 0 ∧ t ∈ D.support 1))
    (h₂ : ¬ (t+(neighborAngle:AngularCircle) ∈ D.support 0 ∧ t+(neighborAngle:AngularCircle) ∈ D.support 1))
    (hstep : ∀ d, t ∈ D.support (diagonalState d) → t+(neighborAngle:AngularCircle) ∉ D.support (diagonalState d))
    (hr : t ∈ steps D true) (hs : t ∈ steps D false) : False := by
  obtain ⟨i,j,hij,hi,hj⟩ := hr
  obtain ⟨k,l,hkl,hk,hl⟩ := hs
  have H₁ (u : Fin 3) (hu : u ∈ [i,k]) : t ∈ D.support u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  have H₂ (u : Fin 3) (hu : u ∈ [j,l]) : t+(neighborAngle:AngularCircle) ∈ D.support u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> assumption
  rcases mixed_order i j k l hij hkl with h | h | h | h
  · exact h₁ ⟨H₁ _ h.1,H₁ _ h.2⟩
  · exact h₂ ⟨H₂ _ h.1,H₂ _ h.2⟩
  · exact hstep false (H₁ _ h.1) (H₂ _ h.2)
  · exact hstep true (H₁ _ h.1) (H₂ _ h.2)

private theorem single_order (D : AngularStates) (O : Set AngularCircle)
    (hopen : IsOpen O) (hc : IsPreconnected O) (dis : ∀ t ∈ O, t ∈ steps D true → t ∈ steps D false → False) :
    ∃ up, ∀ᵐ t ∂angleLaw, t ∈ O → ordered up (D.state t) (D.state (t+(neighborAngle:AngularCircle))) := by
  have cov := step_cover D
  have typ := typical_step D
  have united : O ⊆ (O ∩ (steps D false)ᶜ) ∪ (O ∩ (steps D true)ᶜ) := by
    intro t ht
    by_cases h : t ∈ steps D false
    · exact .inr ⟨ht,fun h' => dis t ht h' h⟩
    · exact .inl ⟨ht,h⟩
  have hd : Disjoint (O ∩ (steps D false)ᶜ) (O ∩ (steps D true)ᶜ) := by
    apply disjoint_left.mpr
    intro t h₁ h₂
    exact (cov t).elim h₂.2 h₁.2
  have fixed : ∃ up : Bool, ∀ t ∈ O, t ∉ steps D (!up) := by
    rcases hc.subset_or_subset (hopen.inter (closed_steps D false).isOpen_compl)
      (hopen.inter (closed_steps D true).isOpen_compl) hd united with h | h
    · exact ⟨true,fun t ht => (h ht).2⟩
    · exact ⟨false,fun t ht => (h ht).2⟩
  obtain ⟨up,hfix⟩ := fixed
  refine ⟨up,?_⟩
  filter_upwards [typ] with t ⟨b,hb,ho⟩ ht
  cases up <;> cases b <;> first | exact ho | exact (hfix t ht hb).elim

private theorem three_steps_in_arc (p : AngularCircle) {t : AngularCircle}
    (hw : t ∈ angularArc p 0 neighborAngle) :
    let O := angularArc p 0 (2*π-neighborAngle)
    let f (z : AngularCircle) := z+(neighborAngle:AngularCircle)
    t ∈ O ∧ f t ∈ O ∧ f (f t) ∈ O := by
  let θ := neighborAngle
  obtain ⟨x,hx,rfl⟩ := hw
  have ht := neighborAngle_bounds.1
  have ht' := neighborAngle_bounds.2
  have H (y : ℝ) (hy : y ∈ Ioo (0:ℝ) (2*π-neighborAngle)) :
      p+(y:AngularCircle) ∈ angularArc p 0 (2*π-neighborAngle) := ⟨y,hy,rfl⟩
  have eq (y : ℝ) : p+(y:AngularCircle)+(neighborAngle:AngularCircle) = p+((y+neighborAngle:ℝ):AngularCircle) := by
    rw [add_assoc,AddCircle.coe_add]
  dsimp only
  rw [eq,eq]
  exact ⟨H x ⟨hx.1,by linarith [hx.2]⟩,H _ ⟨by linarith [hx.1],by linarith [hx.2]⟩,
    H _ ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

private theorem three_typical (p : AngularCircle) (P : AngularCircle → Prop) (h : ∀ᵐ t ∂angleLaw, P t) :
    ∃ t ∈ angularArc p 0 neighborAngle, P t ∧ P (t+(neighborAngle:AngularCircle)) ∧
      P (t+(neighborAngle:AngularCircle)+(neighborAngle:AngularCircle)) := by
  let f (z : AngularCircle) := z+(neighborAngle:AngularCircle)
  have shift (R : AngularCircle → Prop) (hr : ∀ᵐ t ∂angleLaw, R t) : ∀ᵐ t ∂angleLaw, R (f t) :=
    (eventually_add_right_iff angleLaw (neighborAngle:AngularCircle)).mpr hr
  let Q (t : AngularCircle) := P t ∧ P (f t) ∧ P (f (f t))
  have hs : ∀ᵐ t ∂angleLaw, Q t := h.and ((shift P h).and (shift (fun t => P (f t)) (shift P h)))
  have pos := neighborAngle_bounds.1
  have hx : neighborAngle/2 ∈ Ioo (0:ℝ) neighborAngle := ⟨by linarith only [pos],by linarith only [pos]⟩
  have hw : (angularArc p 0 neighborAngle).Nonempty := ⟨_,Set.mem_image_of_mem _ hx⟩
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (p := Q)
    ((isOpen_angularArc p 0 neighborAngle).measure_pos angleLaw hw).ne' (ae_restrict_of_ae hs)

private theorem no_long_order (D : AngularStates) (p : AngularCircle) (up : Bool)
    (inc : ∀ᵐ t ∂angleLaw, t ∈ angularArc p 0 (2*π-neighborAngle) →
      ordered up (D.state t) (D.state (t+(neighborAngle:AngularCircle)))) : False := by
  let f (t : AngularCircle) := t+(neighborAngle:AngularCircle)
  let O := angularArc p 0 (2*π-neighborAngle)
  obtain ⟨t,ht,h₀,h₁,h₂⟩ := three_typical p (fun t => t ∈ O → ordered up (D.state t) (D.state (f t))) inc
  obtain ⟨h₀',h₁',h₂'⟩ := three_steps_in_arc p ht
  have impossible : ∀ (up : Bool) (a b c d : Fin 3), ordered up a b → ordered up b c → ¬ordered up c d := by decide
  exact impossible up (D.state t) (D.state (f t)) (D.state (f (f t))) (D.state (f (f (f t))))
    (h₀ h₀') (h₁ h₁') (h₂ h₂')

/-- With at most one contact of the two diagonals, some diagonal support
meets its own unit-step translate. Away from the contact and its predecessor
the order of successive states is locally constant. Three consecutive steps
in a single order would require four distinct ranks. -/
theorem AngularStates.exists_diagonal_step (D : AngularStates) (p : AngularCircle)
    (hcontact : ∀ t, t ∈ D.support 0 → t ∈ D.support 1 → t = p) :
    ∃ (t : AngularCircle) (d : Bool), t ∈ D.support (diagonalState d) ∧
      t+(neighborAngle:AngularCircle) ∈ D.support (diagonalState d) := by
  by_contra hneg
  have hstep (t) (d : Bool) (ht : t ∈ D.support (diagonalState d)) (hs : t+(neighborAngle:AngularCircle) ∈ D.support (diagonalState d)) : False := hneg ⟨t,d,ht,hs⟩
  let θ := neighborAngle
  let f (t : AngularCircle) := t+(θ:AngularCircle)
  let O := angularArc p 0 (2*π-θ)
  have ht : 0 < θ := neighborAngle_bounds.1
  have ht' : 2*θ < π := neighborAngle_bounds.2
  have away (t) (ho : t ∈ O) : t ≠ p ∧ f t ≠ p := by
    obtain ⟨x,hx,rfl⟩ := ho
    refine ⟨add_angle_ne_self _ ⟨hx.1,by linarith [hx.2]⟩,?_⟩
    change p+(x:AngularCircle)+(θ:AngularCircle) ≠ p
    rw [add_assoc,← AddCircle.coe_add]
    exact add_angle_ne_self _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨up,hu⟩ := single_order D O (isOpen_angularArc p 0 (2*π-θ)) (preconnected_angularArc p 0 (2*π-θ)) (fun t ho =>
    no_mixed_step D t (fun h => (away t ho).1 (hcontact t h.1 h.2))
      (fun h => (away t ho).2 (hcontact (f t) h.1 h.2)) (hstep t))
  exact no_long_order D p up hu

end Lemmata.ThreeSpaceNine
