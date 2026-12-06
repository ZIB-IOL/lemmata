module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace Lemmata.FWSharpRates
open Set Filter Topology

/-- Shooting for a continuous skew product on a strip. The longitudinal space may be
noncompact. Both horizontal faces cross outward, in either fixed orientation. -/
theorem strip_orbit {X : Type*} [TopologicalSpace X] {l r : ℝ} (h : l < r)
    (R : X × Icc l r → X) (P : X × Icc l r → ℝ) (hR : Continuous R) (hP : Continuous P)
    (faces :
      (∀ x, r ≤ P (x, ⟨l, left_mem_Icc.mpr h.le⟩) ∧
             P (x, ⟨r, right_mem_Icc.mpr h.le⟩) ≤ l) ∨
      (∀ x, P (x, ⟨l, left_mem_Icc.mpr h.le⟩) ≤ l ∧
             r ≤ P (x, ⟨r, right_mem_Icc.mpr h.le⟩))) (x₀ : X) :
    ∃ u : ℕ → X, ∃ y : ℕ → Icc l r, u 0 = x₀ ∧
      ∀ t, u (t+1) = R (u t,y t) ∧ (y (t+1) : ℝ) = P (u t,y t) := by
  classical
  let J := Icc l r
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let L : J := ⟨l,left_mem_Icc.mpr h.le⟩
  let H : J := ⟨r,right_mem_Icc.mpr h.le⟩
  let step (z : X × J) : X × J := (R z, projIcc l r h.le (P z))
  have cs : Continuous step := hR.prodMk (continuous_projIcc.comp hP)
  let s : ℕ → J → X × J := fun n y => step^[n] (x₀,y)
  have sz (z : J) : s 0 z = (x₀,z) := rfl
  have ss (n : ℕ) (z : J) : s (n+1) z = step (s n z) := Function.iterate_succ_apply' ..
  have sc (n : ℕ) : Continuous (s n) :=
    (cs.iterate n).comp (continuous_const.prodMk continuous_id)
  have ends : ((∀ x : X, (step (x,L)).2 = H) ∧ (∀ x : X, (step (x,H)).2 = L)) ∨
              ((∀ x : X, (step (x,L)).2 = L) ∧ (∀ x : X, (step (x,H)).2 = H)) := by
    rcases faces with hf | hf
    · exact Or.inl ⟨fun x => projIcc_of_right_le h.le (hf x).1,
                    fun x => projIcc_of_le_left h.le (hf x).2⟩
    · exact Or.inr ⟨fun x => projIcc_of_le_left h.le (hf x).1,
                    fun x => projIcc_of_right_le h.le (hf x).2⟩
  have advance (z : X × J) (hz : z.2 = L ∨ z.2 = H) :
      (step z).2 = L ∨ (step z).2 = H := by
    obtain ⟨x,b⟩ := z
    rcases hz with rfl | rfl <;> rcases ends with ⟨e,f⟩ | ⟨e,f⟩ <;> aesop
  have pair (n : ℕ) :
      ((s n L).2 = L ∧ (s n H).2 = H) ∨ ((s n L).2 = H ∧ (s n H).2 = L) := by
    induction n with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ n ih =>
      rw [ss,ss]
      generalize s n L = z at *
      generalize s n H = w at *
      obtain ⟨x,b⟩ := z
      obtain ⟨v,c⟩ := w
      rcases ih with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases ends with ⟨e,f⟩ | ⟨e,f⟩ <;> aesop
  let good (n : ℕ) : Set J := ⋂ i : Fin n, (P ∘ s i.val) ⁻¹' Icc l r
  have closed (n : ℕ) : IsClosed (good n) :=
    isClosed_iInter fun i => isClosed_Icc.preimage (hP.comp (sc i.val))
  have nesting (n : ℕ) : good (n+1) ⊆ good n := by
    intro z hz
    exact mem_iInter.mpr fun i => mem_iInter.mp hz ⟨i.val,by omega⟩
  have nonempty (n : ℕ) : (good n).Nonempty := by
    let g (z : J) : ℝ := (s n z).2
    have cg : Continuous g := continuous_subtype_val.comp (continuous_snd.comp (sc n))
    have both : l ∈ range g ∧ r ∈ range g := by
      rcases pair n with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨⟨L,congrArg Subtype.val a⟩,⟨H,congrArg Subtype.val b⟩⟩
      · exact ⟨⟨H,congrArg Subtype.val b⟩,⟨L,congrArg Subtype.val a⟩⟩
    obtain ⟨z,hz⟩ := (isPreconnected_range cg).Icc_subset both.1 both.2
      (show (l+r)/2 ∈ Icc l r from ⟨by linarith,by linarith⟩)
    refine ⟨z, mem_iInter.mpr fun i => ?_⟩
    change P (s i.val z) ∈ Icc l r
    by_contra hn
    have bd : (s (i.val+1) z).2 = L ∨ (s (i.val+1) z).2 = H := by
      rw [ss]
      rcases lt_or_ge (P (s i.val z)) l with hl | hl
      · exact Or.inl (projIcc_of_le_left h.le hl.le)
      · exact Or.inr (projIcc_of_right_le h.le (not_le.mp (fun hr => hn ⟨hl,hr⟩)).le)
    have persist (k : ℕ) : (s (i.val+1+k) z).2 = L ∨ (s (i.val+1+k) z).2 = H := by
      induction k with
      | zero => exact bd
      | succ k ih => exact (ss (i.val+1+k) z) ▸ advance _ ih
    have atEnd := persist (n-(i.val+1))
    rw [show i.val+1+(n-(i.val+1)) = n by omega] at atEnd
    change ((s n z).2 : ℝ) = (l+r)/2 at hz
    rcases atEnd with he | he <;> rw [he] at hz
    · change l = _ at hz
      linarith
    · change r = _ at hz
      linarith
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed good
    nesting nonempty (closed 0).isCompact closed
  refine ⟨fun n => (s n z).1,fun n => (s n z).2,rfl,fun n => ?_⟩
  dsimp only
  rw [ss]
  have hn : P (s n z) ∈ Icc l r := mem_iInter.mp (mem_iInter.mp hz (n+1)) ⟨n,by omega⟩
  exact ⟨rfl,congrArg Subtype.val (projIcc_of_mem h.le hn)⟩

/-- Backward expansion forces every bounded perturbed forward orbit to track the fixed point. -/
theorem tends_of_expansion {e b : ℕ → ℝ} {M lam : ℝ}
    (hlam : 1 < lam) (he : ∀ n, 0 ≤ e n) (hM : ∀ n, e n ≤ M)
    (hb : Tendsto b atTop (𝓝 0)) (hstep : ∀ n, lam * e n ≤ e (n+1) + b n) :
    Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d := (lam-1)*ε/2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds hd))
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (he n)]
  by_contra! bad
  have grow (k : ℕ) : ε + k*d ≤ e (n+k) := by
    induction k with
    | zero => simpa using bad
    | succ k ih =>
      have hge : ε ≤ e (n+k) := by
        have hnon : 0 ≤ (k:ℝ)*d := by positivity
        linarith
      have := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hlam.le)
      have hs := hstep (n+k)
      have hb' := hN (n+k) (by omega)
      rw [← Nat.add_assoc]
      push_cast
      dsimp [d] at *
      nlinarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((M-ε)/d)
  have hkd := (div_lt_iff₀ hd).mp hk
  linarith [grow k,hM (n+k)]

end Lemmata.FWSharpRates
