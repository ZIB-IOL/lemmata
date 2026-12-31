module

public import Lemmata.RollingBallRegret.Known.Payoff
public import Lemmata.RollingBallRegret.Known.Law
public import Mathlib.Tactic

/-! Average over the finite frame law and the independent learner seed.
Only promised bodies appear in the prefix feasibility events. -/

@[expose] public section
namespace Lemmata.RollingBallRegret.Known
open Minimax MeasureTheory Real Finset
open scoped Classical RealInnerProductSpace
variable {k Q T m : ℕ} {D r L : ℝ}

theorem Setup.average {kind : PublicSet} (P : Setup k D r kind) (hQ : 0 < Q) (hL : 0 ≤ L) (fits : (T-1)*m < k*k)
    (large : 100*√k*(Fintype.card (Tests T m k):ℝ) ≤ Q*P.η^2)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (A : RandomStrategy S (dimension k Q) m) (feasible : Feasible μ A T D L r) :
    (Fintype.card (Labels k Q):ℝ)*((L/√(1+P.ε^2))*T*(P.ε*(P.a/2)-r*P.ε^2/2)) ≤
      ∑ F : Labels k Q, expected μ A (P.game F hL m T (k*k)) := by
  let E (F : Labels k Q) := P.game F hL m T (k*k)
  have ok : ∀ᵐ s ∂μ, ∀ (F : Labels k Q) (t : Fin T) (cut : ℕ),
      (P.game F hL m T cut).play (A.policy s) t ∈ (P.body F cut).carrier :=
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun t => ae_all_iff.mpr fun cut =>
      feasible (P.game F hL m T cut) (P.geometry F cut).1 t t.isLt
  have path : ∀ᵐ s ∂μ, (Fintype.card (Labels k Q):ℝ)*
      ((L/√(1+P.ε^2))*T*(P.ε*(P.a/2)-r*P.ε^2/2)) ≤ ∑ F, (E F).regret (A.policy s) := by
    filter_upwards [ok] with s fs
    let bad (F : Labels k Q) : ℝ :=
      if ProbesSmall (P.normal L (A.policy s)) P.η T F then 0 else 1
    exact frame_sum E P.comparator P.mem_comparator (A.policy s) bad P.a_pos.le
      (by positivity) P.pos.le (γ := 55/100) (w := P.w) le_rfl
      (div_mul_cancel₀ _ (by have := P.hk; positivity))
      (P.few (A.policy s) L hQ fits large)
      (fun F t => P.round_payoff F (A.policy s) hL t t.isLt fits (fs F t))
  have hi := fun F => feasible.integrable (E F) (P.geometry F _).1
  have he := integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun F _ => hi F)) path
  rw [integral_finsetSum _ (fun F _ => hi F)] at he
  simpa only [expected, E, integral_const, probReal_univ, one_smul] using he

theorem oracle_witness (kind : PublicSet) (T m : ℕ) (hL : 0 < L) (hr : 0 < r)
    (hd : 2*r < D) :
    ∃ (k Q : ℕ) (P : Setup k D r kind), 0 < Q ∧ (T-1)*m < k*k ∧
      ∀ (S : Type) (ms : MeasurableSpace S) (μ : @Measure S ms) [IsProbabilityMeasure μ]
        (A : @RandomStrategy S ms (dimension k Q) m), Feasible μ A T D L r →
        (Fintype.card (Labels k Q):ℝ) * hardnessBound D L r T m ≤
          ∑ F : Labels k Q, expected μ A (P.game F hL.le m T (k*k)) := by
  obtain ⟨k,hk,fits,scale⟩ := block_choice T m hd.le
  let s := hardnessScale D r T m
  have hs : 0 < s := by unfold s hardnessScale; positivity [sub_pos.mpr hd]
  let P : Setup k D r kind := ⟨hk,hd,hr.le,min 1 (s/r),lt_min zero_lt_one (by positivity),min_le_left ..⟩
  obtain ⟨Q,hQ,large⟩ := dimension_choice T m k _ P.eta_pos
  refine ⟨k,Q,P,hQ,fits,?_⟩
  intro S ms μ prob A cert
  apply le_trans _ (P.average hQ hL.le fits large μ A cert)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have opt := optimize_tilt hs.le hr
  change min s (s^2/r)/(2*√2) ≤ (P.ε*s-r*P.ε^2/2)/√(1+P.ε^2) at opt
  have h := div_le_div_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_left scale P.pos.le) (r*P.ε^2/2))
    (sqrt_nonneg (1+P.ε^2))
  calc
    _ = (L*T)*(min s (s^2/r)/(2*√2)) := by unfold hardnessBound s; ring
    _ ≤ (L*T)*((P.ε*(P.a/2)-r*P.ε^2/2)/√(1+P.ε^2)) :=
      mul_le_mul_of_nonneg_left (opt.trans h) (by positivity)
    _ = _ := by ring

theorem oracle_lower (T m : ℕ) (hL : 0 < L) (hr : 0 < r) (hd : 2*r < D) :
    LowerAt T m D L r (hardnessBound D L r T m) := by
  obtain ⟨k,Q,P,hQ,_,avg⟩ := oracle_witness .ball T m hL hr hd
  let : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
  exact ⟨dimension k Q,Fintype.card_pos,Labels k Q,inferInstance,inferInstance,
    fun F => P.game F hL.le m T (k*k), fun F => P.geometry F _,avg⟩

end Lemmata.RollingBallRegret.Known
