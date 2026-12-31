module

public import Lemmata.RollingBallRegret.CertifiedGame
public import Mathlib.Tactic

/-! Sharp rates with explicit transcript certification. The pointwise
infimum need not itself be attained. One strategy attains a universal
multiple of the whole unknown-radius infimum curve. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Rates
open MeasureTheory Minimax
variable {T m n : ℕ} {D L r : ℝ} {unique : Bool} {info : Information}

def disclosed : Information → ℝ → Option ℝ
  | .known => some
  | .unknown => fun _ => none

def constant : Information → ℝ
  | .known => 72
  | .unknown => 64000000000

def certifiedValue (info : Information) (unique : Bool) (T m : ℕ) (D L r : ℝ) :=
  sInf {x : ℝ | ∃ bound : ℝ → ℝ, Attainable (disclosed info r) unique T m D L bound ∧
    bound r = x}

theorem certified_upper (info : Information) (unique : Bool)
    (ht : 0 < T) (hm : 0 < m) (hL : 0 < L) (hr : 0 < r) (hd : 2*r ≤ D) :
    Attainable (disclosed info r) unique T m D L
      (fun b => constant info * formula info T m D L b) := by
  intro n hn
  have hD : 0 < D := by linarith
  cases info with
  | unknown =>
    obtain ⟨A,h⟩ := simultaneous ht hm hD hL hn
    exact ⟨Unit,inferInstance,Measure.dirac (),inferInstance,A,h unique⟩
  | known =>
    obtain ⟨P,hp,reg⟩ := (strategies T m ht hm D L hD hL n hn 0).1 r hr hd
    refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,fixed P,
      fixed_plays ?_ ?_ unique⟩
    · intro b _ h
      have : r = b := by simpa [Matches,disclosed] using h
      exact this ▸ hp
    · intro b _ h _
      have : r = b := by simpa [Matches,disclosed] using h
      subst b
      exact reg

/-- Even certification only against other unique instances suffices
for the lower bounds, so the two constants work for either promise. -/
theorem certified_rates (info : Information) :
    ∃ c : ℝ, 0 < c ∧ ∀ unique : Bool, ∀ T m : ℕ, 0 < T → 0 < m →
      ∀ D L r : ℝ, 0 < L → 0 < r → 2*r ≤ D →
        c * formula info T m D L r ≤ certifiedValue info unique T m D L r ∧
        certifiedValue info unique T m D L r ≤ constant info * formula info T m D L r := by
  obtain ⟨k,u,hk,hu,_,law⟩ := laws
  let c := match info with | .known => k | .unknown => u
  refine ⟨c,by cases info <;> simp [c,hk,hu],?_⟩
  intro unique T m ht hm D L r hL hr hd
  obtain ⟨kl,ul⟩ := law T m ht hm D L r hL hr hd
  have lower (x : ℝ) (hx : ∃ bound : ℝ → ℝ,
      Attainable (disclosed info r) unique T m D L bound ∧ bound r = x) :
      c * formula info T m D L r ≤ x := by
    obtain ⟨bound,h,rfl⟩ := hx
    cases info with
    | known => exact kl.le_achievable (Attainable.known h hr hd)
    | unknown => exact ul.le_achievable hr (Attainable.unknown h hr hd)
  have up := certified_upper info unique ht hm hL hr hd
  exact ⟨le_csInf ⟨_,_,up,rfl⟩ lower, csInf_le ⟨_,lower⟩ ⟨_,up,rfl⟩⟩

theorem certified_sharp (info : Information) (unique : Bool) :
    Sharp info (certifiedValue info unique) (constant info) := by
  obtain ⟨c,hc,h⟩ := certified_rates info
  exact ⟨c,hc,h unique⟩

theorem simultaneous_minimax :
    ∃ K : ℝ, 0 < K ∧ ∀ T m : ℕ, 0 < T → 0 < m → ∀ D L : ℝ, 0 < D → 0 < L →
    ∀ n : ℕ, 0 < n → ∃ A : RandomStrategy Unit n m, ∀ u : Bool,
      Plays none u T D L (Measure.dirac ()) A (fun r => K * certifiedValue .unknown u T m D L r) := by
  obtain ⟨c,hc,h⟩ := certified_rates .unknown
  refine ⟨64000000000/c,by positivity,?_⟩
  intro T m ht hm D L hD hL n hn
  obtain ⟨A,hA⟩ := simultaneous ht hm hD hL hn
  refine ⟨A,?_⟩
  intro u r hr hm' e he
  obtain ⟨cert,reg⟩ := hA u r hr hm' e he
  refine ⟨cert,?_⟩
  intro hd ε hε
  obtain ⟨g,hg,maj,ub⟩ := reg hd ε hε
  refine ⟨g,hg,maj,ub.trans (add_le_add ?_ le_rfl)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (h u T m ht hm D L r hL hr hd).1
    (by positivity : 0 ≤ 64000000000/c))
  exact le_of_eq (by field_simp)

end Lemmata.RollingBallRegret.Rates
