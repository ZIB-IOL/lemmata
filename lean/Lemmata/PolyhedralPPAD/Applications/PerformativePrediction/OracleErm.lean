module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.OracleUpper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Retraining queries on rational codes

Correctness requires exact represented answers on feasible rational inputs.
Polynomial cost is conditional on polynomial cost of this stronger oracle.
The real-arithmetic query bound is a separate statement.
-/

namespace Lemmata.PolyhedralPPAD.Performative.Oracle

open Superstring.BitCode Superstring.BitCode.Poly Complexity PDDec Module
open scoped RealInnerProductSpace
noncomputable section

variable {β : Type} [Coded β]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
variable {d : ℕ} {b : OrthonormalBasis (Fin d) ℝ W} {I : β} {a : Readers β}
variable {p : Model W} {z : W} {α B L R D ν ε : ℝ} {S T : W → W}
variable {Sc : β × ℕ × Vec → Vec} {Tc : β × Vec → Vec} {t : β → Frac}

def centeredMap (Sc : β × ℕ × Vec → Vec) (C : β → Vec) (q : β × ℕ × Vec) :=
  minus (Sc (q.1, q.2.1, plus q.2.2 (C q.1))) (C q.1)

theorem poly_centeredMap {C : β → Vec} (hs : Poly Sc) (hc : Poly C) :
    Poly (centeredMap Sc C) := by unfold centeredMap; fun_prop

def runFixed (a : Readers β) (Sc : β × ℕ × Vec → Vec) (t : β → Frac) (i : β) :=
  nonexpC (residual (centeredProject a.rows a.center) (centeredMap Sc a.center))
    (i, 0, zeros a.center i, (t i).1, (t i).2, above (a.radius i))

def fixed (a : Readers β) (Sc : β × ℕ × Vec → Vec) (t : β → Frac) :=
  restore (centeredProject a.rows a.center) a.center (runFixed a Sc t)

theorem poly_fixed (ha : Readable a) (hs : Poly Sc) (ht : Poly t) : Poly (fixed a Sc t) := by
  have hp := poly_centeredProject ha.rows ha.center
  refine poly_restore hp ha.center ?_
  unfold runFixed
  have hz := poly_zeros ha.center
  have hr := ha.radius
  exact (poly_nonexpC (poly_residual hp (poly_centeredMap hs ha.center))).comp (by fun_prop)

set_option maxHeartbeats 1000000 in
theorem fixed_spec (h : p.Assm α B L) (hcpt : IsCompact p.X) (hx : z ∈ p.X)
    (hR : ∀ x ∈ p.X, ‖x - z‖ ≤ R) (hv : Valid b a I p.X z α B L R)
    (hS : Set.MapsTo S p.X p.X) (hnx : ∀ x ∈ p.X, ∀ y ∈ p.X, ‖S x - S y‖ ≤ ‖x - y‖)
    (hs : Eval b Sc I p.X S) (ht : Scalar (t I) ν) (hν : 0 < ν) :
    ∃ w ∈ p.X, Represents b (fixed a Sc t I) w ∧ ‖S w - w‖ ≤ ν := by
  let e := ContinuousLinearEquiv.refl ℝ W
  by_cases hd : d = 0
  · refine ⟨z, hx, restore_zero hv.center hd, ?_⟩
    rw [trivial_chart b hd e (S z) z, sub_self, norm_zero]; exact hν.le
  have hcard : d = finrank ℝ W := by simpa using (Module.finrank_eq_card_basis b.toBasis).symm
  have hdim := Nat.pos_of_ne_zero hd
  have hrows : RationalDescription b (a.rows I) (e '' p.X) := by simpa [e] using hv.rows
  obtain ⟨P, hP, hp⟩ := centered_projector (e := e) (m := p) (c := z) hrows hv.center hx hcpt h.convex
  simp [e] at hP
  let U := fun w => S (w+z) - z
  have hu : Set.MapsTo U (centered p z).X (centered p z).X := by
    intro w hw; simpa [U, centered] using hS (show w+z ∈ p.X from hw)
  have hn : ∀ x ∈ (centered p z).X, ∀ y ∈ (centered p z).X, ‖U x - U y‖ ≤ ‖x-y‖ := by
    intro x hxx y hyy
    simpa [U] using hnx (x+z) hxx (y+z) hyy
  have he : Eval b (centeredMap Sc a.center) I (centered p z).X U := by
    intro m u x hr hxx
    obtain ⟨y, hy, hh⟩ := hs m _ _ (hr.add hv.center) hxx
    exact ⟨_, hy.sub hv.center, by simpa [U] using hh⟩
  have hr : ∀ x ∈ (centered p z).X,
      ‖x - toW b (fun _ => ((0 : ℤ) : ℚ) / 2 ^ (0 : ℕ))‖ ≤ bv (above (a.radius I)) := by
    intro x hxx
    simpa [toW] using (centered_radius hR x hxx).trans hv.radius.upper
  obtain ⟨hg, hacc⟩ := residual_spec hp (fun v => (hP v).1) he
  obtain ⟨Y, hy, hres⟩ := nonexpC_spec b (hcard ▸ hdim) hcard (centered_compact hcpt z)
    (centered_assm h z).convex hP hu hn
    (residual (centeredProject a.rows a.center) (centeredMap Sc a.center))
    I 0 (zeros_spec hv.center) (ht.npos hν) ht.1 hr hg hacc
  let q := grid b (runFixed a Sc t I).1 Y
  refine ⟨P q + z, (hP q).1, restore_rep (raw := runFixed a Sc t) hp hv.center hdim hy, ?_⟩
  rw [ht.2, show S (P q + z) - (P q + z) = U (P q) - P q by unfold U; abel]
  exact hres

/-- The second output is computed with one final call on the projected answer. -/
def erm (a : Readers β) (Tc : β × Vec → Vec) (t : β → Frac) (i : β) : Vec × Vec :=
  let w := fixed a (retrain Tc a.excessBits a.center) t i
  (w, Tc (i, w))

theorem poly_erm (ha : Readable a) (hc : Poly Tc) (ht : Poly t) : Poly (erm a Tc t) := by
  have hw := poly_fixed ha (poly_retrain hc ha.poly_excess ha.center) ht
  exact hw.pair (hc.comp (Poly.id.pair hw))

def Retrained (p : Model W) (T : W → W) (w : W) (α B L D : ℝ) : Prop :=
  T w ∈ p.X ∧ p.FOLE (T w) (α * rperf α B L * D * ‖w - T w‖) ∧
    ‖T w - T (T w)‖ ≤ rperf α B L * ‖w - T w‖ ∧
    p.reg (T w) (T (T w)) ≤ α / 2 * rperf α B L ^ 2 * ‖w - T w‖ ^ 2

theorem erm_spec (h : p.Assm α B L) (hcpt : IsCompact p.X) (hx : z ∈ p.X)
    (hR : ∀ x ∈ p.X, ‖x - z‖ ≤ R) (hD : ∀ u ∈ p.X, ∀ v ∈ p.X, ‖u - v‖ ≤ D)
    (hv : Valid b a I p.X z α B L R)
    (hT : ∀ x ∈ p.X, p.IsRetrain x (T x))
    (hc : ∀ u x, Represents b u x → x ∈ p.X → Represents b (Tc (I,u)) (T x))
    (ht : Scalar (t I) ν) (hν : 0 < ν) :
    ∃ w ∈ p.X, Represents b (erm a Tc t I).1 w ∧ Represents b (erm a Tc t I).2 (T w) ∧
      ‖w - T w‖ ≤ ν + excess α B L * R / (1 + excess α B L) ∧ Retrained p T w α B L D := by
  obtain ⟨hs, hk⟩ := excess_spec (β := B) (L := L) h.alpha_pos
  have he := retrain_eval (D := a.excessBits) (C := a.center) hc (hv.excess h.alpha_pos) hv.center
  obtain ⟨w, hw, hr, hres⟩ := fixed_spec h hcpt hx hR hv
    (fun _ hw => Model.smap_mem h hT hs hx hw)
    (fun _ hw _ hy => Model.smap_nonexp h hT hs hk hw hy) he ht hν
  exact ⟨w, hw, hr, hc _ _ hr hw, (Model.res_le_of_smap hT hs hR hw).trans (by gcongr),
    (hT _ hw).1, Model.erm_after h hT hD hw⟩

def slackBits (u v : β → Frac) (i : β) := fdiv (fmul (u i) (u i)) (fadd (v i) (u i))

theorem poly_slackBits {u v : β → Frac} (hu : Poly u) (hv : Poly v) : Poly (slackBits u v) :=
  poly_fdiv (poly_fmul hu hu) (poly_fadd hv hu)

theorem erm_eps_spec {u v : β → Frac} (h : p.Assm α B L) (hcpt : IsCompact p.X) (hx : z ∈ p.X)
    (hR : ∀ x ∈ p.X, ‖x - z‖ ≤ R) (hD : ∀ x ∈ p.X, ∀ y ∈ p.X, ‖x - y‖ ≤ D)
    (hv : Valid b a I p.X z α B L R)
    (hT : ∀ x ∈ p.X, p.IsRetrain x (T x))
    (hc : ∀ q x, Represents b q x → x ∈ p.X → Represents b (Tc (I,q)) (T x))
    (ht : Scalar (u I) ε) (hd : Scalar (v I) D) (hε : 0 < ε) (hD0 : 0 < D)
    (hRD : R ≤ D) (hρ : rperf α B L ≤ 1 + ε / D) :
    ∃ w ∈ p.X, Represents b (erm a Tc (slackBits u v) I).1 w ∧
      Represents b (erm a Tc (slackBits u v) I).2 (T w) ∧
      ‖w - T w‖ ≤ ε ∧ Retrained p T w α B L D := by
  have hn : Scalar (slackBits u v I) (ε ^ 2 / (D + ε)) := by
    rw [sq]; exact (ht.mul ht).div (hd.add ht) (by positivity)
  obtain ⟨w, hw, hr, hr', hres, ha⟩ := erm_spec (t := slackBits u v) h hcpt hx hR hD hv
    hT hc hn (by positivity)
  refine ⟨w, hw, hr, hr', hres.trans ?_, ha⟩
  have hs := (excess_spec (β := B) (L := L) h.alpha_pos).1
  have hs' : excess α B L ≤ ε / D := max_le (by linarith) (by positivity)
  have he := erm_slack hε hD0 hs hs'
  have : excess α B L * R / (1 + excess α B L) ≤ excess α B L * D / (1 + excess α B L) :=
    by gcongr
  linarith

end
end Lemmata.PolyhedralPPAD.Performative.Oracle
