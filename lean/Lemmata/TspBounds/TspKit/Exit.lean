module

public import Lemmata.TspBounds.Common.LocalLower
public import Lemmata.TspBounds.Bounds.All

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A separation on a whole metric cube at a linear degree gives a bound for
all listings. The city labels, input and seed spaces and scale may depend on
the sample. Only the arity, gap and normalized prices are fixed. -/

namespace TspKit
open TspCount Listed FixedHost.Rank Filter

def IntegerMetric {N : ℕ} (D : Fin N → Fin N → ℝ) : Prop :=
  IsMetric D ∧ ∀ x y, ∃ a : ℕ, D x y = a

/-- Actual archive interfaces: finite hard witnesses and two full classes. -/
def Output (N : ℕ) (c g : ℝ) : Prop :=
  MetricFamily N c g IntegerMetric ∧ On N IntegerMetric c g ∧ On N IsMetric c g

def Sample (N d k : ℕ) (g β γ : ℝ) : Prop :=
  ∃ (I W X Y : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : Fintype W)
      (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (D : Cube I → W → W → ℝ) (T : Y → Tour W)
      (φ : X → Cube I) (ψ : Y → Cube I) (A : ℝ),
    Fintype.card W = N ∧ (∀ t, TspCount.Metric (D t)) ∧
    (∀ t x y, ∃ a : ℕ, D t x y = a) ∧
    UniformTo φ (2*d) ∧ UniformTo ψ (2*d) ∧ Separation D T φ ψ k A g β γ

variable {N d k h b : ℕ} {g β γ : ℝ}

/-- Once the normalized gap and the linear degree fraction are fixed, the
same exponential rate applies to every such sample and every factor up to g. -/
theorem linear {κ : ℝ} (hgap : γ < β) (hκ : 0 < κ) (k : ℕ) (g : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ d : ℕ, κ*N ≤ d →
      Sample N d k g β γ → Output N c g := by
  obtain ⟨c,u,δ,hc,hu,_,hg,N₁,h₁⟩ := Local.parameters (k := k) hgap hκ
  refine ⟨c,hc,max N₁ 2,?_⟩
  intro N hN d hd hs
  obtain ⟨hn,ht⟩ := max_le_iff.mp hN
  obtain ⟨hk,hr⟩ := h₁ N hn d hd
  obtain ⟨I,W,X,Y,hI,fi,fw,fx,fy,nx,ny,D,T,φ,ψ,A,hw,hm,hi,hφ,hψ,sep⟩ := hs
  let e := (Fintype.equivFinOfCardEq hw).symm
  let M := fun (t : Cube I) (i j : Fin N) => D t (e i) (e j)
  have promise (t) : IntegerMetric (M t) := by
    refine ⟨⟨?_,?_,fun i j => (hm t).symm _ _,fun i j k => (hm t).triangle _ _ _⟩,
      fun i j => hi t (e i) (e j)⟩
    · intro i j
      by_cases h : i = j
      · subst j; exact ((hm t).self _).ge
      · exact ((hm t).positive _ _ (e.injective.ne h)).le
    · intro i j
      constructor
      · intro h
        by_contra hn
        exact ((hm t).positive _ _ (e.injective.ne hn)).ne' h
      · rintro rfl; exact (hm t).self _
  have low : SizeBound M c g := of_bound e id (fun _ _ _ => rfl) ht
    (fun α ha hb => sep.lower hφ hψ hu hk hg hr ha hb)
  obtain ⟨m,hp,f,hf⟩ := enumerate low.requires
  let toInt (t : Cube I) : {D : Fin N → Fin N → ℝ // IntegerMetric D} := ⟨M t,promise t⟩
  let toMet (t : Cube I) : {D : Fin N → Fin N → ℝ // IsMetric D} := ⟨M t,(promise t).1⟩
  exact ⟨⟨m,hp,M ∘ f,fun i => promise (f i),hf⟩,
    low.extend _ toInt (fun _ => rfl),low.extend _ toMet (fun _ => rfl)⟩

/-- Select the number of sheets, the degree and the padding simultaneously. -/
lemma sizes {P : ℕ → ℕ → Prop} (hh : 0 < h) (hb : 0 < b)
    (supply : ∀ᶠ n : ℕ in atTop, ∀ d q : ℕ, b*d ≤ n → q ≤ n → P (h*n+q) d) :
    ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, N ≤ 2*h*(2*b)*d ∧ P N d := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 supply
  filter_upwards [eventually_ge_atTop (max (max h b) n₀ * h)] with N hN
  let n := N / h
  let q := N % h
  let d := n / b
  have hn : max (max h b) n₀ ≤ n := (Nat.le_div_iff_mul_le hh).mpr hN
  obtain ⟨hab,hs⟩ := max_le_iff.mp hn
  obtain ⟨ha,ht⟩ := max_le_iff.mp hab
  have hq : q ≤ n := (Nat.mod_lt N hh).le.trans ha
  have he : h*n+q = N := Nat.div_add_mod _ _
  have hx : N ≤ 2*h*n := by
    have hu := Nat.le_mul_of_pos_left n hh
    rw [mul_assoc]
    omega
  have hy : n ≤ 2*b*d := by
    have hd : 1 ≤ d := Nat.div_pos ht hb
    have hu : b ≤ b*d := Nat.le_mul_of_pos_right _ hd
    have hv : b*d+n%b = n := Nat.div_add_mod _ _
    have := Nat.mod_lt n hb
    rw [mul_assoc]
    omega
  refine ⟨d,hx.trans ?_,he ▸ h₀ n hs d q (Nat.mul_div_le _ _) hq⟩
  rw [mul_assoc (2*h) (2*b) d]
  exact Nat.mul_le_mul_left _ hy

theorem conclude (hh : 0 < h) (hb : 0 < b) (hgap : γ < β)
    (supply : ∀ᶠ n : ℕ in atTop, ∀ d q : ℕ, b*d ≤ n → q ≤ n →
      Sample (h*n+q) d k g β γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Output N c g := by
  let L := 2*h*(2*b)
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  obtain ⟨c,hc,N₁,h₁⟩ := linear hgap (inv_pos.mpr hL) k g
  obtain ⟨N₂,h₂⟩ := eventually_atTop.1 (sizes (P := fun N d => Sample N d k g β γ) hh hb supply)
  refine ⟨c,hc,max N₁ N₂,?_⟩
  intro N hN
  obtain ⟨hn,ht⟩ := max_le_iff.mp hN
  obtain ⟨d,hd,hs⟩ := h₂ N ht
  exact h₁ N hn d ((inv_mul_le_iff₀ hL).mpr (by exact_mod_cast hd)) hs

end TspKit

end Lemmata.TspBounds
