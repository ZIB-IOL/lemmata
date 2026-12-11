module

public import Lemmata.MaximumRatioAugmentation.Lower
public import Lemmata.MaximumRatioAugmentation.Upper

@[expose] public section

/-! What does and does not transfer to the companion's strict threshold rule.
The dyadic trace records failed queries as well, so the oracle cannot voluntarily
halve past an admissible move. It does not assert termination of an optimality test. -/
namespace Lemmata.MaximumRatioAugmentation.Approx
open Finset Arithmetic

noncomputable def score {n} (c : Fin n → ℝ) (μ : ℝ) (x y : Vertex n) :=
  value c y-value c x-μ*hamming x y

def WeakBlock {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (μ : ℝ) (x y : Vertex n) (k : ℕ) :=
  y∈S ∧ 0<score c (μ/2^k) x y ∧ ∀ l<k, ∀ z∈S, score c (μ/2^l) x z≤0

def WeakTrace {n} (S : Finset (Vertex n)) (c : Fin n → ℝ) (x : ℕ → Vertex n) (T : ℕ) (μ₀ : ℝ) :=
  ∃ (μ : ℕ → ℝ) (k : ℕ → ℕ), μ 0=μ₀ ∧ ∀ i<T, 0<μ i ∧ μ (i+1)=μ i/2^(k i) ∧ WeakBlock S c (μ i) (x i) (x (i+1)) (k i)

lemma first_admissible {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} {μ : ℝ} {x y : Vertex n}
    (hμ:0<μ) (h:RealStep S c x y) : ∃ k, WeakBlock S c μ x y k := by
  have hy : x≠y := fun e => h.2.1.ne (congrArg (value c) e)
  have hd : 0<(hamming x y:ℝ) := by exact_mod_cast hamming_pos hy
  have hg := sub_pos.mpr h.2.1
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (μ*hamming x y/(value c y-value c x)) (by norm_num : (1:ℝ)<2)
  have ex : ∃ k : ℕ, 0<score c (μ/2^k) x y := by
    refine ⟨k,?_⟩; unfold score
    have hp : (0:ℝ)<2^k := by positivity
    have hl := (div_lt_iff₀ hg).mp hk
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ hp]; linarith
  refine ⟨Nat.find ex,h.1,Nat.find_spec ex,?_⟩
  intro l hl z hz
  have hy' := le_of_not_gt (Nat.find_min ex hl)
  have comp := h.2.2 z hz
  unfold score at *
  apply sub_nonpos.mpr; apply le_of_mul_le_mul_left ?_ hd
  nlinarith only [comp,mul_nonpos_of_nonpos_of_nonneg hy' (show (0:ℝ)≤hamming x z by positivity)]

/-- Replay every prescribed exact run, from *any* positive starting scale,
by choosing the maximizing-ratio point whenever there is an admissible point. -/
theorem exact_to_weak {n} {S : Finset (Vertex n)} {c : Fin n → ℝ} {x : ℕ → Vertex n} {T : ℕ}
    (steps : ∀ i<T, RealStep S c (x i) (x (i+1))) {μ₀ : ℝ} (pos : 0<μ₀) : WeakTrace S c x T μ₀ := by
  classical
  let skips (i : ℕ) (s : ℝ) := if h : i<T ∧ 0<s then (first_admissible h.2 (steps i h.1)).choose else 0
  let μ : ℕ → ℝ := Nat.rec μ₀ (fun i s => s/2^(skips i s))
  have hp (i : ℕ) : 0<μ i := by induction i with | zero => exact pos | succ i ih => exact div_pos ih (by positivity)
  refine ⟨μ,fun i => skips i (μ i),rfl,?_⟩; intro i hi
  exact ⟨hp i,rfl,by simpa [skips,hi,hp i] using (first_admissible (hp i) (steps i hi)).choose_spec⟩

lemma int_real {n} {S : Finset (Vertex n)} {c : Fin n → ℤ} {x y : Vertex n} (h:RatioMax S c x y) :
    RealStep S (fun j => (c j:ℝ)) x y := by
  refine ⟨h.1,by simpa only [value_int,Int.cast_lt] using sub_pos.mp h.2.1,?_⟩
  intro z hz; simp only [value_int]; exact_mod_cast h.2.2 z hz

/-- On the full prefix, *some* weak choices realize the longer 1/10 count;
there is no universal statement about weak choices or the number of failed calls. -/
theorem weak_lower_large {n} (hn:2^14≤n) :
    ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      FullRun S c x T ∧ (n:ℝ)*Real.sqrt n/10≤T ∧ ∀ μ₀>0, WeakTrace S (fun j => (c j:ℝ)) x T μ₀ := by
  obtain ⟨S,c,x,T,run,lower,_⟩ := lower_large hn
  exact ⟨S,c,x,T,run,lower,fun _ hp => exact_to_weak (fun i h => int_real (run.2.1 i h)) hp⟩

private lemma unique_to_max {n} {S : Finset (Vertex n)} {c : Fin n → ℤ} {x y : Vertex n} (h:UniqueRatioMax S c x y) : RatioMax S c x y := by
  refine ⟨h.1,h.2.1,?_⟩; intro z hz
  by_cases hx:z=x
  · subst z; simp [gain,hamming]
  by_cases hy:z=y
  · subst z; rfl
  exact (h.2.2 z hz hx hy).le

/-- The all-dimensions constant is attainable by a weak oracle for *every*
positive initial scale, not forced on every weak oracle. -/
theorem weak_lower_all_dimensions (n : ℕ) (hn:1≤n) :
    ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
      ForcedRatioRun S c x T ∧ (n:ℝ)*Real.sqrt n/86≤T ∧ ∀ μ₀>0, WeakTrace S (fun j => (c j:ℝ)) x T μ₀ := by
  obtain ⟨S,c,x,T,run,lower⟩ := lower_all_dimensions n hn
  exact ⟨S,c,x,T,run,lower,fun _ hp => exact_to_weak (fun i h => int_real (unique_to_max (run.2.2.1 i h))) hp⟩

/-- Gain and distance both double at the first two-step tie, even when the
one-step score is zero or negative. -/
theorem first_score_double {m q : ℕ} (hm:12≤m) (hq:0<q) (hb:q≤30*m^2-1) (μ : ℝ) :
    let x := vertex m q; let c := fun j => (cost m q j:ℝ)
    score c μ (x 0) (x 2) = 2*score c μ (x 0) (x 1) := by
  let g := concrete_geometry hm hb
  have hH : 2≤H m := by dsimp [H]; omega
  have v0 := g.clock 0 hq 0 (Nat.zero_le _)
  have v1 := g.clock 0 hq 1 (by omega)
  have v2 := g.clock 0 hq 2 hH
  have d1 := g.step 0 hq 0 (by omega)
  have d2 := g.two 0 hq 0 hH
  simp only [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero] at v0 v1 v2 d1 d2
  simp only [score,value_int]
  have hd1 : (hamming (vertex m q 0) (vertex m q 1):ℝ) = (L m 0:ℝ) := by exact_mod_cast d1
  have hd2 : (hamming (vertex m q 0) (vertex m q 2):ℝ) = 2*(L m 0:ℝ) := by exact_mod_cast d2
  rw [hd1,hd2,v0,v1,v2]; push_cast; ring

/-- The admissible successor cannot be an ArgMax step at any scale. -/
theorem successor_not_argmax {m q : ℕ} (hm:12≤m) (hq:0<q) (hb:q≤30*m^2-1) (μ : ℝ) :
    let x := vertex m q; let c := fun j => (cost m q j:ℝ)
    0<score c μ (x 0) (x 1) → score c μ (x 0) (x 1) < score c μ (x 0) (x 2) := by
  dsimp only; intro pos; rw [first_score_double hm hq hb μ]; linarith

end Lemmata.MaximumRatioAugmentation.Approx
