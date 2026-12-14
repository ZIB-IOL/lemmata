module

public import Lemmata.MaximumRatioAugmentation.Family
public import Lemmata.MaximumRatioAugmentation.Thinning
public import Lemmata.MaximumRatioAugmentation.Cube

@[expose] public section

namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

def FullRun {n} (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ) :=
  x 0∈S ∧ (∀ i<T, RatioMax S c (x i) (x (i+1))) ∧ (∀ z∈S, objective c z≤objective c (x T))

/-- The extra coordinates are fixed, so the very same comparison inequalities apply. -/
lemma Geometry.pad (g : Geometry m q x c) (k : ℕ) : Geometry m q (fun i => padVertex k (x i)) (padCost k c) := by
  constructor <;> first | simpa only [pad_objective] using g.clock | simpa only [pad_hamming] using g.step | simpa only [pad_hamming] using g.same | simpa only [pad_hamming] using g.two | simpa only [pad_hamming] using g.adjacent | simpa only [pad_hamming] using g.far

lemma Geometry.full (g : Geometry m q x c) (hm:12≤m) : FullRun (points x (H m*q)) c x (H m*q) := by
  refine ⟨mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩,fun _ hi => g.next_max hm hi,?_⟩
  intro z hz; obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact (g.ordered hm).monotone (a:=⟨j,mem_range.mp hj⟩) (b:=⟨H m*q,Nat.lt_succ_self _⟩) (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Theorem `thm:lower`: the full arithmetic instance, here with its two constant
low bits removed. The other maximizers and forced endpoints are characterized by
`Geometry.max_iff` and `no_skipped_endpoint`. -/
theorem lower_family {m : ℕ} (hm:12≤m) : let q := 30*m^2-1; let x := vertex m q; let c := cost m q
    FullRun (points x (H m*q)) c x (H m*q) ∧
    ∀ i j, i<H m*q → j≤H m*q → (RatioMax (points x (H m*q)) c (x i) (x j) ↔ Allowed (H m) i j) := by
  let g := concrete_geometry (m:=m) hm (le_refl (30*m^2-1)); exact ⟨g.full hm,fun _ _ => g.max_iff hm⟩

private theorem realize {n m q : ℕ} (hm:12≤m) (hq:0<q) (hq':q≤30*m^2-1) (hn:prefixDim m q≤n) :
    ∃ (x : ℕ → Vertex n) (c : Fin n → ℤ), Geometry m q x c := by
  have d : dim m q≤n := (dimension hq).le.trans hn
  let k := n-dim m q
  have e : dim m q+k=n := Nat.add_sub_of_le d
  exact e ▸ ⟨_,_,(concrete_geometry hm hq').pad k⟩

/-- Corollary `cor:lower-all-n`, on a single padded feasible set: one long run,
and a shorter *guarantee* against arbitrary tie-breaking from that same start. -/
theorem lower_large {n : ℕ} (hn:2^14≤n) : ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
    FullRun S c x T ∧ (n:ℝ)*Real.sqrt n/10≤T ∧ ∀ (y : ℕ → Vertex n) (N : ℕ), y 0=x 0 → FullRun S c y N → (n:ℝ)*Real.sqrt n/20≤N := by
  obtain ⟨m,q,hm,hq,hq',hd,_,hf,hs⟩ := large_parameters hn
  obtain ⟨x,c,g⟩ := realize hm hq hq' hd
  refine ⟨_,c,x,_,g.full hm,by dsimp [H]; linarith,?_⟩
  intro y N start run
  have h := g.forced_count hm y start run.2.1 run.2.2
  have h' : (q*((3*m+1)/2):ℕ) ≤ (N:ℝ) := by exact_mod_cast h
  linarith

/-- A terminal run with a unique maximizer at every move. `ForcedRatioRun` also
requires feasibility and no repetitions. -/
def LongForced (n : ℕ) : Prop := ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
    ForcedRatioRun S c x T ∧ (n:ℝ)*Real.sqrt n/86 ≤ T

private lemma long_of_geom {n m q : ℕ} {x : ℕ → Vertex n} {c : Fin n → ℤ}
    (g : Geometry m q x c) (hm:12≤m) (h:(n:ℝ)*Real.sqrt n/86 ≤ (q*((3*m+1)/2):ℕ)) : LongForced n := by
  obtain ⟨y,T,_,hT,hf⟩ := g.thin_forced hm
  exact ⟨_,_,y,T,hf,h.trans (by exact_mod_cast hT.le)⟩

/-- Corollary `cor:lower-all-dimensions`, including unique maximizing moves. -/
theorem lower_all_dimensions (n : ℕ) (hn:1≤n) : LongForced n := by
  by_cases small : n≤86^2
  · exact ⟨univ,weights n,stair n,n,cube_forced n,by linarith [cube_range small]⟩
  by_cases big : 2^14≤n
  · obtain ⟨m,q,hm,hq,hq',hd,_,_,hs⟩ := large_parameters big
    obtain ⟨x,c,g⟩ := realize hm hq hq' hd
    exact long_of_geom g hm (by linarith [show (0:ℝ)≤(q*((3*m+1)/2):ℕ) by positivity])
  · obtain ⟨hd,hb⟩ := bridge_parameters (le_of_not_ge small) (lt_of_not_ge big)
    obtain ⟨x,c,g⟩ := realize (m:=12) (q:=1536) (by decide) (by decide) (by decide) hd
    exact long_of_geom g (by decide) (by linarith)

/-- The all-ties statement is nonvacuous: a complete run exists and any
complete run from the specified start has at least the claimed length. -/
theorem lower_all_ties (n : ℕ) (hn:1≤n) : ∃ (S : Finset (Vertex n)) (c : Fin n → ℤ) (x : ℕ → Vertex n) (T : ℕ),
    ForcedRatioRun S c x T ∧ ∀ (y : ℕ → Vertex n) (N : ℕ), y 0=x 0 → FullRun S c y N → (n:ℝ)*Real.sqrt n/86 ≤ N := by
  obtain ⟨S,c,x,T,h,b⟩ := lower_all_dimensions n hn
  refine ⟨S,c,x,T,h,?_⟩; intro y N start run
  exact b.trans (by exact_mod_cast h.length_le_of_terminal_run y N start run.2.1 run.2.2)

end Lemmata.MaximumRatioAugmentation.Arithmetic
