module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Accuracy
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.ChainCode
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.GraphCode
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Decode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The independent polynomial-time reductions in prop:weakmatching.

* Agrees uses three reverse-indexed incidence slots per player, with a
  binary rational 2 × 2 payoff table at each incidence. See agrees_code
  for a representation of every game.
* Each rounded payoff unit uses a separate pair of coordinates. Counting
  units of the two actions separately allows positive copy coefficients
  throughout. With Q ≥ 24/(εδ), round_loss gives the εδ/8 error budget.
* Graph uses repeated simplex rows. One action may split between two
  labels. Chain alternates a probability and its complement in adjacent
  coordinates. In both cases only fixed local tables depend on Q.
* The decoder reads rational VI coordinates and outputs a list of m
  numerators over the fixed grid denominator q. Solves includes the bit
  bound and the count of players with regret strictly greater than ε.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists

variable {Q C q : ℕ} {ε δ : ℚ}

def Answers {m n : ℕ} (G : Game m) (ε δ : ℚ) (q : ℕ) (ρ : ℚ)
    (read : List QEnt → List ℕ) (P : Set (Fin n → ℝ)) (M : Matching (Fin n)) : Prop :=
  ∀ xs v, RationalVector xs v → v ∈ P → GapLE P M v ρ → Solves G ε δ q (read xs)

/-- Target class (1), including its supplied integral perfect matching. -/
def ToGraph (ε δ ρ : ℚ) (C q : ℕ) : Prop :=
  ∃ make : Code → OutE.MICode, ∃ read : Code × List QEnt → List ℕ,
    FiniteTM make ∧ FiniteTM read ∧
    ∀ (m : ℕ) (G : Game m) (c : Code), 0 < m → Agrees G c →
      ∃ A : MatchingInstance, OutE.Agree1 (make c) A ∧ 0 < A.H.ne ∧ A.H.ne ≤ C*m ∧
        Answers G ε δ q ρ (fun xs => read (c,xs)) A.H.matchingPolytope A.M

/-- Target class (2) with the stronger pair/occurrence bounds. -/
def ToFull (ε δ ρ : ℚ) (C q : ℕ) (ζ : ℚ) (vary : Bool) : Prop :=
  ∃ make : Code → PDBin.BCode, ∃ read : Code × List QEnt → List ℕ,
    FiniteTM make ∧ FiniteTM read ∧
    ∀ (m : ℕ) (G : Game m) (c : Code), 0 < m → Agrees G c →
      ∃ A : FullInstance, PDBin.BAgree (make c) A ∧ 0 < A.n ∧ A.n ≤ C*m ∧
        A.ζ = (if vary then ζ/A.n else ζ) ∧ (interior A.polytope).Nonempty ∧
        (∀ S ∈ A.sets, S.card ≤ 2) ∧
        (∀ j, (A.sets.filter fun S => decide (j ∈ S)).length ≤ 2) ∧
        Answers G ε δ q ρ (fun xs => read (c,xs)) A.polytope A.M

theorem matching_reduction (b : Budget Q C) (s : Scales ε δ Q q) :
    ToGraph ε δ (rho C) C q := by
  obtain ⟨make,hmake,em⟩ := Graph.uniform Q
  obtain ⟨read,hr,er⟩ := reader (fun m => Graph.dim m Q)
    (fun m i => Blocks.block m (Graph.E Q) Graph.D (i,(Component.player Q).port 0))
    (Fintype.equivFin _ ((Component.player Q).port 0)).val (Fintype.card (Graph.E Q)) q
    (fun _ _ => rfl)
  refine ⟨make,read,hmake.finiteTM,hr,fun m G c hm hc => ?_⟩
  let d : Input := ⟨m,G,c,hc⟩
  refine ⟨Graph.build G Q,?_,Graph.pos Q,b.graph_le hm,fun xs v ho hv hg => ?_⟩
  · rw [show make c = Graph.data G Q from em d]
    exact Graph.exact_data _ _
  · change Solves G ε δ q (read (c,xs))
    rw [show read (c,xs) = _ from er d xs v ho hv.1]
    exact decoded (Graph.read_box G Q hv) (graph_sound G hm b s hv hg)

theorem chain_reduction (b : Budget Q C) (s : Scales ε δ Q q) (vary : Bool) :
    ToFull ε δ (rho C) C q (1/base C) vary := by
  have hd : POn Input.c (fun d => denom vary C (d.m*width Q)) := by
    cases vary
    · exact POn.const _
    · exact times (POn.const (base C)) (times players (POn.const (width Q)))
  obtain ⟨make,hmake,em⟩ := Chain.uniform Q hd
  obtain ⟨read,hr,er⟩ := reader (fun m => m*width Q)
    (fun _ i => Chain.atPos i (0 : Fin (Chain.last Q+1))) 0 (width Q) q (fun _ _ => rfl)
  refine ⟨make,read,hmake.finiteTM,hr,fun m G c hm hc => ?_⟩
  let d : Input := ⟨m,G,c,hc⟩
  have hn := full_pos Q hm
  refine ⟨full G hm b vary,?_,hn,b.full_le m,?_,full_interior _,
    fun _ hs => (Chain.arity _ hs).le,fun j => Chain.occurs j,fun xs v ho hv hg => ?_⟩
  · rw [show make c = _ from em d]
    exact Chain.exact_data G Q _ (b.den_pos vary hn) (b.tol_pos vary hn) (b.tol_le vary hn)
  · change tol vary C (m*width Q) = if vary then ((1 : ℚ)/base C)/(m*width Q : ℕ) else (1 : ℚ)/base C
    cases vary
    · rfl
    · change (1 : ℚ) / ↑(base C * (m*width Q)) = 1 / ↑(base C) / ↑(m*width Q)
      rw [Nat.cast_mul,div_div]
  · have hx : Chain.read v ∈ cube (Fin m) := fun i => hv.1 (Chain.atPos i 0)
    change Solves G ε δ q (read (c,xs))
    rw [show read (c,xs) = _ from er d xs v ho hv.1]
    exact decoded hx (full_sound G hm b s vary hv hg)

/-- **prop:weakmatching.** Both output classes at a single positive
rational gap. The full branch accepts a fixed tolerance or that same
tolerance divided by the dimension. The fixed grid is common to all
three polynomial-time decoders. -/
theorem weakmatching (ε δ : ℚ) (he : 0 < ε) (_he' : ε < 1) (hd : 0 < δ) (_hd' : δ < 1) :
    ∃ (ρ ζ : ℚ) (C q : ℕ), 0 < ρ ∧ 0 < ζ ∧ ζ ≤ 1/4 ∧ 0 < q ∧ 3 < q*ε ∧
      ToGraph ε δ ρ C q ∧ ∀ vary, ToFull ε δ ρ C q ζ vary := by
  obtain ⟨Q,q,s⟩ := scales he hd
  obtain ⟨C,b⟩ := budget Q
  exact ⟨rho C,1/base C,C,q,b.rho_pos,b.tol_pos false (Nat.zero_lt_one),
    b.tol_le false (Nat.zero_lt_one),s.q_pos,by exact_mod_cast s.grid,
    matching_reduction b s,chain_reduction b s⟩

end Lemmata.PolyhedralPPAD.WeakNash
