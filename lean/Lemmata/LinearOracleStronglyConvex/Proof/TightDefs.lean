module

public import Lemmata.LinearOracleStronglyConvex.Proof.SimulationDefs
public import Lemmata.LinearOracleStronglyConvex.Proof.UCDefs

/-! Definitions for the tight lower bound on `(α, q)`-uniformly convex sets (`thm:uc` (ii)).

The lift of `thm:lower` is modified in two places so that the hidden summand has diameter of order
`d^{-3/2}` instead of `d^{-1}` at curvature radius of order one:
* the `z`-coordinate of the hidden summand gets a weight `c` (`hiddenSummandZ`), and
* the weight ranks `1, …, m-1` are raised to rank `m` (`truncWeight`), normalized by `truncNorm`.
The dimension is that of the original family at horizon `2T+1` (`tightDim`); `m = T+2`.
The target `truncTarget = A - ρ' w¹` uses the explicit `ρ' = 1/(3d²)` (`truncRho`, `truncA`). -/

@[expose] public section
open scoped InnerProductSpace Pointwise
namespace Lemmata.LinearOracleStronglyConvex.Proof
open Lemmata.DistributionalLowerBounds.Proof

/-- The hidden summand with a weight `c` on the `z`-coordinate:
`{y : ‖y‖² + 2a∑ wᵢ|xᵢ| + 2b|t| + 2c|z| ≤ 2a²C²}`. -/
def hiddenSummandZ {d : ℕ} (w : Fin d → ℝ) (a b c C : ℝ) : Set (Lifted d) :=
  {y | ‖y‖ ^ 2 + 2 * a * ∑ i, w i * |hor y i| + 2 * b * |tco y| + 2 * c * |zco y|
    ≤ 2 * a ^ 2 * C ^ 2}

/-- The lifted body `R(ηH + (1-η)P_a)` with the weighted hidden summand. -/
def liftedBodyZ {d : ℕ} (w : Fin d → ℝ) (a b c C η R : ℝ) : Set (Lifted d) :=
  R • mixSet η (hiddenSummandZ w a b c C) (publicSummand d a)

/-- Dimension `128(T+1)`: the original family at horizon `2T+1`. -/
def tightDim (T : ℕ) : ℕ := linearProofDimension (2 * T + 1)

/-- The raised weight `C√(2m)` (not normalized). -/
noncomputable def raisedWeight (d m : ℕ) : ℝ := hardC d * Real.sqrt (2 * (m : ℝ))

/-- The normalization `ν₀ = (∑ max(w_k, C√(2m))² + 2C²)^{1/2}` of the raised weights. -/
noncomputable def truncNorm (d m : ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) ^ 2 + 2 * hardC d ^ 2)

/-- The raised and normalized weights `w¹ᵢ = max(w_{π(i)}, C√(2m))/ν₀`. -/
noncomputable def truncWeight (d m : ℕ) (π : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  max (permutedHardWeight d π i) (raisedWeight d m) / truncNorm d m

/-- The normalized constant `C₁ = C/ν₀`. -/
noncomputable def truncC (d m : ℕ) : ℝ := hardC d / truncNorm d m

/-- The explicit multiplier `ρ' = 1/(3d²)` of the target. -/
noncomputable def truncRho (d : ℕ) : ℝ := 1 / (3 * (d : ℝ) ^ 2)

/-- The constant `A` of the target: the positive root of
`(d/2)A² + (1-ρ')(∑w¹)A = ρ'(1-ρ'/2)(1-2C₁²) + C₁²`. -/
noncomputable def truncA (d m : ℕ) : ℝ :=
  (Real.sqrt (((1 - truncRho d) * ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m) ^ 2
      + 2 * d * (truncRho d * (1 - truncRho d / 2) * (1 - 2 * truncC d m ^ 2) + truncC d m ^ 2))
    - (1 - truncRho d) * ∑ i : Fin d, max (hardWeight d i) (raisedWeight d m) / truncNorm d m) / d

/-- The hidden part of the optimizer, `u¹ᵢ = A - ρ' w¹ᵢ`. -/
noncomputable def truncTarget (d m : ℕ) (π : Equiv.Perm (Fin d)) (i : Fin d) : ℝ :=
  truncA d m - truncRho d * truncWeight d m π i

/-- The weight of `z`: `c = a w¹_min` with `a = √3/2`. -/
noncomputable def tightCz (d m : ℕ) : ℝ := Real.sqrt 3 / 2 * (raisedWeight d m / truncNorm d m)

/-- The largest norm on the hidden summand, `ζ = √(c² + 2a²C₁²) - c` (`a = √3/2`). -/
noncomputable def tightZeta (d m : ℕ) : ℝ :=
  Real.sqrt (tightCz d m ^ 2 + 2 * (Real.sqrt 3 / 2) ^ 2 * truncC d m ^ 2) - tightCz d m

/-! ### Simulation of the linear minimization (statements) -/

/-- A horizontal direction, set to zero on the positions in `F`. -/
def zeroOn {d : ℕ} (F : List (Fin d)) (p : Fin d → ℝ) (i : Fin d) : ℝ := if i ∈ F then 0 else p i

/-- Proxy weights of the weighted hidden summand: the public raised weight `a wr/ν` on the
positions in `F`, the weights recovered from the original answer `u` (for the direction that is
set to zero on `F`) elsewhere, and the public weights `b`, `c` of `t` and `z`. -/
noncomputable def proxyWeightsZ {d : ℕ} (C ν wr a b c : ℝ) (F : List (Fin d)) (P : Lifted d)
    (u : Fin d → ℝ) : Fin d ⊕ Fin 2 → ℝ :=
  Sum.elim (fun i => if i ∈ F then a * (wr / ν)
    else a / ν * recWeight C (zeroOn F fun i => hor P i) u i) ![b, c]

/-- The property defining an admissible level for the weighted hidden summand. -/
def GoodLevelZ {d : ℕ} (C ν wr a b c : ℝ) (F : List (Fin d)) (P : Lifted d) (u : Fin d → ℝ)
    (ℓ : ℝ) : Prop :=
  0 < ℓ ∧ ((∃ i, zeroOn F (fun i => hor P i) i ≠ 0) →
      ν * recMult C (zeroOn F fun i => hor P i) u / a ≤ ℓ) ∧
    wEnergy (proxyWeightsZ C ν wr a b c F P u)
      (fun j => softCoordinate (P j) (proxyWeightsZ C ν wr a b c F P u j) ℓ) = a ^ 2 * (C / ν) ^ 2

/-- A level chosen from `(F, P, u)` and public constants only. -/
noncomputable def hidLevelZ {d : ℕ} (C ν wr a b c : ℝ) (F : List (Fin d)) (P : Lifted d)
    (u : Fin d → ℝ) : ℝ := by
  classical
  exact if h : ∃ ℓ, GoodLevelZ C ν wr a b c F P u ℓ then h.choose else 1

/-- The candidate for the weighted hidden summand. -/
noncomputable def hidCandZ {d : ℕ} (C ν wr a b c : ℝ) (F : List (Fin d)) (P : Lifted d)
    (u : Fin d → ℝ) : Lifted d :=
  softPt P (proxyWeightsZ C ν wr a b c F P u) (hidLevelZ C ν wr a b c F P u)

/-- The answer of the lifted body with the weighted hidden summand, computed from the direction,
the positions `F` of the raised ranks and **one** original answer `u`. -/
noncomputable def liftAnswerZ {d : ℕ} (C ν wr a b c η R : ℝ) (F : List (Fin d)) (P : Lifted d)
    (u : Fin d → ℝ) : Lifted d := by
  classical
  exact if P = 0 then 0 else R • (η • hidCandZ C ν wr a b c F P u + (1 - η) • pubCand a b P)

/-! ### Locating the raised ranks (statements) -/

open Classical in
/-- One step of the bookkeeping: every nonzero coordinate of the answer gets the current index. -/
noncomputable def foundStep {d : ℕ} (acc : ℕ × (Fin d → Option ℕ)) (a : PairedAnswer d) :
    ℕ × (Fin d → Option ℕ) :=
  (acc.1 + 1, fun i => if a.2.2 i = 0 then acc.2 i else some acc.1)

/-- Positions (with zero-based ranks) found by a list of original answers. -/
noncomputable def foundMap {d : ℕ} (l : List (PairedAnswer d)) : Fin d → Option ℕ :=
  (l.foldl foundStep (0, fun _ => none)).2

/-- The discovery query after the answers `l`: the indicator of the positions not yet found. -/
noncomputable def discQuery {d : ℕ} (l : List (PairedAnswer d)) : PairedQuery d :=
  (0, fun i => if (foundMap l i).isSome then 0 else 1)

/-- The answers to scripted queries `pq` of an oracle `O`. -/
def scripted {Q A : Type} (pq : List A → Q) (O : Q → A) : ℕ → List A
  | 0 => []
  | k + 1 => scripted pq O k ++ [O (pq (scripted pq O k))]

section PrefixDefs
variable {Q A Out : Type}

/-- Ask `pre` scripted queries, then run a method chosen from their answers. -/
def prefixStrategy (pre : ℕ) (pq : List A → Q)
    (S₂ : List A → DeterministicAdaptiveStrategy Q A Out) : DeterministicAdaptiveStrategy Q A Out where
  nextQuery t h := if t < pre then pq h else (S₂ (h.take pre)).nextQuery (t - pre) (h.drop pre)
  output h := (S₂ (h.take pre)).output (h.drop pre)

end PrefixDefs

/-! ### The family of the tight lower bound, with the parameters of the theorem (statements)

`a = √3/2`, `b = 1/2`, `c = tightCz`, hidden scale `R_H`, public scale `R_P = D - 2ζR_H`,
`R = R_H + R_P` and `η = R_H/R`, so that `Rη = R_H` and `R(1-η) = R_P`. -/

section TightFamily
variable (L μ α q D : ℝ) (T : ℕ)

/-- Hidden scale `R_H` of `uc_tight_lower_bound`. -/
noncomputable def tightRH : ℝ :=
  ucRH q (2*α) D (2*tightZeta (tightDim T) (T + 2)/Real.sqrt 6)
/-- Public scale `R_P = D - 2ζR_H`. -/
noncomputable def tightRP : ℝ := D - 2*tightZeta (tightDim T) (T + 2)*tightRH α q D T
/-- `R = R_H + R_P`. -/
noncomputable def tightR : ℝ := tightRH α q D T + tightRP α q D T
/-- `η = R_H/R`. -/
noncomputable def tightEta : ℝ := tightRH α q D T / tightR α q D T
/-- `s = Rηa`, `a = √3/2`. -/
noncomputable def tightS : ℝ := tightR α q D T * tightEta α q D T * (Real.sqrt 3/2)
/-- `t₀ = R(1-η)b`, `b = 1/2`. -/
noncomputable def tightT0 : ℝ := tightR α q D T * (1 - tightEta α q D T) * ((1:ℝ)/2)
/-- `sM`. -/
noncomputable def tightSM : ℝ :=
  tightS α q D T * (truncA (tightDim T) (T + 2) / (1 - truncRho (tightDim T)))
/-- `t_c`. -/
noncomputable def tightTc : ℝ :=
  tightT0 α q D T + L * tightR α q D T * tightEta α q D T *
    (truncRho (tightDim T) / (1 - truncRho (tightDim T))) * ((1:ℝ)/2) / μ

/-- The member of the family of `uc_tight_lower_bound` for the permutation `π`. -/
def tightBody (π : Equiv.Perm (Fin (tightDim T))) : Set (Lifted (tightDim T)) :=
  liftedBodyZ (truncWeight (tightDim T) (T + 2) π) (Real.sqrt 3/2) ((1:ℝ)/2)
    (tightCz (tightDim T) (T + 2)) (truncC (tightDim T) (T + 2)) (tightEta α q D T)
    (tightR α q D T)

/-- Its optimizer. -/
noncomputable def tightStar (π : Equiv.Perm (Fin (tightDim T))) : Lifted (tightDim T) :=
  mkL (fun i => tightS α q D T * truncTarget (tightDim T) (T + 2) π i) (tightT0 α q D T) 0

/-- The positions of the raised ranks. -/
def tightFound (π : Equiv.Perm (Fin (tightDim T))) : List (Fin (tightDim T)) :=
  (List.finRange (tightDim T)).filter fun i => (π i).val + 1 < T + 2

/-- The canonical exact linear minimization oracle of `tightBody` (answer `0` at `0`). -/
noncomputable def tightLMO (π : Equiv.Perm (Fin (tightDim T))) (P : Lifted (tightDim T)) :
    Lifted (tightDim T) :=
  liftAnswerZ (hardC (tightDim T)) (truncNorm (tightDim T) (T + 2))
    (raisedWeight (tightDim T) (T + 2)) (Real.sqrt 3/2) ((1:ℝ)/2) (tightCz (tightDim T) (T + 2))
    (tightEta α q D T) (tightR α q D T) (tightFound T π) P
    (concreteLMO (tightDim T) π (zeroOn (tightFound T π) fun i => hor P i))

end TightFamily

/-- The rate of the tight lower bound for uniformly convex sets, `d = 128(T+1)`:
`L/(36864 d²) · min(D² d/768, (2^q·2α)^{-2/(q-1)} 6^{-(q-2)/(q-1)} (4d²)^{-1/(q-1)} (d/32)^{(q-2)/(q-1)})`,
of order `L α^{-2/(q-1)} T^{-(q+2)/(q-1)}` for fixed `α`. -/
noncomputable def ucTightRate (q α D L : ℝ) (T : ℕ) : ℝ :=
  L / (36864 * (128 * ((T:ℝ) + 1)) ^ 2) * min (D ^ 2 * (128 * ((T:ℝ) + 1)) / 768)
    ((2 ^ q * (2 * α)) ^ (-2 / (q - 1)) * 6 ^ (-(q - 2) / (q - 1))
      * (4 * (128 * ((T:ℝ) + 1)) ^ 2) ^ (-1 / (q - 1))
      * (128 * ((T:ℝ) + 1) / 32) ^ ((q - 2) / (q - 1)))

/-- The rate of the lower bound for `α`-strongly convex sets with `αD ≤ 1/2` (the case `q = 2`
of `ucTightRate`, with `α/2` as uniform convexity constant), `d = 128(T+1)`:
`L/36864 · min(D²/(768d), 1/(64α²d⁴))`. -/
noncomputable def scSmallRate (α D L : ℝ) (T : ℕ) : ℝ :=
  L / 36864 * min (D ^ 2 / (768 * (128 * ((T:ℝ) + 1))))
    (1 / (64 * α ^ 2 * (128 * ((T:ℝ) + 1)) ^ 4))

end Lemmata.LinearOracleStronglyConvex.Proof
