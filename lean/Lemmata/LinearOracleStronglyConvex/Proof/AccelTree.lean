module

public import Lemmata.LinearOracleStronglyConvex.Proof.SolverTree
public import Lemmata.LinearOracleStronglyConvex.Proof.AccelUpper
public import Mathlib.Tactic

@[expose] public section

/-! The accelerated outer loop of `prop:accelerated` (`accSolve`, with the duality-gap routine
`certPair` and its probes) written as adaptive query trees over the paired oracle. The probe loop
has a fuel bound `F`; if the gap tests pass (geometry, `CertExists`) and `F` exceeds the number
of atoms of the actual run, the tree computes `accSolve` with exactly `atoms + grads` queries
(`accSolveT_spec`). Every probe costs at least one query, so `F = T + 1` suffices for a run with
at most `T` calls. -/

namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open QTree

section AccelTree
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stage after a probe as a query tree: step `0` reuses the probe answer `first`. -/
noncomputable def stageAfterProbeT (y c u p₀ first : E) (h B : ℝ) :
    ℕ → QTree (E × E) (ℝ × E × E) (StageState E)
  | 0 => .done ⟨p₀, p₀, c, 0⟩
  | i + 1 => (stageAfterProbeT y c u p₀ first h B i).bind fun prev =>
    ((if i = 0 then QTree.done first else
      atomT ((mass B i / (mass B i + ((i:ℝ)+1)/(2*B))) • prev.w
        + ((((i:ℝ)+1)/(2*B)) / (mass B i + ((i:ℝ)+1)/(2*B))) • prev.z)) :
        QTree (E × E) (ℝ × E × E) E).bind fun s =>
    .done
      (let A := mass B i
       let a := ((i:ℝ)+1)/(2*B)
       let p := (A/(A+a)) • prev.w + (a/(A+a)) • prev.z
       let avg := (A/(A+a)) • prev.avg + (a/(A+a)) • s
       ⟨halfProj u h (p-B⁻¹ • (p+s-y)), halfProj u h ((1+(A+a))⁻¹ • (p₀+(A+a) • (y-avg))), avg,
        prev.calls+1⟩)

lemma stageAfterProbe_calls (atom : E → E) (y c u p₀ first : E) (h B : ℝ) (i : ℕ) :
    (stageAfterProbe atom y c u p₀ first h B i).calls = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [stageAfterProbe]; rw [ih]

lemma stageAfterProbeT_spec (O : E × E → ℝ × E × E) (y c u p₀ first : E) (h B : ℝ) (i : ℕ) :
    eval O (stageAfterProbeT y c u p₀ first h B i) = stageAfterProbe (atomOf O) y c u p₀ first h B i ∧
    calls O (stageAfterProbeT y c u p₀ first h B i) = i - 1 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hi : i = 0
    · subst hi
      refine ⟨?_, ?_⟩
      · rw [stageAfterProbeT, eval_bind, h1, ite_eq_left rfl, eval_bind, eval_done, eval_done]; rfl
      · rw [stageAfterProbeT, calls_bind, h2, h1, ite_eq_left rfl, calls_bind, eval_done, calls_done,
          calls_done]
    · refine ⟨?_, ?_⟩
      · rw [stageAfterProbeT, eval_bind, h1, ite_eq_right hi, eval_bind, eval_atomT, eval_done]
        simp only [stageAfterProbe, ite_eq_right hi]
      · rw [stageAfterProbeT, calls_bind, h2, h1, ite_eq_right hi, calls_bind, calls_atomT, calls_done]
        omega

/-- The probe loop with fuel `F`, starting at probe index `j`: query the atom in the
probe direction, stop if the duality-gap test passes, otherwise run the next stage. -/
noncomputable def probeLoopT (y c u : E) (D α e : ℝ) :
    ℕ → ℕ → ProjectionProbe E → QTree (E × E) (ℝ × E × E) (ProjectionProbe E × E)
  | 0, _, p => .done (p, p.dir)
  | F + 1, j, p => (atomT p.dir).bind fun a => by
      classical
      exact if projCert y p.point p.dir a ≤ e^2/2 then .done (p, a) else
        (stageAfterProbeT y c u p.dir a (height D j) (1+α⁻¹/height D j)
            (stageLength (1+α⁻¹/height D j))).bind fun st =>
          probeLoopT y c u D α e F (j+1) ⟨segProj y c st.avg, st.w, p.spent + st.calls⟩

lemma stageLength_pos {B : ℝ} (hB : 1 ≤ B) : 0 < stageLength B := by
  unfold stageLength
  have : (1:ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.2 hB
  exact Nat.ceil_pos.2 (by linarith)

end AccelTree
end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open QTree

section AccelTree2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma probes_succ (atom : E → E) (y c u : E) (D α : ℝ) (j : ℕ) :
    probes atom y c u D α (j+1) =
      ⟨segProj y c (stageAfterProbe atom y c u (probes atom y c u D α j).dir
          (atom (probes atom y c u D α j).dir) (height D j) (1+α⁻¹/height D j)
          (stageLength (1+α⁻¹/height D j))).avg,
        (stageAfterProbe atom y c u (probes atom y c u D α j).dir
          (atom (probes atom y c u D α j).dir) (height D j) (1+α⁻¹/height D j)
          (stageLength (1+α⁻¹/height D j))).w,
        (probes atom y c u D α j).spent + stageLength (1+α⁻¹/height D j)⟩ := by
  rw [probes, stageAfterProbe_calls]

lemma one_le_stageB {D α : ℝ} (hD : 0 < D) (ha : 0 < α) (j : ℕ) : 1 ≤ 1+α⁻¹/height D j := by
  have := height_pos hD j
  have : 0 ≤ α⁻¹/height D j := by positivity
  linarith

lemma probes_spent_ge (atom : E → E) (y c u : E) {D α : ℝ} (hD : 0 < D) (ha : 0 < α) (j : ℕ) :
    j ≤ (probes atom y c u D α j).spent := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [probes_succ]
    have := stageLength_pos (one_le_stageB hD ha j)
    simp only; omega

lemma probeLoopT_spec (O : E × E → ℝ × E × E) (y c u : E) {D α e : ℝ} (hD : 0 < D) (ha : 0 < α)
    {jstar : ℕ}
    (hgood : projCert y (probes (atomOf O) y c u D α jstar).point (probes (atomOf O) y c u D α jstar).dir
      (atomOf O (probes (atomOf O) y c u D α jstar).dir) ≤ e^2/2)
    (hbad : ∀ i < jstar, ¬ projCert y (probes (atomOf O) y c u D α i).point
      (probes (atomOf O) y c u D α i).dir (atomOf O (probes (atomOf O) y c u D α i).dir) ≤ e^2/2) :
    ∀ (F j : ℕ), j ≤ jstar → jstar < j + F →
      eval O (probeLoopT y c u D α e F j (probes (atomOf O) y c u D α j)) =
        (probes (atomOf O) y c u D α jstar, atomOf O (probes (atomOf O) y c u D α jstar).dir) ∧
      calls O (probeLoopT y c u D α e F j (probes (atomOf O) y c u D α j))
        + (probes (atomOf O) y c u D α j).spent = (probes (atomOf O) y c u D α jstar).spent + 1 := by
  intro F
  induction F with
  | zero => intro j h1 h2; omega
  | succ F ih =>
    intro j h1 h2
    rw [probeLoopT, eval_bind, calls_bind, eval_atomT, calls_atomT]
    by_cases hj : j = jstar
    · subst hj
      constructor
      · simp only [ite_eq_left hgood, eval_done]
      · simp only [ite_eq_left hgood, calls_done]; omega
    · have hlt : j < jstar := lt_of_le_of_ne h1 hj
      simp only [ite_eq_right (hbad j hlt)]
      have hs := stageAfterProbeT_spec O y c u (probes (atomOf O) y c u D α j).dir
        (atomOf O (probes (atomOf O) y c u D α j).dir) (height D j) (1+α⁻¹/height D j)
        (stageLength (1+α⁻¹/height D j))
      rw [eval_bind, calls_bind, hs.1, hs.2, stageAfterProbe_calls]
      have hnext : (⟨segProj y c (stageAfterProbe (atomOf O) y c u (probes (atomOf O) y c u D α j).dir
          (atomOf O (probes (atomOf O) y c u D α j).dir) (height D j) (1+α⁻¹/height D j)
          (stageLength (1+α⁻¹/height D j))).avg,
          (stageAfterProbe (atomOf O) y c u (probes (atomOf O) y c u D α j).dir
          (atomOf O (probes (atomOf O) y c u D α j).dir) (height D j) (1+α⁻¹/height D j)
          (stageLength (1+α⁻¹/height D j))).w,
          (probes (atomOf O) y c u D α j).spent + stageLength (1+α⁻¹/height D j)⟩ : ProjectionProbe E)
          = probes (atomOf O) y c u D α (j+1) := (probes_succ _ _ _ _ _ _ j).symm
      rw [hnext]
      obtain ⟨e1, e2⟩ := ih (j+1) (by omega) (by omega)
      refine ⟨e1, ?_⟩
      have hN := stageLength_pos (one_le_stageB hD ha j)
      have hsp := probes_succ (atomOf O) y c u D α j
      have hspent : (probes (atomOf O) y c u D α (j+1)).spent =
          (probes (atomOf O) y c u D α j).spent + stageLength (1+α⁻¹/height D j) := by rw [hsp]
      omega

/-- `certPair` as a query tree with fuel `F` for the probe loop. -/
noncomputable def certPairT (y c : E) (D α e : ℝ) (F : ℕ) : QTree (E × E) (ℝ × E × E) (E × E × ℕ) := by
  classical
  exact if y = c then .done (c, 0, 0) else
    (probeLoopT y c (‖y-c‖⁻¹ • (y-c)) D α e F 0
        ⟨c, halfProj (‖y-c‖⁻¹ • (y-c)) D (y-c), 0⟩).bind fun pa =>
      .done (pa.1.point,
        (if qval y pa.1.point ≤ qval y pa.1.point+atomModel y pa.1.dir pa.2 then 0 else pa.1.dir),
        pa.1.spent+1)

lemma certPairT_spec (O : E × E → ℝ × E × E) (y c : E) {D α e : ℝ} (hD : 0 < D) (ha : 0 < α)
    {F : ℕ}
    (hex : y ≠ c → ∃ j, projCert y (probes (atomOf O) y c (‖y-c‖⁻¹ • (y-c)) D α j).point
      (probes (atomOf O) y c (‖y-c‖⁻¹ • (y-c)) D α j).dir
      (atomOf O (probes (atomOf O) y c (‖y-c‖⁻¹ • (y-c)) D α j).dir) ≤ e^2/2)
    (hF : (certPair (atomOf O) y c D α e).2.2 ≤ F) :
    eval O (certPairT y c D α e F) = certPair (atomOf O) y c D α e ∧
    calls O (certPairT y c D α e F) = (certPair (atomOf O) y c D α e).2.2 := by
  classical
  by_cases hyc : y = c
  · simp [certPairT, certPair, hyc]
  · set u := ‖y-c‖⁻¹ • (y-c) with hu
    set seq := probes (atomOf O) y c u D α with hseq
    let good := {j : ℕ | projCert y (seq j).point (seq j).dir (atomOf O (seq j).dir) ≤ e^2/2}
    obtain ⟨j₀, hj₀⟩ := hex hyc
    have hne : good.Nonempty := ⟨j₀, hj₀⟩
    set jstar := sInf good with hjs
    have hgood : jstar ∈ good := Nat.sInf_mem hne
    have hbad : ∀ i < jstar, i ∉ good := fun i hi => Nat.notMem_of_lt_sInf hi
    have hcp : certPair (atomOf O) y c D α e =
        ((seq jstar).point,
          (if qval y (seq jstar).point ≤ qval y (seq jstar).point + atomModel y (seq jstar).dir
            (atomOf O (seq jstar).dir) then 0 else (seq jstar).dir), (seq jstar).spent+1) := by
      unfold certPair; rw [ite_eq_right hyc]
    rw [hcp] at hF ⊢
    have hjF : jstar < 0 + F := by
      have h1 : jstar ≤ (seq jstar).spent := probes_spent_ge (atomOf O) y c u hD ha jstar
      simp only at hF; omega
    have h0 : (⟨c, halfProj u D (y-c), 0⟩ : ProjectionProbe E) = seq 0 := rfl
    have hl := probeLoopT_spec O y c u hD ha (jstar := jstar) hgood hbad F 0 (Nat.zero_le _) hjF
    simp only [certPairT, ite_eq_right hyc]
    rw [← hu, h0, eval_bind, calls_bind, hl.1, eval_done, calls_done]
    refine ⟨rfl, ?_⟩
    have h2 := hl.2
    have e1 : (probes (atomOf O) y c u D α jstar).spent = (seq jstar).spent := rfl
    have e0 : (probes (atomOf O) y c u D α 0).spent = 0 := rfl
    change calls O (probeLoopT y c u D α e F 0 (probes (atomOf O) y c u D α 0)) + 0 =
      (probes (atomOf O) y c u D α jstar).spent + 1
    omega

end AccelTree2
end Lemmata.LinearOracleStronglyConvex.Proof
namespace Lemmata.LinearOracleStronglyConvex.Proof
open scoped InnerProductSpace
open QTree

section AccelTree3
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The test set of `certPair` is nonempty (the hypothesis supplied by the geometry). -/
def CertExists (atom : E → E) (c : E) (D α : ℝ) : Prop :=
  ∀ (e : ℝ) (t : E), 0 < e → e ≤ D → t ≠ c → ∃ j,
    projCert t (probes atom t c (‖t-c‖⁻¹ • (t-c)) D α j).point
      (probes atom t c (‖t-c‖⁻¹ • (t-c)) D α j).dir
      (atom (probes atom t c (‖t-c‖⁻¹ • (t-c)) D α j).dir) ≤ e^2/2

noncomputable def accStepT (c : E) (L α D e : ℝ) (F k : ℕ) (st : AccState E) :
    QTree (E × E) (ℝ × E × E) (AccState E) :=
  (gradT ((1-2/((k:ℝ)+2)) • st.y + (2/((k:ℝ)+2)) • st.v)).bind fun gz =>
  (certPairT (st.v - (2*L/((k:ℝ)+1))⁻¹ • gz) c D α e F).bind fun out =>
  .done ⟨(1-2/((k:ℝ)+2)) • st.y + (2/((k:ℝ)+2)) • out.1,
    (st.v - (2*L/((k:ℝ)+1))⁻¹ • gz) - out.2.1, st.atoms + out.2.2, st.grads + 1⟩

lemma accStepT_spec (O : E × E → ℝ × E × E) (c : E) {L α D e : ℝ} (hD : 0 < D) (ha : 0 < α)
    (he : 0 < e) (heD : e ≤ D) (hex : CertExists (atomOf O) c D α) {F : ℕ} (k : ℕ) (st : AccState E)
    (hF : (accStep (atomOf O) (gradOf O) c L α D e k st).atoms ≤ F) :
    eval O (accStepT c L α D e F k st) = accStep (atomOf O) (gradOf O) c L α D e k st ∧
    calls O (accStepT c L α D e F k st) + st.atoms + st.grads =
      (accStep (atomOf O) (gradOf O) c L α D e k st).atoms +
      (accStep (atomOf O) (gradOf O) c L α D e k st).grads := by
  set t := st.v - (2*L/((k:ℝ)+1))⁻¹ • gradOf O ((1-2/((k:ℝ)+2)) • st.y + (2/((k:ℝ)+2)) • st.v)
  have hcnt : (certPair (atomOf O) t c D α e).2.2 ≤ F := by
    have : (accStep (atomOf O) (gradOf O) c L α D e k st).atoms =
        st.atoms + (certPair (atomOf O) t c D α e).2.2 := rfl
    omega
  have hc := certPairT_spec O t c hD ha (e := e) (fun h => hex e t he heD h) hcnt
  refine ⟨?_, ?_⟩
  · rw [accStepT, eval_bind, eval_gradT, eval_bind, hc.1, eval_done]; rfl
  · rw [accStepT, calls_bind, eval_gradT, calls_gradT, calls_bind, hc.1, hc.2, calls_done]
    show 1 + ((certPair (atomOf O) t c D α e).2.2 + 0) + st.atoms + st.grads =
      (st.atoms + (certPair (atomOf O) t c D α e).2.2) + (st.grads + 1)
    omega

noncomputable def accPhaseT (c : E) (L α D e : ℝ) (F : ℕ) (st₀ : AccState E) :
    ℕ → QTree (E × E) (ℝ × E × E) (AccState E)
  | 0 => .done st₀
  | k + 1 => (accPhaseT c L α D e F st₀ k).bind (accStepT c L α D e F k)

lemma accPhase_atoms_mono (atom g : E → E) (c : E) (L α D e : ℝ) (st₀ : AccState E) (k : ℕ) :
    (accPhase atom g c L α D e st₀ k).atoms ≤ (accPhase atom g c L α D e st₀ (k+1)).atoms := by
  show _ ≤ (accStep atom g c L α D e k (accPhase atom g c L α D e st₀ k)).atoms
  exact Nat.le_add_right _ _

lemma accPhaseT_spec (O : E × E → ℝ × E × E) (c : E) {L α D e : ℝ} (hD : 0 < D) (ha : 0 < α)
    (he : 0 < e) (heD : e ≤ D) (hex : CertExists (atomOf O) c D α) {F : ℕ} (st₀ : AccState E) :
    ∀ k, (accPhase (atomOf O) (gradOf O) c L α D e st₀ k).atoms ≤ F →
      eval O (accPhaseT c L α D e F st₀ k) = accPhase (atomOf O) (gradOf O) c L α D e st₀ k ∧
      calls O (accPhaseT c L α D e F st₀ k) + st₀.atoms + st₀.grads =
        (accPhase (atomOf O) (gradOf O) c L α D e st₀ k).atoms +
        (accPhase (atomOf O) (gradOf O) c L α D e st₀ k).grads := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, by simp [accPhaseT, accPhase]⟩
  | succ k ih =>
    intro hF
    have hmono := accPhase_atoms_mono (atomOf O) (gradOf O) c L α D e st₀ k
    obtain ⟨h1, h2⟩ := ih (le_trans hmono hF)
    have hs := accStepT_spec O c hD ha he heD hex (F := F) k
      (accPhase (atomOf O) (gradOf O) c L α D e st₀ k) hF
    refine ⟨?_, ?_⟩
    · rw [accPhaseT, eval_bind, h1, hs.1]; rfl
    · rw [accPhaseT, calls_bind, h1]
      have e1 : accPhase (atomOf O) (gradOf O) c L α D e st₀ (k+1) =
          accStep (atomOf O) (gradOf O) c L α D e k (accPhase (atomOf O) (gradOf O) c L α D e st₀ k) := rfl
      rw [e1]; omega

noncomputable def accRunT (c : E) (L α D H : ℝ) (N : ℕ) (start : E) (F : ℕ) :
    ℕ → QTree (E × E) (ℝ × E × E) (AccState E)
  | 0 => .done ⟨start, start, 2, 1⟩
  | s + 1 => (accRunT c L α D H N start F s).bind fun prev =>
    (accPhaseT c L α D (accTol L D H N s) F ⟨prev.y, prev.y, prev.atoms, prev.grads⟩ N).bind fun st =>
      .done ⟨st.y, st.y, st.atoms, st.grads⟩

lemma accTol_pos {L D H : ℝ} (hL : 0 < L) (hD : 0 < D) (hH : 0 < H) (N s : ℕ) :
    0 < accTol L D H N s ∧ accTol L D H N s ≤ D := by
  unfold accTol
  refine ⟨lt_min hD (Real.sqrt_pos.2 (by positivity)), min_le_left _ _⟩

lemma accPhase_atoms_ge (atom g : E → E) (c : E) (L α D e : ℝ) (st₀ : AccState E) :
    ∀ k, st₀.atoms ≤ (accPhase atom g c L α D e st₀ k).atoms := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (accPhase_atoms_mono atom g c L α D e st₀ k)

lemma accRun_atoms_mono (atom g : E → E) (c : E) (L α D H : ℝ) (N : ℕ) (start : E) (s : ℕ) :
    (accRun atom g c L α D H N start s).atoms ≤ (accRun atom g c L α D H N start (s+1)).atoms :=
  accPhase_atoms_ge atom g c L α D (accTol L D H N s) ⟨(accRun atom g c L α D H N start s).y,
    (accRun atom g c L α D H N start s).y, (accRun atom g c L α D H N start s).atoms,
    (accRun atom g c L α D H N start s).grads⟩ N

lemma accRunT_spec (O : E × E → ℝ × E × E) (c : E) {L α D H : ℝ} (hL : 0 < L) (hD : 0 < D)
    (ha : 0 < α) (hH : 0 < H) (hex : CertExists (atomOf O) c D α) (N : ℕ) (start : E) {F : ℕ} :
    ∀ s, (accRun (atomOf O) (gradOf O) c L α D H N start s).atoms ≤ F →
      eval O (accRunT c L α D H N start F s) = accRun (atomOf O) (gradOf O) c L α D H N start s ∧
      calls O (accRunT c L α D H N start F s) + 3 =
        (accRun (atomOf O) (gradOf O) c L α D H N start s).atoms +
        (accRun (atomOf O) (gradOf O) c L α D H N start s).grads := by
  intro s
  induction s with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ s ih =>
    intro hF
    have hmono := accRun_atoms_mono (atomOf O) (gradOf O) c L α D H N start s
    obtain ⟨h1, h2⟩ := ih (le_trans hmono hF)
    obtain ⟨he, heD⟩ := accTol_pos hL hD hH N s
    set prev := accRun (atomOf O) (gradOf O) c L α D H N start s with hprev
    have hrun : accRun (atomOf O) (gradOf O) c L α D H N start (s+1) =
        let st := accPhase (atomOf O) (gradOf O) c L α D (accTol L D H N s)
          ⟨prev.y, prev.y, prev.atoms, prev.grads⟩ N
        ⟨st.y, st.y, st.atoms, st.grads⟩ := rfl
    have hF' : (accPhase (atomOf O) (gradOf O) c L α D (accTol L D H N s)
        ⟨prev.y, prev.y, prev.atoms, prev.grads⟩ N).atoms ≤ F := by
      rw [hrun] at hF; exact hF
    have hp := accPhaseT_spec O c hD ha he heD hex (F := F) ⟨prev.y, prev.y, prev.atoms, prev.grads⟩ N hF'
    refine ⟨?_, ?_⟩
    · rw [accRunT, eval_bind, h1, eval_bind, hp.1, eval_done, hrun]
    · rw [accRunT, calls_bind, h1, calls_bind, hp.1, calls_done, hrun]
      have := hp.2
      simp only at this ⊢
      omega

noncomputable def accSolveT (xin : E) (L μ α D ε : ℝ) (F : ℕ) :
    QTree (E × E) (ℝ × E × E) (AccState E) := by
  classical
  exact (gradT xin).bind fun gin =>
    if gin = 0 then .done ⟨xin, xin, 0, 1⟩ else
    (atomT (-gin)).bind fun a => (atomT gin).bind fun b =>
    accRunT ((1/2:ℝ) • a + (1/2:ℝ) • b) L α D (L*D^2/2) (accLength (L/μ))
      (segProj (xin-L⁻¹ • gin) xin a) F (outerLength (L*D^2/2) (1/2) ε)

/-- The accelerated solver as a query tree: if the gap tests of the run pass (geometry) and the
fuel exceeds the number of atoms, the tree computes `accSolve` with exactly `atoms + grads`
queries. -/
theorem accSolveT_spec (O : E × E → ℝ × E × E) (xin : E) {L μ α D ε : ℝ} (hL : 0 < L)
    (hD : 0 < D) (ha : 0 < α)
    (hex : gradOf O xin ≠ 0 → CertExists (atomOf O)
      ((1/2:ℝ) • atomOf O (-gradOf O xin) + (1/2:ℝ) • atomOf O (gradOf O xin)) D α)
    {F : ℕ} (hF : (accSolve (atomOf O) (gradOf O) xin L μ α D ε).atoms ≤ F) :
    eval O (accSolveT xin L μ α D ε F) = accSolve (atomOf O) (gradOf O) xin L μ α D ε ∧
    calls O (accSolveT xin L μ α D ε F) =
      (accSolve (atomOf O) (gradOf O) xin L μ α D ε).atoms +
      (accSolve (atomOf O) (gradOf O) xin L μ α D ε).grads := by
  classical
  simp only [accSolveT, accSolve]
  rw [eval_bind, calls_bind, eval_gradT, calls_gradT]
  by_cases h0 : gradOf O xin = 0
  · simp [h0]
  · have hs : accSolve (atomOf O) (gradOf O) xin L μ α D ε = accRun (atomOf O) (gradOf O)
        ((1/2:ℝ) • atomOf O (-gradOf O xin) + (1/2:ℝ) • atomOf O (gradOf O xin)) L α D (L*D^2/2)
        (accLength (L/μ)) (segProj (xin-L⁻¹ • gradOf O xin) xin (atomOf O (-gradOf O xin)))
        (outerLength (L*D^2/2) (1/2) ε) := by
      simp only [accSolve, h0, ite_false]
    rw [hs] at hF
    simp only [h0, ite_false]
    rw [eval_bind, calls_bind, eval_atomT, calls_atomT, eval_bind, calls_bind, eval_atomT,
      calls_atomT]
    have hH : 0 < L*D^2/2 := by positivity
    have hr := accRunT_spec O ((1/2:ℝ) • atomOf O (-gradOf O xin) + (1/2:ℝ) • atomOf O (gradOf O xin))
      hL hD ha hH (hex h0) (accLength (L/μ)) (segProj (xin-L⁻¹ • gradOf O xin) xin (atomOf O (-gradOf O xin)))
      (F := F) _ hF
    refine ⟨hr.1, ?_⟩
    have := hr.2
    omega

end AccelTree3
end Lemmata.LinearOracleStronglyConvex.Proof
