module

public import Lemmata.PolyhedralPPAD.Complexity.ThreeE

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The matching of the compiled instance on codes

The three-colour construction lifts a matching `Mv` on the variables to the
edges: `port v ← port w` whenever `v ← w` (`OccSystem.lift`, with `port v = (⟨v, 0⟩, 0)`).
On codes (`liftC`, `liftC_rk`): an edge code is a port iff it is an occurrence edge of colour
`0` at occurrence index `0`, and then the source is `port` of the source of `Mv`, computed by a
code map `mC` of `Mv.src`. The values of `Option` are coded `none ↦ [0]`, `some x ↦ 1 :: rk x`.

* Class (2): `Mv = Ports.M` (target unit `u` reads source unit `u`), `mC2`/`mC2_rk`.
* Class (1): `Mv = Reindex.push inl Ports.M` on the padded variables, `mC1`/`mC1_rk`.
-/

namespace Lemmata.PolyhedralPPAD.MatchE

open Finset Ranked Enum TermE AllowE GraphData Compiler ThreeE Superstring.BitCode
  Superstring.BitCode.Poly

/-- The code of `port v`. -/
def portC (vc : List ℕ) : List ℕ := 0 :: Enum.pc (Enum.pc vc [0]) [0]

/-- **The source of the lifted matching on codes.** -/
def liftC (mC : List ℕ → List ℕ) (ec : List ℕ) : List ℕ :=
  if AllowE.entry ec 0 = 0 ∧ eCol ec = 0 ∧ AllowE.entry (psnd (eOcc ec)) 0 = 0 then
    (if AllowE.entry (mC (pfst (eOcc ec))) 0 = 0 then [0]
     else 1 :: portC ((mC (pfst (eOcc ec))).drop 1))
  else [0]

section Lift

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] [Ranked V]
  [Ranked R] (T : OccSystem V R)

lemma rk_port (v : V) : rk (T.port v) = portC (rk v) := rfl

/-- **`liftC` computes the source of `T.lift Mv`.** -/
theorem liftC_rk (Mv : Matching V) (mC : List ℕ → List ℕ) (hm : ∀ v, mC (rk v) = rk (Mv.src v))
    (e : T.EH) : liftC mC (rk e) = rk ((T.lift Mv).src e) := by
  by_cases hp : ∃ v, T.port v = e
  · obtain ⟨v, rfl⟩ := hp
    have hex : ∃ w, T.port w = T.port v := ⟨v, rfl⟩
    have hc : hex.choose = v := T.port_inj hex.choose_spec
    have hs : (T.lift Mv).src (T.port v) = (Mv.src v).map T.port := by
      show (if h : ∃ w, T.port w = T.port v then (Mv.src h.choose).map T.port else none) = _
      rw [dif_pos hex, hc]
    rw [hs, rk_port]
    simp only [liftC, portC, eOcc, eCol, CodedSys.entry_cons_zero, List.drop_succ_cons,
      List.drop_zero, pfst_pc, psnd_pc, and_self, ↓reduceIte, hm]
    rcases Mv.src v with _ | w
    · rfl
    · rfl
  · rw [OccSystem.lift_src_other _ _ _ (fun v hv => hp ⟨v, hv⟩)]
    show liftC mC (rk e) = [0]
    rcases e with ⟨⟨v, k⟩, c⟩ | ⟨o, f, ij⟩
    · show liftC mC (0 :: Enum.pc (Enum.pc (rk v) [k.val]) [c.val]) = [0]
      have : ¬ (c.val = 0 ∧ k.val = 0) := by
        rintro ⟨h1, h2⟩
        exact hp ⟨v, by
          have hk : k = 0 := Fin.ext h2
          have hc : c = 0 := Fin.ext h1
          subst hk hc; rfl⟩
      simp only [liftC, eOcc, eCol, CodedSys.entry_cons_zero, List.drop_succ_cons, List.drop_zero,
        pfst_pc, psnd_pc, true_and]
      rw [if_neg this]
    · show liftC mC (1 :: _) = [0]
      simp [liftC, AllowE.entry]

end Lift

/-- `liftC_rk` for the occurrence system of a row system. -/
theorem liftS_rk (S : RowSys) (h : S.Covers) (Mv : Matching S.V) (mC : List ℕ → List ℕ)
    (hm : ∀ v, mC (rk v) = rk (Mv.src v)) (e : (S.toOcc h).EH) :
    liftC mC (rk e) = rk (((S.toOcc h).lift Mv).src e) :=
  liftC_rk _ Mv mC hm e

/-! ### The two port matchings -/

/-- `Ports.M` on codes: a target unit reads its source unit. -/
def mC2 (vc : List ℕ) : List ℕ :=
  if AllowE.entry vc 0 = 1 ∧ AllowE.entry vc 1 = 1 ∧ AllowE.entry vc 2 = 0 then
    1 :: 1 :: 1 :: 1 :: vc.drop 3
  else [0]

/-- The embedding of the port variables into the padded variables. -/
def inlE (S : RowSys) (k : S.V → S.V → ℤ) :
    (Ports.portSys S k).V ↪ (Pad.pad (Ports.portSys S k)).V := ⟨Sum.inl, Sum.inl_injective⟩

/-- `Reindex.push inl Ports.M` on codes (class (1), padded variables). -/
def mC1 (vc : List ℕ) : List ℕ :=
  if AllowE.entry vc 0 = 0 ∧ AllowE.entry (mC2 (vc.drop 1)) 0 = 1 then
    1 :: 0 :: (mC2 (vc.drop 1)).drop 1
  else [0]

theorem mC2_rk (S : RowSys) (k : S.V → S.V → ℤ) (v : (Ports.portSys S k).V) :
    mC2 (rk v) = rk ((Ports.M S k).src v) := by
  rcases v with v | v | u | u
  · show mC2 (0 :: rk v) = [0]
    simp [mC2, AllowE.entry]
  · show mC2 (1 :: 0 :: rk v) = [0]
    simp [mC2, AllowE.entry]
  · show mC2 (1 :: 1 :: 0 :: rk u) = 1 :: 1 :: 1 :: 1 :: rk u
    simp [mC2, AllowE.entry]
  · show mC2 (1 :: 1 :: 1 :: rk u) = [0]
    simp [mC2, AllowE.entry]

theorem mC1_rk (S : RowSys) (k : S.V → S.V → ℤ) (v : (Pad.pad (Ports.portSys S k)).V) :
    mC1 (rk v) = rk ((Reindex.push (inlE S k) (Ports.M S k)).src v) := by
  rcases v with v | v | j
  · have hex : ∃ a, inlE S k a = Sum.inl v := ⟨v, rfl⟩
    have hc : hex.choose = v := Sum.inl_injective hex.choose_spec
    have hs : (Reindex.push (inlE S k) (Ports.M S k)).src (Sum.inl v) =
        ((Ports.M S k).src v).map (inlE S k) := by
      unfold Reindex.push
      simp only
      rw [dif_pos hex, hc]
    rw [hs]
    show mC1 (0 :: rk v) = _
    have h2 := mC2_rk S k v
    simp only [mC1, CodedSys.entry_cons_zero, List.drop_succ_cons, List.drop_zero, h2, true_and]
    rcases (Ports.M S k).src v with _ | w
    · simp [AllowE.entry]; rfl
    · simp [AllowE.entry]; rfl
  · have hne : ¬ ∃ a, inlE S k a = Sum.inr (Sum.inl v) := fun ⟨a, ha⟩ => by cases ha
    have hs : (Reindex.push (inlE S k) (Ports.M S k)).src (Sum.inr (Sum.inl v)) = none := by
      unfold Reindex.push; simp only; exact dif_neg hne
    rw [hs]
    show mC1 (1 :: _) = [0]
    simp [mC1, AllowE.entry]
  · have hne : ¬ ∃ a, inlE S k a = Sum.inr (Sum.inr j) := fun ⟨a, ha⟩ => by cases ha
    have hs : (Reindex.push (inlE S k) (Ports.M S k)).src (Sum.inr (Sum.inr j)) = none := by
      unfold Reindex.push; simp only; exact dif_neg hne
    rw [hs]
    show mC1 (1 :: _) = [0]
    simp [mC1, AllowE.entry]

/-! ### Cost -/

attribute [local irreducible] AllowE.entry pfst psnd in
theorem poly_liftC {mC : List ℕ → List ℕ} (hm : Poly mC) : Poly (liftC mC) := by
  unfold liftC portC eOcc eCol
  have hd : Poly (fun c : List ℕ => c.drop 1) := Poly.drop.comp ((const 1).pair Poly.id)
  have hmo : Poly (fun c : List ℕ => mC (pfst (pfst (c.drop 1)))) := hm.comp (pfstFn (pfstFn hd))
  exact iteP (andP (eqFn (LenE.entryFn Poly.id (const 0)) (const 0))
      (andP (eqFn (LenE.entryFn (psndFn hd) (const 0)) (const 0))
        (eqFn (LenE.entryFn (psndFn (pfstFn hd)) (const 0)) (const 0))))
    (iteP (eqFn (LenE.entryFn hmo (const 0)) (const 0)) (const _)
      (TermE.consFn' (const 1) (TermE.consFn' (const 0)
        (pcFn (pcFn (Poly.drop.comp ((const 1).pair hmo)) (const _)) (const _)))))
    (const _)

attribute [local irreducible] AllowE.entry in
theorem poly_mC2 : Poly mC2 := by
  unfold mC2
  exact iteP (andP (eqFn (LenE.entryFn Poly.id (const 0)) (const 1))
      (andP (eqFn (LenE.entryFn Poly.id (const 1)) (const 1))
        (eqFn (LenE.entryFn Poly.id (const 2)) (const 0))))
    (TermE.consFn' (const 1) (TermE.consFn' (const 1) (TermE.consFn' (const 1)
      (TermE.consFn' (const 1) (Poly.drop.comp ((const 3).pair Poly.id))))))
    (const _)

attribute [local irreducible] AllowE.entry mC2 in
theorem poly_mC1 : Poly mC1 := by
  unfold mC1
  have h2 : Poly (fun c : List ℕ => mC2 (c.drop 1)) :=
    poly_mC2.comp (Poly.drop.comp ((const 1).pair Poly.id))
  exact iteP (andP (eqFn (LenE.entryFn Poly.id (const 0)) (const 0))
      (eqFn (LenE.entryFn h2 (const 0)) (const 1)))
    (TermE.consFn' (const 1) (TermE.consFn' (const 0) (Poly.drop.comp ((const 1).pair h2))))
    (const _)

/-! ### The instances -/

open PortsE

/-- Named instances: synthesis through `SA E` otherwise fails. They are the structure fields. -/
noncomputable instance instDV2 (E : EndOfLine) : DecidableEq (Ports.portSys (SA E) (kA E)).V :=
  (Ports.portSys (SA E) (kA E)).dV
noncomputable instance instDV1 (E : EndOfLine) :
    DecidableEq (Pad.pad (Ports.portSys (SA E) (kA E))).V := (Pad.pad (Ports.portSys (SA E) (kA E))).dV
noncomputable instance instDR2 (E : EndOfLine) : DecidableEq (Ports.portSys (SA E) (kA E)).R :=
  (Ports.portSys (SA E) (kA E)).dR
/-- The rank code of the edges of an occurrence system of a row system (structural). -/
noncomputable def rkEH (S : RowSys) (h : S.Covers) : Ranked (S.toOcc h).EH := inferInstance

noncomputable instance instRkEH1 (E : EndOfLine) :
    Ranked ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH := rkEH _ _
noncomputable instance instRkEH2 (E : EndOfLine) :
    Ranked ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).EH := rkEH _ _

noncomputable instance instDR1 (E : EndOfLine) :
    DecidableEq (Pad.pad (Ports.portSys (SA E) (kA E))).R := (Pad.pad (Ports.portSys (SA E) (kA E))).dR


/-! ### Agreement for the two actual instances

The statements fix the rank code of the edges as `rkEH` (the structural code, `= instRkEH1 E`,
`instRkEH2 E` by `rfl`): unifying the named instance with the structural one after `SA E` is
substituted unfolds `SA E` and does not terminate in the heartbeat budget, so the agreement is
proved for a generic row system and specialised. `lift1_eq`, `lift2_eq` identify the matchings
with those of the compiled instances, by `rfl`. -/

/-- Class (1) source on codes, for any `S`, `k`. -/
theorem src1_gen (S : RowSys) (k : S.V → S.V → ℤ)
    (e : ((Pad.pad (Ports.portSys S k)).toOcc Pad.covers).EH) :
    letI := rkEH (Pad.pad (Ports.portSys S k)) Pad.covers
    liftC mC1 (rk e) = rk ((((Pad.pad (Ports.portSys S k)).toOcc Pad.covers).lift
      (Reindex.push (inlE S k) (Ports.M S k))).src e) :=
  liftS_rk _ Pad.covers _ mC1 (mC1_rk S k) e

/-- Class (2) source on codes, for any `S`, `k`. -/
theorem src2_gen (S : RowSys) (k : S.V → S.V → ℤ) (h : (Ports.portSys S k).Covers)
    (e : ((Ports.portSys S k).toOcc h).EH) :
    letI := rkEH (Ports.portSys S k) h
    liftC mC2 (rk e) = rk ((((Ports.portSys S k).toOcc h).lift (Ports.M S k)).src e) :=
  liftS_rk _ h _ mC2 (mC2_rk S k) e

/-- The lifted matching of class (1) (`Compilable.compile`, before `Reindex`). -/
lemma lift1_eq (E : EndOfLine) : (Asm.QE E).toCompilerInput.toCompilable.T.lift
      (Asm.QE E).toCompilerInput.toCompilable.Mv =
    ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).lift
      (Reindex.push (inlE (SA E) (kA E)) (Ports.M (SA E) (kA E))) := rfl

/-- The lifted matching of class (2) (`QuadInput.full`, before `Reindex`). -/
lemma lift2_eq (E : EndOfLine) : (Asm.QE E).TP.lift (Ports.M (Asm.QE E).S (Asm.QE E).k) =
    ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).lift (Ports.M (SA E) (kA E)) := rfl

/-- **Class (1)**: the matching source of the padded instance on codes is `liftC mC1`. -/
theorem src1_rk (E : EndOfLine)
    (e : ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH) :
    letI := rkEH (Pad.pad (Ports.portSys (SA E) (kA E))) Pad.covers
    liftC mC1 (rk e) = rk ((((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).lift
      (Reindex.push (inlE (SA E) (kA E)) (Ports.M (SA E) (kA E)))).src e) :=
  src1_gen (SA E) (kA E) e

/-- **Class (2)**: the matching source of the unpadded instance on codes is `liftC mC2`. -/
theorem src2_rk (E : EndOfLine) (e : ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).EH) :
    letI := rkEH (Ports.portSys (SA E) (kA E)) (covers2 E)
    liftC mC2 (rk e) = rk ((((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).lift
      (Ports.M (SA E) (kA E))).src e) :=
  src2_gen (SA E) (kA E) (covers2 E) e

/-- The named instances are the structural codes. -/
lemma instRkEH1_eq (E : EndOfLine) : instRkEH1 E = rkEH _ Pad.covers := rfl
lemma instRkEH2_eq (E : EndOfLine) : instRkEH2 E = rkEH _ (covers2 E) := rfl

/-- The named rank codes are those listed by `ThreeE.enumEH1`. -/
theorem enumEH1_mem (E : EndOfLine) (c : List ℕ) :
    c ∈ ThreeE.enumEH1.f E.encode ↔
      ∃ e : ((Pad.pad (Ports.portSys (SA E) (kA E))).toOcc Pad.covers).EH, rk e = c :=
  ThreeE.enumEH1.mem E c

/-- The named rank codes are those listed by `ThreeE.enumEH2`. -/
theorem enumEH2_mem (E : EndOfLine) (c : List ℕ) :
    c ∈ ThreeE.enumEH2.f E.encode ↔
      ∃ e : ((Ports.portSys (SA E) (kA E)).toOcc (covers2 E)).EH, rk e = c :=
  ThreeE.enumEH2.mem E c

/-- **Cost** of the two sources on codes. -/
theorem poly_src1 : Poly (liftC mC1) := poly_liftC poly_mC1
theorem poly_src2 : Poly (liftC mC2) := poly_liftC poly_mC2

end Lemmata.PolyhedralPPAD.MatchE
