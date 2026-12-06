module

public import Lemmata.MinimumSOSBasis.Hardness.Encoding
public import Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauFits

@[expose] public section

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness

open _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity _root_.Lemmata.MinimumSOSBasis.Dependency.Complexity.StackTableauEmitter

def slotCount {n : ℕ} : ClauseProgram n → ℕ → ℕ
  | .clause _, _ => 1
  | .seq p q, B => slotCount p B + slotCount q B
  | .forDown _ p, B => B * slotCount p B
  | .ifLe _ _ p q, B => slotCount p B + slotCount q B
  | .ifInput _ p q r, B => slotCount p B + (slotCount q B + slotCount r B)

@[reducible] def Slots {n : ℕ} : ClauseProgram n → ℕ → Type
  | .clause _, _ => Fin 1
  | .seq p q, B => Slots p B ⊕ Slots q B
  | .forDown _ p, B => Fin B × Slots p B
  | .ifLe _ _ p q, B => Slots p B ⊕ Slots q B
  | .ifInput _ p q r, B => Slots p B ⊕ (Slots q B ⊕ Slots r B)

def slotEquiv {n : ℕ} (p : ClauseProgram n) (B : ℕ) : Slots p B ≃ Fin (slotCount p B) :=
  match p with
  | .clause _ => Equiv.refl _
  | .seq p q => (Equiv.sumCongr (slotEquiv p B) (slotEquiv q B)).trans finSumFinEquiv
  | .forDown _ p =>
    (Equiv.prodCongr (Equiv.refl _) (slotEquiv p B)).trans finProdFinEquiv
  | .ifLe _ _ p q => (Equiv.sumCongr (slotEquiv p B) (slotEquiv q B)).trans finSumFinEquiv
  | .ifInput _ p q r =>
    (Equiv.sumCongr (slotEquiv p B)
      ((Equiv.sumCongr (slotEquiv q B) (slotEquiv r B)).trans finSumFinEquiv)).trans finSumFinEquiv

@[simp] theorem slotEquiv_seq_inl {n B : ℕ} (p q : ClauseProgram n) (s : Slots p B) :
    (slotEquiv (.seq p q) B (.inl s)).val = (slotEquiv p B s).val := rfl
@[simp] theorem slotEquiv_seq_inr {n B : ℕ} (p q : ClauseProgram n) (s : Slots q B) :
    (slotEquiv (.seq p q) B (.inr s)).val = slotCount p B + (slotEquiv q B s).val := rfl
@[simp] theorem slotEquiv_forDown {n B : ℕ} (e : NumExpr n) (p : ClauseProgram (n+1)) (i : Fin B) (s : Slots p B) :
    (slotEquiv (.forDown e p) B (i,s)).val = (slotEquiv p B s).val + slotCount p B * i.val := rfl
@[simp] theorem slotEquiv_ifLe_inl {n B : ℕ} (a b : NumExpr n) (p q : ClauseProgram n) (s : Slots p B) :
    (slotEquiv (.ifLe a b p q) B (.inl s)).val = (slotEquiv p B s).val := rfl
@[simp] theorem slotEquiv_ifLe_inr {n B : ℕ} (a b : NumExpr n) (p q : ClauseProgram n) (s : Slots q B) :
    (slotEquiv (.ifLe a b p q) B (.inr s)).val = slotCount p B + (slotEquiv q B s).val := rfl
@[simp] theorem slotEquiv_input₁ {n B : ℕ} (a : NumExpr n) (p q r : ClauseProgram n) (s : Slots p B) :
    (slotEquiv (.ifInput a p q r) B (.inl s)).val = (slotEquiv p B s).val := rfl
@[simp] theorem slotEquiv_input₂ {n B : ℕ} (a : NumExpr n) (p q r : ClauseProgram n) (s : Slots q B) :
    (slotEquiv (.ifInput a p q r) B (.inr (.inl s))).val = slotCount p B + (slotEquiv q B s).val := rfl
@[simp] theorem slotEquiv_input₃ {n B : ℕ} (a : NumExpr n) (p q r : ClauseProgram n) (s : Slots r B) :
    (slotEquiv (.ifInput a p q r) B (.inr (.inr s))).val = slotCount p B + (slotCount q B + (slotEquiv r B s).val) := rfl

@[instance_reducible] def slotsFintype {n : ℕ} (p : ClauseProgram n) (B : ℕ) : Fintype (Slots p B) :=
  match p with
  | .clause _ => inferInstanceAs (Fintype (Fin 1))
  | .seq p q =>
    letI := slotsFintype p B
    letI := slotsFintype q B
    inferInstanceAs (Fintype (Slots p B ⊕ Slots q B))
  | .forDown _ p =>
    letI := slotsFintype p B
    inferInstanceAs (Fintype (Fin B × Slots p B))
  | .ifLe _ _ p q =>
    letI := slotsFintype p B
    letI := slotsFintype q B
    inferInstanceAs (Fintype (Slots p B ⊕ Slots q B))
  | .ifInput _ p q r =>
    letI := slotsFintype p B
    letI := slotsFintype q B
    letI := slotsFintype r B
    inferInstanceAs (Fintype (Slots p B ⊕ (Slots q B ⊕ Slots r B)))

instance {n : ℕ} (p : ClauseProgram n) (B : ℕ) : Fintype (Slots p B) := slotsFintype p B

theorem slotCount_pos {n B : ℕ} (p : ClauseProgram n) (hB : 0 < B) : 0 < slotCount p B := by
  induction p <;> simp only [slotCount] <;> positivity

def slotValue {n : ℕ} (p : ClauseProgram n) (B : ℕ) (input : Word) (env : Env n) :
    Slots p B → Option SAT.Clause :=
  match p with
  | .clause ls => fun _ => some (ls.map (fun l => l.eval env))
  | .seq p q => Sum.elim (slotValue p B input env) (slotValue q B input env)
  | .forDown e p => fun (i,s) =>
      if i.val < e.eval env then slotValue p B input (extend i.val env) s else none
  | .ifLe l r p q => Sum.elim
      (fun s => if l.eval env ≤ r.eval env then slotValue p B input env s else none)
      (fun s => if l.eval env ≤ r.eval env then none else slotValue q B input env s)
  | .ifInput i p q r => Sum.elim
      (fun s => if input[i.eval env]? = none then slotValue p B input env s else none)
      (Sum.elim
        (fun s => if input[i.eval env]? = some false then slotValue q B input env s else none)
        (fun s => if input[i.eval env]? = some true then slotValue r B input env s else none))

/-- Padding to a rectangular finite family changes no conjunction of active clauses. -/
theorem mem_emit_iff_slot {n B : ℕ} (p : ClauseProgram n) (input : Word) (env : Env n)
    (hfit : p.Fits input env B) (c : SAT.Clause) :
    c ∈ p.emit input env ↔ ∃ s, slotValue p B input env s = some c := by
  induction p with
  | clause ls => simp [Slots, ClauseProgram.emit, slotValue, eq_comm]
  | seq p q ihp ihq =>
      simp [Slots, ClauseProgram.emit, slotValue, ihp env hfit.1, ihq env hfit.2, Sum.exists]
  | forDown e p ih =>
      constructor
      · intro hc
        obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hc
        have hi' : i < e.eval env := by simpa using hi
        obtain ⟨s, hs⟩ := ih _ (hfit.2 i hi') |>.mp hc
        exact ⟨(⟨i, hi'.trans_le hfit.1.value⟩, s), by simpa [slotValue, hi'] using hs⟩
      · rintro ⟨⟨i,s⟩, hs⟩
        by_cases hi : i.val < e.eval env
        · apply List.mem_flatMap.mpr
          exact ⟨i.val, by simpa using hi, (ih _ (hfit.2 i.val hi)).mpr
            ⟨s, by simpa [slotValue, hi] using hs⟩⟩
        · simp [slotValue, hi] at hs
  | ifLe l r p q ihp ihq =>
      by_cases h : l.eval env ≤ r.eval env
      · simp [Slots, ClauseProgram.emit, slotValue, h, Sum.exists, ihp env hfit.2.2.1]
      · simp [Slots, ClauseProgram.emit, slotValue, h, Sum.exists, ihq env hfit.2.2.2]
  | ifInput i p q r ihp ihq ihr =>
      cases h : input[i.eval env]? with
      | none => simp [Slots, ClauseProgram.emit, slotValue, h, Sum.exists, ihp env hfit.2.1]
      | some b =>
        cases b
        · simp [Slots, ClauseProgram.emit, slotValue, h, Sum.exists, ihq env hfit.2.2.1]
        · simp [Slots, ClauseProgram.emit, slotValue, h, Sum.exists, ihr env hfit.2.2.2]

def shiftLiteral (l : SAT.Literal) : SAT.Literal := ⟨l.var + 1, l.positive⟩

def paddedClause : Option SAT.Clause → SAT.Clause
  | none => [⟨0,true⟩]
  | some c => c.map shiftLiteral

def slotFamily {n : ℕ} (p : ClauseProgram n) (B : ℕ) (input : Word) (env : Env n) :
    Slots p B ⊕ Fin 1 → SAT.Clause :=
  Sum.elim (fun s => paddedClause (slotValue p B input env s)) (fun _ => [⟨0,true⟩])

def FamilySAT {ι : Type*} (F : ι → SAT.Clause) : Prop :=
  ∃ a : SAT.Assignment, ∀ i, SAT.evalClause a (F i) = true

lemma evalClause_shift (a : SAT.Assignment) (c : SAT.Clause) :
    SAT.evalClause a (c.map shiftLiteral) = SAT.evalClause (fun i => a (i+1)) c := by
  simp only [SAT.evalClause, List.any_map]
  rfl

theorem familySAT_iff {n B : ℕ} (p : ClauseProgram n) (input : Word) (env : Env n)
    (hfit : p.Fits input env B) :
    FamilySAT (slotFamily p B input env) ↔ SAT.Satisfiable (p.emit input env) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a (i+1), ?_⟩
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨s, hs⟩ := (mem_emit_iff_slot p input env hfit c).mp hc
    have h := ha (Sum.inl s)
    simpa [slotFamily, paddedClause, hs, evalClause_shift] using h
  · rintro ⟨a, ha⟩
    let a' : SAT.Assignment := fun i => match i with | 0 => true | j+1 => a j
    refine ⟨a', ?_⟩
    rintro (s | j)
    · cases hs : slotValue p B input env s with
      | none => simp [slotFamily, paddedClause, hs, SAT.evalClause, SAT.evalLiteral, a']
      | some c =>
        have hc := (mem_emit_iff_slot p input env hfit c).mpr ⟨s,hs⟩
        have hv := List.all_eq_true.mp ha c hc
        simpa [slotFamily, paddedClause, hs, evalClause_shift, a'] using hv
    · simp [slotFamily, SAT.evalClause, SAT.evalLiteral, a']

/-- A fixed emitter has a fixed maximum leaf width, also covering dummy clauses. -/
def width {n : ℕ} : ClauseProgram n → ℕ
  | .clause ls => max 1 ls.length
  | .seq p q => max (width p) (width q)
  | .forDown _ p => width p
  | .ifLe _ _ p q => max (width p) (width q)
  | .ifInput _ p q r => max (width p) (max (width q) (width r))

theorem width_pos {n : ℕ} (p : ClauseProgram n) : 0 < width p := by
  induction p <;> simp only [width] <;> omega

theorem slotValue_width {n B : ℕ} (p : ClauseProgram n) (input : Word) :
    ∀ env s c, slotValue p B input env s = some c → c.length ≤ width p := by
  induction p with
  | clause ls =>
    intro env s c hc
    have hh : ls.map (fun l => l.eval env) = c := Option.some.inj hc
    subst c
    simp [width]
  | seq p q ihp ihq =>
    intro env s c hc
    cases s with
    | inl s => exact (ihp env s c hc).trans (Nat.le_max_left _ _)
    | inr s => exact (ihq env s c hc).trans (Nat.le_max_right _ _)
  | forDown e p ih =>
    rintro env ⟨i,s⟩ c hc
    dsimp [slotValue] at hc
    split at hc
    · exact ih _ s c hc
    · contradiction
  | ifLe l r p q ihp ihq =>
    intro env s c hc
    cases s with
    | inl s =>
      dsimp [slotValue] at hc
      split at hc
      · exact (ihp env s c hc).trans (Nat.le_max_left _ _)
      · contradiction
    | inr s =>
      dsimp [slotValue] at hc
      split at hc
      · contradiction
      · exact (ihq env s c hc).trans (Nat.le_max_right _ _)
  | ifInput i p q r ihp ihq ihr =>
    intro env s c hc
    rcases s with s | s | s <;> dsimp [slotValue] at hc <;> split at hc
    · exact (ihp env s c hc).trans (Nat.le_max_left _ _)
    · contradiction
    · exact (ihq env s c hc).trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    · contradiction
    · exact (ihr env s c hc).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    · contradiction

theorem slotFamily_width {n B : ℕ} (p : ClauseProgram n) (input : Word) (env : Env n)
    (s : Slots p B ⊕ Fin 1) : (slotFamily p B input env s).length ≤ width p := by
  cases s with
  | inl s =>
    simp only [slotFamily]
    cases hc : slotValue p B input env s with
    | none => simpa [paddedClause,hc] using (Nat.succ_le_iff.mpr (width_pos p))
    | some c => simpa [paddedClause,hc] using slotValue_width p input env s c hc
  | inr s => simpa [slotFamily] using (Nat.succ_le_iff.mpr (width_pos p))

end Lemmata.MinimumSOSBasis.Hardness
