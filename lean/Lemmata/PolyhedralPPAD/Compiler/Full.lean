module

public import Lemmata.PolyhedralPPAD.Compiler.PortsR

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The full-dimensional instance (class (2) of `thm:core`)

Manuscript: `thm:core`, part 2, and its proof: "Replace every row constraint by
`|∑_S x − 1| ≤ ζ` … the strict point `(1 − ζ/2)·x_int + (ζ/2)·½` has slack `ζ/4` …
For a comparison replace exactly the components that change by exact solutions and leave all
other coordinates as they are; this is feasible since the components share no rows."

For a `QuadInput` `I` the three-colour construction is applied to the port system of `I`
without padding (`ports_covers`: every port variable occurs). `I.full ζ` is the
`FullInstance` whose sets are the vertex incidence sets of the hypergraph (at most three
elements, every coordinate in at most three of them), with relaxation `ζ` and the strict
point above. `I.decodeF x` reads the original variables from the representatives.

`soundR`: if `x` lies in the polytope and has normalized gap at most `ρ`, then the decoded
assignment satisfies every row within `δ = (1 + 36N)ζ` (`N` the occurrences of the port
system), and for every set of components `ch` and every `q` that solves the rows of the
changed components exactly,
`bilinGain k p (pw ch own q p) ≤ ρ n + 4δ · units k`.
-/

open Finset

namespace Lemmata.PolyhedralPPAD.Compiler

/-! ### Incidence sets of a hypergraph -/

namespace HG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : HG V E)

/-- The incidence set of a vertex of `toH3`. -/
noncomputable def inc (v : Fin H.toH3.nv) : Finset (Fin H.toH3.ne) := univ.filter fun e => v ∈ H.toH3.edge e

/-- The incidence sets, as a list. -/
noncomputable def sets : List (Finset (Fin H.toH3.ne)) := (List.finRange H.toH3.nv).map H.inc

variable {H}

lemma mem_sets {S : Finset (Fin H.toH3.ne)} : S ∈ H.sets ↔ ∃ v, H.inc v = S := by
  simp [sets]

lemma inc_card (v : Fin H.toH3.nv) : (H.inc v).card = H.deg (H.eV.symm v) := toH3_deg v

lemma length_filter_finRange {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (univ.filter fun i => p i = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i; simp

lemma occ_len (i : Fin H.toH3.ne) :
    (H.sets.filter fun S => decide (i ∈ S)).length = (H.edge (H.eE.symm i)).card := by
  unfold sets
  rw [List.filter_map, List.length_map, length_filter_finRange]
  have : (univ.filter fun v => ((fun S => decide (i ∈ S)) ∘ H.inc) v = true) =
      H.toH3.edge i := by
    ext v; simp [inc]
  rw [this]
  show ((H.edge ((Fintype.equivFin E).symm i)).map (Fintype.equivFin V).toEmbedding).card = _
  rw [card_map]; rfl

/-- Rows of the incidence sets in terms of the original vertices. -/
lemma sets_rows (x : Fin H.toH3.ne → ℝ) (ζ : ℝ) :
    (∀ S ∈ H.sets, |∑ i ∈ S, x i - 1| ≤ ζ) ↔
      ∀ v, |∑ e ∈ univ.filter (fun e => v ∈ H.edge e), H.pull x e - 1| ≤ ζ := by
  constructor
  · intro h v
    have := h (H.inc (H.eV v)) (mem_sets.2 ⟨_, rfl⟩)
    unfold inc at this
    rw [sum_incident, Equiv.symm_apply_apply] at this
    exact this
  · intro h S hS
    obtain ⟨v, rfl⟩ := mem_sets.1 hS
    unfold inc
    rw [sum_incident]
    exact h _

end HG

/-! ### Edge sizes and degrees of the three-colour hypergraph -/

namespace OccSystem

variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] [DecidableEq R] (S : OccSystem V R)

lemma card_edge (e : S.EH) : (S.edge e).card = 3 := by
  rw [card_eq_sum_card_fiberwise (f := S.part) (t := univ) (fun _ _ => mem_univ _)]
  have := S.tripartite e
  exact (sum_congr rfl fun c _ => this c).trans (by simp)

lemma deg_le (hsz : ∀ r, (univ.filter fun o : S.Occ => S.rowOf o = r).card ≤ 3) (v : S.VH) :
    S.H.deg v ≤ 3 := by
  rcases v with ⟨r, c⟩ | ⟨o, f, c, i⟩
  · rw [deg_row]; exact hsz r
  · rw [deg_gadget]

end OccSystem

/-! ### The instance -/

namespace QuadInput

open Ports

variable (I : QuadInput)

lemma ports_covers : (portSys I.S I.k).Covers := by
  rintro (v | v | u | u)
  · exact ⟨.inr (.inl (v, 0)), by simp [var']⟩
  · exact ⟨.inr (.inl (v, 1)), by simp [var']⟩
  · exact ⟨.inr (.inr (.inl (u, 0))), by simp [var']⟩
  · exact ⟨.inr (.inr (.inr (u, 0))), by simp [var']⟩

/-- The occurrence system of the port system. -/
noncomputable abbrev TP : OccSystem (V' I.S I.k) (R' I.S I.k) :=
  (portSys I.S I.k).toOcc I.ports_covers

/-- Its hypergraph. -/
noncomputable abbrev HP : HG I.TP.VH I.TP.EH := I.TP.H

lemma TP_rows (r : R' I.S I.k) :
    (univ.filter fun o : I.TP.Occ => I.TP.rowOf o = r).card ≤ 3 := by
  rw [RowSys.toOcc_size]; exact (size_ext r I.size_pos I.size_le).2

/-- The integral point of the port system. -/
noncomputable def pInt : V' I.S I.k → ℝ := fun v => if I.toCompilerInput.p0 v then 1 else 0

lemma pInt_sol : (portSys I.S I.k).Sol I.pInt := I.toCompilerInput.p0_sol

/-- The integral point of the hypergraph, as a rational vector. -/
noncomputable def xInt (e : Fin I.HP.toH3.ne) : ℚ :=
  if I.TP.ext I.pInt (I.HP.eE.symm e) = 1 then 1 else 0

lemma xInt_cast (e : Fin I.HP.toH3.ne) : (I.xInt e : ℝ) = I.TP.ext I.pInt (I.HP.eE.symm e) := by
  unfold xInt
  have h01 := I.TP.ext_01 (p := I.pInt) (fun v => by unfold pInt; split_ifs <;> simp)
    (I.HP.eE.symm e)
  split_ifs with h
  · rw [h]; simp
  · rcases h01 with h' | h'
    · rw [h']; simp
    · exact absurd h' h

lemma xInt_rows (v : Fin I.HP.toH3.nv) : ∑ e ∈ I.HP.inc v, (I.xInt e : ℝ) = 1 := by
  have hm := I.TP.ext_mem ((RowSys.toOcc_sol I.ports_covers).2 I.pInt_sol)
  unfold HG.inc
  rw [HG.sum_incident]
  have := hm.2 (I.HP.eV.symm v)
  refine (sum_congr rfl fun e _ => ?_).trans this
  simp only [HG.pull, xInt_cast, Equiv.symm_apply_apply]

/-- **Construction**: the class (2) instance with relaxation `ζ`. -/
noncomputable def full (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) : FullInstance where
  n := I.HP.toH3.ne
  sets := I.HP.sets
  ζ := ζ
  M := Reindex.matching I.HP.eE (I.TP.lift (M I.S I.k))
  x0 e := (1 - ζ / 2) * I.xInt e + ζ / 4
  card_le S hS := by
    obtain ⟨v, rfl⟩ := HG.mem_sets.1 hS
    rw [HG.inc_card]; exact I.TP.deg_le I.TP_rows _
  occ_le i := by rw [HG.occ_len]; exact (OccSystem.card_edge _ _).le
  ζ_pos := hζ.1
  strict_box i := by
    unfold xInt; split_ifs <;> constructor <;> linarith [hζ.1, hζ.2]
  strict_rows S hS := by
    obtain ⟨v, rfl⟩ := HG.mem_sets.1 hS
    have hr : ∑ e ∈ I.HP.inc v, I.xInt e = 1 := by exact_mod_cast I.xInt_rows v
    have hc : (I.HP.inc v).card ≤ 3 := by rw [HG.inc_card]; exact I.TP.deg_le I.TP_rows _
    rw [sum_add_distrib, ← mul_sum, hr, sum_const, nsmul_eq_mul]
    have hc' : ((I.HP.inc v).card : ℚ) ≤ 3 := by exact_mod_cast hc
    have hc0 : (0 : ℚ) ≤ (I.HP.inc v).card := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> nlinarith [hζ.1]

/-- **Decoder**: the original variables of the representatives. -/
noncomputable def decodeF (x : Fin I.HP.toH3.ne → ℝ) : I.S.V → ℝ :=
  restrict (I.TP.rep (I.HP.pull x))

variable {I}

lemma full_n (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) : (I.full ζ hζ).n = I.HP.toH3.ne := rfl

theorem full_card (ζ : ℚ) (hζ : 0 < ζ ∧ ζ ≤ 1) :
    (I.full ζ hζ).n = 19 * (Fintype.card I.S.O + 2 * Fintype.card I.S.V + 4 * units I.k) := by
  show Fintype.card I.TP.EH = _
  rw [OccSystem.card_edges, RowSys.card_occ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_unit]
  ring

lemma mem_full {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin I.HP.toH3.ne → ℝ} :
    x ∈ (I.full ζ hζ).polytope ↔ I.HP.pull x ∈ I.TP.polyR ζ := by
  constructor
  · rintro ⟨hc, hr⟩
    exact ⟨fun e => hc _, (HG.sets_rows x ζ).1 hr⟩
  · rintro ⟨hc, hr⟩
    refine ⟨fun e => ?_, (HG.sets_rows x ζ).2 hr⟩
    have := hc (I.HP.eE.symm e)
    simp only [HG.pull] at this
    have h := Equiv.apply_symm_apply I.HP.eE e
    rw [h] at this
    exact this

/-! ### Soundness -/

/-- The error of the rows at the representatives. -/
noncomputable def dW (I : QuadInput) (ζ : ℚ) : ℝ := (1 + 36 * Fintype.card (O' I.S I.k)) * ζ

lemma rep_solW {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin I.HP.toH3.ne → ℝ}
    (hx : x ∈ (I.full ζ hζ).polytope) :
    (portSys I.S I.k).SolW (I.TP.rep (I.HP.pull x)) (I.dW ζ) := by
  have hx' := mem_full.1 hx
  refine ⟨fun v => hx'.1 _, fun r => ?_⟩
  have h := I.TP.rep_rows hx' I.TP_rows r
  rw [RowSys.card_occ] at h
  have e : ∑ o ∈ univ.filter (fun o : I.TP.Occ => I.TP.rowOf o = r),
      I.TP.rep (I.HP.pull x) o.1 =
      ∑ o ∈ univ.filter (fun o => (portSys I.S I.k).row o = r),
        I.TP.rep (I.HP.pull x) ((portSys I.S I.k).var o) :=
    (sum_congr rfl fun o _ => congrArg _ ((portSys I.S I.k).var_occEquiv o).symm).trans
      (RowSys.toOcc_rowsum I.ports_covers
        (fun o => I.TP.rep (I.HP.pull x) ((portSys I.S I.k).var o)) r)
  rw [← e]; exact h

/-- The decoded assignment satisfies the rows of `S` within `δ`. -/
theorem decodeF_solW {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin I.HP.toH3.ne → ℝ}
    (hx : x ∈ (I.full ζ hζ).polytope) : I.S.SolW (I.decodeF x) (I.dW ζ) := by
  have h := rep_solW hx
  refine ⟨fun v => h.1 _, fun r => ?_⟩
  have h2 := h.2 (.inl r)
  have e := sum_orig (S := I.S) (k := I.k)
    (fun o => I.TP.rep (I.HP.pull x) (var' I.S I.k o)) r
  rw [show (∑ o ∈ univ.filter (fun o => (portSys I.S I.k).row o = .inl r),
    I.TP.rep (I.HP.pull x) ((portSys I.S I.k).var o)) = _ from e] at h2
  exact h2

lemma Gain_le_of_gain {ι : Type} [Fintype ι] {M : Matching ι} {x z : ι → ℝ} {ρ : ℝ}
    (h : gain M x z ≤ ρ) : Gain M x z ≤ ρ * Fintype.card ι := by
  rw [gain_eq] at h
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · haveI := Fintype.card_eq_zero_iff.1 h0
    simp [Gain, dot, h0]
  · have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    rwa [div_le_iff₀ hn] at h

lemma extend_rows {C : Type} {own : I.S.V → C} {ch : C → Prop} [DecidablePred ch]
    {q : I.S.V → ℝ}
    (hrow : ∀ o, ch (own (I.S.var o)) →
      ∑ o' ∈ univ.filter (fun o' => I.S.row o' = I.S.row o), q (I.S.var o') = 1)
    (o₀ : O' I.S I.k) (hc : ch (ownP own (var' I.S I.k o₀))) :
    ∑ o' ∈ univ.filter (fun o' => row' I.S I.k o' = row' I.S I.k o₀),
      extend q (var' I.S I.k o') = 1 := by
  rcases o₀ with o | ⟨v, j⟩ | ⟨u, j⟩ | ⟨u, j⟩
  · show ∑ o' ∈ univ.filter (fun o' => row' I.S I.k o' = .inl (I.S.row o)),
      extend q (var' I.S I.k o') = 1
    rw [sum_orig]
    simpa [var', extend] using hrow o hc
  · show ∑ o' ∈ univ.filter (fun o' => row' I.S I.k o' = .inr (.inl v)),
      extend q (var' I.S I.k o') = 1
    rw [Ports.sum_comp]; simp [var', extend]
  · show ∑ o' ∈ univ.filter (fun o' => row' I.S I.k o' = .inr (.inr (.inl u))),
      extend q (var' I.S I.k o') = 1
    rw [sum_tgt]; simp only [var', extend]
    by_cases h0 : 0 < I.k u.1.1 u.1.2 <;> simp [h0]
  · show ∑ o' ∈ univ.filter (fun o' => row' I.S I.k o' = .inr (.inr (.inr u))),
      extend q (var' I.S I.k o') = 1
    rw [sum_src]; simp [var', extend]

/-- **Soundness of the class (2) compiler.** -/
theorem soundR {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin I.HP.toH3.ne → ℝ} {ρ : ℝ}
    (hx : x ∈ (I.full ζ hζ).polytope)
    (hgap : GapLE (I.full ζ hζ).polytope (I.full ζ hζ).M x ρ)
    {C : Type} {own : I.S.V → C} (hown : I.S.Owned own)
    (ch : C → Prop) [DecidablePred ch] {q : I.S.V → ℝ}
    (hq : ∀ v, ch (own v) → 0 ≤ q v ∧ q v ≤ 1)
    (hrow : ∀ o, ch (own (I.S.var o)) →
      ∑ o' ∈ univ.filter (fun o' => I.S.row o' = I.S.row o), q (I.S.var o') = 1) :
    bilinGain I.k (I.decodeF x) (pw ch own q (I.decodeF x)) ≤
      ρ * (I.full ζ hζ).n + 4 * I.dW ζ * units I.k := by
  have hx' := mem_full.1 hx
  have hP := rep_solW hx
  have hζ0 : (0 : ℝ) ≤ ζ := by exact_mod_cast hζ.1.le
  -- the comparison point
  set y := OccSystem.repl (S := I.TP) (ownP own) ch (I.HP.pull x) (extend q) with hy
  have hown' : OccSystem.RowsOwned I.TP (ownP own) := by
    intro o o' hr
    have := owned_ports (k := I.k) hown ((portSys I.S I.k).occEquiv o)
      ((portSys I.S I.k).occEquiv o') hr
    convert this using 2
    · exact ((portSys I.S I.k).var_occEquiv o).symm
    · exact ((portSys I.S I.k).var_occEquiv o').symm
  have hp : ∀ v : V' I.S I.k, ch (ownP own v) → 0 ≤ extend q v ∧ extend q v ≤ 1 := by
    rintro (v | v | u | u) hc
    · exact hq v hc
    · have := hq v hc; simp only [extend]; constructor <;> linarith
    · have := hq _ hc; simp only [extend]; split_ifs <;> constructor <;> linarith
    · exact hq _ hc
  have hrow' : ∀ o : I.TP.Occ, ch (ownP own o.1) →
      ∑ o' ∈ univ.filter (fun o' : I.TP.Occ => I.TP.rowOf o' = I.TP.rowOf o), extend q o'.1 = 1 := by
    intro o hc
    have e : ∑ o' ∈ univ.filter (fun o' : I.TP.Occ => I.TP.rowOf o' = I.TP.rowOf o),
        extend q o'.1 =
        ∑ o' ∈ univ.filter (fun o' => (portSys I.S I.k).row o' = I.TP.rowOf o),
          extend q ((portSys I.S I.k).var o') :=
      (sum_congr rfl fun o' _ => congrArg _ ((portSys I.S I.k).var_occEquiv o').symm).trans
        (RowSys.toOcc_rowsum I.ports_covers (fun o' => extend q ((portSys I.S I.k).var o')) _)
    rw [e]
    have hc' : ch (ownP own (var' I.S I.k ((portSys I.S I.k).occEquiv o))) := by
      have := (portSys I.S I.k).var_occEquiv o
      show ch (ownP own ((portSys I.S I.k).var ((portSys I.S I.k).occEquiv o)))
      rw [this]; exact hc
    exact extend_rows hrow _ hc'
  have hyR : y ∈ I.TP.polyR ζ := OccSystem.repl_mem (ownP own) ch hζ0 hx' hown' hp hrow'
  set z : Fin I.HP.toH3.ne → ℝ := fun e => y (I.HP.eE.symm e) with hz
  have hpz : I.HP.pull z = y := by funext e; simp [HG.pull, hz]
  have hzF : z ∈ (I.full ζ hζ).polytope := mem_full.2 (by rw [hpz]; exact hyR)
  have hG := Gain_le_of_gain (hgap z hzF)
  rw [Fintype.card_fin] at hG
  have e1 : Gain (I.full ζ hζ).M x z = Gain (M I.S I.k) (I.TP.rep (I.HP.pull x))
      (pw ch (ownP own) (extend q) (I.TP.rep (I.HP.pull x))) := by
    show Gain (Reindex.matching I.HP.eE (I.TP.lift (M I.S I.k))) x z = _
    rw [Reindex.Gain_matching, OccSystem.Gain_lift]
    congr 1
    have : (fun a => z (I.HP.eE a)) = y := by
      funext a; simp [hz]
    rw [this]
    funext v
    rw [hy, OccSystem.rep_repl]; rfl
  rw [e1] at hG
  have hW := gainW (own := own) (ch := ch) hP hq
  have : bilinGain I.k (I.decodeF x) (pw ch own q (I.decodeF x)) ≤
      Gain (M I.S I.k) (I.TP.rep (I.HP.pull x))
        (pw ch (ownP own) (extend q) (I.TP.rep (I.HP.pull x))) + 4 * I.dW ζ * units I.k := by
    have := (abs_le.1 hW).1
    unfold decodeF; linarith
  have hn : ((I.full ζ hζ).n : ℝ) = (I.HP.toH3.ne : ℝ) := rfl
  have hG' : Gain (M I.S I.k) (I.TP.rep (I.HP.pull x))
      (pw ch (ownP own) (extend q) (I.TP.rep (I.HP.pull x))) ≤ ρ * (I.full ζ hζ).n := by
    rw [hn]; exact hG
  linarith

/-! ### The decoder on the coordinates of `I.full ζ` -/

/-- The decoder, typed at the coordinates of `I.full ζ`. -/
noncomputable def decodeZ {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} (x : Fin (I.full ζ hζ).n → ℝ) :
    I.S.V → ℝ :=
  I.decodeF x

theorem decodeZ_solW {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin (I.full ζ hζ).n → ℝ}
    (hx : x ∈ (I.full ζ hζ).polytope) : I.S.SolW (I.decodeZ x) (I.dW ζ) :=
  decodeF_solW (x := x) hx

/-- `soundR` for the decoder `decodeZ`. -/
theorem soundZ {ζ : ℚ} {hζ : 0 < ζ ∧ ζ ≤ 1} {x : Fin (I.full ζ hζ).n → ℝ} {ρ : ℝ}
    (hx : x ∈ (I.full ζ hζ).polytope)
    (hgap : GapLE (I.full ζ hζ).polytope (I.full ζ hζ).M x ρ)
    {C : Type} {own : I.S.V → C} (hown : I.S.Owned own)
    (ch : C → Prop) [DecidablePred ch] {q : I.S.V → ℝ}
    (hq : ∀ v, ch (own v) → 0 ≤ q v ∧ q v ≤ 1)
    (hrow : ∀ o, ch (own (I.S.var o)) →
      ∑ o' ∈ univ.filter (fun o' => I.S.row o' = I.S.row o), q (I.S.var o') = 1) :
    bilinGain I.k (I.decodeZ x) (pw ch own q (I.decodeZ x)) ≤
      ρ * (I.full ζ hζ).n + 4 * I.dW ζ * units I.k :=
  soundR (x := x) hx hgap hown ch hq hrow

end QuadInput

end Lemmata.PolyhedralPPAD.Compiler
