module

public import Lemmata.PolyhedralPPAD.Applications.PerformativePrediction.LowerCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Interpretation of the target code, including its source array, scaled rows and
supplied centre. Correctness is for every rational answer to the encoded problem. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.Performative.Lower
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutE MinMax

def domain (I : Code) (n : ℕ) : Set (Fin n ⊕ Fin 2 → ℝ) :=
  dom (polyOf ((rows1 I.1).map decP)) (qval I.2.2) (qval I.2.1.1)

def sources (I : Code) : List ℕ := I.1.2.2.2.2.1

/-- All data for the relation come from the target code. A source array names
at most one matching. The fixed extra pair is built into `datum`. -/
def Sol (I : Code) (c : ℝ) (t : Task) (xs : List QEnt) : Prop :=
  let n := I.1.2.1
  RatW (n + 2) xs ∧ ∃ M : Matching (Fin n), SrcOK (sources I) M ∧
    Answer t (domain I n) M (qval I.2.1.1) (qval I.2.1.2.1) (qval I.2.1.2.2) c (point n xs)

lemma src_unique {n : ℕ} {u : List ℕ} {M N : Matching (Fin n)}
    (hm : SrcOK u M) (hn : SrcOK u N) : M = N := by
  have he : M.src = N.src := by
    funext j
    have hh := (hm.src j).symm.trans (hn.src j)
    cases e : M.src j <;> cases f : N.src j <;> simp [e, f, Fin.ext_iff] at hh ⊢
    exact hh
  cases M
  cases N
  congr

variable {b : MICode} {A : MatchingInstance} {p : Parameters} {c ρ : ℝ}

theorem domain_eq (h : Agree1 b A) (p : Parameters) :
    domain (pack b p) A.H.ne =
      dom A.H.matchingPolytope (qval (scale b.2.1 p.1)) (qval p.1) := by
  have he : polyOf ((rows1 b).map decP) = A.H.matchingPolytope := by
    rw [← polyOf_matchRows]
    ext x
    simp only [polyOf, Set.mem_ofPred_eq, mem_rows1 h]
  unfold domain pack
  rw [he]

lemma sol_iff (h : Agree1 b A) (p : Parameters) (c : ℝ) (t : Task) (xs : List QEnt) :
    Sol (pack b p) c t xs ↔ RatW (A.H.ne + 2) xs ∧
      Answer t (dom A.H.matchingPolytope (qval (scale b.2.1 p.1)) (qval p.1)) A.M
        (qval p.1) (qval p.2.1) (qval p.2.2) c (point A.H.ne xs) := by
  have hd : (pack b p).1.2.1 = A.H.ne := h.ne
  have hm : SrcOK (sources (pack b p)) A.M := srcOK1 h
  unfold Sol
  rw [hd]
  dsimp only
  rw [domain_eq h]
  refine and_congr_right fun _ => ⟨?_, fun hx => ⟨A.M, hm, hx⟩⟩
  rintro ⟨M, hM, hx⟩
  rwa [src_unique hM hm] at hx

lemma scale_formula (h : Agree1 b A) (p : Parameters) :
    (qval (scale b.2.1 p.1) : ℝ) =
      qval p.1 / (4 * ⌈Real.sqrt (Fintype.card (Fin A.H.ne))⌉₊) := by
  rw [scale_value, h.ne, Fintype.card_fin]

theorem pack_promises (h : Agree1 b A) (hn : 0 < A.H.ne) (hp : Legal p) :
    Promises (dom A.H.matchingPolytope (qval (scale b.2.1 p.1)) (qval p.1)) A.M
      (qval p.1) (qval p.2.1) (qval p.2.2) := by
  have hc : IsClosed A.H.matchingPolytope := by
    rw [← polyOf_matchRows]
    exact isClosed_polyOf _
  have hb := A.H.matchingPolytope_subset_cube
  obtain ⟨hD, hs, hs1, hα⟩ := hp
  exact promises (matchingPolytope_nonempty _) (isCompact_cube.of_isClosed_subset hc hb)
    A.H.matchingPolytope_convex hb _ (by simpa) (by exact_mod_cast hD) (by exact_mod_cast hs)
    (by exact_mod_cast hs1) (by exact_mod_cast hα) (scale_formula h p)

/-- Recover a well-formed binary rational solution to the original VI. -/
theorem sol_decode (h : Agree1 b A) (hn : 0 < A.H.ne) (hp : Legal p) (hc : Cutoff ρ c)
    {t : Task} {xs : List QEnt} (hx : Sol (pack b p) c t xs) :
    RatW A.H.ne (unscale (pack b p) xs) ∧
    SolvesVI A.H.matchingPolytope A.M ρ (ptOf (unscale (pack b p) xs) A.H.ne) := by
  obtain ⟨hw, ha⟩ := (sol_iff h p c t xs).mp hx
  have hq : 0 < qval (pack b p).2.2 := scale_pos (h.ne.symm ▸ hn) hp.1
  refine ⟨unscale_valid _ h.ne hq hw, ?_⟩
  rw [unscale_value _ h.ne]
  exact answer_sound A.H.matchingPolytope_subset_cube A.H.matchingPolytope_convex
    (by simpa) hc (scale_formula h p) (pack_promises h hn hp) ha

/-- The perfect matching is part of the target incidence data. Read its scaled
indicator with two trailing zeros as the centre, so one may use `R = D`. -/
def indicator (b : MICode) : List QEnt :=
  b.2.2.2.2.2.map fun a => if a then qOfRat 1 else qOfRat 0

def centre (I : Code) : List QEnt := liftW I.2.2 (indicator I.1)

theorem poly_centre : Poly centre := by
  have hi : Poly indicator := by unfold indicator; fun_prop
  exact poly_liftW.comp ((snd.comp snd).pair (hi.comp fst))

lemma indicator_ok (h : Agree1 b A) :
    RatW A.H.ne (indicator b) ∧ ptOf (indicator b) A.H.ne ∈ A.H.matchingPolytope := by
  have e : ptOf (indicator b) A.H.ne = fun i => if A.pm i then 1 else 0 := by
    funext i
    have hl : i.val < b.2.2.2.2.2.length := by rw [h.len_pm]; exact i.isLt
    rw [← h.pm, List.getD_eq_getElem _ _ hl]
    simp only [ptOf, entry, indicator, List.getElem?_map, List.getElem?_eq_getElem hl,
      Option.map_some, Option.getD_some]
    split <;> simp
  refine ⟨⟨by simp [indicator, h.len_pm], fun r hr => ?_⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
    cases a <;> simp [qOfRat, bv_bitsL_self]
  rw [e]
  refine ⟨fun i => by dsimp only; split <;> norm_num, fun v => ?_⟩
  rw [sum_boole, filter_filter]
  simpa only [and_comm, A.pm_ok, Nat.cast_one] using
    congrArg (Nat.cast : ℕ → ℝ) (A.pm_ok v)

theorem centre_ok (h : Agree1 b A) (hn : 0 < A.H.ne) (hp : Legal p) :
    RatW (A.H.ne + 2) (centre (pack b p)) ∧
      point A.H.ne (centre (pack b p)) ∈ domain (pack b p) A.H.ne := by
  obtain ⟨hw, hm⟩ := indicator_ok h
  have hD : (0 : ℝ) < qval p.1 := by exact_mod_cast hp.1
  rw [domain_eq h]
  change RatW _ (liftW (scale b.2.1 p.1) (indicator b)) ∧
    point _ (liftW (scale b.2.1 p.1) (indicator b)) ∈ _
  rw [point_liftW _ hw]
  exact ⟨rat_liftW (scale_pos (h.ne.symm ▸ hn) hp.1) hw,
    join_mem hm (fun _ => ⟨le_rfl, (half_pos hD).le⟩)⟩

end Lemmata.PolyhedralPPAD.Performative.Lower
