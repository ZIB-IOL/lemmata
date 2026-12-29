module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareBand

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A supplied strict point for the square product, with quantitative slack. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}

def padStrict (c : FCode) : List (ℕ × ℕ) :=
  c.2.2.2.2 ++ (List.range (extra c.1)).map (fun _ => (1,2))

def supply (l : List Bool) := padStrict (build2 l)

theorem poly_supply : Poly supply := by
  have hp : Poly padStrict := Poly.append.comp ((by fun_prop :
      Poly (fun c : FCode => c.2.2.2.2)).pair (mapFn
      (f := fun _ : FCode × ℕ => ((1,2) : ℕ × ℕ)) (const _)
      (Poly.range.comp (poly_extra.comp Poly.fst))))
  exact hp.comp OutF.poly_build2

def readStrict (xs : List (ℕ × ℕ)) (d : ℕ) : Fin d → ℝ :=
  fun i => (qv (xs.getD i.val (0,1)) : ℝ)

lemma padStrict_ok {A : FullInstance} {c : FCode} (hc : Agree2 c A) :
    (padStrict c).length = A.n + extra A.n ∧
    (∀ i : Fin (A.n + extra A.n), 0 < ((padStrict c).getD i.val (0,1)).2) ∧
    readStrict (padStrict c) (A.n + extra A.n) =
      Fin.append (fun i => (A.x0 i : ℝ)) (fun _ => 1/2) := by
  have h (i : Fin A.n) :
      (padStrict c).getD i.val (0,1) = c.2.2.2.2.getD i.val (0,1) := by
    have hi : i.val < c.2.2.2.2.length := by simp [hc.len_x0]
    simp only [padStrict,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
  have k (i : Fin (extra A.n)) : (padStrict c).getD (A.n+i.val) (0,1) = (1,2) := by
    simp [padStrict,List.getD_eq_getElem?_getD,hc.n,hc.len_x0,i.isLt]
  refine ⟨by simp [padStrict,hc.n,hc.len_x0],fun i => ?_,?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.val_castAdd,h]; exact hc.x0_den j
    rw [Fin.val_natAdd,k]; decide
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [readStrict,Fin.val_castAdd,h,hc.x0,Fin.append_left]
  simp only [readStrict,Fin.val_natAdd,k,Fin.append_right]; norm_num [qv]

lemma interior_of_slack {R : List (ARow (Fin n))} {x : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (hx : ∀ u ∈ R, dot u.α x ≤ u.β - s) : x ∈ interior (polyOf R) := by
  have hop (L : List (ARow (Fin n))) : IsOpen {z | ∀ u ∈ L, dot u.α z < u.β} := by
    induction L with
    | nil => simp
    | cons u L ih =>
      simp only [List.forall_mem_cons,Set.ofPred_and]
      exact (isOpen_lt (by unfold dot; fun_prop) continuous_const).inter ih
  apply interior_maximal (s := polyOf R)
    (fun _ hz u hu => (hz u hu).le) (hop R)
  exact fun u hu => lt_of_le_of_lt (hx u hu) (by linarith)

lemma strict_slack {A : FullInstance} {c : FCode} (hc : Agree2 c A) {N : ℕ}
    (hN : bitSize c ≤ N) : 0 < N ∧ 1 / (4 * (N : ℝ)) ≤ A.ζ / 4 := by
  have hD : c.2.2.1.2 ≤ N := by
    obtain ⟨_,_,⟨_,_⟩,_,_⟩ := c
    simp only [bitSize_prod,bitSize_nat] at hN ⊢
    omega
  have hd := hc.ζ_den
  have hn := hd.trans_le hD
  have hp : 0 < qv c.2.2.1 := hc.ζ.symm ▸ A.ζ_pos
  have hm : 1 ≤ c.2.2.1.1 := by
    by_contra! h
    have : c.2.2.1.1 = 0 := by omega
    simp [qv,this] at hp
  refine ⟨hn,?_⟩
  rw [← hc.ζ,qv]
  push_cast
  rw [div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right
    (div_le_div₀ (by positivity) (by exact_mod_cast hm)
      (by positivity) (by exact_mod_cast hD)) (by norm_num)

/-- A polynomial bound on the reciprocal of the row slack, and the same
supplied point in the interior and strictly feasible for the coupled game. -/
def Supplied (E : EndOfLine) (a : ℝ) (N : ℕ) : Prop :=
  let d := (outF E).n + extra (outF E).n
  let R := extendRows (extra (outF E).n) (fullRows (outF E))
  let xs := supply E.encode
  let x := readStrict xs d
  let s := 1 / (4 * (N : ℝ))
  xs.length = d ∧ (∀ i : Fin d, 0 < (xs.getD i.val (0,1)).2) ∧
    0 < s ∧ (∀ u ∈ R, dot u.α x ≤ u.β - s) ∧ x ∈ interior (polyOf R) ∧
    gOf (bandRows R a 1) x x ≤ -(min s a / 4)

attribute [local irreducible] Asm.QE OutF.build2 in
theorem square_supplied {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ P : Polynomial ℕ, ∀ E : EndOfLine, Supplied E a (P.eval (bitSize E.encode)) := by
  obtain ⟨P,hP⟩ := OutF.poly_build2.output_size
  refine ⟨P,fun E => ?_⟩
  obtain ⟨hl,hd,hx⟩ := padStrict_ok (build2_agree E)
  obtain ⟨hn,hζ⟩ := strict_slack (build2_agree E) (hP E.encode)
  have hs : 0 < 1 / (4 * ((P.eval (bitSize E.encode) : ℕ) : ℝ)) := by positivity
  have hrow : ∀ u ∈ extendRows (extra (outF E).n) (fullRows (outF E)),
      dot u.α (readStrict (supply E.encode) ((outF E).n + extra (outF E).n)) ≤
        u.β - 1 / (4 * ((P.eval (bitSize E.encode) : ℕ) : ℝ)) := by
    rw [supply,hx]
    exact fun u hu => (extendRows_strict _ _ (outF_zeta_le E) u hu).trans
      (sub_le_sub_left hζ _)
  refine ⟨hl,hd,hs,hrow,interior_of_slack hs hrow,?_⟩
  simpa only [inv_one,one_smul,mul_one] using
    (gOf_bandRows_strict (q := 1) le_rfl ha ha1 hs hrow).1

end Lemmata.PolyhedralPPAD.MinMax
