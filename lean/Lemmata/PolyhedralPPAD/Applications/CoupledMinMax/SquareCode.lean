module

public import Lemmata.PolyhedralPPAD.Applications.CoupledMinMax.SquareBand

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Uniform padding of source wires and inequality rows, including the new box bounds. -/

open Finset
noncomputable section
namespace Lemmata.PolyhedralPPAD.MinMax
open Superstring.BitCode Superstring.BitCode.Poly Complexity Asm OutF OutE PDBin PDDec
variable {n r : ℕ}
variable {α : Type} [Coded α]

def padSrc (r : ℕ) (src : List ℕ) := src ++ (List.range r).map (fun _ => 0)

def clipRow (n : ℕ) (u : PRowE) : PRowE := (u.1.take n,u.2)

def padRows (n r : ℕ) (rs : List PRowE) := boxE (n+r) ++ rs.map (clipRow n)

@[fun_prop] theorem poly_padSrc {r : α → ℕ} {u : α → List ℕ} (hr : Poly r) (hu : Poly u) :
    Poly fun a => padSrc (r a) (u a) :=
  Poly.append.comp (hu.pair (mapFn (f := fun _ : α × ℕ => (0 : ℕ)) (const _) (Poly.range.comp hr)))

@[fun_prop] theorem poly_padRows {n r : α → ℕ} {rs : α → List PRowE}
    (hn : Poly n) (hr : Poly r) (hs : Poly rs) : Poly fun a => padRows (n a) (r a) (rs a) :=
  Poly.append.comp ((poly_boxE.comp (by fun_prop : Poly (fun b => n b + r b))).pair
    (mapFn (f := fun b : α × PRowE => clipRow (n b.1) b.2)
      ((Poly.take.comp ((hn.comp fst).pair (fst.comp snd))).pair (snd.comp snd)) hs))

lemma padSrc_ok {src : List ℕ} {M : Matching (Fin n)} (hs : SrcOK src M) (r : ℕ) :
    SrcOK (padSrc r src) (zeroBlock M r) := by
  refine ⟨by simp [padSrc,hs.len],fun i => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have hj : j.val < src.length := by rw [hs.len]; exact j.isLt
    simp only [padSrc,List.getD_eq_getElem?_getD,Fin.val_castAdd,List.getElem?_append_left hj,
      zeroBlock,Fin.append_left]
    have e := hs.src j
    rw [List.getD_eq_getElem?_getD] at e
    rw [e]
    cases M.src j <;> rfl
  simp [padSrc,List.getD_eq_getElem?_getD,zeroBlock,hs.len,j.isLt]

lemma clipRow_decode (n r : ℕ) (u : PRowE) :
    decP (clipRow n u) = extendRow r (decP (n := n) u) := by
  unfold decP extendRow
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [clipRow,List.getD_eq_getElem?_getD,j.isLt]
  simp [clipRow,List.getD_eq_getElem?_getD]

variable {rs : List PRowE} {R : List (ARow (Fin n))}

lemma padRows_mem (hm : ∀ u, u ∈ rs.map decP ↔ u ∈ R) (u : ARow (Fin (n+r))) :
    u ∈ (padRows n r rs).map decP ↔ u ∈ extendRows r R := by
  rw [padRows,List.map_append,List.mem_append,mem_boxE,extendRows,List.mem_append]
  have he : (rs.map (clipRow n)).map decP = (rs.map decP).map (extendRow (n := n) r) := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun v _ => clipRow_decode n r v
  rw [he]
  simp only [List.mem_map (f := extendRow r),hm]

lemma padRows_ok (r : ℕ) (hm : ∀ u, u ∈ rs.map decP ↔ u ∈ R)
    (hd : ∀ u ∈ rs, bv u.2.2 ≠ 0) (a : ℚ) :
    RowsOK (n+r) (padRows n r rs) (extendRows r R) a := by
  have hn : ∀ u ∈ padRows n r rs, bv u.2.2 ≠ 0 := by
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · simp only [boxE,List.mem_flatten,List.mem_map] at h
      obtain ⟨_,⟨j,_,rfl⟩,hj⟩ := h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> simp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact hd v hv
  intro qb hq x y
  rw [gE_bandE _ _ _ _ hq (wdOf_ne a) hn,wq_of]
  exact bandRows_congr (fun u => (padRows_mem hm u).mp)
    (fun u => (padRows_mem hm u).mpr) _ _ _ _

/-- Serialized dimension, partial matching and rows for the unscaled polytope. -/
abbrev BandData := ℕ × List ℕ × List PRowE

def squareData (b : BandData) : BandData :=
  (b.1 + extra b.1, padSrc (extra b.1) b.2.1, padRows b.1 (extra b.1) b.2.2)

theorem poly_squareData : Poly squareData := by
  have h := poly_extra.comp (Poly.fst : Poly (fun b : BandData => b.1))
  unfold squareData
  exact Poly.pair (by fun_prop) (Poly.pair (poly_padSrc h (by fun_prop))
    (poly_padRows Poly.fst h (by fun_prop)))

def data1 (l : List Bool) : BandData :=
  let c := build1 l
  (c.2.1,c.2.2.2.2.1,rows1 c)

def data2 (l : List Bool) : BandData :=
  let c := hardB l
  (c.1,c.2.2.2.1,rows2 c)

theorem poly_data1 : Poly data1 := by
  have h := poly_build1
  exact ((fst.comp snd).comp h).pair
    (((fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp h).pair (poly_rows1.comp h))

theorem poly_data2 : Poly data2 := by
  have h := poly_hardB
  exact (fst.comp h).pair (((fst.comp (snd.comp (snd.comp snd))).comp h).pair (poly_rows2.comp h))

def squareE (b : List Bool → BandData) (a : ℚ) (l : List Bool) :=
  let d := squareData (b l)
  mmE a d.1 d.2.1 d.2.2

def squareG (b : List Bool → BandData) (a : ℚ) (p : List Bool × QEnt × QEnt) :=
  let d := squareData (b p.1)
  mmG a p.2.1 p.2.2 d.1 d.2.1 d.2.2

theorem poly_squareE {b : List Bool → BandData} (hb : Poly b) (a : ℚ) :
    Poly (squareE b a) := (poly_mmE a).comp (poly_squareData.comp hb)

theorem poly_squareG {b : List Bool → BandData} (hb : Poly b) (a : ℚ) :
    Poly (squareG b a) :=
  (poly_mmG a).comp (snd.pair (poly_squareData.comp (hb.comp fst)))

end Lemmata.PolyhedralPPAD.MinMax
