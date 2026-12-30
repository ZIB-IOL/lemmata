module

public import Lemmata.MatmulRank23.Binary.PointData
public import Lemmata.MatmulRank23.Binary.SymmetricKernel

@[expose] public section

namespace Lemmata.MatmulRank23.Binary

open Code Finset Module

variable {a b c : Labels} {d : Bool} {u : Vec} {p : Axis} {x : Label} {k : ℕ}

theorem Oriented.cut_data (h : Oriented d a b c) (hp : u p = 1) (hx : x ≠ 0)
    (hk : k = 1 ∨ k = 2) (ha : BlockFloor a 4 13) (hb : PencilBound b (6+k))
    (hf : PhysicalBound b (11-k)) (hs : 8 ≤ (zone (projected d a u p) x).card + k) :
    PointData (projected d a u p) (lost d b u) x k := by
  let z := zone (projected d a u p) x
  let q := lost d b u
  have hu : u ≠ 0 := fun he => one_ne_zero (hp.symm.trans (congrFun he p))
  have hh : z.card + width (rows q) zᶜ ≤ 8 ∧ z.card ≤ 7 := h.zone_cost hp hx
  have hc : zᶜ.card + z.card = 22 := (card_compl_add_card _).trans (Fintype.card_fin _)
  have he : 9 ≤ z.card + 3 * width (rows q) zᶜ := by
    have := (h.pivot hp).varying zᶜ
    rwa [compl_compl] at this
  have hw : width (rows q) zᶜ = k := by
    change 8 ≤ z.card + k at hs
    by_cases hw : width (rows q) zᶜ ≤ 1
    · have := hb.shortening hu (d := d) hw
      omega
    · omega
  change 8 ≤ z.card + k at hs
  have hz : z.card + k = 8 := by omega
  refine ⟨hk,hx,hz,hw,?_,h.cell_size hp ha hz⟩
  have := hf.activeOn_card (d := d) hu zᶜ
  change 3 + 2*k ≤ (activeOn (lost d b u) zᶜ).card
  omega

variable {m l : PlaneRows F₂ (Fin 22)} {q : Axis → Fin 22 → F₂}
    {n : Axis × Axis → Fin 22 → F₂}

theorem PointData.length (h : PointData m q x k) :
    Fintype.card ↥((zone m x)ᶜ) = 14 + finrank F₂ (rows (onSet q (zone m x)ᶜ)) := by
  rw [Fintype.card_coe,card_compl,Fintype.card_fin,rows_onSet]
  have hw := h.dim
  have := h.size
  unfold width at hw
  omega

theorem PointData.not_planar (h : PointData m q x k) (hm : Slice m l n q) : ¬Planar x := by
  intro hx
  obtain ⟨e,he,hf⟩ := hx.frame
  have ho : x = offDiag e := by funext r; fin_cases r; exact hf.symm; exact he.symm
  subst x
  let o := (zone m (offDiag e))ᶜ
  let a := sym (reframe e m)
  let f := free (reframe e m)
  have hz (j) (hj : j ∉ o) : (∀ i, a i j = 0) ∧ ∀ r, f r j = 0 :=
    (sym_zero j).mp (mem_zone.mp (not_not.mp (mt mem_compl.mpr hj)))
  have hh := (hm.reframe e).symmetric.restrict_to (s := o) (fun j hj => (hz j hj).1)
    (fun j hj => (hz j hj).2)
  have ha : ActiveFive (onSet a o) (onSet f o) := by
    intro j h1 h2
    exact mem_compl.mp j.property (mem_zone.mpr ((sym_zero j.val).mpr ⟨h1,h2⟩))
  have hu := hh.support ha h.length (activeOn q o)
    (fun _ hj => (mem_filter.mp hj).2) (r := k+1) (by
      intro j
      apply h.cell (label m j.val)
      intro i hi
      obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
      exact sym_same (e := e) i.val j.val h1 h2)
  rw [rows_onSet] at hu
  have hw : finrank F₂ (puncture (rows q) o) = k := h.dim
  rw [hw] at hu
  have hs : 3 + 2*k ≤ (activeOn q o).card := h.support
  rcases h.range with rfl|rfl <;> omega

end Lemmata.MatmulRank23.Binary
