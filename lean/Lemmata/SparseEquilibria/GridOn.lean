module

public import Lemmata.SparseEquilibria.RowCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Entry computation by structural cases

A row program takes the instance code, a permuted row rank and a
homogeneous coordinate. Branch on a disjoint sum by reading the first
symbol. A fixed finite parameter can instead be selected by its rank.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

set_option synthInstance.maxSize 4000

variable {H : ℕ} {X Y : FullInput → Type} [∀ F, Ranked (X F)] [∀ F, Ranked (Y F)]

def entryInput (H : ℕ) (u : ∀ F, Equiv.Perm (X F)) :=
  gridCode (fun F a => rk (u F a)) (homCode H)

def GridOn (u : ∀ F, Equiv.Perm (X F)) (z : ∀ F, X F → HomCoord (fullA F) H → ℝ) :=
  RealOn (entryInput H u) (fun p => z p.1 p.2.1 p.2.2)

variable {u : ∀ F, Equiv.Perm (X F)} {v : ∀ F, Equiv.Perm (Y F)}

theorem GridOn.sumType {z : ∀ F, X F ⊕ Y F → HomCoord (fullA F) H → ℝ}
    (l : GridOn u (fun F a => z F (.inl a))) (r : GridOn v (fun F b => z F (.inr b))) :
    GridOn (fun F => Equiv.sumCongr (u F) (v F)) z := by
  obtain ⟨s, hs, es⟩ := l
  obtain ⟨t, ht, et⟩ := r
  let g := fun p : PayInput => (p.1, p.2.1.drop 1, p.2.2)
  have hg : Poly g :=
    fst.pair ((Poly.drop.comp ((const 1).pair (fst.comp snd))).pair (snd.comp snd))
  have hb : Poly (fun p : PayInput => decide (p.2.1[0]?.getD 0 = 0)) :=
    Poly.eq.comp ((getDFn 0 (fst.comp snd) (const 0)).pair (const 0))
  refine ⟨_, Poly.ite hb (hs.comp hg) (ht.comp hg), ?_⟩
  rintro ⟨F, a | b, o⟩
  · exact es ⟨F, a, o⟩
  · exact et ⟨F, b, o⟩

theorem GridOn.fixedLeft {T : Type} [Ranked T] [Fintype T]
    {z : ∀ F, T × X F → HomCoord (fullA F) H → ℝ}
    (h : ∀ t, GridOn u (fun F a => z F (t,a))) :
    GridOn (fun F => Equiv.prodCongr (Equiv.refl _) (u F)) z := by
  let d := entryInput H (fun F => Equiv.prodCongr (Equiv.refl T) (u F))
  have hp := POn.input d
  have hc : POn d (fun p => pc (rk p.2.1.1) (rk (u p.1 p.2.1.2))) := hp.snd.fst
  refine RealOn.casesOf (I := (Σ F, (T × X F) × HomCoord (fullA F) H)) (e := d) (a := fun p => p.2.1.1)
    (z := fun p t => z p.1 (t,p.2.1.2) p.2.2) (POn.firstCode hc) fun t => ?_
  exact RealOn.pull (J := (Σ F, (T × X F) × HomCoord (fullA F) H)) (d := d)
    (I := Σ F, X F × HomCoord (fullA F) H) (e := entryInput H u)
    (x := fun p => z p.1 (t,p.2.1) p.2.2) (h t) (fun p => ⟨p.1, p.2.1.2, p.2.2⟩)
    (hp.fst.pair ((POn.lastCode hc).pair hp.snd.snd))

theorem GridOn.fixedRight {T : Type} [Ranked T] [Fintype T]
    {z : ∀ F, X F × T → HomCoord (fullA F) H → ℝ}
    (h : ∀ t, GridOn u (fun F a => z F (a,t))) :
    GridOn (fun F => Equiv.prodCongr (u F) (Equiv.refl _)) z := by
  let d := entryInput H (fun F => Equiv.prodCongr (u F) (Equiv.refl T))
  have hp := POn.input d
  have hc : POn d (fun p => pc (rk (u p.1 p.2.1.1)) (rk p.2.1.2)) := hp.snd.fst
  refine RealOn.casesOf (I := (Σ F, (X F × T) × HomCoord (fullA F) H)) (e := d) (a := fun p => p.2.1.2)
    (z := fun p t => z p.1 (p.2.1.1,t) p.2.2) (POn.lastCode hc) fun t => ?_
  exact RealOn.pull (J := (Σ F, (X F × T) × HomCoord (fullA F) H)) (d := d)
    (I := Σ F, X F × HomCoord (fullA F) H) (e := entryInput H u)
    (x := fun p => z p.1 (p.2.1,t) p.2.2) (h t) (fun p => ⟨p.1, p.2.1.1, p.2.2⟩)
    (hp.fst.pair ((POn.firstCode hc).pair hp.snd.snd))

theorem GridOn.prove {z : ∀ F, X F → HomCoord (fullA F) H → ℝ}
    (h : ∀ {I A : Type} [Coded A] {e : I → A} (E : I → FullInput)
      (x : ∀ i, X (E i)) (o : ∀ i, HomCoord (fullA (E i)) H),
      POn e (fun i => (E i).encode) → POn e (fun i => rk (u (E i) (x i))) →
      POn e (fun i => homCode H (E i) (o i)) → RealOn e (fun i => z (E i) (x i) (o i))) :
    GridOn u z := by
  have hp := POn.input (entryInput H u)
  exact h (I := Σ F, X F × HomCoord (fullA F) H) (e := entryInput H u)
    (fun p => p.1) (fun p => p.2.1) (fun p => p.2.2) hp.fst hp.snd.fst hp.snd.snd

end Lemmata.SparseEquilibria.Exchange
