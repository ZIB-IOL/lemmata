module

public import Lemmata.TspBounds.Weave.Layers
public import Lemmata.TspBounds.Weighted.Conditional

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A description gives two free row colours, all list links and two
loose check contacts per list. Adapted from Weighted.Descriptions. -/
noncomputable section
namespace Weave
open Finset TspCount
open FixedHost.Rank (Cube)
open TspWeighted (plus Reading valid split_sum)
open scoped BigOperators
variable {l n : ℕ}

def evenRow (x y : Word l n) (c : Color) : Word l n :=
  match c.val with | 0 => x | 1 => y | _ => plus x y

def slotBits (w : Wiring l n) (x y : Word l n) (v : Name n) :=
  column (scatter (w v.1) (evenRow x y v.1)) v.2

def readings (w : Wiring l n) (x y : Word l n) (u : Cube (Root l n)) (g : Cube (Loose n))
    (j : Switch l n) : Reading :=
  let f := fill j.1.1 (slotBits w x y j.1) (fun b => g (j.1,b))
  (u (j.1,j.2.castSucc), u (j.1,j.2.succ), f (j.2,false), f (j.2,true))

def score (t : Twists l n) (r : Switch l n → Reading) :=
  ∑ j, toll (t j) (r j)

def terms (t : Twists l n) (r : Switch l n → Reading) :=
  ∏ j, term (t j) (r j)

def Z (w : Wiring l n) (t : Twists l n) :=
  ∑ x, ∑ y, ∑ u, ∑ g, terms t (readings w x y u g)

lemma terms_nn (t : Twists l n) (r) : 0 ≤ terms t r :=
  prod_nonneg fun _ _ => term_nn _ _

lemma Z_nn (w : Wiring l n) (t) : 0 ≤ Z w t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => terms_nn _ _

theorem included (w : Wiring l n) (t : Twists l n) (x y : Word l n) (u g)
    (h : ∀ j, valid (readings w x y u g j)) :
    z^score t (readings w x y u g) ≤ Z w t := by
  let f a b i k := terms t (readings w a b i k)
  have he : z^score t (readings w x y u g) = f x y u g := by
    simp only [f,terms,term,h,ite_true,score,← prod_pow_eq_pow_sum]
  have nn (a b i k) : 0 ≤ f a b i k := terms_nn _ _
  rw [he]
  refine le_trans ?_ (single_le_sum (f := fun a => ∑ b, ∑ i, ∑ k, f a b i k)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _)
    (mem_univ x))
  refine le_trans ?_ (single_le_sum (f := fun b => ∑ i, ∑ k, f x b i k)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _) (mem_univ y))
  refine le_trans ?_ (single_le_sum (f := fun i => ∑ k, f x y i k)
    (fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _) (mem_univ u))
  exact single_le_sum (f := f x y u) (fun _ _ => nn _ _ _ _) (mem_univ g)

lemma sum_terms (r : Switch l n → Reading) :
    (∑ t, terms t r) = ∏ j, mass (r j) :=
  by
    unfold terms mass
    rw [Fintype.prod_sum]

lemma sum_chains (w : Wiring l n) (x y : Word l n) :
    (∑ u, ∑ g, ∑ t, terms t (readings w x y u g)) =
      ∏ c, colorMass c (scatter (w c) (evenRow x y c)) := by
  let f (v : Name n) (d : Cube Bool) (u : Cube (Fin (l+2))) :=
    raw (fill v.1 (slotBits w x y v) d) u
  rw [sum_comm]
  calc
    _ = ∑ g : Cube (Loose n), ∑ u : Cube (Root l n),
          ∏ v, f v (fun b => g (v,b)) (fun j => u (v,j)) := by
      refine sum_congr rfl fun g _ => sum_congr rfl fun u _ => ?_
      rw [sum_terms,Fintype.prod_prod_type]
      rfl
    _ = ∑ g : Cube (Loose n), ∏ v, ∑ u, f v (fun b => g (v,b)) u :=
      sum_congr rfl fun g _ => split_sum (fun v => f v (fun b => g (v,b)))
    _ = ∏ v, ∑ d, ∑ u, f v d u := split_sum (fun v d => ∑ u, f v d u)
    _ = _ := by rw [Fintype.prod_prod_type]; rfl

theorem sum_Z (w : Wiring l n) :
    (∑ t, Z w t) = ∑ x, ∑ y, ∏ c, colorMass c (scatter (w c) (evenRow x y c)) := by
  rw [Z_sum_aux]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_chains _ _ _
where
  Z_sum_aux : (∑ t, Z w t) = ∑ x, ∑ y, ∑ u, ∑ g, ∑ t, terms t (readings w x y u g) := by
    unfold Z
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

end Weave
