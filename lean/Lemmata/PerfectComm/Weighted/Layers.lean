module

public import Lemmata.PerfectComm.Weighted.Mass

/-! Deterministic layer growth. Unless there is a sparse cut, a layer of
centers can be chosen with a small sum of any prescribed nonnegative costs.
The mass of each fresh neighborhood pays for the cost of its center. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V F R : Finset α} {q W b z : ℝ}

def Thin (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (a d : ℝ) :=
  ∃ X ⊆ V, ∃ Y ⊆ V, Disjoint X Y ∧ a ≤ mass w X ∧ a ≤ mass w Y ∧
    (∀ x ∈ X, deg G w Y x ≤ d) ∧ (∀ y ∈ Y, deg G w X y ≤ d)

structure Pool (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (q W b : ℝ) : Prop where
  nn : NN w
  pw : 0 < W
  pq : 0 < q
  big : W ≤ 200*b
  total : mass w V ≤ W
  sp : Sparse G w V (b/10)
  no : ¬Thin G w V (b/2) (q*W)

private lemma Pool.many (p : Pool G w V q W b)
    (fv : F ⊆ V) (rv : R ⊆ V) (dis : Disjoint F R)
    (fm : b ≤ mass w F) (rm : b ≤ mass w R) :
    W/400 ≤ mass w (F.filter (fun x => q*W/400 ≤ deg G w R x)) := by
  have pw := p.pw
  have pq := p.pq
  have big := p.big
  by_contra! few
  let X := F.filter (fun x => ¬q*W/400 ≤ deg G w R x)
  have xf : X ⊆ F := filter_subset ..
  have xm : b/2 ≤ mass w X := by
    have cov := p.nn.expand (U:=F) (P:=fun x => q*W/400 ≤ deg G w R x)
    dsimp only [X]
    linarith
  have low (x) (hx : x ∈ X) : deg G w R x ≤ q*W/400 :=
    (lt_of_not_ge (mem_filter.mp hx).2).le
  let A := R.filter (fun y => q*W < deg G w X y)
  have ar : A ⊆ R := filter_subset ..
  have am : mass w A ≤ W/400 := by
    have h := p.nn.cross (G:=G) (U:=A) (V:=X) (d:=q*W) (e:=q*W/400)
      (fun _ ha => (mem_filter.mp ha).2.le)
      (fun x hx => (p.nn.dmono G ar x).trans (low x hx))
    have mx := (p.nn.mono (xf.trans fv)).trans p.total
    apply le_of_mul_le_mul_right _ (mul_pos pq pw)
    linarith only [h,mul_le_mul_of_nonneg_right mx (by positivity : 0 ≤ q*W/400)]
  apply p.no
  refine ⟨X,xf.trans fv,R \ A,sdiff_subset.trans rv,dis.mono xf sdiff_subset,xm,?_,?_,?_⟩
  · linarith [p.nn.diff R A]
  · intro x hx
    apply (p.nn.dmono G sdiff_subset x).trans
    linarith [low x hx,mul_pos pq pw]
  · intro y hy
    obtain ⟨yr,ya⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun h => ya (mem_filter.mpr ⟨yr,h⟩))

lemma Pool.cheap (p : Pool G w V q W b)
    (fv : F ⊆ V) (rv : R ⊆ V) (dis : Disjoint F R)
    (fm : b ≤ mass w F) (rm : b ≤ mass w R)
    {cost : α → ℝ} (pos : ∀ x, 0 ≤ cost x) (pz : 0 < z)
    (budget : ∑ x ∈ V, w x * cost x ≤ q * W * z / 10^6) :
    ∃ x ∈ F, q*W/400 ≤ deg G w R x ∧ cost x ≤ q*z/400 := by
  have pw := p.pw
  have pq := p.pq
  let T := F.filter fun x => q*W/400 ≤ deg G w R x
  have tm : W/400 ≤ mass w T := p.many fv rv dis fm rm
  by_contra! h
  have bound := p.nn.sum_lower (U:=T) (d:=q*z/400) (f:=cost)
    (fun x hx => (h x (mem_filter.mp hx).1 (mem_filter.mp hx).2).le)
  have sub : T ⊆ V := (filter_subset ..).trans fv
  have lower := bound.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => mul_nonneg (p.nn x) (pos x)))
  linarith only [lower,budget,mul_le_mul_of_nonneg_right tm (by positivity : 0 ≤ q*z/400),
    show 0 < q*W*z by positivity]

structure Layer (G : SimpleGraph α) (w : α → ℝ) (F R P D : Finset α) (b : ℝ) : Prop where
  source : P ⊆ F
  sub : D ⊆ R
  lo : b ≤ mass w D
  hi : mass w D ≤ 11*b/10
  pred : ∀ y ∈ D, ∃ x ∈ P, G.Adj x y
  miss : Anti G P (R \ D)

/-- Grow one layer by moving entire fresh neighborhoods out of the reservoir. -/
lemma Pool.grow (p : Pool G w V q W b)
    (fv : F ⊆ V) (rv : R ⊆ V) (dis : Disjoint F R)
    (fm : b ≤ mass w F) (rm : 2*b ≤ mass w R)
    {cost : α → ℝ} (pos : ∀ x, 0 ≤ cost x) (pz : 0 < z)
    (budget : ∑ x ∈ V, w x * cost x ≤ q * W * z / 10^6) :
    ∃ P D, Layer G w F R P D b ∧ ∑ x ∈ P, cost x ≤ z := by
  have pw := p.pw
  have pq := p.pq
  have pb : 0 < b := by linarith [p.big]
  let Good (D : Finset α) := D ⊆ R ∧ mass w D ≤ 11*b/10 ∧ ∃ P ⊆ F,
    (∀ y ∈ D, ∃ x ∈ P, G.Adj x y) ∧ Anti G P (R \ D) ∧
    (∑ x ∈ P, cost x) * W ≤ z * mass w D
  have start : Good ∅ := by
    refine ⟨empty_subset _,by simp [mass]; linarith,∅,empty_subset _,by simp,?_,by simp [mass]⟩
    simp [Anti]
  obtain ⟨D,hd,maxD⟩ := (R.powerset.filter Good).exists_max_image (mass w)
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),start⟩⟩
  obtain ⟨dr,dhi,P,pf,pr,miss,spent⟩ := (mem_filter.mp hd).2
  suffices b ≤ mass w D by
    refine ⟨P,D,⟨pf,dr,this,dhi,pr,miss⟩,?_⟩
    apply le_of_mul_le_mul_right _ pw
    exact spent.trans (mul_le_mul_of_nonneg_left
      ((p.nn.mono (dr.trans rv)).trans p.total) pz.le)
  by_contra! dsmall
  have dead : R \ D ⊆ V := sdiff_subset.trans rv
  obtain ⟨x,hx,xd,xc⟩ := p.cheap fv dead (dis.mono_right sdiff_subset) fm
    (by linarith [p.nn.diff R D]) pos pz budget
  let N := nbr G (R \ D) x
  have nr : N ⊆ R := (nbr_sub ..).trans sdiff_subset
  have dN : Disjoint D N := by
    apply disjoint_left.mpr
    intro y yd yn
    exact (mem_sdiff.mp (mem_nbr.mp yn).1).2 yd
  have pl : q*W/400 ≤ mass w N := xd
  have ph : mass w N ≤ b/10 := (p.nn.dmono G dead x).trans (p.sp x (fv hx))
  have nx : x ∉ P := by
    intro xp
    obtain ⟨y,yr,xy⟩ := pos_nbr (lt_of_lt_of_le (by positivity : 0 < q*W/400) xd)
    exact other (miss x xp y yr) xy
  have equal : mass w (D ∪ N) = mass w D + mass w N := sum_union dN
  have sub := union_subset dr nr
  have aug : Good (D ∪ N) := by
    refine ⟨sub,by linarith,insert x P,insert_subset hx pf,?_,?_,?_⟩
    · intro y hy
      rcases mem_union.mp hy with yd | yn
      · obtain ⟨v,vp,vy⟩ := pr y yd
        exact ⟨v,mem_insert_of_mem vp,vy⟩
      · exact ⟨x,mem_insert_self ..,(mem_nbr.mp yn).2⟩
    · intro a ha y hy
      obtain ⟨yr,yn⟩ := mem_sdiff.mp hy
      have yrd := mem_sdiff.mpr ⟨yr,fun h => yn (mem_union.mpr (.inl h))⟩
      rcases mem_insert.mp ha with rfl | ap
      · apply (G.compl_adj _ _).mpr
        exact ⟨fun e => disjoint_left.mp dis hx (e.symm ▸ yr),
          fun h => yn (mem_union.mpr (.inr (mem_nbr.mpr ⟨yrd,h⟩)))⟩
      · exact miss a ap y yrd
    · rw [sum_insert nx,equal]
      linarith only [spent,mul_le_mul_of_nonneg_right xc pw.le,
        mul_le_mul_of_nonneg_left pl pz.le]
  have he := maxD _ (mem_filter.mpr ⟨mem_powerset.mpr sub,aug⟩)
  linarith [mul_pos pq pw]

end Lemmata.PerfectComm.Weighted
