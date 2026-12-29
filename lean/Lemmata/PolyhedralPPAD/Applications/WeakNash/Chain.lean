module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Ports
public import Lemmata.PolyhedralPPAD.Compiler.Full

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Interleaved chains for the full-dimensional weak Nash reduction. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

namespace Chain

variable {m k : ℕ}

abbrev atPos (i : Fin m) (t : Fin k) := finProdFinEquiv (i,t)

def ends (m k : ℕ) (b : Bool) : Fin (m*k) ↪ Fin (m*(k+1)) where
  toFun j := let p := finProdFinEquiv.symm j
             atPos p.1 (if b then p.2.succ else p.2.castSucc)
  inj' := by
    intro i j h
    apply finProdFinEquiv.symm.injective
    cases b <;> simpa [atPos,Prod.ext_iff] using h

def pair (m k : ℕ) (j : Fin (m*k)) : Finset (Fin (m*(k+1))) :=
  {ends m k false j, ends m k true j}

def rows (m k : ℕ) := (List.finRange (m*k)).map (pair m k)

lemma pair_at (i : Fin m) (t : Fin k) :
    pair m k (atPos i t) = {atPos i t.castSucc, atPos i t.succ} := by
  change {atPos (finProdFinEquiv.symm (atPos i t)).1 (finProdFinEquiv.symm (atPos i t)).2.castSucc,
    atPos (finProdFinEquiv.symm (atPos i t)).1 (finProdFinEquiv.symm (atPos i t)).2.succ} = _
  simp only [atPos,Equiv.symm_apply_apply]

lemma diff (i : Fin m) (t : Fin k) : atPos i t.castSucc ≠ atPos i t.succ := by
  intro h
  have := congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective h)).2
  simp at this

lemma mem_rows {s : Finset (Fin (m*(k+1)))} :
    s ∈ rows m k ↔ ∃ i : Fin m, ∃ t : Fin k, s = {atPos i t.castSucc, atPos i t.succ} := by
  simp only [rows,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact ⟨i,t,pair_at i t⟩
  · rintro ⟨i,t,rfl⟩
    exact ⟨_,pair_at i t⟩

lemma arity (s) (hs : s ∈ rows m k) : s.card = 2 := by
  obtain ⟨i,t,rfl⟩ := mem_rows.mp hs
  exact card_pair (diff i t)

lemma occurs (j : Fin (m*(k+1))) :
    ((rows m k).filter fun s => decide (j ∈ s)).length ≤ 2 := by
  let f (b : Bool) := univ.filter fun i => j = ends m k b i
  have h (b) : (f b).card ≤ 1 := by
    refine card_le_one.mpr fun i hi i' hi' => (ends m k b).injective ?_
    exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2
  rw [rows,List.filter_map,List.length_map,HG.length_filter_finRange]
  refine le_trans (card_le_card (t := f false ∪ f true) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (h false) (h true)))
  intro i hi
  simpa [f,pair] using hi

variable {Q : ℕ}

def last (Q : ℕ) := 2 * Fintype.card (Slot Bool Q) + 1

def label (s : Slot Bool Q) := if s.2 then s.1.2.1 else s.1.2.2.1

/-- Reserve the first pair for the representative. Each other pair
has one designated endpoint, even for action one and odd for zero. -/
def site (Q : ℕ) : Slot Bool Q ↪ Fin (last Q + 1) where
  toFun s := ⟨2 * ((Fintype.equivFin _ s).val+1) + (if label s then 0 else 1),by
    have := (Fintype.equivFin _ s).isLt
    unfold last
    split <;> omega⟩
  inj' := by
    intro s t h
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp at he
    split_ifs at he <;> omega

variable (G : Game m) (Q : ℕ) (ζ : ℚ) (hζ : 0 < ζ) (hb : ζ ≤ 1/4)
include hζ hb in
abbrev build : FullInstance where
  n := m * (last Q+1)
  sets := rows m (last Q)
  ζ := ζ
  M := wired G id finProdFinEquiv.toEmbedding (site Q)
  x0 _ := 1/2
  card_le s hs := (arity s hs).le.trans (by decide)
  occ_le j := (occurs j).trans (by decide)
  ζ_pos := hζ
  strict_box _ := by constructor <;> linarith
  strict_rows s hs := by
    rw [sum_const,arity s hs]
    norm_num
    linarith

def copy (x : Fin m → ℝ) (j : Fin (m*(k+1))) : ℝ :=
  let p := finProdFinEquiv.symm j
  if p.2.val % 2 = 0 then x p.1 else 1-x p.1

lemma copy_at (x : Fin m → ℝ) (i : Fin m) (t : Fin (k+1)) :
    copy x (atPos i t) = if t.val % 2 = 0 then x i else 1-x i := by
  simp [copy,atPos]

lemma adjacent (x : Fin m → ℝ) (i : Fin m) (t : Fin k) :
    copy x (atPos i t.castSucc) + copy x (atPos i t.succ) = 1 := by
  rw [copy_at,copy_at]
  simp only [Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> first | omega | ring

lemma feasible {x : Fin m → ℝ} (hx : x ∈ cube _) : copy x ∈ (build G Q ζ hζ hb).polytope := by
  constructor
  · intro j
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [show finProdFinEquiv (i,t) = atPos i t from rfl,copy_at]
    split
    · exact hx i
    · constructor <;> linarith [(hx i).1,(hx i).2]
  · intro s hs
    obtain ⟨i,t,rfl⟩ := mem_rows.mp hs
    rw [sum_pair (diff i t),adjacent,sub_self,abs_zero]
    exact_mod_cast hζ.le

def read (v : Fin (m*(k+1)) → ℝ) (i : Fin m) := v (atPos i 0)

def weights (x : Fin m → ℝ) (i : Fin m) (a : Bool) := if a then x i else 1-x i

lemma masses (x : Fin m → ℝ) : Mass id x (weights x) := by
  intro i f
  simp [weights,mix,add_comm]

lemma on_wire (x : Fin m → ℝ) (w : Wire m Bool Q) :
    copy x (wireMap finProdFinEquiv.toEmbedding (site Q) w) = value (weights x) w := by
  change copy x (atPos _ (site Q _)) = _
  rw [copy_at]
  simp only [site,Function.Embedding.coeFn_mk,label,value,weights]
  split_ifs <;> first | rfl | omega

lemma near {v : Fin (m*(last Q+1)) → ℝ} (hv : v ∈ (build G Q ζ hζ hb).polytope)
    (j : Fin (m*(last Q+1))) : |copy (read v) j - v j| ≤ ((last Q+1 : ℕ) : ℝ) * ζ := by
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  suffices |copy (read v) (atPos i t) - v (atPos i t)| ≤ t.val * (ζ : ℝ) from
    this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast t.isLt.le) (by positivity))
  induction t using Fin.induction with
  | zero => simp [copy_at,read]
  | succ t ih =>
    have hr := hv.2 _ (mem_rows.mpr ⟨i,t,rfl⟩)
    rw [sum_pair (diff i t)] at hr
    change |_ - 1| ≤ (ζ : ℝ) at hr
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at *
    rw [abs_le] at ih hr ⊢
    constructor <;> linarith [adjacent (read v) i t]

theorem bound (hm : 0 < m) {v : Fin (m*(last Q+1)) → ℝ}
    (hv : v ∈ (build G Q ζ hζ hb).polytope) {ρ : ℝ}
    (hg : GapLE (build G Q ζ hζ hb).polytope (build G Q ζ hζ hb).M v ρ) :
    ∀ z ∈ cube (Fin m), score G Q (read v) z ≤
      ρ*(m*(last Q+1) : ℕ)+(m*(last Q+1) : ℕ)*(2*(((last Q+1 : ℕ) : ℝ)*ζ)) := by
  have hx : read v ∈ cube (Fin m) := fun i => hv.1 (atPos i 0)
  exact score_bound (block := finProdFinEquiv.toEmbedding) (slot := site Q)
    (Nat.mul_pos hm (Nat.succ_pos _)) hv.1 (feasible G Q ζ hζ hb hx).1
    (build G Q ζ hζ hb).polytope_subset_cube (by positivity) (near G Q ζ hζ hb hv)
    hg (masses _) (on_wire _ _) (fun z hz =>
      ⟨_,feasible G Q ζ hζ hb hz,_,masses _,on_wire _ _⟩)

end Chain

end Lemmata.PolyhedralPPAD.WeakNash
