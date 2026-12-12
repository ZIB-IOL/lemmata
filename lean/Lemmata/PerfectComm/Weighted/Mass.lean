module

public import Lemmata.PerfectComm.Extension
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Finite nonnegative measures and weighted degrees. All estimates are
homogeneous, so normalization and rational approximation are unnecessary. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {U V X Y : Finset α} {w : α → ℝ} {G : SimpleGraph α}

def NN (w : α → ℝ) := ∀ x, 0 ≤ w x
def mass (w : α → ℝ) (U : Finset α) := ∑ x ∈ U, w x
def nbr (G : SimpleGraph α) (U : Finset α) (x : α) := U.filter (G.Adj x)
def deg (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (x : α) :=
  mass w (nbr G U x)

def Sparse (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (d : ℝ) :=
  ∀ x ∈ U, deg G w U x ≤ d

def Anti (G : SimpleGraph α) (U V : Finset α) :=
  ∀ x ∈ U, ∀ y ∈ V, Gᶜ.Adj x y

lemma Anti.symm (h : Anti G U V) : Anti G V U :=
  fun x hx y hy => (h y hy x hx).symm

lemma Anti.sub (h : Anti G U V) (xu : X ⊆ U) (yv : Y ⊆ V) : Anti G X Y :=
  fun x hx y hy => h x (xu hx) y (yv hy)

lemma other {x y : α} (h : Gᶜ.Adj x y) : ¬ G.Adj x y := ((G.compl_adj x y).mp h).2

lemma NN.pos (h : NN w) (U : Finset α) : 0 ≤ mass w U :=
  sum_nonneg (fun x _ => h x)

lemma NN.mono (h : NN w) (uv : U ⊆ V) : mass w U ≤ mass w V :=
  sum_le_sum_of_subset_of_nonneg uv fun x _ _ => h x

lemma NN.join (h : NN w) (U V : Finset α) : mass w (U ∪ V) ≤ mass w U + mass w V := by
  have p := h.pos (U ∩ V)
  unfold mass at *
  exact (le_add_of_nonneg_right p).trans_eq sum_union_inter

lemma NN.cover (h : NN w) (hu : U ⊆ X ∪ Y) : mass w U ≤ mass w X + mass w Y :=
  (h.mono hu).trans (h.join _ _)

lemma NN.diff (h : NN w) (U V : Finset α) : mass w U ≤ mass w (U \ V) + mass w V :=
  h.cover <| by intro x hx; by_cases hv : x ∈ V <;> simp [hx,hv]

lemma NN.expand (h : NN w) {P : α → Prop} [DecidablePred P] :
    mass w U ≤ mass w (U.filter P) + mass w (U.filter (fun x => ¬P x)) :=
  h.cover <| by intro x hx; by_cases hp : P x <;> simp [hx,hp]

lemma NN.remove (h : NN w) (U V : Finset α) (hv : ∀ x ∈ U, x ∉ V → x ∈ X) :
    mass w U ≤ mass w V + mass w X :=
  h.cover <| by
    intro x hx
    by_cases ha : x ∈ V
    · exact mem_union.mpr (.inl ha)
    · exact mem_union.mpr (.inr (hv x hx ha))

lemma nonempty_mass (h : 0 < mass w U) : U.Nonempty := by
  by_contra h'
  simp [not_nonempty_iff_eq_empty.mp h',mass] at h

@[simp] lemma mem_nbr {x y : α} : y ∈ nbr G U x ↔ y ∈ U ∧ G.Adj x y := mem_filter

lemma nbr_sub (G : SimpleGraph α) (U : Finset α) (x : α) : nbr G U x ⊆ U :=
  filter_subset ..

lemma NN.dmono (h : NN w) (G : SimpleGraph α) (uv : U ⊆ V) (x : α) :
    deg G w U x ≤ deg G w V x :=
  h.mono (filter_subset_filter _ uv)

lemma NN.dle (h : NN w) (G : SimpleGraph α) (U : Finset α) (x : α) :
    deg G w U x ≤ mass w U := h.mono (nbr_sub ..)

lemma NN.dpos (h : NN w) (G : SimpleGraph α) (U : Finset α) (x : α) :
    0 ≤ deg G w U x := h.pos _

lemma NN.djoin (h : NN w) (G : SimpleGraph α) (U V : Finset α) (x : α) :
    deg G w (U ∪ V) x ≤ deg G w U x + deg G w V x := by
  unfold deg nbr
  rw [filter_union]
  exact h.join _ _

lemma pos_nbr {x : α} (h : 0 < deg G w U x) : ∃ y ∈ U, G.Adj x y := by
  obtain ⟨y,hy⟩ := nonempty_mass h
  exact ⟨y,mem_nbr.mp hy⟩

lemma Sparse.sub {d d' : ℝ} (h : Sparse G w U d) (nn : NN w)
    (vu : V ⊆ U) (dd : d ≤ d') : Sparse G w V d' :=
  fun x hx => (nn.dmono G vu x).trans ((h x (vu hx)).trans dd)

lemma deg_swap (G : SimpleGraph α) (w : α → ℝ) (U V : Finset α) :
    ∑ x ∈ U, w x * deg G w V x = ∑ y ∈ V, w y * deg G w U y := by
  simp only [deg,mass,nbr,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [@SimpleGraph.adj_comm _ G x y]
  split <;> simp [mul_comm]

lemma NN.sum_upper (nn : NN w) {f : α → ℝ} {d : ℝ} (h : ∀ x ∈ U, f x ≤ d) :
    ∑ x ∈ U, w x * f x ≤ mass w U * d := by
  unfold mass
  rw [sum_mul]
  exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (nn x))

lemma NN.sum_lower (nn : NN w) {f : α → ℝ} {d : ℝ} (h : ∀ x ∈ U, d ≤ f x) :
    mass w U * d ≤ ∑ x ∈ U, w x * f x := by
  unfold mass
  rw [sum_mul]
  exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (nn x))

lemma NN.cross (nn : NN w) {d e : ℝ}
    (lo : ∀ x ∈ U, d ≤ deg G w V x) (hi : ∀ y ∈ V, deg G w U y ≤ e) :
    mass w U * d ≤ mass w V * e :=
  (nn.sum_lower lo).trans ((deg_swap G w U V).le.trans (nn.sum_upper hi))

/-- Minimal crossing of a target by a finite union. -/
lemma cross_threshold (w : α → ℝ) (f : Finset α → Finset α) {a b : ℝ}
    (start : mass w (f ∅) < a) (stop : a ≤ mass w (f U))
    (incr : ∀ X ⊆ U, ∀ x ∈ U, mass w (f (insert x X)) ≤ mass w (f X) + b) :
    ∃ X ⊆ U, a ≤ mass w (f X) ∧ mass w (f X) ≤ a + b := by
  let C := U.powerset.filter fun X => a ≤ mass w (f X)
  obtain ⟨X,hX,minX⟩ := C.exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,stop⟩⟩
  obtain ⟨xu,xm⟩ := mem_filter.mp hX
  have xsub := mem_powerset.mp xu
  refine ⟨X,xsub,xm,?_⟩
  have ne : X.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at xm
    exact start.not_ge xm
  obtain ⟨x,hx⟩ := ne
  have su := (erase_subset x X).trans xsub
  have small : mass w (f (X.erase x)) < a := by
    by_contra! h
    exact (card_erase_lt_of_mem hx).not_ge
      (minX _ (mem_filter.mpr ⟨mem_powerset.mpr su,h⟩))
  have hh := incr (X.erase x) su x (xsub hx)
  rw [insert_erase hx] at hh
  linarith

lemma NN.trim (nn : NN w) {a b : ℝ} (pa : 0 < a) (h : a ≤ mass w U)
    (atom : ∀ x ∈ U, w x ≤ b) :
    ∃ X ⊆ U, a ≤ mass w X ∧ mass w X ≤ a + b := by
  refine cross_threshold w id (by simpa [mass] using pa) h ?_
  intro X _ x hx
  change mass w (insert x X) ≤ mass w X + b
  by_cases he : x ∈ X
  · rw [insert_eq_of_mem he]
    exact le_add_of_nonneg_right ((nn x).trans (atom x hx))
  · unfold mass
    rw [sum_insert he, add_comm]
    exact add_le_add le_rfl (atom x hx)

end Lemmata.PerfectComm.Weighted
