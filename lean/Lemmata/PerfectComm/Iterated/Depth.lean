module

public import Lemmata.PerfectComm.Iterated.High

/-! A recursive version of the light/heavy partition. At each vertex,
outside a small part of its neighborhood the depth decreases by one.
The witness may depend on the previous choices. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V S U : Finset α} {p q : ℝ} {b m : ℕ}

def Depth (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) : ℕ → Finset α → Prop
  | 0, V => V = ∅
  | b+1, V => ∀ v ∈ V, ∃ E : Finset α, Weighted.mass w E ≤ p ∧
      Depth G w p b (nbr G V v \ E)

lemma Depth.sub (h : Depth G w p b V) (uv : U ⊆ V) (pq : p ≤ q) :
    Depth G w q b U := by
  induction b generalizing U V with
  | zero =>
    change V = ∅ at h
    subst V
    exact subset_empty.mp uv
  | succ b ih =>
    rw [Depth] at h ⊢
    intro v hv
    obtain ⟨E,em,rest⟩ := h v (uv hv)
    refine ⟨E,em.trans pq,ih rest ?_⟩
    exact sdiff_subset_sdiff (filter_subset_filter _ uv) le_rfl

def Part (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (p q : ℝ) (S : Finset α) :=
  S ⊆ V ∧ (Weighted.mass w S ≤ 2*p ∨ Sparse G w S q)

def width : ℕ → ℕ
  | 0 => 1
  | b+1 => 24 + 12*(width b + 1)

lemma width_pos (b : ℕ) : 0 < width b := by cases b <;> simp [width]

lemma singleton_sparse (G : SimpleGraph α) (w : α → ℝ) (pq : 0 < q) (small : S.card ≤ 1) :
    Sparse G w S q := by
  intro x hx
  have empty : nbr G S x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ys,xy⟩ := mem_nbr.mp hy
    exact xy.ne (card_le_one.mp small x hx y ys)
  rw [deg,empty,Weighted.mass,sum_empty]
  exact pq.le

/-- The number of sets to send is now bounded solely in terms of b. -/
theorem depth_book [Fintype α] (h : Short G) (nn : NN w) (pq : 0 < q)
    (le : q ≤ p) (hr : 2 ≤ m) (cap : Weighted.mass w V ≤ m*q)
    (uv : U ⊆ V) (dp : Depth G w p b U) :
    Book G (Pack (Part G w V p q) (width b)) U (m^width b) := by
  have pos : 0 < m := by omega
  induction b generalizing U with
  | zero =>
    change U = ∅ at dp
    subst U
    exact (Book.fixed (Pack.empty (Part G w V p q) (width 0)) le_rfl).restrict
      le_rfl (Nat.one_le_pow _ _ pos)
  | succ b ih =>
    have first := high_book h nn pq hr ((nn.mono uv).trans cap)
    have go (T) (ht : Piece G w U q T) :
        Book G (Pack (Part G w V p q) (width b+1)) T (m^width b) := by
      obtain ⟨tu,tiny | small | ⟨v,vu,tv⟩⟩ := ht
      · have ok : Part G w V p q T :=
          ⟨tu.trans uv,.inr (singleton_sparse _ _ pq tiny)⟩
        exact (Book.fixed (Pack.single ok) le_rfl).widen (by omega) (Nat.one_le_pow _ _ pos)
      · have ok : Part G w V p q T := ⟨tu.trans uv,.inl (by linarith)⟩
        exact (Book.fixed (Pack.single ok) le_rfl).widen (by omega) (Nat.one_le_pow _ _ pos)
      · rw [Depth] at dp
        obtain ⟨E,em,next⟩ := dp v vu
        have smallPart : Part G w V p q (T ∩ E) :=
          ⟨(inter_subset_left.trans tu).trans uv,.inl
            ((nn.mono inter_subset_right).trans (by linarith))⟩
        have A : Book G (Pack (Part G w V p q) 1) (T ∩ E) 1 :=
          Book.fixed (Pack.single smallPart) le_rfl
        have B := ih ((sdiff_subset.trans tu).trans uv)
          (next.sub (sdiff_subset_sdiff tv (le_refl E)) le_rfl)
        apply (B.merge A).restrict _ (by simp)
        intro x hx
        by_cases xe : x ∈ E <;> simp [hx,xe]
    have top := first.expand (Nat.one_le_pow _ _ pos : 1 ≤ m^width b) go
    let L := U \ hot G w U q
    have lu : L ⊆ U := sdiff_subset
    have low : Part G w V p q L := by
      refine ⟨lu.trans uv,.inr ?_⟩
      intro v hv
      obtain ⟨vu,vn⟩ := mem_sdiff.mp hv
      exact (nn.dmono G lu v).trans (le_of_not_gt (fun e => vn (mem_filter.mpr ⟨vu,e⟩)))
    have bot : Book G (Pack (Part G w V p q) 1) L 1 :=
      Book.fixed (Pack.single low) le_rfl
    have all : U ⊆ hot G w U q ∪ L := by
      intro x hx
      by_cases hh : x ∈ hot G w U q <;> simp [L,hh,hx]
    apply ((top.merge bot).restrict all le_rfl).widen
    · rw [width]; omega
    · rw [mul_one,← pow_mul,← pow_add,width]
      exact Nat.pow_le_pow_right pos (by omega)

end Lemmata.PerfectComm.Iterated
