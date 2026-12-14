module

public import Lemmata.PerfectComm.Multi.Slots

/-! Alice (in G) or Bob (in the complement) sends a set covering every high
vertex in that player's input. Discard the high vertices it omits. A singleton
that remains in the high set has a neighbor and hence small weight. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V T U : Finset α}
  {b n : ℕ} {p q : ℝ}

lemma piece_mass (nn : NN w) (pq : 0 < q) (le : q ≤ p)
    (sp : Sparse G w T p) (pc : Piece G w T q U) :
    Weighted.mass w (U ∩ hot G w T q) ≤ 2*p := by
  obtain ⟨sub,tiny | cheap | ⟨v,vt,uv⟩⟩ := pc
  · by_cases hem : (U ∩ hot G w T q).Nonempty
    · obtain ⟨x,hx⟩ := hem
      obtain ⟨xu,xh⟩ := mem_inter.mp hx
      have hi : 0 < deg G w T x := pq.trans (mem_filter.mp xh).2
      obtain ⟨y,hy⟩ := nonempty_mass hi
      obtain ⟨yt,xy⟩ := mem_nbr.mp hy
      have within : U ⊆ nbr G T y := by
        intro z zu
        have eq := card_le_one.mp tiny z zu x xu
        exact mem_nbr.mpr ⟨sub zu,eq.symm ▸ xy.symm⟩
      exact (nn.mono (inter_subset_left.trans within)).trans ((sp y yt).trans (by linarith))
    · rw [not_nonempty_iff_eq_empty.mp hem]
      simp only [Weighted.mass,sum_empty]
      linarith
  · exact (nn.mono inter_subset_left).trans (cheap.trans (by linarith))
  · exact (nn.mono (inter_subset_left.trans uv)).trans ((sp v vt).trans (by linarith))

lemma pack_mass (nn : NN w) (pq : 0 < q) (le : q ≤ p)
    (sp : Sparse G w T p) (pc : Pack (Piece G w T q) 12 U) :
    Weighted.mass w (U ∩ hot G w T q) ≤ 24*p := by
  obtain ⟨L,len,good,rfl⟩ := pc
  suffices h : Weighted.mass w (L.biUnion id ∩ hot G w T q) ≤ L.card * (2*p) by
    have len' : (L.card:ℝ) ≤ 12 := by exact_mod_cast len
    nlinarith
  clear len
  induction L using Finset.induction_on with
  | empty => simp [Weighted.mass]
  | @insert S L sl ih =>
    have lo := ih (fun x hx => good x (mem_insert_of_mem hx))
    have first := piece_mass nn pq le sp (good S (mem_insert_self ..))
    rw [card_insert_of_notMem sl,biUnion_insert,id,union_inter_distrib_right]
    push_cast
    apply (nn.join ..).trans
    linarith only [first,lo]

lemma high_mass_book [Fintype α] (clean : Short G) (nn : NN w)
    (pq : 0 < q) (le : q ≤ p) (hr : 2 ≤ n) (cap : Weighted.mass w V ≤ n*q)
    (sub : T ⊆ V) (sp : Sparse G w T p) :
    Book G (fun S => Weighted.mass w S ≤ 24*p) (hot G w T q) (n^23) := by
  obtain ⟨L,size,good,hit⟩ := high_book clean nn pq hr ((nn.mono sub).trans cap)
  refine ⟨L.image (fun S => S ∩ hot G w T q),card_image_le.trans size,?_,?_⟩
  · intro S hs
    obtain ⟨Z,zl,rfl⟩ := mem_image.mp hs
    exact pack_mass nn pq le sp (good Z zl)
  · intro K hk
    obtain ⟨Z,zl,kz⟩ := hit K hk
    exact ⟨_,mem_image_of_mem _ zl,subset_inter kz inter_subset_right⟩

def allHigh (G : SimpleGraph α) (w : α → ℝ) (q : ℝ) (C : Palette α b) :=
  univ.biUnion (fun i => hot G w (C i) q)

lemma refine_book [Fintype α] (clean : Short G) (nn : NN w)
    (pq : 0 < q) (le : q ≤ p) (hr : 2 ≤ n) (cap : Weighted.mass w V ≤ n*q)
    {C : Palette α b} (good : ∀ i, C i ⊆ V ∧ Sparse G w (C i) p) :
    Book G (fun S => Weighted.mass w S ≤ b*(24*p)) (allHigh G w q C) ((n^23)^b) := by
  suffices h : ∀ I : Finset (Fin b), Book G (fun S => Weighted.mass w S ≤ I.card*(24*p))
      (I.biUnion (fun i => hot G w (C i) q)) ((n^23)^I.card) by
    simpa [allHigh] using h univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty,card_empty,pow_zero]
    exact Book.fixed (by simp [Weighted.mass]) le_rfl
  | @insert i I ni ih =>
    rw [card_insert_of_notMem ni,biUnion_insert,pow_succ']
    have first := high_mass_book clean nn pq le hr cap (good i).1 (good i).2
    apply first.join ih
    intro S Z hs hz
    push_cast
    linarith only [hs,hz,nn.join S Z]

lemma preserve {x : α} {C : Palette α b} (out : x ∉ allHigh G w q C) :
    count C x ≤ count (trim G w q C) x := by
  apply sum_le_sum
  intro i _
  by_cases member : x ∈ C i
  · have small : deg G w (C i) x ≤ q :=
      le_of_not_gt fun high => out (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨member,high⟩⟩)
    have mem : x ∈ trim G w q C i := mem_filter.mpr ⟨member,small⟩
    simp [bit,member,mem]
  · simp [bit,member]

end Lemmata.PerfectComm.Multi
