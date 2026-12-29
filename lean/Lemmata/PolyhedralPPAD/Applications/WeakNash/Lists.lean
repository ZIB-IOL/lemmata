module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Blocks
public import Lemmata.PolyhedralPPAD.Complexity.Exact.OnCode

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Uniform enumeration of repeated blocks in product order with an optional fixed suffix. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

namespace Lists
variable {I A B : Type} [Coded A] [Coded B] {e : I → A} {m : I → ℕ}

theorem plus {x y : I → ℕ} (h : POn e x) (k : POn e y) :
    POn e (fun i => x i + y i) := (h.pair k).comp Poly.add

theorem times {x y : I → ℕ} (h : POn e x) (k : POn e y) :
    POn e (fun i => x i * y i) := (h.pair k).comp Poly.mul

theorem cond {f g : I → B} {b : I → Bool} (h : POn e b) (hf : POn e f) (hg : POn e g) :
    POn e (fun i => if b i then f i else g i) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := hf
  obtain ⟨w,hw,ew⟩ := hg
  exact ⟨_, Poly.ite hu hv hw,fun i => by rw [eu,ev,ew]⟩

theorem fixedList {X : Type} (l : List X) {f : I → X → B}
    (h : ∀ x, POn e (fun i => f i x)) :
    POn e (fun i => l.map (f i)) := by
  induction l with
  | nil => exact POn.const []
  | cons a l ih => exact ((h a).pair ih).comp Poly.cons

theorem fixed {k : ℕ} {f : I → Fin k → B} (h : ∀ j, POn e (fun i => f i j)) :
    POn e (fun i => List.ofFn (f i)) := by
  exact (fixedList (List.finRange k) h).congr fun i => by simp [List.finRange,List.map_ofFn,Function.comp_def]

def loc (e : I → A) (m : I → ℕ) (s : Σ i, Fin (m i)) := (e s.1,s.2.val)

theorem each (hm : POn e m) {f : ∀ i, Fin (m i) → B}
    (h : POn (loc e m) (fun s => f s.1 s.2)) : POn e (fun i => List.ofFn (f i)) := by
  obtain ⟨g,hg,eg⟩ := h
  obtain ⟨u,hu,eu⟩ := hm
  refine ⟨_, mapFn hg (Poly.range.comp hu),fun i => ?_⟩
  rw [Function.comp_apply,eu]
  apply List.ext_getElem
  · simp
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact eg ⟨i,⟨j,by simpa using hj'⟩⟩

theorem chunks (hm : POn e m) (k : ℕ) {f : ∀ i, Fin (m i*k) → B}
    (h : ∀ j : Fin k, POn (loc e m) (fun s => f s.1 (finProdFinEquiv (s.2,j)))) :
    POn e (fun i => List.ofFn (f i)) := by
  have hh := each hm (f := fun i a => List.ofFn fun j : Fin k => f i (finProdFinEquiv (a,j)))
    (fixed h)
  refine (hh.comp Poly.flatten).congr fun i => ?_
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext l
  congr 1
  apply Fin.ext
  change l.val + k * j.val = j.val*k + l.val
  ac_rfl

variable {E D : Type} [Fintype E] [Fintype D]
def series (m : ℕ) (f : Blocks m E D → B) :=
  List.ofFn fun j => f ((Blocks.index m E D).symm j)

lemma size (m : ℕ) (E D : Type) [Fintype E] [Fintype D] :
    Fintype.card (Blocks m E D) = m * Fintype.card E + Fintype.card D := by simp [Blocks]

omit [Coded B] in
theorem series_eq (n : ℕ) (f : Blocks n E D → B) :
    series n f =
    (List.ofFn fun j : Fin (n * Fintype.card E) =>
      f (.inl ((finProdFinEquiv.symm j).1,(Fintype.equivFin E).symm (finProdFinEquiv.symm j).2))) ++
    (List.ofFn fun j : Fin (Fintype.card D) => f (.inr ((Fintype.equivFin D).symm j))) := by
  unfold series
  rw [List.ofFn_congr (size n E D), List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext j
    congr 1
    apply (Blocks.index n E D).symm_apply_eq.mpr
    simp [Blocks.index]
    have he : finProdFinEquiv (j.divNat, j.modNat) = j := finProdFinEquiv.apply_symm_apply j
    rw [he]; rfl
  · apply congrArg List.ofFn
    funext j
    congr 1
    apply (Blocks.index n E D).symm_apply_eq.mpr
    simp [Blocks.index]

theorem blocks (hm : POn e m) {f : ∀ i, Blocks (m i) E D → B}
    (h : ∀ x : E, POn (loc e m) (fun s => f s.1 (.inl (s.2,x))))
    (hd : ∀ d : D, POn e (fun i => f i (.inr d))) : POn e (fun i => series (m i) (f i)) := by
  simp_rw [series_eq]
  refine POn.comp (POn.pair (chunks hm _ ?_) (fixed ?_)) Poly.append
  · intro j
    exact (h ((Fintype.equivFin E).symm j)).congr fun s => by rw [Equiv.symm_apply_apply]
  · intro j
    exact hd _

omit [Coded B] in
lemma get {n : ℕ} (f : Blocks n E D → B) (j : Blocks n E D) (b : B) :
    (series n f).getD (Blocks.index n E D j).val b = f j := by
  have hj := (Blocks.index n E D j).isLt
  have hj := lt_of_lt_of_eq hj (size n E D)
  simp [series,List.getD,hj]

end Lists

end Lemmata.PolyhedralPPAD.WeakNash
