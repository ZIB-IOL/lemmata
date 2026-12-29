module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Inputs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Computing the matching field. A fixed slot table and a single local payoff test suffice for each source address. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists

def src {n : ℕ} (M : Matching (Fin n)) (k : Fin n) :=
  ((M.src k).map fun j => j.val+1).getD 0

lemma get_ofFn {A : Type} {n : ℕ} (f : Fin n → A) (j : Fin n) (a : A) :
    (List.ofFn f).getD j.val a = f j := by
  rw [List.getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]
  rfl

variable {E A : Type} {Q m n : ℕ}

lemma unused {G : Game m} {act : A → Bool} {b : Fin m × E ↪ Fin n} {u : Slot A Q ↪ E}
    {k : Fin n} (h : ∀ i e, b (i,e) ≠ k) : src (wired G act b u) k = 0 := by
  have hn : ¬∃ w, wireMap b u w = k := fun ⟨_,hw⟩ => h _ _ hw
  simp only [src,wired,Reindex.push,dite_eq_right hn,Option.map_none,Option.getD_none]

lemma used {G : Game m} {act : A → Bool} {b : Fin m × E ↪ Fin n} {u : Slot A Q ↪ E}
    (w : Wire m A Q) : src (wired G act b u) (wireMap b u w) =
    if w.2 = true ∧ live G act w.1.1 w.1.2 then
      (b ((G.rev w.1.1).1,u (((G.rev w.1.1).2,w.1.2),false))).val + 1 else 0 := by
  have h : ∃ t, wireMap b u t = wireMap b u w := ⟨w,rfl⟩
  have he := (wireMap b u).injective h.choose_spec
  unfold src wired Reindex.push
  simp only [dite_eq_left h,he,link]
  split <;> rfl

theorem source {d : ℕ → ℕ} (act : A → Bool) (b : ∀ m, Fin m × E ↪ Fin (d m))
    (u : Slot A Q ↪ E) (k : ℕ) (off : E → ℕ)
    (addr : ∀ m i e, (b m (i,e)).val = off e + k*i.val) (e : E) :
    POn here (fun s => src (wired s.1.G act (b s.1.m) u) (b s.1.m (s.2,e))) := by
  by_cases he : ∃ r, u r = e
  · obtain ⟨⟨⟨j,t⟩,flag⟩,rfl⟩ := he
    have hu (s : Pos) := used (G := s.1.G) (b := b s.1.m) (act := act) (u := u)
      (((s.2,j),t),flag)
    cases flag
    · refine (POn.const (e := here) (0 : ℕ)).congr fun s => ?_
      exact Eq.trans (by simp) (hu s).symm
    let L := List.ofFn fun l : Fin 3 => off (u ((l,t),false))
    have hj := (POn.const (e := here) L).atD (reverseSeat j).snd 0
    have ha := plus (plus hj (times (POn.const k) (reverseSeat j).fst)) (POn.const 1)
    have ht := testTick Q t.2.2.val (payAt j (act t.1) (act t.2.1))
      (fun s => (pay_range _ _ _ _).1)
    refine (Lists.cond ht ha (POn.const 0)).congr fun s => Eq.trans ?_ (hu s).symm
    have hl := get_ofFn (fun l : Fin 3 => off (u ((l,t),false))) (s.1.G.rev (s.2,j)).2 0
    simp only [List.getD] at hl
    simp only [addr,live,true_and,L,hl,decide_eq_true_eq]
  · refine (POn.const (e := here) (0 : ℕ)).congr fun s => ?_
    have hn : ¬∃ w, wireMap (b s.1.m) u w = b s.1.m (s.2,e) := by
      rintro ⟨w,hw⟩
      exact he ⟨_,(Prod.mk.inj ((b s.1.m).injective hw)).2⟩
    simp only [src,wired,Reindex.push,dite_eq_right hn,Option.map_none,Option.getD_none]

end Lemmata.PolyhedralPPAD.WeakNash
