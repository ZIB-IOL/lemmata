module

public import Lemmata.AprileFacetHitting.Chain
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

namespace Lemmata.AprileFacetHitting

open SimpleGraph

private def pos {n : ℕ} : ChainVertex n → ℕ
  | .inl (k,d) => if d.val = 0 then 2*k.val else 3*n+1-k.val
  | .inr (i,_) => 2*i.val+1

private def cyclic (N a b : ℕ) : Prop :=
  a+1 = b ∨ b+1 = a ∨ (a+1 = N ∧ b = 0) ∨ (b+1 = N ∧ a = 0)

private theorem wrap {N : ℕ} (a b : Fin (N+2)) :
    (cycleGraph (N+2)).Adj a b ↔ cyclic (N+2) a.val b.val := by
  rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add']
  have plus (x : Fin (N+2)) : (x+1).val = if x.val+1 < N+2 then x.val+1 else 0 := by
    by_cases h : x.val+1 < N+2
    · simp [h,Fin.val_add_one_of_lt' h]
    · rw [show x = Fin.last (N+1) from Fin.ext (by simp; omega)]
      simp
  simp only [Fin.ext_iff,plus,cyclic]
  split_ifs <;> omega

/-- The induced graph on exactly the selected vertices is a single simple cycle. -/
theorem chain_shore_cycle {n : ℕ} (w : Fin n → Bool) :
    Nonempty ((chainGraph n).induce {x | inChain w x} ≃g cycleGraph (3*n+2)) := by
  let f (a : {x // inChain w x}) : Fin (3*n+2) := ⟨pos a.1,by
    rcases a with ⟨⟨i,d⟩|⟨i,t⟩,h⟩ <;> simp only [pos]
    · split <;> omega
    · omega⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨i,d⟩|⟨i,t⟩,h⟩ ⟨⟨j,e⟩|⟨j,u⟩,k⟩ he <;> have he' := congrArg Fin.val he <;>
      have hh : inChain w _ := h <;> have kk : inChain w _ := k <;>
      simp only [inChain] at hh kk <;> simp only [f,pos] at he' <;> apply Subtype.ext <;>
      simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff] <;> grind
  have surj : Function.Surjective f := by
    intro y
    by_cases hl : y.val ≤ 2*n
    · by_cases ev : y.val % 2 = 0
      · refine ⟨⟨.inl (⟨y.val/2,by omega⟩,0),by simp +decide [inChain]⟩,Fin.ext ?_⟩
        simp [f,pos]; omega
      · let i : Fin n := ⟨y.val/2,by omega⟩
        refine ⟨⟨.inr (i,w i),rfl⟩,Fin.ext ?_⟩
        simp [f,pos,i]; omega
    · refine ⟨⟨.inl (⟨3*n+1-y.val,by omega⟩,1),by simp +decide [inChain]⟩,Fin.ext ?_⟩
      simp [f,pos]; omega
  refine ⟨⟨Equiv.ofBijective f ⟨inj,surj⟩,?_⟩⟩
  intro x y
  change (cycleGraph (3*n+2)).Adj (f x) (f y) ↔ (chainGraph n).Adj x.val y.val
  rcases x with ⟨⟨i,d⟩|⟨i,t⟩,h⟩ <;> rcases y with ⟨⟨j,e⟩|⟨j,u⟩,k⟩ <;>
    have hh := h <;> have kk := k <;> simp only [Set.mem_ofPred_eq,inChain] at hh kk <;>
    simp only [wrap,cyclic,f,pos,chainGraph,fromRel_adj,chainArc,ne_eq,
      Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff,Fin.lt_def] <;> grind (splits := 32)


/-- The complementary induced graph is connected. Its unused branches attach
to the third rail, which spans the remaining terminals. -/
theorem chain_complement_connected {n : ℕ} (w : Fin n → Bool) :
    ((chainGraph n).induce {x | ¬inChain w x}).Connected := by
  let U := {x : ChainVertex n | ¬inChain w x}
  let G := (chainGraph n).induce U
  let r (i : Fin (n+1)) : U := ⟨.inl (i,2),by simp +decide [U,inChain]⟩
  have rail (k : Fin (n+1)) : G.Reachable (r 0) (r k) := by
    induction k using Fin.induction with
    | zero => rfl
    | succ i hi =>
      apply hi.trans (Adj.reachable ?_)
      change (chainGraph n).Adj (.inl (i.castSucc,2)) (.inl (i.succ,2))
      simp [chainGraph,fromRel_adj,chainArc,Fin.ext_iff]
  have reaches (x : U) : G.Reachable (r 0) x := by
    rcases x with ⟨⟨k,d⟩|⟨i,t⟩,h⟩
    · have hh : ¬d.val < 2 := h
      obtain rfl : d = 2 := Fin.ext (by have := d.isLt; omega)
      exact rail k
    · apply (rail i.castSucc).trans (Adj.reachable ?_)
      change (chainGraph n).Adj (.inl (i.castSucc,2)) (.inr (i,t))
      simp [chainGraph,fromRel_adj,chainArc]
  let : Nonempty U := ⟨r 0⟩
  exact (show G.Connected from ⟨fun x y => (reaches x).symm.trans (reaches y)⟩)

end Lemmata.AprileFacetHitting
