module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Matching
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Sources

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Class (1) output in block order. The local simplex hypergraphs and the dummy have fixed finite tables. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists

namespace Blocks

variable {V E W D : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype D]
variable (H : HG V E) (K : HG W D) {m : ℕ}

def edgeCode (m : ℕ) : Blocks m E D → List ℕ
  | .inl (i,e) => (H.edge e).toList.map fun v => (index m V W (.inl (i,v))).val
  | .inr d => (K.edge d).toList.map fun w => (index m V W (.inr w)).val

omit [Fintype E] [Fintype D] in
lemma mem_edge (v : Blocks m V W) (e : Blocks m E D) :
    v ∈ (unionG H K m).edge e ↔ (index m V W v).val ∈ edgeCode H K m e := by
  rcases e with ⟨i,e⟩|d <;> simp [unionG,edgeCode,Fin.val_inj]

omit [Fintype E] [Fintype D] in
lemma edge_len (h : ∀ e, (H.edge e).card = 3) (k : ∀ d, (K.edge d).card = 3)
    (e : Blocks m E D) : (edgeCode H K m e).length = 3 := by
  rcases e with ⟨i,e⟩|d <;> simp [edgeCode,h,k]

def data (m : ℕ) (M : Matching (Fin (Fintype.card (Blocks m E D)))) (p : E → Bool)
    (q : D → Bool) : OutE.MICode :=
  (Fintype.card (Blocks m V W),Fintype.card (Blocks m E D),series m (edgeCode H K m),
   series m (fun v => ((unionG H K m).part v).val),
   series m (fun e => src M (index m E D e)),series m (join (fun _ => p) q))

theorem exact_data [DecidableEq V] [DecidableEq W]
    (M : Matching (Fin (Fintype.card (Blocks m E D)))) (p : E → Bool) (q : D → Bool)
    (h : ∀ e, (H.edge e).card = 3) (k : ∀ d, (K.edge d).card = 3) (ht hl hd hp) :
    OutE.Agree1 (data H K m M p q)
      (Numbering.inst (unionG H K m) (index m V W) (index m E D) M
        (join (fun _ => p) q) ht hl hd hp) := by
  refine ⟨rfl,rfl,List.length_ofFn,List.length_ofFn,List.length_ofFn,List.length_ofFn,
    ?_,?_,?_,?_,?_⟩
  · intro j v
    obtain ⟨e,rfl⟩ := (index m E D).surjective j
    obtain ⟨w,rfl⟩ := (index m V W).surjective v
    exact (Numbering.edge _ _ _ _ _).trans ((mem_edge H K w e).trans
      (by rw [data]; dsimp only; rw [Lists.get]))
  · intro j
    obtain ⟨e,rfl⟩ := (index m E D).surjective j
    exact (congrArg List.length (Lists.get (edgeCode H K m) e [])).trans (edge_len H K h k e)
  · intro v
    obtain ⟨w,rfl⟩ := (index m V W).surjective v
    exact (Lists.get (fun v => ((unionG H K m).part v).val) w 0).trans
      (congrArg Fin.val (Numbering.part _ _ _ _)).symm
  · intro j
    obtain ⟨e,rfl⟩ := (index m E D).surjective j
    exact Lists.get (fun e => src M (index m E D e)) e 0
  · intro j
    obtain ⟨e,rfl⟩ := (index m E D).surjective j
    refine (Lists.get (join (fun _ => p) q) e false).trans ?_
    exact congrArg (join (fun _ => p) q) ((index m E D).symm_apply_apply e).symm

lemma countOn (V W : Type) [Fintype V] [Fintype W] :
    POn Input.c (fun d => Fintype.card (Blocks d.m V W)) :=
  (plus (times players (POn.const (Fintype.card V))) (POn.const (Fintype.card W))).congr
    fun _ => (size _ _ _).symm

theorem uniform {A : Type} {Q : ℕ} (act : A → Bool) (u : Slot A Q ↪ E)
    (p : E → Bool) (q : D → Bool) :
    POn Input.c (fun d => data H K d.m (wired d.G act (block d.m E D) u) p q) := by
  unfold data
  refine (countOn V W).pair ((countOn E D).pair (POn.pair (blocks players ?_ ?_)
    (POn.pair (blocks players ?_ ?_) (POn.pair (blocks players ?_ ?_) (blocks players ?_ ?_)))))
  · intro e
    exact fixedList (H.edge e).toList
      (f := fun (s : Pos) v => (Fintype.equivFin V v).val + Fintype.card V*s.2.val)
      (fun v => plus (POn.const _) (times (POn.const _) (POn.input here).snd))
  · intro d
    exact fixedList (K.edge d).toList
      (f := fun (s : Input) w => s.m*Fintype.card V + (Fintype.equivFin W w).val)
      (fun w => plus (times players (POn.const _)) (POn.const _))
  · exact fun v => POn.const (H.part v).val
  · exact fun w => POn.const (K.part w).val
  · exact source (d := fun n => Fintype.card (Blocks n E D)) act (fun n => block n E D)
      u (Fintype.card E) (fun e => (Fintype.equivFin E e).val) (fun _ _ _ => rfl)
  · intro d
    refine (POn.const 0).congr fun s => (unused ?_).symm
    intro i e he
    have := (index s.m E D).injective he
    contradiction
  · exact fun e => POn.const (p e)
  · exact fun d => POn.const (q d)

end Blocks

namespace Graph
open Component

def data {m : ℕ} (G : Game m) (Q : ℕ) :=
  Blocks.data (player Q).H dummy.H m (wired G act (Blocks.block m (E Q) D) (site Q))
    (pm 3 (count Q)) (pm 2 0)

theorem exact_data {m : ℕ} (G : Game m) (Q : ℕ) : OutE.Agree1 (data G Q) (build G Q) :=
  Blocks.exact_data _ _ _ _ _ (player Q).card_edge dummy.card_edge _ _ _ _

theorem uniform (Q : ℕ) : POn Input.c (fun d => data d.G Q) :=
  Blocks.uniform _ _ _ _ _ _

end Graph

end Lemmata.PolyhedralPPAD.WeakNash
