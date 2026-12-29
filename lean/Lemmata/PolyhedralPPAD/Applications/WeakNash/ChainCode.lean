module

public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Chain
public import Lemmata.PolyhedralPPAD.Applications.WeakNash.Sources

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Serialization of the chain instance. Both denominator schedules use the binary class (2) format. -/

open Finset
open scoped Classical
noncomputable section
namespace Lemmata.PolyhedralPPAD.WeakNash
open Compiler

open Exact Superstring.BitCode Superstring.BitCode.Poly Complexity

open WeakNash.Lists

namespace Chain

variable {m k : ℕ}

def rowCode (m k : ℕ) (j : Fin (m*k)) :=
  [(ends m k false j).val,(ends m k true j).val]

lemma row_eq (i : Fin m) (t : Fin k) :
    rowCode m k (atPos i t) = [t.val + (k+1)*i.val, t.val+1 + (k+1)*i.val] := by
  change [(atPos (finProdFinEquiv.symm (atPos i t)).1
      (finProdFinEquiv.symm (atPos i t)).2.castSucc).val,
    (atPos (finProdFinEquiv.symm (atPos i t)).1 (finProdFinEquiv.symm (atPos i t)).2.succ).val] = _
  simp only [atPos,Equiv.symm_apply_apply]
  rfl

lemma rows_eq (m k : ℕ) :
    (List.ofFn (rowCode m k)).map List.toFinset =
      (rows m k).map (Finset.map Fin.valEmbedding) := by
  simp only [rows,List.finRange,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp [rowCode,pair]

lemma rows_nodup (l) (hl : l ∈ List.ofFn (rowCode m k)) : l.Nodup := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [show finProdFinEquiv (i,t) = atPos i t from rfl,row_eq]
  simp

def data (G : Game m) (Q den : ℕ) : OutF.FCode :=
  (m*(last Q+1),List.ofFn (rowCode m (last Q)),(1,den),
    List.ofFn (src (wired G id finProdFinEquiv.toEmbedding (site Q))),
    List.ofFn fun _ : Fin (m*(last Q+1)) => (1,2))

theorem exact_data (G : Game m) (Q den : ℕ) (hd : 0 < den)
    (hp : (0 : ℚ) < 1 / den) (hb : (1 : ℚ)/den ≤ 1/4) :
    PDBin.BAgree (PDBin.pack (data G Q den)) (build G Q (1/den) hp hb) := by
  rw [PDBin.BAgree,PDBin.expand_pack]
  refine ⟨rfl,rows_eq _ _,fun _ hl => rows_nodup _ hl,hd,?_,List.length_ofFn,
    fun j => get_ofFn _ j _,List.length_ofFn,fun j => ?_,fun j => ?_⟩
  · simp [OutF.qv,data]
  · change 0 < ((List.ofFn fun _ : Fin (m*(last Q+1)) => (1,2)).getD j.val (0,1)).2
    rw [get_ofFn]; decide
  · change OutF.qv ((List.ofFn fun _ : Fin (m*(last Q+1)) => (1,2)).getD j.val (0,1)) = 1/2
    rw [get_ofFn]; norm_num [OutF.qv]

theorem uniform (Q : ℕ) {den : Input → ℕ} (h : POn Input.c den) :
    POn Input.c (fun d => PDBin.pack (data d.G Q (den d))) := by
  apply POn.comp _ PDBin.poly_pack
  have hn := times players (POn.const (last Q+1))
  refine hn.pair (POn.pair (chunks players (last Q) ?_)
    (((POn.const 1).pair h).pair (POn.pair (chunks players (last Q+1) ?_) (each hn ?_))))
  · intro j
    have hmul := times (POn.const (last Q+1)) (POn.input here).snd
    refine (POn.comp ((plus (POn.const j.val) hmul).pair
      (POn.comp ((plus (POn.const (j.val+1)) hmul).pair (POn.const [])) Poly.cons)) Poly.cons).congr
        fun s => (row_eq s.2 j).symm
  · intro j
    exact source (d := fun n => n*(last Q+1)) id (fun _ => finProdFinEquiv.toEmbedding)
      (site Q) _ Fin.val (fun _ _ _ => rfl) j
  · exact POn.const (1,2)

end Chain

end Lemmata.PolyhedralPPAD.WeakNash
