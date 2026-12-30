module

public import Lemmata.MatmulRank23.Binary.Symmetric

@[expose] public section

namespace Lemmata.MatmulRank23.Binary.Code

open Finset Module

variable {I : Type} {a : PlaneRows F₂ I} {x : Label} {e : Frame}

noncomputable def offDiag (e : Frame) : Label := ![e 1,e 0]

theorem sym_kernel (j : I) (c : F₂) :
    label a j = c • offDiag e ↔
      (∀ i, sym (reframe e a) i j = 0) ∧ (∀ r, free (reframe e a) r j = 0) ∧
        reframe e a 0 1 j = c := by
  rw [funext_iff]
  simp only [reframe_eq e a j,Pi.smul_apply,map_smul,smul_eq_mul,
    Fin.forall_fin_succ,offDiag,Matrix.cons_val_zero,← covec_dot,covec_pair]
  simp [sym,free,covec_pair,CharTwo.add_eq_zero]
  grind

theorem sym_zero (j : I) :
    (label a j = 0 ∨ label a j = offDiag e) ↔
      (∀ i, sym (reframe e a) i j = 0) ∧ (∀ r, free (reframe e a) r j = 0) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ : ∃ c : F₂, label a j = c • offDiag e := by
      rcases h with h|h
      · exact ⟨0,by simpa using h⟩
      · exact ⟨1,by simpa using h⟩
    exact ⟨((sym_kernel j c).mp hc).1,((sym_kernel j c).mp hc).2.1⟩
  · rintro ⟨ha,hf⟩
    have hh := (sym_kernel (e := e) (a := a) j _).mpr ⟨ha,hf,rfl⟩
    rcases bits (reframe e a 0 1 j) with he|he <;> simp [hh,he]

theorem sym_same (j k : I) (ha : ∀ i, sym (reframe e a) i j = sym (reframe e a) i k)
    (hf : ∀ r, free (reframe e a) r j = free (reframe e a) r k) :
    ∃ c : F₂, label a j = c • offDiag e + label a k := by
  let d : PlaneRows F₂ Unit := fun r i _ => a r i j + a r i k
  have he (r i) : reframe e d r i () = reframe e a r i j + reframe e a r i k := by
    simp [reframe,d,Finset.sum_apply,mul_add,sum_add_distrib]
  have hs (i) : sym (reframe e d) i () = 0 := by
    have hi := CharTwo.add_eq_zero.mpr (ha i)
    fin_cases i <;> simp [sym,he] at hi ⊢ <;> grind
  have hz (r) : free (reframe e d) r () = 0 :=
    (he r 2).trans (CharTwo.add_eq_zero.mpr (hf r))
  have hh : label a j + label a k = _ := (sym_kernel (e := e) (a := d) () _).mpr ⟨hs,hz,rfl⟩
  exact ⟨reframe e d 0 1 (),by rw [← hh,add_assoc,ZModModule.add_self,add_zero]⟩

end Lemmata.MatmulRank23.Binary.Code
