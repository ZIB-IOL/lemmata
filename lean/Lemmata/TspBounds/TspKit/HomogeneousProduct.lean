module

public import Lemmata.TspBounds.TspKit.Radix

@[expose] public section

namespace Lemmata.TspBounds

/-! Exact multiplication of packed homogeneous polynomials. A finite
set of monomials with repetitions suffices as a representation. There
is no need to calculate or prove a convolution formula for each table. -/
namespace TspKit.Homogeneous
open Finset
open scoped BigOperators
set_option maxHeartbeats 1300000
abbrev Index := ℕ × ℕ × ℕ
abbrev Point := ℝ × ℝ × ℝ
def rank (i : Index) := i.1 + 47*(i.2.1 + 11*i.2.2)
def bits : ℕ := 512
def base : ℕ := 2^bits

def UnitBox (x : Point) :=
  x.1 ∈ Set.Icc (0:ℝ) 1 ∧ x.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ x.2.2 ∈ Set.Icc (0:ℝ) 1

structure Table where
  grade : Index
  count : ℕ
  code : ℕ

namespace Table
def atom (g i : Index) : Table := ⟨g,1,base^rank i⟩
def const (k : ℕ) : Table := ⟨0,k,k⟩
def plus (a b : Table) : Table := ⟨a.grade,a.count+b.count,a.code+b.code⟩
def times (a b : Table) : Table := ⟨a.grade+b.grade,a.count*b.count,a.code*b.code⟩
end Table

noncomputable section
def factor (x : ℝ) (g i : ℕ) := x^i*(1-x)^(g-i)
def mon (x : Point) (g i : Index) :=
  factor x.1 g.1 i.1 * factor x.2.1 g.2.1 i.2.1 * factor x.2.2 g.2.2 i.2.2

variable {x : Point} {g h i j : Index}
lemma rank_add (i j : Index) : rank (i+j) = rank i + rank j := by
  simp only [rank,Prod.fst_add,Prod.snd_add]
  omega

lemma factor_nn {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (p q : ℕ) : 0 ≤ factor y p q :=
  mul_nonneg (pow_nonneg hy.1 _) (pow_nonneg (sub_nonneg.mpr hy.2) _)

lemma mon_nn (hx : UnitBox x) (g i) : 0 ≤ mon x g i :=
  mul_nonneg (mul_nonneg (factor_nn hx.1 _ _) (factor_nn hx.2.1 _ _)) (factor_nn hx.2.2 _ _)

lemma factor_times (t : ℝ) {a b c d : ℕ} (u : a ≤ b) (v : c ≤ d) :
    factor t (b+d) (a+c) = factor t b a * factor t d c := by
  rw [factor,factor,factor,show b+d-(a+c) = b-a+(d-c) by omega,pow_add,pow_add]
  ring

lemma mon_times (x) (u : i ≤ g) (v : j ≤ h) :
    mon x (g+h) (i+j) = mon x g i * mon x h j := by
  simp only [mon,Prod.fst_add,Prod.snd_add,factor_times _ u.1 v.1,
    factor_times _ u.2.1 v.2.1,factor_times _ u.2.2 v.2.2]
  ring

def Holds (x : Point) (a : Table) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Index), (∀ i, f i ≤ a.grade) ∧
    Fintype.card I = a.count ∧ (∑ i, base^rank (f i)) = a.code ∧
    (∑ i, mon x a.grade (f i)) = r

namespace Holds
variable {a b : Table} {r s : ℝ}
lemma atom (x) (hi : i ≤ g) : Holds x (Table.atom g i) (mon x g i) := by
  exact ⟨Unit,inferInstance,fun _ => i,fun _ => hi,by simp [Table.atom],
    by simp [Table.atom],by simp [Table.atom]⟩

lemma const (x) (k) : Holds x (Table.const k) k := by
  refine ⟨Fin k,inferInstance,fun _ => 0,fun _ => le_rfl,?_,?_,?_⟩
  · simp [Table.const]
  · simp [Table.const,rank]
  simp [Table.const,mon,factor]

lemma plus (ha : Holds x a r) (hb : Holds x b s) (h : a.grade = b.grade) :
    Holds x (Table.plus a b) (r+s) := by
  obtain ⟨I,_,f,hf,cf,pf,rf⟩ := ha
  obtain ⟨J,_,u,hu,cu,pu,ru⟩ := hb
  refine ⟨I ⊕ J,inferInstance,Sum.elim f u,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hf i
    exact (hu j).trans_eq h.symm
  · simp [Table.plus,cf,cu]
  · simp [Fintype.sum_sum_type,Table.plus,pf,pu]
  simp only [Table.plus,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,rf]
  rw [h,ru]

lemma times (ha : Holds x a r) (hb : Holds x b s) :
    Holds x (Table.times a b) (r*s) := by
  obtain ⟨I,_,f,hf,cf,pf,rf⟩ := ha
  obtain ⟨J,_,u,hu,cu,pu,ru⟩ := hb
  refine ⟨I × J,inferInstance,fun ij => f ij.1 + u ij.2,
    fun ij => ⟨Nat.add_le_add (hf ij.1).1 (hu ij.2).1,
      Nat.add_le_add (hf ij.1).2.1 (hu ij.2).2.1,Nat.add_le_add (hf ij.1).2.2 (hu ij.2).2.2⟩,?_,?_,?_⟩
  · simp [Table.times,cf,cu]
  · simp only [Table.times,Fintype.sum_prod_type,rank_add,pow_add,← mul_sum,← sum_mul,pf,pu]
  simp only [Table.times,Fintype.sum_prod_type,mon_times _ (hf _) (hu _),
    ← mul_sum,← sum_mul,rf,ru]
end Holds
end
end TspKit.Homogeneous
