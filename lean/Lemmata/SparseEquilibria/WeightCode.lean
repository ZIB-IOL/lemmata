module

public import Lemmata.SparseEquilibria.InputScalar

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Computing lift weights

The weight adds absolute values before collecting repeated variables.
Keep the multiplicity of every family, including equality rows, and erase
only the zero contributions from trivial rows.
-/

open Finset
open scoped Classical
noncomputable section
open Lemmata.PolyhedralPPAD Lemmata.PolyhedralPPAD.Exact
namespace Lemmata.SparseEquilibria.Exchange
open Lemmata.SparseEquilibria.Info Lemmata.SparseEquilibria.Sparse Lemmata.PolyhedralPPAD.MinMax
open Asm Size
open Superstring.BitCode Superstring.BitCode.Poly Ranked Enum NumE
open Complexity PaperMembership
open OutF
open PDDec AllowE

set_option synthInstance.maxSize 4000

variable {V W X : Type}

def termsAbs (l : List (V × ℝ)) : ℝ := (l.map fun t => |t.2|).sum

lemma termsAbs_nil : termsAbs ([] : List (V × ℝ)) = 0 := rfl
lemma termsAbs_cons (v : V) (x : ℝ) (l : List (V × ℝ)) :
    termsAbs ((v,x) :: l) = |x| + termsAbs l := by simp [termsAbs]
lemma termsAbs_append (l r : List (V × ℝ)) :
    termsAbs (l ++ r) = termsAbs l + termsAbs r := by simp [termsAbs]
lemma termsAbs_sum [Fintype X] (g : X → V × ℝ) :
    termsAbs (sumT g) = ∑ a, |(g a).2| := by
  rw [termsAbs, sumT, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

def oneWeight (K : ℝ) (r : SRow V) := |r.rhs| + K * termsAbs r.terms

lemma weight_le (K : ℝ) (l : List (V × ℝ)) (b : ℝ) :
    oneWeight K (leRow l b) = |b| + K * termsAbs l := rfl
lemma weight_eq (K : ℝ) (l : List (V × ℝ)) (b : ℝ) :
    oneWeight K (eqRow l b) = |b| + K * termsAbs l := rfl
lemma weight_triv (K : ℝ) : oneWeight K (trivRow : SRow V) = 0 := by
  simp [oneWeight, trivRow, termsAbs_nil]
lemma weight_ite (K : ℝ) (P : Prop) [Decidable P] (r s : SRow V) :
    oneWeight K (if P then r else s) = if P then oneWeight K r else oneWeight K s :=
  apply_ite _ _ _ _

lemma weight_append (rs ts : List (SRow V)) (K : ℝ) :
    rowWeight (rs ++ ts) K = rowWeight rs K + rowWeight ts K := by simp [rowWeight]

lemma weight_fam [Fintype X] (g : X → SRow V) (K : ℝ) :
    rowWeight (fam g) K = ∑ a, oneWeight K (g a) := by
  rw [rowWeight, fam, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

lemma weight_map (f : V → W) (rs : List (SRow V)) (K : ℝ) :
    rowWeight (rs.map (SRow.mapV f)) K = rowWeight rs K := by
  simp [rowWeight, SRow.mapV, List.map_map, Function.comp_def]

lemma weight_filter (rs : List (SRow V)) (K : ℝ) :
    rowWeight (rs.filter fun r => decide (r ≠ trivRow)) K = rowWeight rs K := by
  change ((rs.filter _).map (oneWeight K)).sum = (rs.map (oneWeight K)).sum
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r = trivRow <;> simp [h, weight_triv] at ih ⊢ <;> exact ih

lemma weight_prod (rs : List (SRow V)) (ts : List (SRow W)) (K : ℝ) :
    rowWeight (prodRows rs ts) K = rowWeight rs K + rowWeight ts K := by
  rw [prodRows, weight_filter, weight_append, weight_map, weight_map]

variable {I A : Type} [Coded A] {e : I → A} {E : I → FullInput}

theorem RealOn.sizeOf {X : FullInput → Type} [∀ i, Fintype (X i)] [∀ i, Ranked (X i)]
    (a : UEnum FullInput.encode X) (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => (Fintype.card (X (E i)) : ℝ)) := by
  refine (RealOn.nat (he.comp (Poly.length.comp a.poly))).congr fun i => ?_
  have hs := order_spec (Equiv.refl (X (E i))) (a.nodup (E i)) (a.mem (E i))
  simp only [Function.comp_apply, hs.card]

theorem RealOn.dim (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => ((fullA (E i)).n : ℝ)) :=
  (RealOn.nat (he.comp poly_gameDim)).congr (fun i => congrArg Nat.cast (gameDim_eq (E i)))

theorem RealOn.nrows (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => ((fullRows (fullA (E i))).length : ℝ)) :=
  (RealOn.nat (he.comp poly_gameRows)).congr (fun i => congrArg Nat.cast (gameRows_eq (E i)))

theorem RealOn.columnAbs (he : POn e (fun i => (E i).encode))
    {k : ∀ i, Fin (fullA (E i)).n} (hk : POn e (fun i => (fullπ (E i) (k i)).val)) :
    RealOn e (fun i => ∑ j, |-(fullR (fullA (E i))).α j (k i)|) := by
  let c := fun i => rowCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i j => |-(fullR (fullA (E i))).α j (k i)|)
    (he.comp enumConstraint.poly) (fun i => order_spec (rowOrder (E i))
      (enumConstraint.nodup _) (enumConstraint.mem _)) ?_
  exact (RealOn.alphaCode (I := Σ i, Fin (fullRows (fullA (E i))).length)
    (e := inputWith e c) (E := fun p => E p.1) (k := fun p => k p.1) (j := fun p => p.2)
    (POn.base c he) (POn.num (POn.arg e c)) (POn.base c hk)).neg.abs

theorem RealOn.betaAbs (he : POn e (fun i => (E i).encode)) :
    RealOn e (fun i => ∑ j, |-(fullR (fullA (E i))).β j|) := by
  let c := fun i => rowCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i j => |-(fullR (fullA (E i))).β j|)
    (he.comp enumConstraint.poly) (fun i => order_spec (rowOrder (E i))
      (enumConstraint.nodup _) (enumConstraint.mem _)) ?_
  exact (RealOn.betaCode (I := Σ i, Fin (fullRows (fullA (E i))).length)
    (e := inputWith e c) (E := fun p => E p.1) (j := fun p => p.2)
    (POn.base c he) (POn.num (POn.arg e c))).neg.abs

def sideMap (b : Bool) (F : FullInstance) : (Fin F.n → ℝ) →ₗ[ℝ] (Fin F.n → ℝ) :=
  if b then jmap F.M else LinearMap.id

lemma sideMap_entry (F : FullInput) (b : Bool) (j k : Fin (fullA F).n) :
    LinearMap.toMatrix' (sideMap b (fullA F)) j k =
      (if (fullπ F j).val = (fullπ F k).val then 1 else 0) +
      (if b then (if sourceNo (fullπ F) ((fullA F).M.src j) = (fullπ F k).val + 1
        then 1 else 0) else 0) := by
  cases b
  · simp [sideMap, LinearMap.toMatrix'_apply, Fin.val_inj, Pi.single_apply]
  · rw [sideMap, ite_eq_left rfl, LinearMap.toMatrix'_apply, jmap_apply, Pi.add_apply]
    unfold Matching.apply
    cases (fullA F).M.src j <;> simp [sourceNo, Fin.val_inj, Pi.single_apply]

theorem RealOn.sideEntry (b : Bool) (he : POn e (fun i => (E i).encode))
    {j k : ∀ i, Fin (fullA (E i)).n} (hj : POn e (fun i => (fullπ (E i) (j i)).val))
    (hk : POn e (fun i => (fullπ (E i) (k i)).val)) :
    RealOn e (fun i => LinearMap.toMatrix' (sideMap b (fullA (E i))) (j i) (k i)) := by
  have ha := RealOn.pick (hj.test hk) RealOn.one RealOn.zero
  have hs := POn.source he hj
  have hn := hk.comp (show Poly (fun n : ℕ => n + 1) by fun_prop)
  have hc := RealOn.pick (hs.test hn) RealOn.one RealOn.zero
  exact (ha.add (RealOn.boolChoice (POn.const b) hc RealOn.zero)).congr fun i =>
    (sideMap_entry _ _ _ _).symm

theorem RealOn.sideAbs (b : Bool) (he : POn e (fun i => (E i).encode))
    {j : ∀ i, Fin (fullA (E i)).n} (hj : POn e (fun i => (fullπ (E i) (j i)).val)) :
    RealOn e (fun i => ∑ k,
      |-(LinearMap.toMatrix' (sideMap b (fullA (E i))) (j i) k / 16)|) := by
  let c := fun i => coordCode (E i)
  refine RealOn.enumSum (c := c) (z := fun i k =>
    |-(LinearMap.toMatrix' (sideMap b (fullA (E i))) (j i) k / 16)|)
    (he.comp enumCoord.poly) (fun i => order_spec (fullπ (E i))
      (enumCoord.nodup _) (enumCoord.mem _)) ?_
  have hx := RealOn.sideEntry (I := Σ i, Fin (fullA (E i)).n) (e := inputWith e c)
    (E := fun p => E p.1) (j := fun p => j p.1) (k := fun p => p.2)
    b (POn.base c he) (POn.base c hj) (POn.num (POn.arg e c))
  exact (hx.div (RealOn.fixed (ofNat_mem ratS 16))).neg.abs

end Lemmata.SparseEquilibria.Exchange
