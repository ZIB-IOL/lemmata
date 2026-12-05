module

public import Lemmata.AprileFacetHitting.Incidence
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped Classical
open SimpleGraph

/-- Three terminals at every interface, and two branch vertices per piece. -/
abbrev ChainVertex (n : ℕ) := (Fin (n+1) × Fin 3) ⊕ (Fin n × Bool)

/-- Edges surviving all interior triangle deletions. The two end triangles remain. -/
def chainArc {n : ℕ} : ChainVertex n → ChainVertex n → Prop
  | .inl (k,d), .inl (l,e) =>
      (d = e ∧ d.val ≠ 0 ∧ k.val+1 = l.val) ∨
      (k = l ∧ (k.val = 0 ∨ k.val = n) ∧ d < e)
  | .inl (k,d), .inr (i,_) =>
      (d.val = 0 ∧ (k.val = i.val ∨ k.val = i.val+1)) ∨ (d.val = 2 ∧ k.val = i.val)
  | _, _ => False

def chainGraph (n : ℕ) : SimpleGraph (ChainVertex n) := fromRel chainArc

/-- An interval of pieces, embedded on the common vertex labels. Outside vertices are
isolated and contribute no elements to its cycle matroid. -/
def segmentArc {n : ℕ} (a b : ℕ) : ChainVertex n → ChainVertex n → Prop
  | .inl (k,d), .inl (l,e) =>
      (d = e ∧ d.val ≠ 0 ∧ k.val+1 = l.val ∧ a ≤ k.val ∧ l.val ≤ b) ∨
      (k = l ∧ (k.val = a ∨ k.val = b) ∧ d < e)
  | .inl (k,d), .inr (i,_) => a ≤ i.val ∧ i.val < b ∧
      ((d.val = 0 ∧ (k.val = i.val ∨ k.val = i.val+1)) ∨ (d.val = 2 ∧ k.val = i.val))
  | _, _ => False

def segment (n a b : ℕ) : SimpleGraph (ChainVertex n) := fromRel (segmentArc a b)

def interfaceArc {n : ℕ} (s : ℕ) : ChainVertex n → ChainVertex n → Prop
  | .inl (k,d), .inl (l,e) => k.val = s ∧ k = l ∧ d < e
  | _, _ => False

def interface (n s : ℕ) : SimpleGraph (ChainVertex n) := fromRel (interfaceArc s)

set_option maxHeartbeats 2500000 in
/-- The intersection of the two input edge sets is precisely the interface triangle.
Their union with that triangle deleted is the output graph. -/
theorem triangle_gluing {n a s b : ℕ} (has : a < s) (hsb : s < b) (x y : ChainVertex n) :
    (((segment n a s).Adj x y ∧ (segment n s b).Adj x y) ↔ (interface n s).Adj x y) ∧
    ((segment n a b).Adj x y ↔
      ((segment n a s).Adj x y ∨ (segment n s b).Adj x y) ∧ ¬ (interface n s).Adj x y) := by
  rcases x with ⟨k,d⟩ | ⟨i,t⟩ <;> rcases y with ⟨l,e⟩ | ⟨j,u⟩ <;>
    simp only [segment,interface,fromRel_adj,segmentArc,interfaceArc,Fin.ext_iff,Fin.lt_def] <;> grind (splits := 32)

theorem chain_is_segment (n : ℕ) : chainGraph n = segment n 0 n := by
  ext x y
  rcases x with ⟨k,d⟩ | ⟨i,t⟩ <;> rcases y with ⟨l,e⟩ | ⟨j,u⟩ <;>
    simp only [chainGraph,segment,fromRel_adj,chainArc,segmentArc,Fin.ext_iff] <;> grind

instance (n : ℕ) : DecidableRel (chainGraph n).Adj := fun a b => by
  unfold chainGraph
  rw [fromRel_adj]
  rcases a with ⟨k,d⟩ | ⟨k,d⟩ <;> rcases b with ⟨l,e⟩ | ⟨l,e⟩ <;>
    simp only [chainArc] <;> infer_instance

/-- Exact size of the simple graph used for every piece. -/
theorem piece_size : (chainGraph 1).edgeFinset.card = 14 := by decide +kernel

def inChain {n : ℕ} (w : Fin n → Bool) : ChainVertex n → Prop
  | .inl (_,d) => d.val < 2
  | .inr (i,b) => b = w i

noncomputable def chainShore {n : ℕ} (w : Fin n → Bool) : Finset (ChainVertex n) :=
  Finset.univ.filter (inChain w)

private def between {n : ℕ} (i j : Fin n) : ChainVertex n → Prop
  | .inl (k,d) => d.val = 0 ∧ i.val < k.val ∧ k.val ≤ j.val
  | .inr (k,_) => i.val < k.val ∧ k.val < j.val

/-- Two missing diamond passages cut off a nonempty interval of the main lane. -/
theorem chain_cut {n : ℕ} {w z : Fin n → Bool} {i j : Fin n} (hij : i < j)
    (hi : w i ≠ z i) (hj : w j ≠ z j) : CutWitness (chainGraph n) (chainShore w) (chainShore z) := by
  classical
  have arc (a c : ChainVertex n) (ha : inChain w a) (ha' : inChain z a)
      (hc : inChain w c) (hc' : inChain z c) (h : chainArc a c) :
      between i j a ↔ between i j c := by
    rcases a with ⟨k,d⟩ | ⟨k,d⟩ <;> rcases c with ⟨l,e⟩ | ⟨l,e⟩ <;>
      simp only [inChain,chainArc,between] at *
    · rcases h with ⟨rfl,hne,_⟩ | ⟨rfl,hl,-⟩ <;> omega
    · have hli : l ≠ i := by rintro rfl; exact hi (hc.symm.trans hc')
      have hlj : l ≠ j := by rintro rfl; exact hj (hc.symm.trans hc')
      have hli' : l.val ≠ i.val := fun he => hli (Fin.ext he)
      have hlj' : l.val ≠ j.val := fun he => hlj (Fin.ext he)
      omega
  refine ⟨between i j, ⟨.inl (i.succ,0),?_,?_⟩,⟨.inl (i.castSucc,1),?_,?_⟩,?_⟩
  · simp [chainShore,inChain]
  · simp [between]; omega
  · simp [chainShore,inChain]
  · simp [between]
  intro a ha c hc h
  simp only [chainShore,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at ha hc
  obtain ⟨_,h|h⟩ := h
  · exact arc a c ha.1 ha.2 hc.1 hc.2 h
  · exact (arc c a hc.1 hc.2 ha.1 ha.2 h).symm

def weight {m : ℕ} (w : Fin m → Bool) := ∑ k, if w k then 1 else (0 : ℕ)

/-- Append a check bit so that the number of true bits is even. -/
def parityCode {m : ℕ} (w : Fin m → Bool) : Fin (m+1) → Bool :=
  Fin.snoc w (decide (weight w % 2 = 1))

/-- The systematic single-parity-check code has minimum distance at least two. -/
theorem parity_two {m : ℕ} {w z : Fin m → Bool} (hne : w ≠ z) :
    ∃ i j : Fin (m+1), i < j ∧ parityCode w i ≠ parityCode z i ∧
      parityCode w j ≠ parityCode z j := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  by_cases hs : ∃ j, j ≠ i ∧ w j ≠ z j
  · obtain ⟨j,hji,hj⟩ := hs
    rcases lt_or_gt_of_ne hji with h | h
    · exact ⟨j.castSucc,i.castSucc,by simpa,by simpa [parityCode],by simpa [parityCode]⟩
    · exact ⟨i.castSucc,j.castSucc,by simpa,by simpa [parityCode],by simpa [parityCode]⟩
  · have e : ∀ k, k ≠ i → w k = z k := by push Not at hs; exact hs
    have es : (∑ k ∈ Finset.univ.erase i, if w k then 1 else (0 : ℕ)) =
        ∑ k ∈ Finset.univ.erase i, if z k then 1 else (0 : ℕ) :=
      Finset.sum_congr rfl fun k hk => by rw [e k (Finset.mem_erase.mp hk).1]
    have count (v : Fin m → Bool) :
        (∑ k ∈ Finset.univ.erase i, if v k then 1 else (0 : ℕ)) +
           (if v i then 1 else 0) = weight v :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    refine ⟨i.castSucc,Fin.last m,Fin.castSucc_lt_last i,by simpa [parityCode],?_⟩
    simp only [parityCode,Fin.snoc_last]
    have hw := count w
    have hz := count z
    cases ha : w i <;> cases hb : z i <;> simp_all <;> omega

private theorem chain_unique {m : ℕ} (w z : Fin m → Bool) (T : TreesOf (chainGraph (m+1)))
    (hw : Tight T.1 (chainShore (parityCode w))) (hz : Tight T.1 (chainShore (parityCode z))) :
    w = z := by
  by_contra h
  obtain ⟨_,_,hij,hi,hj⟩ := parity_two h
  exact incompatible_of_cut T.2.1 T.2.2.isAcyclic (chain_cut hij hi hj) hw hz

/-- The graph with n=m+1 pieces has at least 2^m fractionally incompatible rows. -/
theorem chain_fractional (m : ℕ) (a : TreesOf (chainGraph (m+1)) → ℝ)
    (ha : FractionalCover (fun (w : Fin m → Bool) (T : TreesOf (chainGraph (m+1))) =>
      Tight T.1 (chainShore (parityCode w))) a) : (2 : ℝ)^m ≤ ∑ T, a T := by
  simpa using fractional_packing chain_unique ha

theorem chain_integral (m : ℕ) (C : Finset (TreesOf (chainGraph (m+1))))
    (hc : Hits (fun (w : Fin m → Bool) (T : TreesOf (chainGraph (m+1))) =>
      Tight T.1 (chainShore (parityCode w))) C) : 2^m ≤ C.card := by
  simpa using integral_packing chain_unique hc

/-- A large end-to-end deficit forces a large individual step, for real or integer-valued costs. -/
theorem telescoping_step (h : ℕ → ℝ) (m : ℕ) (B D : ℝ)
    (hg : h 0 + m * (B+D) < h m) : ∃ k < m, h k + B + D < h (k+1) := by
  by_contra! hh
  have bound (k : ℕ) (hk : k ≤ m) : h k ≤ h 0 + k*(B+D) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hh k (by omega)
      have hp := ih (by omega)
      push_cast
      linarith
  exact (not_lt_of_ge (bound m le_rfl)) hg

/-- The one-step excess is unbounded for any real sequence with the exhibited
exponential endpoint lower bounds, with a uniform additive bound for the new piece. -/
theorem unbounded_step (h : ℕ → ℝ) (hh : ∀ k, (2 : ℝ)^k ≤ h k) (B D : ℝ) :
    ∃ k, h k + B + D < h (k+1) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (|h 0| + |B+D| + 5)
  have ht4 : 4 ≤ t := by
    by_contra! hn
    have he : (t : ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
    linarith [abs_nonneg (h 0),abs_nonneg (B+D)]
  have sq (m : ℕ) (hm : 4 ≤ m) : (m : ℝ)^2 ≤ (2 : ℝ)^m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ (2 : ℝ) k]
      push_cast
      have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [sq_nonneg ((k : ℝ)-2)]
  have e1 : h 0 < t := by linarith [le_abs_self (h 0),abs_nonneg (B+D)]
  have e2 : B+D+1 < t := by linarith [le_abs_self (B+D),abs_nonneg (h 0)]
  have et : (0 : ℝ) < t := by positivity
  have mul := mul_lt_mul_of_pos_left e2 et
  obtain ⟨k,_,hk⟩ := telescoping_step h t B D (by nlinarith [sq t ht4,hh t])
  exact ⟨k,hk⟩

end Lemmata.AprileFacetHitting
