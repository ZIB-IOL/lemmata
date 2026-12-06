module

public import Lemmata.MinimumSOSBasis.Hardness.FamilyClique

@[expose] public section

noncomputable section
namespace Lemmata.MinimumSOSBasis.Hardness
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Joining a graph to a clique amplifies the size of a clique in the original graph. -/
def boost {n M : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+M)) where
  Adj i j := i ≠ j ∧ (∀ (hi : i.val < n) (hj : j.val < n), G.Adj ⟨i.val,hi⟩ ⟨j.val,hj⟩)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hi hj => (h.2 hj hi).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem boost_original {n M : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (boost (M:=M) G).Adj (i.castAdd M) (j.castAdd M) ↔ G.Adj i j := by
  constructor
  · intro h; exact h.2 i.isLt j.isLt
  · intro h; refine ⟨?_,fun _ _ => h⟩
    intro he
    have hh : i.val = j.val := congrArg (fun x : Fin (n+M) => x.val) he
    exact G.ne_of_adj h (Fin.ext hh)


@[simp] theorem boost_join {n M : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) (b : Fin M) :
    (boost G).Adj (i.castAdd M) (b.natAdd n) := by
  constructor
  · intro h; have hh := congrArg Fin.val h; simp only [Fin.val_castAdd,Fin.val_natAdd] at hh; omega
  · intro _ hb; simp only [Fin.val_natAdd] at hb; omega

@[simp] theorem boost_clique {n M : ℕ} (G : SimpleGraph (Fin n)) (b c : Fin M) :
    (boost G).Adj (b.natAdd n) (c.natAdd n) ↔ b ≠ c := by
  constructor
  · intro h he; exact h.1 (congrArg (Fin.natAdd n) he)
  · intro h; constructor
    · intro he; exact h (Fin.ext (by have hh := congrArg Fin.val he; simpa using hh))
    · intro hb; simp only [Fin.val_natAdd] at hb; omega

def joinPair {n M : ℕ} (i : Fin n) (b : Fin M) : Pair (n+M) :=
  ⟨(i.castAdd M,b.natAdd n),by change i.val < n+b.val; omega⟩

lemma joinPair_injective {n M : ℕ} : Function.Injective (fun p : Fin M × Fin n => joinPair p.2 p.1) := by
  intro p q h
  have h₁ := congrArg (fun a => a.val.1.val) h
  have h₂ := congrArg (fun a => a.val.2.val) h
  apply Prod.ext
  · apply Fin.ext; simpa [joinPair] using h₂
  · apply Fin.ext; exact h₁


/-- The original vertices in any block containing a new vertex form a clique. -/
lemma boost_block_clique {n M : ℕ} {G : SimpleGraph (Fin n)} {C : Setoid (Fin (n+M))}
    (hC : IsCliquePartition (boost G) C) (b : Fin M) :
    ∀ i ∈ (univ.filter (fun i : Fin n => C.r (i.castAdd M) (b.natAdd n))),
    ∀ j ∈ (univ.filter (fun i : Fin n => C.r (i.castAdd M) (b.natAdd n))),
    i ≠ j → G.Adj i j := by
  intro i hi j hj hne
  apply (boost_original G i j).mp
  apply hC
  · intro he; exact hne (Fin.ext (congrArg (fun x : Fin (n+M) => x.val) he))
  · exact C.trans (mem_filter.mp hi).2 (C.symm (mem_filter.mp hj).2)

lemma join_crossing_bound {n M k : ℕ} {G : SimpleGraph (Fin n)}
    {C : Setoid (Fin (n+M))} (hC : IsCliquePartition (boost G) C)
    (hno : ¬ HasClique G k) (hk : k ≤ n) :
    M * (n-k+1) ≤ (crossing (boost G) C).card := by
  let S := univ.filter (fun p : Fin M × Fin n => ¬ C.r (p.2.castAdd M) (p.1.natAdd n))
  have hsub : S.image (fun p => joinPair p.2 p.1) ⊆ crossing (boost G) C := by
    intro p hp
    obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,boost_join G i b,(mem_filter.mp hi).2⟩
  have hcard : S.card = ∑ b : Fin M,
      (univ.filter (fun i : Fin n => ¬ C.r (i.castAdd M) (b.natAdd n))).card := by
    simp only [S,card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type]
  have hb : ∀ b : Fin M, n-k+1 ≤
      (univ.filter (fun i : Fin n => ¬ C.r (i.castAdd M) (b.natAdd n))).card := by
    intro b
    have hs : (univ.filter (fun i : Fin n => C.r (i.castAdd M) (b.natAdd n))).card < k := by
      by_contra hn
      exact hno ⟨_,Nat.le_of_not_gt hn,boost_block_clique hC b⟩
    have he := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i : Fin n => C.r (i.castAdd M) (b.natAdd n))
    simp only [card_univ,Fintype.card_fin] at he
    omega
  calc
    M*(n-k+1) = ∑ _b : Fin M, (n-k+1) := by simp
    _ ≤ S.card := by rw [hcard]; exact sum_le_sum (fun b _ => hb b)
    _ = (S.image (fun p => joinPair p.2 p.1)).card := (card_image_of_injective _ joinPair_injective).symm
    _ ≤ (crossing (boost G) C).card := card_le_card hsub

/-- Put the chosen original clique and all added vertices in one block. -/
def largeBlock {n M : ℕ} (S : Finset (Fin n)) (v : Fin (n+M)) : Prop :=
  ∀ h : v.val < n, (⟨v.val,h⟩ : Fin n) ∈ S

def boostPartition {n M : ℕ} (S : Finset (Fin n)) : Setoid (Fin (n+M)) where
  r i j := i = j ∨ (largeBlock S i ∧ largeBlock S j)
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
    by
      intro i j k hij hjk
      rcases hij with rfl | hij
      · exact hjk
      rcases hjk with rfl | hjk
      · exact Or.inr hij
      exact Or.inr ⟨hij.1,hjk.2⟩⟩

lemma boostPartition_clique {n M : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) :
    IsCliquePartition (boost G) (boostPartition (M:=M) S) := by
  intro i j hne hrel
  refine ⟨hne,?_⟩
  have hb := hrel.resolve_left hne
  intro hi hj
  exact hS ⟨i.val,hi⟩ (hb.1 hi) ⟨j.val,hj⟩ (hb.2 hj)
    (fun he => hne (Fin.ext (congrArg (fun x : Fin n => x.val) he)))

lemma boostPartition_crossing_bound {n M : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (crossing (boost G) (boostPartition (M:=M) S)).card ≤ n*n + M*(n-S.card) := by
  let C := boostPartition (M:=M) S
  let X := crossing (boost G) C
  have hbad : ∀ p ∈ X, ¬p.val.2.val < n →
      ∃ hi : p.val.1.val < n, (⟨p.val.1.val,hi⟩ : Fin n) ∉ S := by
    intro p hp hj
    have hc := (mem_filter.mp hp).2.2
    by_contra hn
    apply hc
    right
    constructor
    · intro hi
      by_contra hm
      exact hn ⟨hi,hm⟩
    · intro hh; exact (hj hh).elim
  let f : {p // p ∈ X} → (Fin n × Fin n) ⊕ (Fin M × {i : Fin n // i ∉ S}) := fun p =>
    if hj : p.val.val.2.val < n then
      .inl (⟨p.val.val.1.val, lt_trans p.val.property hj⟩,⟨p.val.val.2.val,hj⟩)
    else .inr (⟨p.val.val.2.val-n, by have hh := p.val.val.2.isLt; omega⟩,
      ⟨⟨p.val.val.1.val,(hbad p.val p.property hj).choose⟩,(hbad p.val p.property hj).choose_spec⟩)
  let g : (Fin n × Fin n) ⊕ (Fin M × {i : Fin n // i ∉ S}) → Fin (n+M) × Fin (n+M) :=
    Sum.elim (fun p => (p.1.castAdd M,p.2.castAdd M))
      (fun p => (p.2.val.castAdd M,p.1.natAdd n))
  have hgf : ∀ p, g (f p) = p.val.val := by
    intro p
    dsimp [f]
    split <;> apply Prod.ext <;> apply Fin.ext <;> simp [g]
    omega
  have hf : Function.Injective f := by
    intro p q hpq
    have hh : p.val.val = q.val.val := (hgf p).symm.trans ((congrArg g hpq).trans (hgf q))
    exact Subtype.ext (Subtype.ext hh)
  have hcard : Fintype.card {i : Fin n // i ∉ S} = n-S.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have hh := Fintype.card_le_of_injective f hf
  simpa [hcard,X] using hh

/-- An explicit polynomial-size many-one reduction from CLIQUE to Cluster Deletion. -/
theorem clique_iff_clusterDeletion {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : k ≤ n) :
    HasClique G k ↔ ClusterDeletion (boost (M:=n*n+1) G) ((n*n+1)*(n-k)+n*n) := by
  constructor
  · rintro ⟨S,hsize,hS⟩
    refine ⟨boostPartition S,boostPartition_clique hS,?_⟩
    have hbound := boostPartition_crossing_bound (M:=n*n+1) G S
    have hs : n-S.card ≤ n-k := Nat.sub_le_sub_left hsize n
    calc
      _ ≤ n*n+(n*n+1)*(n-S.card) := hbound
      _ ≤ n*n+(n*n+1)*(n-k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
      _ = _ := Nat.add_comm _ _
  · rintro ⟨C,hC,hcost⟩
    by_contra hn
    have hb := join_crossing_bound hC hn hk
    have he : (n*n+1)*(n-k+1) = (n*n+1)*(n-k)+(n*n+1) := by ring
    omega

end Lemmata.MinimumSOSBasis.Hardness
