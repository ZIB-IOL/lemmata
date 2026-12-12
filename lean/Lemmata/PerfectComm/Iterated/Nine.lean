module

public import Lemmata.PerfectComm.Weighted.Alternative

/-! Adding the nine-cycle and its complement to the three earlier exclusions. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α}

def No9 (G : SimpleGraph α) : Prop :=
  ∀ a b c d e f g h i,
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e f → G.Adj f g →
    G.Adj g h → G.Adj h i → G.Adj i a → Gᶜ.Adj a c → Gᶜ.Adj b d → Gᶜ.Adj c e →
    Gᶜ.Adj d f → Gᶜ.Adj e g → Gᶜ.Adj f h → Gᶜ.Adj g i → Gᶜ.Adj h a → Gᶜ.Adj i b →
    Gᶜ.Adj a d → Gᶜ.Adj b e → Gᶜ.Adj c f → Gᶜ.Adj d g → Gᶜ.Adj e h → Gᶜ.Adj f i →
    Gᶜ.Adj g a → Gᶜ.Adj h b → Gᶜ.Adj i c → Gᶜ.Adj a e → Gᶜ.Adj b f → Gᶜ.Adj c g →
    Gᶜ.Adj d h → Gᶜ.Adj e i → Gᶜ.Adj f a → Gᶜ.Adj g b → Gᶜ.Adj h c → Gᶜ.Adj i d →
    False

structure Short (G : SimpleGraph α) : Prop where
  five : No5 G
  seven : No7 G
  nine : No9 G

structure Clean (G : SimpleGraph α) : Prop where
  red : Short G
  blue : Short Gᶜ

lemma Clean.free (h : Clean G) : Free G := ⟨h.red.five,h.red.seven,h.blue.seven⟩

lemma Clean.color (h : Clean G) (b : Bool) : Short (Weighted.color G b) := by
  cases b
  · exact h.blue
  · exact h.red

private def Cap (G : SimpleGraph α) (U : Finset α) (k : ℕ) :=
  ∀ K : Finset α, K ⊆ U → G.IsClique (K : Set α) → K.card ≤ k

private lemma product_bound (pg : Perfect G) {U : Finset α} {k l : ℕ}
    (red : Cap G U k) (blue : Cap Gᶜ U l) : U.card ≤ k * l := by
  obtain ⟨f,hf,proper⟩ := pg U k red
  have bound (i : ℕ) : (U.filter fun x => f x = i).card ≤ l := by
    apply blue _ (filter_subset ..)
    intro x hx y hy ne
    obtain ⟨xu,xi⟩ := mem_filter.mp hx
    obtain ⟨yu,yi⟩ := mem_filter.mp hy
    exact (G.compl_adj x y).mpr ⟨ne,fun adj => proper x xu y yu adj (xi.trans yi.symm)⟩
  have h := sum_le_sum (s:=range k) (fun i _ => bound i)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun x hx => mem_range.mpr (hf x hx)),
    sum_const,card_range,smul_eq_mul] at h
  exact h

private lemma forbidden_pair {K : Finset α} (h : G.IsClique (K : Set α)) {x y : α}
    (xy : Gᶜ.Adj x y) : bit (x ∈ K) + bit (y ∈ K) ≤ 1 := by
  by_cases hx : x ∈ K
  · have hy : y ∉ K := fun p => other xy (h hx p xy.ne)
    simp [bit,hx,hy]
  · by_cases hy : y ∈ K <;> simp [bit,hx,hy]

private lemma no9 (pg : Perfect G ∨ Perfect Gᶜ) : No9 G := by
  intro a b c d e f g h i ab bc cd de ef fg gh hi ia ac bd ce df eg fh gi ha ib
    ad be cf dg eh fi ga hb ic ae bf cg dh ei fa gb hc id
  let U : Finset α := {a,b,c,d,e,f,g,h,i}
  have hm_a : a ∉ ({b,c,d,e,f,g,h,i} : Finset α) := by
    simp [ab.ne,ac.ne,ad.ne,ae.ne,fa.ne.symm,ga.ne.symm,ha.ne.symm,ia.ne.symm]
  have hm_b : b ∉ ({c,d,e,f,g,h,i} : Finset α) := by
    simp [bc.ne,bd.ne,be.ne,bf.ne,gb.ne.symm,hb.ne.symm,ib.ne.symm]
  have hm_c : c ∉ ({d,e,f,g,h,i} : Finset α) := by
    simp [cd.ne,ce.ne,cf.ne,cg.ne,hc.ne.symm,ic.ne.symm]
  have hm_d : d ∉ ({e,f,g,h,i} : Finset α) := by
    simp [de.ne,df.ne,dg.ne,dh.ne,id.ne.symm]
  have hm_e : e ∉ ({f,g,h,i} : Finset α) := by
    simp [ef.ne,eg.ne,eh.ne,ei.ne]
  have hm_f : f ∉ ({g,h,i} : Finset α) := by
    simp [fg.ne,fh.ne,fi.ne]
  have hm_g : g ∉ ({h,i} : Finset α) := by
    simp [gh.ne,gi.ne]
  have hm_h : h ∉ ({i} : Finset α) := by
    simp [hi.ne]
  have cardinal : U.card = 9 := by
    simp only [U,card_insert_of_notMem hm_a,card_insert_of_notMem hm_b,card_insert_of_notMem hm_c,
      card_insert_of_notMem hm_d,card_insert_of_notMem hm_e,card_insert_of_notMem hm_f,
      card_insert_of_notMem hm_g,card_insert_of_notMem hm_h,card_singleton]
  have total (K : Finset α) (sub : K ⊆ U) : K.card =
      bit (a ∈ K) + (bit (b ∈ K) + (bit (c ∈ K) + (bit (d ∈ K) + (bit (e ∈ K) + (
      bit (f ∈ K) + (bit (g ∈ K) + (bit (h ∈ K) + (bit (i ∈ K))))))))) := by
    have eq : K.card = num U (fun x => x ∈ K) := by rw [num_inter, inter_eq_right.mpr sub]
    rw [eq]
    simp only [num,U,sum_insert hm_a,sum_insert hm_b,sum_insert hm_c,sum_insert hm_d,
      sum_insert hm_e,sum_insert hm_f,sum_insert hm_g,sum_insert hm_h,
      sum_singleton]
  have red : Cap G U 2 := by
    intro K sub kl
    rw [total K sub]
    have := forbidden_pair kl ac
    have := forbidden_pair kl bd
    have := forbidden_pair kl ce
    have := forbidden_pair kl df
    have := forbidden_pair kl eg
    have := forbidden_pair kl fh
    have := forbidden_pair kl gi
    have := forbidden_pair kl ha
    have := forbidden_pair kl ib
    have := forbidden_pair kl ad
    have := forbidden_pair kl be
    have := forbidden_pair kl cf
    have := forbidden_pair kl dg
    have := forbidden_pair kl eh
    have := forbidden_pair kl fi
    have := forbidden_pair kl ga
    have := forbidden_pair kl hb
    have := forbidden_pair kl ic
    have := forbidden_pair kl ae
    have := forbidden_pair kl bf
    have := forbidden_pair kl cg
    have := forbidden_pair kl dh
    have := forbidden_pair kl ei
    have := forbidden_pair kl fa
    have := forbidden_pair kl gb
    have := forbidden_pair kl hc
    have := forbidden_pair kl id
    by_cases a0 : bit (a ∈ K) = 0
    · by_cases b0 : bit (b ∈ K) = 0
      · by_cases c0 : bit (c ∈ K) = 0
        · by_cases d0 : bit (d ∈ K) = 0
          · by_cases e0 : bit (e ∈ K) = 0 <;> omega
          · omega
        · omega
      · omega
    · omega
  have blue : Cap Gᶜ U 4 := by
    intro K sub kl
    rw [total K sub]
    have H {x y} (adj : G.Adj x y) := forbidden_pair kl (x:=x) (y:=y) (by simpa using adj)
    have := H ab
    have := H bc
    have := H cd
    have := H de
    have := H ef
    have := H fg
    have := H gh
    have := H hi
    have := H ia
    omega
  rcases pg with p | p
  · have := product_bound p red blue
    omega
  · have := product_bound p blue (by simpa using red : Cap Gᶜᶜ U 2)
    omega

theorem clean_of_perfect (pg : Perfect G) : Clean G := by
  have f := free_of_perfect pg
  exact ⟨⟨f.five,f.seven,no9 (.inl pg)⟩,⟨f.five.compl,f.antiSeven,
    no9 (.inr (by simpa using pg))⟩⟩

end Lemmata.PerfectComm.Iterated
