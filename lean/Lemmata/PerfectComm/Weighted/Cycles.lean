module

public import Lemmata.PerfectComm.Weighted.Mass

/-! The two local obstructions used in the graph argument. The complement
is the simple graph complement, so prescribing a nonedge forces distinctness. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α}

def No5 (G : SimpleGraph α) : Prop :=
  ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
    Gᶜ.Adj a c → Gᶜ.Adj b d → Gᶜ.Adj c e → Gᶜ.Adj d a → Gᶜ.Adj e b → False

def No7 (G : SimpleGraph α) : Prop :=
  ∀ a b c d e f g, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e →
    G.Adj e f → G.Adj f g → G.Adj g a →
    Gᶜ.Adj a c → Gᶜ.Adj b d → Gᶜ.Adj c e → Gᶜ.Adj d f → Gᶜ.Adj e g →
    Gᶜ.Adj f a → Gᶜ.Adj g b → Gᶜ.Adj a d → Gᶜ.Adj b e → Gᶜ.Adj c f →
    Gᶜ.Adj d g → Gᶜ.Adj e a → Gᶜ.Adj f b → Gᶜ.Adj g c → False

structure Free (G : SimpleGraph α) : Prop where
  five : No5 G
  seven : No7 G
  antiSeven : No7 Gᶜ

lemma No5.compl (h : No5 G) : No5 Gᶜ := by
  intro a b c d e ab bc cd de ea ac bd ce da eb
  simp only [compl_compl] at ac bd ce da eb
  exact h a c e b d ac ce eb bd da ea.symm bc.symm de.symm ab.symm cd.symm

lemma Free.compl (h : Free G) : Free Gᶜ :=
  ⟨h.five.compl,h.antiSeven,by simpa using h.seven⟩

lemma no5_of_perfect (pg : Perfect G) : No5 G := by
  intro a b c d e ab bc cd de ea ac bd ce da eb
  exact pg.noPentagon a b c d e ab.ne ac.ne da.ne.symm ea.ne.symm bc.ne bd.ne eb.ne.symm
    cd.ne ce.ne de.ne ab bc cd de ea.symm (other ac) (other da.symm)
    (other bd) (other eb.symm) (other ce)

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

private lemma no7 (pg : Perfect G ∨ Perfect Gᶜ) : No7 G := by
  intro a b c d e f g ab bc cd de ef fg ga ac bd ce df eg fa gb ad be cf dg ea fb gc
  let U : Finset α := {a,b,c,d,e,f,g}
  have ha : a ∉ ({b,c,d,e,f,g} : Finset α) := by
    simp [ab.ne,ac.ne,ad.ne,ea.ne.symm,fa.ne.symm,ga.ne.symm]
  have hb : b ∉ ({c,d,e,f,g} : Finset α) := by
    simp [bc.ne,bd.ne,be.ne,fb.ne.symm,gb.ne.symm]
  have hc : c ∉ ({d,e,f,g} : Finset α) := by simp [cd.ne,ce.ne,cf.ne,gc.ne.symm]
  have hd : d ∉ ({e,f,g} : Finset α) := by simp [de.ne,df.ne,dg.ne]
  have he : e ∉ ({f,g} : Finset α) := by simp [ef.ne,eg.ne]
  have hf : f ∉ ({g} : Finset α) := by simp [fg.ne]
  have cardinal : U.card = 7 := by
    simp only [U,card_insert_of_notMem ha,card_insert_of_notMem hb,card_insert_of_notMem hc,
      card_insert_of_notMem hd,card_insert_of_notMem he,card_insert_of_notMem hf,card_singleton]
  have total (K : Finset α) (sub : K ⊆ U) : K.card =
      bit (a ∈ K) + (bit (b ∈ K) + (bit (c ∈ K) + (bit (d ∈ K) + (bit (e ∈ K) +
      (bit (f ∈ K) + bit (g ∈ K)))))) := by
    have eq : K.card = num U (fun x => x ∈ K) := by rw [num_inter, inter_eq_right.mpr sub]
    rw [eq]
    simp only [num,U,sum_insert ha,sum_insert hb,sum_insert hc,sum_insert hd,sum_insert he,
      sum_insert hf,sum_singleton]
  have red : Cap G U 2 := by
    intro K sub h
    rw [total K sub]
    have := forbidden_pair h ac
    have := forbidden_pair h bd
    have := forbidden_pair h ce
    have := forbidden_pair h df
    have := forbidden_pair h eg
    have := forbidden_pair h fa
    have := forbidden_pair h gb
    have := forbidden_pair h ad
    have := forbidden_pair h be
    have := forbidden_pair h cf
    have := forbidden_pair h dg
    have := forbidden_pair h ea
    have := forbidden_pair h fb
    have := forbidden_pair h gc
    omega
  have blue : Cap Gᶜ U 3 := by
    intro K sub h
    rw [total K sub]
    have H {x y} (adj : G.Adj x y) := forbidden_pair h (x:=x) (y:=y) (by simpa using adj)
    have := H ab
    have := H bc
    have := H cd
    have := H de
    have := H ef
    have := H fg
    have := H ga
    omega
  rcases pg with p | p
  · have := product_bound p red blue
    omega
  · have := product_bound p blue (by simpa using red : Cap Gᶜᶜ U 2)
    omega

theorem free_of_perfect (pg : Perfect G) : Free G :=
  ⟨no5_of_perfect pg,no7 (.inl pg),no7 (.inr (by simpa using pg))⟩

end Lemmata.PerfectComm.Weighted
