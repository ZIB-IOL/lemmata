module

public import Lemmata.PerfectComm.Iterated.Attenuate

/-! Turning the output of one reduction into a short public list of
sparse sets, outside a single small exception. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V U A B : Finset α} {P : Promise α} {q p : ℝ} {h b e : ℕ}

lemma Pack.log {f : Bool} (nn : NN w) (pp : 0 ≤ p)
    (pack : Pack (Part (color G f) w V p q) h U) :
    U ⊆ V ∧ ∃ E : Finset α, ∃ l : Logbook α, Weighted.mass w E ≤ h*(2*p) ∧
      Logged G w q l ∧ l.length ≤ h ∧ ∀ x ∈ U, x ∉ E → 1 ≤ freq l x := by
  obtain ⟨L,sz,all,rfl⟩ := pack
  suffices good : L.biUnion id ⊆ V ∧ ∃ E : Finset α, ∃ l : Logbook α,
      Weighted.mass w E ≤ L.card*(2*p) ∧ Logged G w q l ∧ l.length ≤ L.card ∧
      ∀ x ∈ L.biUnion id, x ∉ E → 1 ≤ freq l x by
    obtain ⟨sub,E,l,em,ok,len,full⟩ := good
    exact ⟨sub,E,l,em.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz)
      (by positivity)),ok,len.trans sz,full⟩
  clear sz
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨by simp,∅,[],by simp [Weighted.mass],by simp [Logged],by simp,by simp⟩
  | @insert S L hs ih =>
    obtain ⟨sub,E,l,em,ok,len,full⟩ := ih (fun T ht => all T (mem_insert_of_mem ht))
    obtain ⟨sv,small | sparse⟩ := all S (mem_insert_self ..)
    · rw [biUnion_insert,card_insert_of_notMem hs]
      refine ⟨union_subset sv sub,E ∪ S,l,?_,ok,by omega,?_⟩
      · push_cast
        linarith only [nn.join E S,em,small]
      · intro x hx xn
        have ne := notMem_union.mp xn
        exact full x ((mem_union.mp hx).resolve_left ne.2) ne.1
    · rw [biUnion_insert,card_insert_of_notMem hs]
      refine ⟨union_subset sv sub,E,(f,S)::l,?_,ok.cons sparse,by simp; omega,?_⟩
      · push_cast
        linarith only [em,pp]
      · intro x hx xn
        rw [freq_add]
        rcases mem_union.mp hx with inS | rest
        · simp [show x ∈ S from inS]
        · exact (full x rest xn).trans (Nat.le_add_right ..)

structure Step (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (p q : ℝ)
    (h : ℕ) (P : Promise α) : Prop where
  result : ∃ U ⊆ V, ∃ E : Finset α, ∃ l : Logbook α, Weighted.mass w E ≤ p ∧
    Logged G w q l ∧ l.length ≤ h ∧ Inside P U ∧ ∀ x ∈ U, x ∉ E → 1 ≤ freq l x

lemma Step.tiny (inside : Inside P V) (small : Weighted.mass w V ≤ p) :
    Step G w V p q h P := by
  exact ⟨V,le_rfl,V,[],small,by simp [Logged],by simp,inside,fun _ h hn => (hn h).elim⟩

lemma collect {E : Finset α} (nn : NN w) (pp : 0 ≤ p)
    (sub : E ⊆ V) (em : Weighted.mass w E ≤ p) (inside : Inside P (E ∪ (A ∪ B)))
    (a : Covered true (Pack (Part (color G true) w V p q) h) A P)
    (b : Covered false (Pack (Part (color G false) w V p q) h) B P) :
    Step G w V ((1+4*(h:ℝ))*p) q (2*h) P := by
  obtain ⟨X,px,ax⟩ := a
  obtain ⟨Y,py,byy⟩ := b
  obtain ⟨xv,F,l,fm,ol,ll,fl⟩ := px.log nn pp
  obtain ⟨yv,H,r,hm,orr,lr,fr⟩ := py.log nn pp
  refine ⟨E ∪ (X ∪ Y),union_subset sub (union_subset xv yv),
    E ∪ (F ∪ H),l ++ r,?_,?_,?_,?_,?_⟩
  · linarith only [nn.join E (F ∪ H),nn.join F H,em,fm,hm]
  · intro f T ht
    exact (List.mem_append.mp ht).elim (ol _ _) (orr _ _)
  · rw [List.length_append]; omega
  · intro K S hp y yk ys
    have hy := inside K S hp y yk ys
    simp only [mem_union] at hy ⊢
    rcases hy with ey | ay | by'
    · exact .inl ey
    · exact .inr (.inl (ax K S hp (mem_inter.mpr ⟨yk,ay⟩)))
    · exact .inr (.inr (byy K S hp (mem_inter.mpr ⟨ys,by'⟩)))
  · intro x hx xn
    simp only [mem_union,not_or] at hx xn
    rw [freq_append]
    rcases hx with he | hx | hy
    · exact (xn.1 he).elim
    · have := fl _ hx xn.2.1; omega
    · have := fr _ hy xn.2.2; omega

/-- Specify the two public covers, one by each player. -/
theorem Reduced.finish [Fintype α] (free : Clean G) (nn : NN w) (legal : P ≤ game G)
    (pq : 0 < q) (le : q ≤ p) (pe : 0 < e) (cap : Weighted.mass w V ≤ (2:ℝ)^e*q)
    (red : Reduced G w V p b P) :
    Sends P (e*width b + e*width b)
      (Step G w V ((1+4*(width b:ℝ))*p) q (2*width b)) := by
  obtain ⟨E,ev,A,av,B,bv,em,da,db,inside⟩ := red.result
  have hr : 2 ≤ (2:ℕ)^e := by
    exact (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) pe)
  have cp : Weighted.mass w V ≤ ((2^e:ℕ):ℝ)*q := by simpa using cap
  have cost : ((2:ℕ)^e)^width b ≤ 2^(e*width b) := by rw [pow_mul]
  have left := depth_book (free.color true) nn pq le hr cp av da
  have right := depth_book (free.color false) nn pq le hr cp bv db
  apply (left.send cost legal).bind
  intro Q sub a
  apply (right.send cost (sub.trans legal)).mono le_rfl
  intro R sub' b'
  obtain ⟨X,px,hx⟩ := a
  exact collect nn (pq.le.trans le) ev em
    (fun K S h => inside K S (sub K S (sub' K S h)))
    ⟨X,px,fun K S h => hx K S (sub' K S h)⟩ b'

end Lemmata.PerfectComm.Iterated
