module

public import Lemmata.AprileFacetHitting.Chain
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Lemmata.AprileFacetHitting

open scoped BigOperators Classical
open SimpleGraph

/-- Symmetric binary edge coefficients, supported on the graph, with even degree at each vertex. -/
def BinaryCycle {V : Type*} [Fintype V] (G : SimpleGraph V) (z : V → V → ZMod 2) : Prop :=
  (∀ x y, z x y = z y x) ∧ (∀ x y, ¬ G.Adj x y → z x y = 0) ∧ ∀ x, ∑ y, z x y = 0

private theorem boundary_sum {V : Type*} [Fintype V] (u : V → V → ZMod 2)
    (hs : ∀ x y, u x y = u y x) (hd : ∀ x, u x x = 0) : ∑ x, ∑ y, u x y = 0 := by
  classical
  let e := Fintype.equivFin V
  let a x y := if e x < e y then u x y else 0
  have h (x y : V) : u x y = a x y + a y x := by
    rcases lt_trichotomy (e x) (e y) with lt|eq|gt
    · simp [a,lt,lt_asymm lt]
    · obtain rfl := e.injective eq
      simp [a,hd]
    · simp [a,gt,lt_asymm gt,hs x y]
  calc
    _ = (∑ x, ∑ y, a x y) + ∑ x, ∑ y, a y x := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => h x y
    _ = (∑ x, ∑ y, a x y) + ∑ y, ∑ x, a y x := by rw [Finset.sum_comm (f := fun x y => a y x)]
    _ = 0 := ZModModule.add_self _

/-- Gluing along a clique of common vertices. The shared edge coordinates of the sum
vanish, and the two even edge sets have identical traces on the deleted interface. -/
theorem binary_gluing {V : Type*} [Fintype V] (A B H : SimpleGraph V) (S : Set V) (p : V)
    (hp : p ∈ S)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A.Adj x y ∧ B.Adj x y)
    (hsep : ∀ x ∉ S, (∀ y, ¬ A.Adj x y) ∨ (∀ y, ¬ B.Adj x y))
    (hH : ∀ x y, H.Adj x y ↔ (A.Adj x y ∨ B.Adj x y) ∧ ¬ (A.Adj x y ∧ B.Adj x y))
    (z : V → V → ZMod 2) :
    BinaryCycle H z ↔
      (∀ x y, A.Adj x y → B.Adj x y → z x y = 0) ∧
      ∃ l r, BinaryCycle A l ∧ BinaryCycle B r ∧ ∀ x y, z x y = l x y + r x y := by
  classical
  constructor
  · rintro ⟨hz,hZ,h0⟩
    have zshared (x y) (hA : A.Adj x y) (hB : B.Adj x y) : z x y = 0 :=
      hZ x y fun hh => ((hH x y).1 hh).2 ⟨hA,hB⟩
    refine ⟨zshared,?_⟩
    let u x y := if A.Adj x y then z x y else 0
    have us (x y) : u x y = u y x := by
      by_cases h : A.Adj x y
      · simp [u,h,h.symm,hz x y]
      · have h' : ¬ A.Adj y x := fun k => h k.symm
        simp [u,h,h']
    let d x := ∑ y, u x y
    have dsum : ∑ x, d x = 0 := boundary_sum u us (by intro x; simp [u])
    have dz (x) (hx : x ∉ S) : d x = 0 := by
      rcases hsep x hx with ha|hb
      · simp [d,u,ha]
      · rw [← h0 x]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : A.Adj x y
        · simp [u,h]
        · have : z x y = 0 := hZ x y fun hh => ((hH x y).1 hh).1.elim h (hb y)
          simp [u,h,this]
    let k x y := (if x = p ∧ y ≠ p then d y else 0) + (if y = p ∧ x ≠ p then d x else 0)
    have ks (x y) : k x y = k y x := by simp only [k,add_comm]
    have k0 (x) : ∑ y, k x y = d x := by
      by_cases e : x = p
      · subst x
        have split : (∑ y, if y ≠ p then d y else 0) + d p = 0 := by
          calc
            _ = (∑ y, if y ≠ p then d y else 0) + ∑ y, if y = p then d y else 0 := by simp
            _ = ∑ y, d y := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro y _
              by_cases e : y = p <;> simp [e]
            _ = 0 := dsum
        simpa [k] using (eq_neg_of_add_eq_zero_left split).trans (ZMod.neg_eq_self_mod_two _)
      · simp [k,e]
    have ksup (x y) (hn : ¬ (A.Adj x y ∧ B.Adj x y)) : k x y = 0 := by
      by_cases ex : x = p
      · subst x
        by_cases ey : y = p
        · simp [k,ey]
        · have yn : y ∉ S := fun hy => hn (hcl p hp y hy (Ne.symm ey))
          simp [k,ey,dz _ yn]
      · by_cases ey : y = p
        · subst y
          have xn : x ∉ S := fun hx => hn (hcl x hx p hp ex)
          simp [k,ex,dz _ xn]
        · simp [k,ex,ey]
    let l x y := u x y + k x y
    have ls (x y) : l x y = l y x := by simp only [l,us x y,ks x y]
    have lc (x) : ∑ y, l x y = 0 := by
      simp only [l,Finset.sum_add_distrib,k0,← show (∑ y, u x y) = d x from rfl]
      exact ZModModule.add_self _
    refine ⟨l,fun x y => z x y + l x y,⟨ls,?_,lc⟩,⟨?_,?_,?_⟩,?_⟩
    · intro x y hn
      simp [l,u,hn,ksup x y fun h => hn h.1]
    · intro x y
      exact congrArg₂ (· + ·) (hz x y) (ls x y)
    · intro x y hb
      have no := ksup x y fun h => hb h.2
      by_cases ha : A.Adj x y
      · simp [l,u,ha,no,ZModModule.add_self]
      · have zero := hZ x y fun hh => ((hH x y).1 hh).1.elim ha hb
        simp [l,u,ha,no,zero]
    · intro x
      rw [Finset.sum_add_distrib,h0,lc,add_zero]
    · intro x y
      rw [add_left_comm,ZModModule.add_self,add_zero]
  · rintro ⟨hsh,l,r,⟨ls,lz,lc⟩,⟨rs,rz,rc⟩,hz⟩
    refine ⟨fun x y => by rw [hz x y,ls x y,rs x y,← hz],?_,?_⟩
    · intro x y hn
      by_cases ha : A.Adj x y
      · by_cases hb : B.Adj x y
        · exact hsh x y ha hb
        · exact (hn ((hH x y).2 ⟨.inl ha,fun k => hb k.2⟩)).elim
      · by_cases hb : B.Adj x y
        · exact (hn ((hH x y).2 ⟨.inr hb,fun k => ha k.1⟩)).elim
        · rw [hz,lz _ _ ha,rz _ _ hb,add_zero]
    · intro x
      simp only [hz,Finset.sum_add_distrib,lc,rc,add_zero]


private def occurs {n : ℕ} (a b : ℕ) : ChainVertex n → Prop
  | .inl (k,_) => a ≤ k.val ∧ k.val ≤ b
  | .inr (k,_) => a ≤ k.val ∧ k.val < b

private theorem occurs_of_adj {n a b : ℕ} (hab : a ≤ b) {x y : ChainVertex n}
    (h : (segment n a b).Adj x y) : occurs a b x := by
  rcases x with ⟨k,d⟩|⟨k,t⟩ <;> rcases y with ⟨l,e⟩|⟨l,u⟩ <;>
    simp only [segment,fromRel_adj,segmentArc,occurs,Fin.ext_iff] at * <;> grind

/-- The binary cycle space of the actual deleted-triangle segment is the 3-sum
of the input graphic cycle spaces: cycles add over GF(2) with matching traces. -/
theorem segment_cycles {n a b : ℕ} (s : Fin (n+1)) (ha : a < s.val) (hb : s.val < b)
    (z : ChainVertex n → ChainVertex n → ZMod 2) :
    BinaryCycle (segment n a b) z ↔
      (∀ x y, (interface n s).Adj x y → z x y = 0) ∧
      ∃ l r, BinaryCycle (segment n a s) l ∧ BinaryCycle (segment n s b) r ∧
        ∀ x y, z x y = l x y + r x y := by
  classical
  let S := Set.range fun d : Fin 3 => (Sum.inl (s,d) : ChainVertex n)
  have cut := triangle_gluing (n := n) ha hb
  have cl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (segment n a s).Adj x y ∧ (segment n s b).Adj x y := by
    rintro _ ⟨d,rfl⟩ _ ⟨e,rfl⟩ h
    apply (cut _ _).1.mpr
    simpa [interface,fromRel_adj,interfaceArc,lt_or_gt_of_ne,ne_comm] using h
  have sep : ∀ x ∉ S, (∀ y, ¬(segment n a s).Adj x y) ∨ (∀ y, ¬(segment n s b).Adj x y) := by
    intro x hx
    by_cases hl : occurs a s x
    · right
      intro y he
      have hr := occurs_of_adj hb.le he
      apply hx
      rcases x with ⟨k,d⟩|⟨i,t⟩
      · exact ⟨d,by simp only [occurs] at hl hr; rw [show k = s from Fin.ext (by omega)]⟩
      · simp only [occurs] at hl hr
        omega
    · exact .inl (fun _ h => hl (occurs_of_adj ha.le h))
  have G := binary_gluing (segment n a s) (segment n s b) (segment n a b) S (.inl (s,0))
    ⟨0,rfl⟩ cl sep (fun x y => by rw [(cut x y).2,(cut x y).1]) z
  rw [G]
  refine and_congr_left fun _ => ⟨fun h x y ht => ?_, fun h x y hl hr => ?_⟩
  · obtain ⟨hl,hr⟩ := (cut x y).1.mpr ht
    exact h x y hl hr
  · exact h x y ((cut x y).1.mp ⟨hl,hr⟩)


/-- A cut of an input segment supported only on its gluing triangle is empty.
Equivalently, the triangle contains no bond of the input graphic matroid. -/
theorem triangle_no_cut {n : ℕ} (a b s : Fin (n+1)) (hab : a < b) (hs : s = a ∨ s = b)
    (c : ChainVertex n → Bool)
    (hc : ∀ x y, (segment n a b).Adj x y → ¬(interface n s).Adj x y → c x = c y) :
    ∀ d e : Fin 3, c (.inl (s,d)) = c (.inl (s,e)) := by
  let T (k : Fin (n+1)) (d : Fin 3) : ChainVertex n := .inl (k,d)
  have travel (d : Fin 3) (hd : d.val ≠ 0) (k : ℕ) (hk : a.val ≤ k) (hb : k ≤ b.val) :
      c (T a d) = c (T ⟨k,by omega⟩ d) := by
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      refine (ih (by omega)).trans (hc _ _ ?_ ?_)
      · simp only [T,segment,fromRel_adj,segmentArc,ne_eq,Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff]
        grind
      · simp [T,interface,fromRel_adj,interfaceArc,Fin.ext_iff]
  have tqr (k : Fin (n+1)) (hk : k = a ∨ k = b) (hks : k ≠ s) :
      c (T k 1) = c (T k 2) := by
    apply hc
    · rcases hk with rfl|rfl <;> simp +decide [T,segment,fromRel_adj,segmentArc]
    · have hdiff : k.val ≠ s.val := fun h => hks (Fin.ext h)
      simp [T,interface,fromRel_adj,interfaceArc,hdiff]
  have te (d : Fin 3) (hd : d.val ≠ 0) : c (T a d) = c (T b d) := travel d hd b.val hab.le le_rfl
  have eqA : c (T a 1) = c (T a 2) := by
    rcases hs with h|h
    · exact (te 1 (by decide)).trans ((tqr b (.inr rfl) (by omega)).trans (te 2 (by decide)).symm)
    · exact tqr a (.inl rfl) (by omega)
  have has : a.val ≤ s.val := by rcases hs with rfl|rfl <;> omega
  have hsb : s.val ≤ b.val := by rcases hs with rfl|rfl <;> omega
  obtain ⟨i,hai,hib,hsi⟩ : ∃ i : Fin n, a.val ≤ i.val ∧ i.val < b.val ∧
      (s.val = i.val ∨ s.val = i.val+1) := by
    rcases hs with h|h
    · exact ⟨⟨a.val,by omega⟩,le_rfl,hab,.inl (congrArg Fin.val h)⟩
    · exact ⟨⟨b.val-1,by omega⟩,by dsimp; omega,by dsimp; omega,.inr (by dsimp; omega)⟩
  let u : ChainVertex n := .inr (i,false)
  have pu : c (T s 0) = c u := by
    apply hc
    · simp [T,u,segment,fromRel_adj,segmentArc,hai,hib,hsi]
    · simp [T,u,interface,fromRel_adj,interfaceArc]
  have ru : c (T i.castSucc 2) = c u := by
    apply hc
    · simp [T,u,segment,fromRel_adj,segmentArc,hai,hib]
    · simp [T,u,interface,fromRel_adj,interfaceArc]
  have allEq (d : Fin 3) : c (T s d) = c (T a 2) := by
    fin_cases d
    · exact pu.trans (ru.symm.trans (travel 2 (by decide) i.val hai hib.le).symm)
    · exact (travel 1 (by decide) s.val has hsb).symm.trans eqA
    · exact (travel 2 (by decide) s.val has hsb).symm
  exact fun d e => (allEq d).trans (allEq e).symm

end Lemmata.AprileFacetHitting
