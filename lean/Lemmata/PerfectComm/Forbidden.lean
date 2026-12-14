module

public import Lemmata.PerfectComm.Bound
public import Lemmata.PerfectComm.Greedy

/-! Communication on arbitrary forbidden-induced-subgraph classes. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.General
open Finset Classical Function
variable {α : Type} {h : ℕ}

def Omits (G : SimpleGraph α) (H : SimpleGraph (Fin h)) : Prop :=
  ¬∃ f : Fin h → α, Injective f ∧ ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)

private def strict (G : SimpleGraph α) (b : Bool) : RelationOn α :=
  fun x y => x ≠ y ∧ (b = true ↔ G.Adj x y)

private lemma strict_legal (G : SimpleGraph α) : Legal (game G) (strict G) := by
  rintro K S ⟨cl,st⟩ b x hx y hy ky ne
  refine ⟨ne,?_⟩
  cases b
  · have := st hx ky ne
    simp [this]
  · have := cl hx hy ne
    simp [this]

private def array (H : SimpleGraph (Fin h)) (i j : ℕ) : Bool :=
  if hi : i < h then if hj : j < h then decide (H.Adj ⟨i,hi⟩ ⟨j,hj⟩) else false else false

private theorem forbidden {G : SimpleGraph α} {H : SimpleGraph (Fin h)} (om : Omits G H)
    (f : Word α h) : ¬Fits (array H) (strict G) f := by
  intro fit
  have pair (i j : Fin h) (ij : i < j) : f i ≠ f j ∧ (H.Adj i j ↔ G.Adj (f i) (f j)) := by
    simpa [array,i.isLt,j.isLt,strict] using fit i j ij
  apply om
  refine ⟨f,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with l|e|g
    · exact ((pair i j l).1 eq).elim
    · exact e
    · exact ((pair j i g).1 eq.symm).elim
  · intro i j
    rcases lt_trichotomy i j with l|e|g
    · exact (pair i j l).2
    · subst j; simp
    · exact ⟨fun a => ((pair j i g).2.mp a.symm).symm,fun a => ((pair j i g).2.mpr a.symm).symm⟩

/-- Bounded-scale form. -/
theorem finite_bound [Fintype α] {G : SimpleGraph α} {H : SimpleGraph (Fin h)}
    (om : Omits G H) (hh : 2 ≤ h) {r N t : ℕ}
    (hr : h ≤ r) (hn : Fintype.card α ≤ 2^N)
    (ht : Fintype.card α * (h+1)^t < r^t) :
    Can (game G) (t * cost h (2*h) (r^(depth h)) r N) := by
  have rp : 0 < r := by omega
  have scripts : HasScripts (strict G) h (2*h) (r^(depth h)) r := by
    intro W pos L
    exact script_exists (array H) pos (rare L (array H) hh hr pos (forbidden om))
  exact repeat_rounds scripts (by omega) (by positivity) rp hn t (strict_legal G)
    (V:=univ) (fun _ _ _ _ _ _ => mem_univ _) (by rwa [card_univ])

def generalBits (h n : ℕ) := 144 * h^3 * digits n ^ 2 / digits (digits n)

private lemma parameters (n h : ℕ) (hh : 2 ≤ h)
    (big : 20*h^3 ≤ Nat.log 2 (digits n)) :
    ∃ r t : ℕ, h ≤ r ∧ n * (h+1)^t < r^t ∧
      t * cost h (2*h) (r^(depth h)) r (digits n) ≤ generalBits h n := by
  let L := digits n
  let J := Nat.log 2 L
  let k := J / (12*h^2)
  let r := 2^(h+1+k)
  let t := L/(k+1)+1
  have hp : 0 < h := by omega
  have lp : 0 < L := Nat.succ_pos _
  have kp : 0 < 12*h^2 := by positivity
  have hk : k*(12*h^2) ≤ J := Nat.div_mul_le_self ..
  have jk : J < (k+1)*(12*h^2) := (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  have size : h+1 ≤ 2^h := Nat.lt_two_pow_self
  have hr : h ≤ r := by
    unfold r
    exact (Nat.le_succ h).trans (size.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_succ h).trans (Nat.le_add_right (h+1) k))))
  have rp : 0 < r := by omega
  have lk : k+1 ≤ L := by
    have := Nat.le_mul_of_pos_right k kp
    have jl : J < L := Nat.log_lt_self 2 lp.ne'
    omega
  have power : r^(depth h+3) ≤ L := by
    unfold r
    rw [← Nat.pow_mul]
    apply le_trans _ (Nat.pow_log_le_self 2 lp.ne')
    apply Nat.pow_le_pow_right (by decide)
    have ek : depth h+3 ≤ 6*h^2 := by unfold depth; nlinarith
    have hk2 : 2*(k*(6*h^2)) ≤ J := by convert hk using 1; ring
    have hj : 20*h^3 ≤ J := big
    have h3 : 2*((h+1)*(6*h^2)) ≤ 20*h^3 := by
      nlinarith [Nat.mul_le_mul_right (h^2) hh]
    apply (Nat.mul_le_mul_left _ ek).trans
    rw [add_mul]
    change _ ≤ J
    omega
  have ht : L < t*(k+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self _)
  have ht' : t * digits L ≤ 24*h^2*L := by
    have hu : digits L ≤ (k+1)*(12*h^2) := jk
    have hx : t*(k+1) ≤ 2*L := by
      unfold t
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self L (k+1)
      omega
    calc
      _ ≤ t*((k+1)*(12*h^2)) := Nat.mul_le_mul_left _ hu
      _ = (t*(k+1))*(12*h^2) := by ring
      _ ≤ (2*L)*(12*h^2) := Nat.mul_le_mul_right _ hx
      _ = _ := by ring
  refine ⟨r,t,hr,?_,?_⟩
  · have hn : n < 2^L := Nat.lt_pow_succ_log_self (by decide) _
    calc
      _ < 2^L * (h+1)^t := Nat.mul_lt_mul_of_pos_right hn (by positivity)
      _ ≤ 2^((k+1)*t) * (2^h)^t := by
        rw [mul_comm (k+1)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht.le) (Nat.pow_le_pow_left size _)
      _ = r^t := by
        rw [Nat.pow_mul,← Nat.mul_pow, ← pow_add, show k+1+h = h+1+k by omega]
  · have hc : cost h (2*h) (r^(depth h)) r L ≤ 6*h*L := by
      have hd : 1 ≤ r^(depth h) := Nat.one_le_pow _ _ rp
      calc
        _ ≤ h*(2*L)+(2*r*r*r)*(h*(r^(depth h)+r^(depth h))) := by
          have : L+1 ≤ 2*L := by omega
          unfold cost
          gcongr
        _ = 2*h*L + 4*h*r^(depth h+3) := by ring
        _ ≤ 2*h*L + 4*h*L := Nat.add_le_add_left (Nat.mul_le_mul_left _ power) _
        _ = _ := by ring
    apply (Nat.le_div_iff_mul_le (by unfold digits; omega : 0 < digits L)).mpr
    calc
      _ = (t * digits L) * cost h (2*h) (r^(depth h)) r L := by unfold L; ring
      _ ≤ (24*h^2*L)*(6*h*L) := Nat.mul_le_mul ht' hc
      _ = _ := by unfold L; ring

/-- Uniform in the forbidden graph. In particular every fixed H gives
O_H(log² n / log log n) for all sufficiently large n. -/
theorem forbidden_communication [Fintype α] {G : SimpleGraph α} {H : SimpleGraph (Fin h)}
    (om : Omits G H) (hh : 2 ≤ h)
    (big : 20*h^3 ≤ Nat.log 2 (digits (Fintype.card α))) :
    Can (game G) (generalBits h (Fintype.card α)) := by
  obtain ⟨r,t,hr,ht,hb⟩ := parameters _ h hh big
  have hn : Fintype.card α ≤ 2^digits (Fintype.card α) := (Nat.lt_pow_succ_log_self (by decide) _).le
  exact (finite_bound om hh hr hn ht).pad hb
end Lemmata.PerfectComm.General
