module

public import Lemmata.PerfectComm.Multi.Round

/-! Combine both orientations without duplicating the width. Vertices
may receive records in either or both of the two orientations. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V X : Finset α}
  {P : Promise α} {b e a t t' k c : ℕ} {l r : Logbook α}

lemma append_log {q : ℝ} (left : Logged G w q l) (right : Logged G w q r) :
    Logged G w q (l ++ r) :=
  fun f T h => (List.mem_append.mp h).elim (left f T) (right f T)

lemma compress [Fintype α] (pg : Perfect G) (nn : NN w) (pw : 0 < Weighted.mass w V)
    (legal : P ≤ game G) (pk : 8 ≤ k) (bk : b ≤ k) (tk : t ≤ 3*k)
    (time : t'+2*a+1 ≤ 2*t) (deep : 8*k ≤ e)
    (two : Discount G w V (2*b) a (2*t) (128*k) P) :
    Sends P (46*b*e) (Discount G w V b (2*a) t' e) := by
  obtain ⟨X,xv,l,ok,len,live,old⟩ := two.result
  let W := Weighted.mass w V
  let p := W / 2^(8*k)
  let q := W / 2^e
  have wp : 0 < W := pw
  have pe : 0 < e := by omega
  have pq : 0 < q := by unfold q; positivity
  have le : q ≤ p := div_le_div_of_nonneg_left wp.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) deep)
  have cap : W ≤ (2:ℝ)^e*q := le_of_eq (by unfold q; field_simp)
  have hD : 8*k ≤ (2:ℕ)^(8*k) := (Nat.lt_two_pow_self (n:=8*k)).le
  have eq : Weighted.mass w V = ((2^(8*k):ℕ):ℝ)*p := by
    unfold p W
    push_cast
    field_simp
  have countL : l.length ≤ b*4 := by
    rw [slot_total]
    have := len true
    have := len false
    omega
  have en (f : Bool) : Enough (demand f l) (color G f) w p b X := by
    apply cover_of_log nn pw (by omega : 1 ≤ (2:ℕ)^(8*k)) eq xv (perfect_color pg f)
      (len f) (by positivity) ok
    exact charge_trials pw.le (by omega) (by omega) (by omega) countL
  have clean := clean_of_perfect pg
  rw [show 46*b*e = 23*b*e+23*b*e by ring]
  apply (serve (clean.color true) nn legal pq le pe cap xv live (en true)).bind
  intro Q sub a'
  apply (serve (clean.color false) nn (sub.trans legal) pq le pe cap xv
    (fun K S hp => live K S (sub K S hp)) (en false)).mono le_rfl
  intro R qr b'
  obtain ⟨Y,yx,E,L,em,logs,ll,iy,hy⟩ := a'.result
  obtain ⟨Z,zx,F,M,fm,okM,lm,iz,hz⟩ := b'.result
  refine ⟨Y ∩ Z,inter_subset_left.trans (yx.trans xv),L ++ M,append_log logs okM,?_,?_,?_⟩
  · intro f
    rw [slot_append,ll,lm]
    cases f <;> simp
  · intro K S hp x kx sx
    exact mem_inter.mpr ⟨iy K S (qr K S hp) _ kx sx,iz K S hp _ kx sx⟩
  · have small : Weighted.mass w (E ∪ F) ≤ Weighted.mass w V / 2^(2*t) := by
      apply le_trans _ (exceptional pw.le pk bk tk)
      change Weighted.mass w (E ∪ F) ≤ (2+48*(b:ℝ))*p
      linarith only [nn.join E F,em,fm]
    apply rounding nn time small (((damp_nn nn a l).mono (inter_subset_left.trans yx)).trans old)
    intro x hx out
    obtain ⟨y,z⟩ := mem_inter.mp hx
    obtain ⟨ne,nf⟩ := notMem_union.mp out
    have left := hy x y ne
    have right := hz x z nf
    rw [freq_append]
    unfold demand at left right
    rw [freq]
    omega

end Lemmata.PerfectComm.Multi
