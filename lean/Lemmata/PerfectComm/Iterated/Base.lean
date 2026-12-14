module

public import Lemmata.PerfectComm.Iterated.BaseMoves

/-! A weighted reduction of cost O(k²). Batching compresses each run
of default deletions to a pair of indices. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {P P₀ : Promise α} {l : Logbook α}
  {V V₀ : Finset α} {w : α → ℝ} {k C e j i t : ℕ} {c r m : ℝ}

private structure State (G : SimpleGraph α) (w : α → ℝ) (c r m : ℝ) (k C j : ℕ)
    (P₀ : Promise α) (V₀ : Finset α) (P : Promise α) (V : Finset α) (l : Logbook α) : Prop where
  sub : P ≤ P₀
  inside : Inside P V
  small : V ⊆ V₀
  bound : Logged G w (allowance c r m) l
  len : l.length + j ≤ C*k
  budget : Weighted.mass (damp w 1 l) V * shrink c ^ j ≤ target k m

private lemma batch (p : Rates c r k C e) (alt : Alternative G c) (pm : 0 < m)
    (nn : NN w) (vm : Weighted.mass w V₀ ≤ m) (legal : P₀ ≤ game G)
    (done : ∀ {Q X h}, State G w c r m k C j P₀ V₀ Q X h → Can Q t)
    (st : State G w c r m k C (j+1) P₀ V₀ P V l)
    (paid : Weighted.mass (damp w 1 l) V * 2^e ≤ (i:ℝ) * m) :
    Batch P (i+1) t := by
  have nl := damp_nn nn 1 l
  induction i generalizing V P with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at paid
    have le := nonpos_of_mul_nonpos_left paid (by positivity : (0:ℝ) < 2^e)
    have h := mul_nonpos_of_nonpos_of_nonneg le (pow_nonneg p.ps.le j)
    exact Batch.stop (done (X:=V) (h:=l) ⟨st.sub,st.inside,st.small,st.bound,
      by have := st.len; omega,h.trans (by unfold target; positivity)⟩)
  | succ i ih =>
    by_cases light : Weighted.mass (damp w 1 l) V ≤ target k m
    · have decay : Weighted.mass (damp w 1 l) V * shrink c ^ j ≤ target k m := by
        have little : shrink c ≤ 1 := by unfold shrink; linarith [p.pc]
        apply le_trans _ light
        exact mul_le_of_le_one_right (nl.pos V) (pow_le_one₀ p.ps.le little)
      exact Batch.stop (done (X:=V) (h:=l)
        ⟨st.sub,st.inside,st.small,st.bound,by have := st.len; omega,decay⟩)
    have large := lt_of_not_ge light
    have pw : 0 < Weighted.mass (damp w 1 l) V := lt_trans (by unfold target; positivity) large
    obtain ⟨b,hole | spot⟩ := alt (damp w 1 l) V r nl pw p.lr
    · obtain ⟨A,av,B,bv,am,bm,anti⟩ := hole
      apply Batch.prepend b (fun I => Disjoint I A)
      · apply done (X:=V \ A) (h:=l)
        exact ⟨fun K S h => st.sub K S h.1,delete_left st.inside b A,
          sdiff_subset.trans st.small,st.bound,by have := st.len; omega,
          p.pay st.budget (large_delete nl av am)⟩
      · apply ih (V:=V \ B) _ (small_delete p pm.le bv large paid bm)
        have dec : Weighted.mass (damp w 1 l) (V \ B) ≤ Weighted.mass (damp w 1 l) V :=
          nl.mono sdiff_subset
        exact ⟨fun K S h => st.sub K S h.1,delete_right st.inside (st.sub.trans legal) anti,
          sdiff_subset.trans st.small,st.bound,st.len,
          (mul_le_mul_of_nonneg_right dec (pow_nonneg p.ps.le _)).trans st.budget⟩
    · obtain ⟨D,ok,drop⟩ := record_base p nn pm ((nn.mono st.small).trans vm) pw st.bound spot
      apply Batch.stop
      exact done (X:=V) (h:=(b,D)::l) ⟨st.sub,st.inside,st.small,ok,by
        rw [List.length_cons]; have := st.len; omega,p.pay st.budget drop⟩

private lemma phase (p : Rates c r k C e) (alt : Alternative G c)
    (pm : 0 < m) (nn : NN w) (vm : Weighted.mass w V₀ ≤ m) (legal : P₀ ≤ game G)
    (cont : ∀ Q : Promise α, Q ≤ P₀ → Reduced G w V₀ (m/2^k) C Q → Can Q t)
    (st : State G w c r m k C j P₀ V₀ P V l) :
    Can P (j*(2*(e+1)) + t) := by
  induction j generalizing P V l with
  | zero =>
    rw [zero_mul,zero_add]
    have light := st.budget
    rw [pow_zero,mul_one,target] at light
    have len : l.length ≤ C*k := by simpa using st.len
    have allow := p.nonneg pm.le
    apply cont P st.sub
    apply combine nn allow st.bound p.pk len _ st.small st.inside
    · apply damp_rare nn (a:=1) (l:=l)
      exact light.trans (div_le_div_of_nonneg_left pm.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    · have low : (l.length : ℝ) ≤ (C:ℝ)*k := by exact_mod_cast len
      apply (mul_le_mul_of_nonneg_right low allow).trans
      rw [le_div_iff₀ (by positivity)]
      linarith only [p.names_cost pm.le,pm]
  | succ j ih =>
    rw [Nat.succ_mul]
    have paid : Weighted.mass (damp w 1 l) V * 2^e ≤ ((2^e:ℕ):ℝ) * m := by
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((damp_total nn 1 l V).trans ((nn.mono st.small).trans vm)) (by positivity)
    have slots : (2:ℕ)^e + 1 ≤ 2^(e+1) := by
      rw [pow_succ]
      have : 0 < (2:ℕ)^e := by positivity
      omega
    exact ((batch p alt pm nn vm legal (fun h => ih h) st paid).send slots).pad (by omega)

theorem base (p : Rates c r k C e) (alt : Alternative G c)
    (nn : NN w) (legal : P ≤ game G) (inside : Inside P V) :
    Sends P ((C*k)*(2*(e+1))) (Reduced G w V (Weighted.mass w V / 2^k) C) := by
  by_cases pm : 0 < Weighted.mass w V
  · intro t cont
    exact phase p alt pm nn le_rfl legal cont (V:=V) (l:=[])
      ⟨le_rfl,inside,le_rfl,by simp [Logged],by simp,p.budget pm.le (by simp)⟩
  · have zero := le_antisymm (le_of_not_gt pm) (nn.pos V)
    exact Sends.now (Reduced.tiny inside (by simp [zero]))

theorem family_one : ∃ b, Family 1 b := by
  obtain ⟨c,pc,uc,alt⟩ := weighted_alternative
  obtain ⟨C,D,rates⟩ := choose_rates pc uc
  refine ⟨C,?_⟩
  intro z pz
  refine ⟨C*z*(2*(D*z+1)),?_⟩
  intro n pn α _ G w V P free nn legal inside
  obtain ⟨r,p⟩ := rates (z*n) (by positivity)
  rw [pow_one]
  apply (base p (alt free.free) nn legal inside).pad
  calc
    _ ≤ C*(z*n)*(2*((D*z+1)*n)) := by
      have h : D*(z*n)+1 ≤ (D*z+1)*n := by rw [add_mul,one_mul,mul_assoc]; omega
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

end Lemmata.PerfectComm.Iterated
