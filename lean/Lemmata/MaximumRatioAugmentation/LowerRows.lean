module

public import Lemmata.MaximumRatioAugmentation.Stages
public import Lemmata.MaximumRatioAugmentation.PrimeCode

@[expose] public section

/-! From the printed clock and metric estimates to all (not just sampled) ratio comparisons.
The fields of Geometry are the explicit coordinate obligations; none asserts an MRA move. -/
namespace Lemmata.MaximumRatioAugmentation.Arithmetic
open Finset

def H (m : ℕ) := 3*m
def L (m t : ℕ) : ℤ := 2*m+3+2*t
def G (q μ : ℕ) : ℤ := 4^(q-1-μ)

/-- Metric interface for items (i)--(vi). The finite prefix ends at H*multiplicity.
A paper-facing existence result requires constructing this object, not just assuming it. -/
structure Geometry {n : ℕ} (m q : ℕ) (x : ℕ → Vertex n) (c : Fin n → ℤ) : Prop where
  clock : ∀ μ<q, ∀ t≤H m, objective c (x (H m*μ+t)) = -(4*(m:ℤ)-t)*G q μ
  step : ∀ μ<q, ∀ t<H m, (hamming (x (H m*μ+t)) (x (H m*μ+(t+1))) : ℤ) = L m t
  same : ∀ μ<q, ∀ t u, t<u → u≤H m →
    ((u:ℤ)-t)*(2*m+t+u)+2 ≤ (hamming (x (H m*μ+t)) (x (H m*μ+u)) : ℤ)
  two : ∀ μ<q, ∀ t, t+2≤H m → (hamming (x (H m*μ+t)) (x (H m*μ+(t+2))) : ℤ) = 2*L m t
  adjacent : ∀ μ, μ+1<q → ∀ t u, 0<u → u≤t → t<H m →
    15*(m:ℤ)^2-(t-u:ℤ)*(2*m+t+u)+2 ≤ (hamming (x (H m*μ+t)) (x (H m*(μ+1)+u)) : ℤ)
  far : ∀ μ ν, μ<ν → ν<q → ∀ t u, t<H m → 0<u → u≤H m → (μ+1<ν ∨ t<u) →
    15*(m:ℤ)^2-2^(digits m+2) ≤ (hamming (x (H m*μ+t)) (x (H m*ν+u)) : ℤ)

lemma adjacent_strict {m t u : ℤ} (h1 : 1≤u) (ht : t<3*m) :
    (4*(3*m-t)+u)*(2*m+3+2*t) < 4*(15*m^2-(t-u)*(2*m+t+u)+2) := by
  have hprod : 0≤(3*m-t-1)*(3*m-t-2) := by
    rcases eq_or_lt_of_le (show t≤3*m-1 by omega) with he|he
    · rw [he]; ring_nf; omega
    · apply mul_nonneg <;> omega
  nlinarith [mul_pos (show 0<u by omega) (show 0<6*m-2*t+4*u-3 by omega)]

lemma far_strict {m t : ℕ} (hm : 12≤m) :
    (4*(m:ℤ)-t)*L m t < 15*(m:ℤ)^2-2^(digits m+2) := by
  have hcap : 2*(2:ℤ)^(digits m+2) + 16*m ≤ 5*(m:ℤ)^2 := by exact_mod_cast far_cap hm
  dsimp [L]; have hm' : (12:ℤ)≤m := by exact_mod_cast hm
  nlinarith [sq_nonneg (6*(m:ℤ)-4*t-3)]

variable {n m q : ℕ} {x : ℕ → Vertex n} {c : Fin n → ℤ}

lemma Geometry.gain_step (g : Geometry m q x c) {μ t : ℕ} (hμ : μ<q) (ht : t<H m) :
    gain c (x (H m*μ+t)) (x (H m*μ+t+1)) = G q μ := by
  simp only [gain,Nat.add_assoc,g.clock μ hμ _ (show t+1≤H m by omega),g.clock μ hμ _ ht.le]
  push_cast; ring

lemma Geometry.ordered (g : Geometry m q x c) (hm : 12≤m) :
    StrictMono (fun i : Fin (H m*q+1) => objective c (x i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hH : 0<H m := by dsimp [H]; omega
  have he := Nat.div_add_mod i.val (H m)
  have hs := g.gain_step ((Nat.div_lt_iff_lt_mul hH).mpr (by simpa [Nat.mul_comm] using i.isLt)) (Nat.mod_lt i.val hH)
  rw [he] at hs
  have hp : 0<G q (i.val/H m) := by unfold G; positivity
  change objective c (x i.val) < objective c (x (i.val+1)); unfold gain at hs; omega

def margin (x : ℕ → Vertex n) (c : Fin n → ℤ) (i j : ℕ) : ℤ :=
  gain c (x i) (x (i+1))*hamming (x i) (x j)-gain c (x i) (x j)*hamming (x i) (x (i+1))

/-- Classify every future competitor, including a target written at a stage endpoint. -/
theorem Geometry.row (g : Geometry m q x c) (hm : 12≤m) {i j : ℕ} (hij : i<j) (hj : j≤H m*q) :
    0≤margin x c i j ∧ (margin x c i j=0 ↔ Allowed (H m) i j) := by
  have hH : 0<H m := by dsimp [H]; omega
  let μ := i/H m; let t := i%H m; let ν := (j-1)/H m; let u := (j-1)%H m+1
  have ei : H m*μ+t=i := Nat.div_add_mod _ _
  have ej : H m*ν+u=j := by dsimp [ν,u]; have := Nat.div_add_mod (j-1) (H m); omega
  have ht : t<H m := Nat.mod_lt _ hH
  have hu : 0<u := by dsimp [u]; omega
  have hu' : u≤H m := by dsimp [u]; have := Nat.mod_lt (j-1) hH; omega
  have hv : ν<q := (Nat.div_lt_iff_lt_mul hH).mpr (by rw [Nat.mul_comm]; omega)
  have hμ : μ≤ν := Nat.div_le_div_right (show i≤j-1 by omega)
  have hμq := hμ.trans_lt hv
  have hg := g.gain_step hμq ht
  have hd := g.step μ hμq t ht
  rw [← Nat.add_assoc,ei] at hd
  rw [ei] at hg
  have hxi := g.clock μ hμq t ht.le; rw [ei] at hxi
  have hxj := g.clock ν hv u hu'; rw [ej] at hxj
  have gp : 0<G q μ := by unfold G; positivity
  have lp : 0<L m t := by unfold L; positivity
  have hmarg : margin x c i j = G q μ*(hamming (x i) (x j):ℤ)-
      ((4*(m:ℤ)-t)*G q μ-(4*(m:ℤ)-u)*G q ν)*L m t := by
    rw [margin,hg,hd,gain,hxi,hxj]; ring
  have hadv : i%(H m)=t := rfl
  by_cases he : μ=ν
  · rw [←he] at ej hmarg
    have htu : t<u := by omega
    have diff : margin x c i j = G q μ*((hamming (x i) (x j):ℤ)-((u:ℤ)-t)*L m t) := by rw [hmarg]; ring
    have heq : Allowed (H m) i j ↔ u≤t+2 := by unfold Allowed; omega
    by_cases h1 : u=t+1
    · have h : j=i+1 := by omega
      rw [heq]; simp [h,margin,h1]
    by_cases h2 : u=t+2
    · have hh := g.two μ hμq t (by omega); rw [ei,←h2,ej] at hh
      rw [diff,hh,heq,h2]; push_cast; ring_nf; simp
    · have h3 : (3:ℤ)≤(u:ℤ)-t := by omega
      have hd' := g.same μ hμq t u htu hu'; rw [ei,ej] at hd'
      have hp : 0<(hamming (x i) (x j):ℤ)-((u:ℤ)-t)*L m t := by
        unfold L; nlinarith [mul_nonneg (show (0:ℤ)≤(u:ℤ)-t by omega) (show (0:ℤ)≤(u:ℤ)-t-3 by omega)]
      have pos : 0<margin x c i j := diff ▸ mul_pos gp hp
      exact ⟨pos.le,iff_of_false pos.ne' (fun h => by have := heq.mp h; omega)⟩
  · have hmn : μ<ν := lt_of_le_of_ne hμ he
    have hjgt : H m*(μ+1)<j := by
      have hh : H m*(μ+1) ≤ H m*ν := Nat.mul_le_mul_left _ hmn
      omega
    have hnot : ¬Allowed (H m) i j := by intro hh; have := hh.2; rw [Nat.mul_add_one] at hjgt; omega
    suffices pos : 0<margin x c i j from ⟨pos.le,iff_of_false pos.ne' hnot⟩
    by_cases near : ν=μ+1 ∧ u≤t
    · obtain ⟨hv',hut⟩ := near
      have hd' := g.adjacent μ (by omega) t u hu hut ht
      rw [ei,←hv',ej] at hd'
      have gs : G q μ=4*G q ν := by unfold G; rw [show q-1-μ=q-1-ν+1 by omega,pow_succ]; ring
      have hstrict := adjacent_strict (m:=(m:ℤ)) (t:=(t:ℤ)) (u:=(u:ℤ)) (by omega) (by exact_mod_cast ht)
      have p : 0<4*(hamming (x i) (x j):ℤ)-(4*(3*(m:ℤ)-t)+u)*L m t := by unfold L; linarith
      rw [hmarg,gs]; nlinarith only [mul_pos p (show 0<G q ν by unfold G; positivity)]
    · have hd' := g.far μ ν hmn hv t u ht hu hu' (by omega); rw [ei,ej] at hd'
      have fr := far_strict (t:=t) hm
      have p : 0<(hamming (x i) (x j):ℤ)-(4*(m:ℤ)-t)*L m t := by linarith
      have hvp : 0<4*(m:ℤ)-u := by dsimp [H] at hu'; omega
      rw [hmarg]; nlinarith only [mul_pos gp p,mul_pos (mul_pos hvp (show 0<G q ν by unfold G; positivity)) lp]

end Lemmata.MaximumRatioAugmentation.Arithmetic
