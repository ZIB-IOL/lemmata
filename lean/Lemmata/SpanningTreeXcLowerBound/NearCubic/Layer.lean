module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Product

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Binomial modes, nested uniform samples, and the fair cube on a fixed layer. -/

namespace BranchingLayer
open Finset BranchingSpread
noncomputable section

def bin (g : ℕ) (p : ℝ) (j : ℕ) := p^j * (1-p)^(g-j) * (g.choose j : ℝ)

lemma bin_nonneg (g : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (j : ℕ) :
    0 ≤ bin g p j :=
  mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
    (Nat.cast_nonneg _)

lemma bin_ratio (g : ℕ) (p : ℝ) (j : ℕ) (hj : j < g) :
    bin g p (j+1) * (j+1) * (1-p) = bin g p j * (g-j : ℝ) * p := by
  unfold bin
  have h : (g.choose (j+1) : ℝ) * (j+1) = g.choose j * ((g:ℝ)-j) := by
    have hu := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq g j)
    simpa [Nat.cast_mul,Nat.cast_sub hj.le] using hu
  rw [pow_succ p j, show (1-p)^(g-j) = (1-p)^(g-(j+1))*(1-p) by
    rw [← pow_succ, show g-(j+1)+1 = g-j by omega]]
  linarith [congrArg (fun x => p^j*p*(1-p)^(g-(j+1))*(1-p)*x) h]

lemma bin_peak {g s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hps : (g:ℝ)*p = s) (hs : s ≤ g) {j : ℕ} (hj : j ≤ g) :
    bin g p j ≤ bin g p s := by
  have hstep : ∀ i, i < g →
      (i < s → bin g p i ≤ bin g p (i+1)) ∧
      (s ≤ i → bin g p (i+1) ≤ bin g p i) := by
    intro i hi
    have hfac : 0 < ((i:ℝ)+1)*(1-p) :=
      mul_pos (by positivity) (sub_pos.mpr hp')
    have he := bin_ratio g p i hi
    have hn := bin_nonneg g hp hp'.le i
    constructor
    · intro his
      have hle : (i:ℝ)+1 ≤ s := by exact_mod_cast (show i+1 ≤ s from his)
      have hc : ((i:ℝ)+1)*(1-p) ≤ (g-i : ℝ)*p := by linarith
      apply le_of_mul_le_mul_right _ hfac
      linarith [mul_le_mul_of_nonneg_left hc hn]
    · intro hsi
      have hle : (s:ℝ) ≤ i := by exact_mod_cast hsi
      have hc : (g-i : ℝ)*p ≤ ((i:ℝ)+1)*(1-p) := by linarith
      apply le_of_mul_le_mul_right _ hfac
      linarith [mul_le_mul_of_nonneg_left hc hn]
  rcases le_total s j with hsj | hjs
  · induction j, hsj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hl ih =>
      exact ((hstep j hj).2 hl).trans (ih (by omega))
  · suffices h : ∀ i, i ≤ s → j ≤ i → bin g p j ≤ bin g p i from h s le_rfl hjs
    intro i hi hji
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hl ih =>
      exact (ih (by omega)).trans ((hstep i (by omega)).1 hi)

theorem bin_mode {g s : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hps : (g:ℝ)*p = s) (hs : s ≤ g) : 1 ≤ ((g:ℝ)+1)*bin g p s := by
  have h : (∑ j ∈ range (g+1), bin g p j) = 1 := by
    unfold bin
    rw [← add_pow, add_sub_cancel, one_pow]
  have hh := sum_le_sum (s := range (g+1)) (fun j hj =>
    bin_peak hp hp' hps hs (Nat.le_of_lt_succ (mem_range.mp hj)))
  simpa only [h, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one] using hh

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G C : Finset V} {s a b : ℕ}
  {p : ℝ} {f g : Finset V → ℝ}

def layer (G : Finset V) (s : ℕ) (f : Finset V → ℝ) :=
    (∑ S ∈ G.powersetCard s, f S) / G.card.choose s

omit [DecidableEq V] in
lemma layer_mono (h : ∀ S ∈ G.powersetCard s, f S ≤ g S) :
    layer G s f ≤ layer G s g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

omit [DecidableEq V] in
lemma layer_const (hs : s ≤ G.card) (c : ℝ) : layer G s (fun _ => c) = c := by
  have h : 0 < (G.card.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  rw [layer,sum_const,card_powersetCard,nsmul_eq_mul]
  field_simp

omit [DecidableEq V] in
lemma layer_nonneg (hf : ∀ S ⊆ G, 0 ≤ f S) : 0 ≤ layer G s f :=
  div_nonneg (sum_nonneg (fun _ h => hf _ (mem_powersetCard.mp h).1)) (by positivity)

omit [DecidableEq V] in
lemma layer_sum {ι : Type} (G : Finset V) (s : ℕ)
    (F : Finset ι) (f : ι → Finset V → ℝ) :
    layer G s (fun W => ∑ i ∈ F, f i W) = ∑ i ∈ F, layer G s (f i) := by
  unfold layer
  rw [sum_comm,sum_div]

omit [DecidableEq V] in
lemma layer_add (G : Finset V) (s : ℕ) (f g : Finset V → ℝ) :
    layer G s (fun W => f W + g W) = layer G s f + layer G s g := by
  unfold layer
  rw [sum_add_distrib,add_div]

lemma decompose (G : Finset V) (p : ℝ) (f : Finset V → ℝ) :
    ber G p f = ∑ j ∈ range (G.card+1), bin G.card p j * layer G j f := by
  rw [ber,sum_powerset]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  have hpos : 0 < (G.card.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hle
  rw [bin,layer, sum_div,mul_sum]
  apply sum_congr rfl
  intro S hs
  obtain ⟨hsg,hsj⟩ := mem_powersetCard.mp hs
  rw [weight,card_sdiff_of_subset hsg,hsj]
  field_simp

lemma layer_mode (hp : 0 ≤ p) (hp' : p < 1) (hps : (G.card : ℝ)*p = s)
    (hs : s ≤ G.card) (hf : ∀ S ⊆ G, 0 ≤ f S) :
    layer G s f ≤ (G.card + 1:ℝ) * ber G p f := by
  have hle : bin G.card p s * layer G s f ≤ ber G p f := by
    rw [decompose]
    exact single_le_sum (f := fun j => bin G.card p j * layer G j f)
      (fun j _ => mul_nonneg (bin_nonneg _ hp hp'.le j) (layer_nonneg hf))
      (mem_range.mpr (Nat.lt_succ_of_le hs))
  linarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ G.card + 1 by positivity),
    mul_le_mul_of_nonneg_right (bin_mode hp hp' hps hs) (layer_nonneg (s := s) hf)]

lemma flags (G : Finset V) (hab : a ≤ b) (P : Finset V → Finset V → ℝ) :
    (∑ F ∈ G.powersetCard b, ∑ C ∈ F.powersetCard a, P F C) =
    ∑ C ∈ G.powersetCard a, ∑ X ∈ (G \ C).powersetCard (b-a), P (C ∪ X) C := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨p.2, p.1 \ p.2⟩)
    (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨F,C⟩ h
    obtain ⟨hf,hc⟩ := mem_sigma.mp h
    obtain ⟨hfg,hfb⟩ := mem_powersetCard.mp hf
    obtain ⟨hcf,hca⟩ := mem_powersetCard.mp hc
    simp only at hfg hfb hcf hca
    have hsub : F \ C ⊆ G \ C := fun x hx =>
      mem_sdiff.mpr ⟨hfg (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hcf.trans hfg,hca⟩,
      mem_powersetCard.mpr ⟨hsub, by simp [card_sdiff_of_subset hcf, hfb, hca]⟩⟩
  · rintro ⟨C,X⟩ h
    obtain ⟨hc,hx⟩ := mem_sigma.mp h
    obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
    obtain ⟨hxg,hxb⟩ := mem_powersetCard.mp hx
    simp only at hcg hca hxg hxb
    obtain ⟨hxg,hdis⟩ := subset_sdiff.mp hxg
    have hcard : (C ∪ X).card = b := by
      rw [card_union_of_disjoint hdis.symm, hca,hxb,Nat.add_sub_of_le hab]
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨union_subset hcg hxg,hcard⟩,
       mem_powersetCard.mpr ⟨subset_union_left,hca⟩⟩
  · rintro ⟨F,C⟩ h
    have hcf : C ⊆ F := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    simp [union_sdiff_of_subset hcf]
  · rintro ⟨C,X⟩ h
    have hxc : X ⊆ G \ C := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    have heq : (C ∪ X) \ C = X := by
      ext i
      by_cases hi : i ∈ X
      · have hn := (mem_sdiff.mp (hxc hi)).2
        simp [hi,hn]
      · simp [hi]
    simp [heq]
  · rintro ⟨F,C⟩ h
    have hcf : C ⊆ F := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    simp [union_sdiff_of_subset hcf]

theorem nested_average (G : Finset V) (hab : a ≤ b) (P : Finset V → Finset V → ℝ) :
    layer G b (fun F => layer F a (P F)) =
    layer G a (fun C => layer (G \ C) (b-a) (fun X => P (C ∪ X) C)) := by
  have h₁ : ∀ F ∈ G.powersetCard b,
      layer F a (P F) = (∑ C ∈ F.powersetCard a, P F C) / b.choose a := by
    intro F hf
    rw [layer,(mem_powersetCard.mp hf).2]
  have h₂ : ∀ C ∈ G.powersetCard a,
      layer (G \ C) (b-a) (fun X => P (C ∪ X) C) =
        (∑ X ∈ (G \ C).powersetCard (b-a), P (C ∪ X) C) / (G.card-a).choose (b-a) := by
    intro C hc
    obtain ⟨hcg,hca⟩ := mem_powersetCard.mp hc
    rw [layer, card_sdiff_of_subset hcg,hca]
  conv => lhs; rw [layer, sum_congr rfl h₁,← sum_div,div_div]
  conv => rhs; rw [layer, sum_congr rfl h₂,← sum_div,div_div]
  rw [flags G hab P]
  have hid := Nat.choose_mul (n := G.card) hab
  rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm (b.choose a),
    mul_comm ((G.card-a).choose (b-a)), hid]

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G C D H N : Finset V} {s a b : ℕ}
  {B : Finset (Finset V)} {p β : ℝ} {f g : Finset V → ℝ}

lemma half_weight (h : H ⊆ G) : weight G (1/2) H = (1/2 : ℝ)^G.card := by
  rw [weight, show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, add_comm,
    card_sdiff_add_card_eq_card h]

lemma half_total (G : Finset V) (f : Finset V → ℝ) :
    ber G (1/2) f = (1/2:ℝ)^G.card * ∑ W ∈ G.powerset, f W := by
  rw [ber,mul_sum]
  apply sum_congr rfl
  intro W hW
  rw [half_weight (mem_powerset.mp hW)]

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G C D H N : Finset V} {s a b : ℕ}
  {B : Finset (Finset V)} {p β γ : ℝ}

def event (B : Finset (Finset V)) (S : Finset V) : ℝ := if S ∈ B then 1 else 0

lemma bin_sum (g : ℕ) (p : ℝ) :
    ∑ j ∈ range (g+1), bin g p j = 1 := by
  unfold bin
  rw [← add_pow, add_sub_cancel, one_pow]

lemma coin_le_layer (G : Finset V) (hs : s ≤ G.card) (hB : ∀ S ∈ B, S.card = s) :
    ber G (1/2) (event B) ≤ layer G s (event B) := by
  have he : s ∈ range (G.card+1) := mem_range.mpr (Nat.lt_succ_of_le hs)
  have hle : bin G.card (1/2) s ≤ 1 := by
    conv => rhs; rw [← bin_sum G.card (1/2)]
    exact single_le_sum (f := bin G.card (1/2))
      (fun j _ => bin_nonneg _ (by norm_num) (by norm_num) j) he
  rw [decompose, sum_eq_single_of_mem s he]
  · exact mul_le_of_le_one_left
      (layer_nonneg (by intro S _; unfold event; split <;> norm_num)) hle
  · intro j _ hjs
    have hz : ∀ S ∈ G.powersetCard j, event B S = 0 := by
      intro S hS
      exact ite_eq_right (fun hsB => hjs ((mem_powersetCard.mp hS).2.symm.trans (hB S hsB)))
    rw [layer,sum_eq_zero hz,zero_div,mul_zero]

end
end BranchingLayer

namespace BranchingLayer
open Finset BranchingSpread
noncomputable section
variable {V : Type} [DecidableEq V] {G N : Finset V} {s a b r K : ℕ}
  {f g : Finset V → ℝ} {p β γ δ ν Λ : ℝ}

omit [DecidableEq V] in
lemma layer_scale (G : Finset V) (s : ℕ) (k : ℝ) (f : Finset V → ℝ) :
    layer G s (fun F => k * f F) = k * layer G s f := by
  rw [layer,layer,← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
lemma below_mean (G : Finset V) (hs : s ≤ G.card) (f : Finset V → ℝ) :
    ∃ F ∈ G.powersetCard s, f F ≤ layer G s f := by
  obtain ⟨F,hF,hmin⟩ := exists_min_image _ f (powersetCard_nonempty.mpr hs)
  exact ⟨F,hF,(layer_const hs (f F)).ge.trans (layer_mono hmin)⟩

def omitLabel (B : Finset (Finset V)) (z : V) := B.filter (fun S => z ∉ S)

end
end BranchingLayer

namespace BranchingPrune
open Finset BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {N H G : Finset V}
variable {r K Δ M : ℕ}

abbrev Bank (V : Type) (r : ℕ) := Fin r → Finset (Finset V)

lemma choose_ratio {h g a M : ℕ} (hg : g ≤ h) (hm : h-g ≤ M)
    (hsmall : 2*M*a ≤ h) : h.choose a ≤ 2*g.choose a := by
  by_cases hh : h = 0
  · have hg0 : g = 0 := by omega
    rw [hh,hg0]
    omega
  cases a with
  | zero => simp
  | succ a =>
    have hbound : ∀ i, g ≤ i → i ≤ h →
        i.choose (a+1) ≤ g.choose (a+1) + (i-g)*(h-1).choose a := by
      intro i hgi
      induction i, hgi using Nat.le_induction with
      | base => simp
      | succ i hgi ih =>
        intro hih
        rw [Nat.choose_succ_succ, Nat.succ_sub hgi, Nat.succ_mul, Nat.succ_eq_add_one a]
        have h₁ := ih (by omega)
        have h₂ := Nat.choose_le_choose a (show i ≤ h-1 by omega)
        omega
    have hterm : h.choose (a+1)*(a+1) = h*(h-1).choose a := by
      simpa using Nat.choose_mul (n := h) (k := a+1) (s := 1) (by omega)
    have h₁ := hbound h hg le_rfl
    have h₂ : 2*(h-g)*(a+1) ≤ h :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)).trans hsmall
    have h₃ : 2*((h-g)*(h-1).choose a) ≤ h.choose (a+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
      rw [hterm]
      nlinarith [Nat.mul_le_mul_right ((h-1).choose a) h₂]
    omega

end
end BranchingPrune

end Lemmata.SpanningTreeXcLowerBound
