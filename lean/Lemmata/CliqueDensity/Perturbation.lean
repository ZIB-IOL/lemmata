module

public import Lemmata.CliqueDensity.Statement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section

namespace Lemmata.CliqueDensity

section Counts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma countCliques_continuous (j : ℕ) : Continuous (fun x : V → ℝ => countCliques G x j) := by
  unfold countCliques
  fun_prop

lemma countCliques_one (x : V → ℝ) : countCliques G x 1 = ∑ v, x v := by
  unfold countCliques
  have h1 : G.cliqueFinset 1 = univ.image (fun v : V => ({v} : Finset V)) := by
    ext Q
    simp [mem_cliqueFinset_iff, isNClique_one, eq_comm]
  rw [h1, sum_image]
  · simp
  · intro a _ b _ hab
    exact singleton_injective hab

/-- On a uniformly weighted clique of positive total weight `N`, the positive support has size
`m ≥ 1` and every clique count equals `C(m, j) * (N / m)^j`. -/
lemma countCliques_uniform_clique {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    {N : ℝ} (hN : 0 < N) (hS : ∑ v, x v = N)
    (hc : G.IsClique {v | 0 < x v})
    (hu : ∀ u w, 0 < x u → 0 < x w → x u = x w) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ j : ℕ, countCliques G x j = (m.choose j : ℝ) * (N / m) ^ j := by
  let T : Finset V := univ.filter (fun v => 0 < x v)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 0 < x v₀ := by
    by_contra! h
    linarith [sum_nonpos (s := univ) (f := x) fun v _ => h v]
  have hT_pos : 1 ≤ T.card := card_pos.mpr ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀⟩⟩
  have hm_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_pos
  have hx_eq : ∀ v ∈ T, x v = x v₀ := fun v hv => hu v v₀ (mem_filter.mp hv).2 hv₀
  have hsum_T : ∑ v, x v = T.card * x v₀ := by
    calc
      ∑ v, x v = ∑ v ∈ T, x v := by
        symm
        refine sum_subset (subset_univ T) fun v hv hvT => le_antisymm ?_ (hx v)
        exact le_of_not_gt fun h => hvT (mem_filter.mpr ⟨hv, h⟩)
      _ = ∑ _v ∈ T, x v₀ := sum_congr rfl hx_eq
      _ = T.card * x v₀ := by simp
  have hv₀_val : x v₀ = N / T.card := by
    rw [eq_div_iff hm_pos.ne']
    linarith [hS, hsum_T]
  refine ⟨T.card, hT_pos, fun j => ?_⟩
  have hsub : T.powersetCard j ⊆ G.cliqueFinset j := by
    intro Q hQ
    obtain ⟨hQT, hQc⟩ := mem_powersetCard.mp hQ
    refine mem_cliqueFinset_iff.mpr ⟨?_, hQc⟩
    exact hc.subset fun v hv => (mem_filter.mp (hQT hv)).2
  unfold countCliques
  rw [← sum_subset hsub]
  · calc
      ∑ Q ∈ T.powersetCard j, ∏ v ∈ Q, x v
          = ∑ Q ∈ T.powersetCard j, (N / T.card) ^ j := by
            refine sum_congr rfl fun Q hQ => ?_
            obtain ⟨hQT, hQc⟩ := mem_powersetCard.mp hQ
            calc
              ∏ v ∈ Q, x v = ∏ _v ∈ Q, (N / T.card) :=
                prod_congr rfl fun v hv => by rw [hx_eq v (hQT hv), hv₀_val]
              _ = (N / T.card) ^ j := by rw [prod_const, hQc]
      _ = (T.card.choose j : ℝ) * (N / T.card) ^ j := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]
  · intro Q hQ hn
    have hnot : ¬ Q ⊆ T := fun hQT =>
      hn (mem_powersetCard.mpr ⟨hQT, (mem_cliqueFinset_iff.mp hQ).card_eq⟩)
    obtain ⟨v, hvQ, hvT⟩ := Finset.not_subset.mp hnot
    have hxv : x v = 0 := le_antisymm
      (le_of_not_gt fun h => hvT (mem_filter.mpr ⟨mem_univ _, h⟩)) (hx v)
    exact prod_eq_zero hvQ hxv

end Counts

section TwoVertexEdit

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Replace the weights at `u` and `w` by `a` and `b`, leaving all other weights unchanged. -/
private def edit (x : V → ℝ) (u w : V) (a b : ℝ) (v : V) : ℝ :=
  if v = u then a else if v = w then b else x v

omit [Fintype V] in
private lemma edit_self (x : V → ℝ) (u w : V) : edit x u w (x u) (x w) = x := by
  ext v
  simp only [edit]
  split_ifs <;> simp_all

omit [Fintype V] in
private lemma edit_continuous (x : V → ℝ) (u w : V) :
    Continuous (fun p : ℝ × ℝ => edit x u w p.1 p.2) := by
  refine continuous_pi fun v => ?_
  unfold edit
  split_ifs <;> fun_prop

private lemma edit_sum_sq (x : V → ℝ) {u w : V} (huw : u ≠ w) (a b : ℝ) :
    ∑ v, (edit x u w a b v) ^ 2 =
      (∑ v, (x v) ^ 2) - (x u) ^ 2 - (x w) ^ 2 + a ^ 2 + b ^ 2 := by
  have hw : w ∈ univ.erase u := mem_erase.mpr ⟨huw.symm, mem_univ _⟩
  have hrest : (∑ v ∈ (univ.erase u).erase w, (edit x u w a b v) ^ 2) =
      ∑ v ∈ (univ.erase u).erase w, (x v) ^ 2 := by
    refine sum_congr rfl fun v hv => ?_
    simp [edit, (mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).1]
  rw [← add_sum_erase univ _ (mem_univ u), ← add_sum_erase _ _ hw, hrest,
    ← add_sum_erase univ (fun v => (x v) ^ 2) (mem_univ u), ← add_sum_erase _ _ hw]
  simp only [edit, ↓reduceIte, huw.symm]
  ring

omit [Fintype V] in
private lemma split_prod (Q : Finset V) (i : V) (f : V → ℝ) :
    (∏ v ∈ Q, f v) = (if i ∈ Q then f i else 1) * ∏ v ∈ Q.erase i, f v := by
  by_cases h : i ∈ Q
  · rw [ite_eq_left h, mul_prod_erase Q f h]
  · simp [h]

omit [Fintype V] in
private lemma edit_prod (x : V → ℝ) {u w : V} (huw : u ≠ w) (Q : Finset V) (a b : ℝ) :
    (∏ v ∈ Q, edit x u w a b v) =
      (if u ∈ Q then a else 1) * ((if w ∈ Q then b else 1) * ∏ v ∈ (Q.erase u).erase w, x v) := by
  rw [split_prod Q u, split_prod (Q.erase u) w]
  have h : (∏ v ∈ (Q.erase u).erase w, edit x u w a b v) = ∏ v ∈ (Q.erase u).erase w, x v := by
    refine prod_congr rfl fun v hv => ?_
    simp [edit, (mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).1]
  rw [h]
  simp [edit, huw.symm]

/-- Every clique count is multiaffine in `(x_u, x_w)`; the bilinear term vanishes on a nonedge. -/
private lemma countCliques_multiaffine (x : V → ℝ) {u w : V} (huw : u ≠ w) (j : ℕ) :
    ∃ A B C D : ℝ, (¬ G.Adj u w → D = 0) ∧ ∀ a b,
      countCliques G (edit x u w a b) j = A + B * a + C * b + D * (a * b) := by
  suffices h : ∀ T ⊆ G.cliqueFinset j, ∃ A B C D : ℝ, (¬ G.Adj u w → D = 0) ∧ ∀ a b,
      (∑ Q ∈ T, ∏ v ∈ Q, edit x u w a b v) = A + B * a + C * b + D * (a * b) from
    h (G.cliqueFinset j) (Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨0, 0, 0, 0, by simp⟩
  | @insert Q T hQ ih =>
    intro hT
    obtain ⟨hQ', hT'⟩ := insert_subset_iff.mp hT
    obtain ⟨A, B, C, D, hD, h⟩ := ih hT'
    let P := ∏ v ∈ (Q.erase u).erase w, x v
    by_cases hu : u ∈ Q <;> by_cases hw : w ∈ Q
    · have he := (mem_cliqueFinset_iff.mp hQ').isClique hu hw huw
      refine ⟨A, B, C, D + P, fun hn => (hn he).elim, fun a b => ?_⟩
      rw [sum_insert hQ, h, edit_prod x huw]
      simp only [hu, hw, ↓reduceIte, P]
      ring
    · refine ⟨A, B + P, C, D, hD, fun a b => ?_⟩
      rw [sum_insert hQ, h, edit_prod x huw]
      simp only [hu, hw, ↓reduceIte, P]
      ring
    · refine ⟨A, B, C + P, D, hD, fun a b => ?_⟩
      rw [sum_insert hQ, h, edit_prod x huw]
      simp only [hu, hw, ↓reduceIte, P]
      ring
    · refine ⟨A + P, B, C, D, hD, fun a b => ?_⟩
      rw [sum_insert hQ, h, edit_prod x huw]
      simp only [hu, hw, ↓reduceIte, P]
      ring

private lemma countCliques_eq_top_of_clique (x y : V → ℝ)
    (hc : G.IsClique {v | 0 < x v}) (hy : ∀ v, y v ≠ 0 → 0 < x v) (j : ℕ) :
    countCliques G y j = countCliques (⊤ : SimpleGraph V) y j := by
  apply sum_subset (cliqueFinset_mono ⊤ (show G ≤ ⊤ from le_top))
  intro Q hQ hn
  by_contra hp
  apply hn
  refine mem_cliqueFinset_iff.mpr ⟨?_, (mem_cliqueFinset_iff.mp hQ).card_eq⟩
  exact hc.subset fun v hv => hy v fun hz => hp (prod_eq_zero hv hz)

private lemma countCliques_swap_top (x : V → ℝ) {u w : V} (huw : u ≠ w) (j : ℕ) (a b : ℝ) :
    countCliques (⊤ : SimpleGraph V) (edit x u w a b) j =
      countCliques (⊤ : SimpleGraph V) (edit x u w b a) j := by
  let e := (Equiv.swap u w).toEmbedding
  have he (Q : Finset V) (hQ : Q ∈ (⊤ : SimpleGraph V).cliqueFinset j) :
      Q.map e ∈ (⊤ : SimpleGraph V).cliqueFinset j :=
    mem_cliqueFinset_iff.mpr ⟨IsClique.top _, by rw [card_map, (mem_cliqueFinset_iff.mp hQ).card_eq]⟩
  have hinv (Q : Finset V) : (Q.map e).map e = Q := by
    rw [Finset.map_map, show e.trans e = Function.Embedding.refl V from by
      ext v
      exact Equiv.swap_apply_self u w v]
    simp
  refine sum_bij' (fun Q _ => Q.map e) (fun Q _ => Q.map e) he he
    (fun Q _ => hinv Q) (fun Q _ => hinv Q) fun Q _ => ?_
  rw [prod_map]
  refine prod_congr rfl fun v _ => ?_
  change edit x u w a b v = edit x u w b a (Equiv.swap u w v)
  by_cases hu : v = u
  · simp [hu, edit, huw.symm]
  by_cases hw : v = w
  · simp [hw, edit, huw.symm]
  simp [Equiv.swap_apply_of_ne_of_ne hu hw, edit, hu, hw]

/-- When `u` and `w` are nonadjacent, every clique count is affine in `(x_u, x_w)`. -/
private lemma countCliques_nonadj_affine (x : V → ℝ) {u w : V} (huw : u ≠ w) (hn : ¬ G.Adj u w) :
    ∃ A B C : ℕ → ℝ, ∀ a b j,
      countCliques G (edit x u w a b) j = A j + B j * a + C j * b := by
  have h (j : ℕ) : ∃ A B C : ℝ, ∀ a b,
      countCliques G (edit x u w a b) j = A + B * a + C * b := by
    obtain ⟨A, B, C, D, hD, hj⟩ := countCliques_multiaffine G x huw j
    exact ⟨A, B, C, fun a b => by simp [hj, hD hn]⟩
  choose A B C hABC using h
  exact ⟨A, B, C, fun a b j => hABC j a b⟩

/-- When the positive support is a clique, every clique count is affine in `(x_u + x_w, x_u x_w)`. -/
private lemma countCliques_clique_sym_affine (x : V → ℝ) (hx : ∀ v, 0 ≤ x v)
    (hc : G.IsClique {v | 0 < x v}) {u w : V} (huw : u ≠ w) (hu : 0 < x u) (hw : 0 < x w) :
    ∃ A B D : ℕ → ℝ, ∀ a b j,
      countCliques G (edit x u w a b) j = A j + B j * (a + b) + D j * (a * b) := by
  have hsupp (s t : ℝ) (v : V) (hv : edit x u w s t v ≠ 0) : 0 < x v := by
    by_cases hvu : v = u
    · exact hvu.symm ▸ hu
    by_cases hvw : v = w
    · exact hvw.symm ▸ hw
    exact (hx v).lt_of_ne (by simpa [edit, hvu, hvw, ne_comm] using hv)
  have h (j : ℕ) : ∃ A B D : ℝ, ∀ a b,
      countCliques G (edit x u w a b) j = A + B * (a + b) + D * (a * b) := by
    obtain ⟨A, B, C, D, _, hj⟩ := countCliques_multiaffine G x huw j
    have hswap : countCliques G (edit x u w 1 0) j = countCliques G (edit x u w 0 1) j := by
      rw [countCliques_eq_top_of_clique G x _ hc (hsupp 1 0),
        countCliques_eq_top_of_clique G x _ hc (hsupp 0 1)]
      exact countCliques_swap_top x huw j 1 0
    rw [hj, hj] at hswap
    have hBC : B = C := by linarith
    exact ⟨A, B, D, fun a b => by rw [hj, hBC]; ring⟩
  choose A B D hABD using h
  exact ⟨A, B, D, fun a b j => hABD j a b⟩

end TwoVertexEdit

section Fact1And2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Fact 1 (local-coordinate line segment).** If every clique count `C_j` is affine in local
coordinates `c ↦ φ c` near `c₀` for `(x_u, x_w)`, then along some nontrivial line through `c₀`
the sum `x_u^2 + x_w^2` attains a local maximum at `c₀`. -/
private lemma local_coord_segment
    {U : Set (V → ℝ)} (hU : IsOpen U)
    {f : (ℕ → ℝ) → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    {g : (ℕ → ℝ) →ᵃ[ℝ] ℝ} {x : V → ℝ}
    (hxD : x ∈ {y | y ∈ U ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0})
    (hmin : ∀ y ∈ {y | y ∈ U ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0},
      f (countCliques G x) ≤ f (countCliques G y))
    (hmax : ∀ y ∈ {y | y ∈ U ∧ (∀ v, 0 ≤ y v) ∧ g (countCliques G y) = 0},
      f (countCliques G y) = f (countCliques G x) →
        ∑ v, (y v) ^ 2 ≤ ∑ v, (x v) ^ 2)
    {u w : V} (huw : u ≠ w) (hu : 0 < x u) (hw : 0 < x w)
    (φ : ℝ × ℝ → ℝ × ℝ) (c₀ : ℝ × ℝ)
    (hφ0 : φ c₀ = (x u, x w)) (hφ_cont : ContinuousAt φ c₀)
    (A B C : ℕ → ℝ)
    (haff : ∀ᶠ c in 𝓝 c₀, ∀ j,
      countCliques G (edit x u w (φ c).1 (φ c).2) j = A j + B j * c.1 + C j * c.2) :
    ∃ d₁ d₂ ε : ℝ, (d₁ ≠ 0 ∨ d₂ ≠ 0) ∧ 0 < ε ∧
      ∀ t, |t| < ε →
        (φ (c₀.1 + d₁ * t, c₀.2 + d₂ * t)).1 ^ 2 +
          (φ (c₀.1 + d₁ * t, c₀.2 + d₂ * t)).2 ^ 2 ≤ (x u) ^ 2 + (x w) ^ 2 := by
  let α : ℝ := g.linear B
  let β : ℝ := g.linear C
  obtain ⟨d₁, d₂, hd_ne, hker⟩ : ∃ d₁ d₂ : ℝ, (d₁ ≠ 0 ∨ d₂ ≠ 0) ∧ α * d₁ + β * d₂ = 0 := by
    by_cases hα : α = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hα]⟩
    · exact ⟨-β, α, Or.inr hα, by ring⟩
  let γ : ℝ → ℝ × ℝ := fun t => (c₀.1 + d₁ * t, c₀.2 + d₂ * t)
  let y : ℝ → V → ℝ := fun t => edit x u w (φ (γ t)).1 (φ (γ t)).2
  have hγ0 : γ 0 = c₀ := by simp [γ]
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  have hγt : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 c₀) := by
    rw [← hγ0]
    exact hγ_cont.continuousAt.tendsto
  have hφγ_cont : ContinuousAt (fun t => φ (γ t)) 0 := by
    have hφ0' : ContinuousAt φ (γ 0) := by rwa [hγ0]
    exact hφ0'.comp hγ_cont.continuousAt
  have hy0 : y 0 = x := by simp [y, hγ0, hφ0, edit_self]
  have hy_cont : ContinuousAt y 0 :=
    (edit_continuous x u w).continuousAt.comp hφγ_cont
  have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ U :=
    hy_cont.tendsto.eventually (hU.mem_nhds (hy0.symm ▸ hxD.1))
  have hu_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (φ (γ t)).1 :=
    (continuous_fst.continuousAt.comp hφγ_cont).tendsto.eventually
      (eventually_gt_nhds (by simpa [hγ0, hφ0] using hu))
  have hw_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (φ (γ t)).2 :=
    (continuous_snd.continuousAt.comp hφγ_cont).tendsto.eventually
      (eventually_gt_nhds (by simpa [hγ0, hφ0] using hw))
  have haff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j,
      countCliques G (y t) j = A j + B j * (γ t).1 + C j * (γ t).2 :=
    hγt.eventually haff
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      y t ∈ U ∧ 0 < (φ (γ t)).1 ∧ 0 < (φ (γ t)).2 ∧
      ∀ j, countCliques G (y t) j = A j + B j * (γ t).1 + C j * (γ t).2 :=
    hU_ev.and (hu_ev.and (hw_ev.and haff_ev))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hcount0 : ∀ j, countCliques G x j = A j + B j * c₀.1 + C j * c₀.2 := by
    have h0 := (hball (y := 0) (by simpa using hε)).2.2.2
    simpa [hy0, hγ0] using h0
  have hvec : ∀ t, |t| < ε →
      countCliques G (y t) = countCliques G x + t • (d₁ • B + d₂ • C) := by
    intro t ht
    have haff_t := (hball (y := t) (by simpa [Real.dist_eq] using ht)).2.2.2
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, haff_t j, hcount0 j, γ]
    ring
  have hmem : ∀ t, |t| < ε →
      y t ∈ {z | z ∈ U ∧ (∀ v, 0 ≤ z v) ∧ g (countCliques G z) = 0} := by
    intro t ht
    obtain ⟨hUt, hut, hwt, _⟩ := hball (y := t) (by simpa [Real.dist_eq] using ht)
    refine ⟨hUt, ?_, ?_⟩
    · intro v
      unfold y edit
      split_ifs
      · exact hut.le
      · exact hwt.le
      · exact hxD.2.1 v
    · rw [hvec t ht, add_comm, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, hxD.2.2, add_zero,
        map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have : d₁ * α + d₂ * β = 0 := by linarith
      rw [show g.linear B = α from rfl, show g.linear C = β from rfl, this, mul_zero]
  refine ⟨d₁, d₂, ε, hd_ne, hε, fun t ht => ?_⟩
  have hnt : |-t| < ε := by simpa using ht
  have hmid : (1 / 2 : ℝ) • countCliques G (y t) + (1 / 2 : ℝ) • countCliques G (y (-t)) =
      countCliques G x := by
    ext j
    rw [hvec t ht, hvec (-t) hnt]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hconc := hf.2 (Set.mem_univ (countCliques G (y t))) (Set.mem_univ (countCliques G (y (-t))))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [hmid] at hconc
  simp only [smul_eq_mul] at hconc
  have hft : f (countCliques G (y t)) = f (countCliques G x) :=
    le_antisymm (by linarith [hmin (y t) (hmem t ht), hmin (y (-t)) (hmem (-t) hnt), hconc])
      (hmin (y t) (hmem t ht))
  have hnorm := hmax (y t) (hmem t ht) hft
  rw [edit_sum_sq x huw] at hnorm
  linarith

/-- Proof of **Fact 2** (`SupportUniformClique`). -/
lemma support_uniform_clique_proof : SupportUniformClique := by
  intro V _ _ G _ U hU f hf g x D hxD hmin hmax
  have hclique : G.IsClique {v | 0 < x v} := by
    intro u hu w hw huw
    by_contra hnot
    obtain ⟨A, B, C, haff⟩ := countCliques_nonadj_affine G x huw hnot
    obtain ⟨d₁, d₂, ε, hd_ne, hε, hseg⟩ :=
      local_coord_segment G hU hf hxD hmin hmax huw hu hw id (x u, x w) rfl continuousAt_id
        A B C (Eventually.of_forall fun c j => haff c.1 c.2 j)
    let t : ℝ := ε / 2
    have ht : |t| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have hpos := hseg t ht
    have hneg := hseg (-t) (by simpa using ht)
    dsimp only [id_eq] at hpos hneg
    have hsq : 0 < (d₁ ^ 2 + d₂ ^ 2) * t ^ 2 := by
      have ht_pos : 0 < t := half_pos hε
      rcases hd_ne with hd | hd <;> positivity
    linarith
  refine ⟨hclique, fun u w hu hw => ?_⟩
  by_contra hne
  wlog hlt : x w < x u generalizing u w
  · exact this w u hw hu (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) hne)
  have huw : u ≠ w := fun h => hne (congrArg x h)
  let s₀ : ℝ := x u + x w
  let p₀ : ℝ := x u * x w
  let φ : ℝ × ℝ → ℝ × ℝ := fun c =>
    ((c.1 + Real.sqrt (c.1 ^ 2 - 4 * c.2)) / 2,
     (c.1 - Real.sqrt (c.1 ^ 2 - 4 * c.2)) / 2)
  have hdisc0 : s₀ ^ 2 - 4 * p₀ = (x u - x w) ^ 2 := by unfold s₀ p₀; ring
  have hφ0 : φ (s₀, p₀) = (x u, x w) := by
    have hsqrt : Real.sqrt (s₀ ^ 2 - 4 * p₀) = x u - x w := by
      rw [hdisc0, Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
    ext <;> dsimp only [φ] <;> rw [hsqrt] <;> unfold s₀ <;> ring
  have hφ_cont : ContinuousAt φ (s₀, p₀) := by unfold φ; fun_prop
  have hdisc_pos : ∀ᶠ c in 𝓝 (s₀, p₀), 0 < c.1 ^ 2 - 4 * c.2 := by
    have hcont : Continuous (fun c : ℝ × ℝ => c.1 ^ 2 - 4 * c.2) := by fun_prop
    refine hcont.continuousAt.tendsto.eventually (eventually_gt_nhds ?_)
    rw [hdisc0]
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  obtain ⟨A, B, D, hsym⟩ := countCliques_clique_sym_affine G x hxD.2.1 hclique huw hu hw
  have haff : ∀ᶠ c in 𝓝 (s₀, p₀), ∀ j,
      countCliques G (edit x u w (φ c).1 (φ c).2) j = A j + B j * c.1 + D j * c.2 := by
    refine hdisc_pos.mono fun c hc j => ?_
    rw [hsym]
    have hsq : Real.sqrt (c.1 ^ 2 - 4 * c.2) ^ 2 = c.1 ^ 2 - 4 * c.2 := Real.sq_sqrt hc.le
    have hsum : (φ c).1 + (φ c).2 = c.1 := by dsimp only [φ]; ring
    have hprod : (φ c).1 * (φ c).2 = c.2 := by
      dsimp only [φ]
      nlinarith
    rw [hsum, hprod]
  obtain ⟨d₁, d₂, ε₁, hd_ne, hε₁, hseg⟩ :=
    local_coord_segment G hU hf hxD hmin hmax huw hu hw φ (s₀, p₀) hφ0 hφ_cont A B D haff
  have hline_disc : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (s₀ + d₁ * t) ^ 2 - 4 * (p₀ + d₂ * t) := by
    have hcont : Continuous (fun t : ℝ => (s₀ + d₁ * t, p₀ + d₂ * t)) := by fun_prop
    have htend : Tendsto (fun t : ℝ => (s₀ + d₁ * t, p₀ + d₂ * t)) (𝓝 (0 : ℝ)) (𝓝 (s₀, p₀)) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact htend.eventually hdisc_pos
  obtain ⟨ε₂, hε₂, hdisc_ball⟩ := Metric.eventually_nhds_iff.mp hline_disc
  let t : ℝ := min ε₁ ε₂ / 2
  have ht_pos : 0 < t := half_pos (lt_min hε₁ hε₂)
  have ht1 : |t| < ε₁ := by
    rw [abs_of_pos ht_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
  have ht2 : |t| < ε₂ := by
    rw [abs_of_pos ht_pos]
    exact lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
  have hquad : ∀ s : ℝ, |s| < ε₁ → |s| < ε₂ →
      (s₀ + d₁ * s) ^ 2 - 2 * (p₀ + d₂ * s) ≤ s₀ ^ 2 - 2 * p₀ := by
    intro s hs1 hs2
    have hle := hseg s hs1
    have hd : 0 < (s₀ + d₁ * s) ^ 2 - 4 * (p₀ + d₂ * s) :=
      hdisc_ball (y := s) (by simpa [Real.dist_eq] using hs2)
    have hsq := Real.sq_sqrt hd.le
    have hsum_sq :
        (φ (s₀ + d₁ * s, p₀ + d₂ * s)).1 ^ 2 + (φ (s₀ + d₁ * s, p₀ + d₂ * s)).2 ^ 2 =
          (s₀ + d₁ * s) ^ 2 - 2 * (p₀ + d₂ * s) := by
      dsimp only [φ]
      nlinarith
    have h0_sq : (x u) ^ 2 + (x w) ^ 2 = s₀ ^ 2 - 2 * p₀ := by unfold s₀ p₀; ring
    linarith
  have hpos := hquad t ht1 ht2
  have hneg := hquad (-t) (by simpa using ht1) (by simpa using ht2)
  have hd1 : d₁ = 0 := by
    by_contra h
    have : 0 < d₁ ^ 2 * t ^ 2 := by positivity
    linarith
  subst hd1
  have hd2 : d₂ = 0 := by
    have : d₂ * t = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right ht_pos.ne'
  exact hd_ne.elim (fun h => h rfl) (fun h => h hd2)

end Fact1And2

end Lemmata.CliqueDensity
