module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Orbit

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Average the orbit bound in the original layer distribution. A polynomial
fraction of the middle layer has the required low probability of a miss.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

omit [DecidableEq V] in
lemma layer_congr {f g : Finset V → ℝ} (h : ∀ X ∈ G.powersetCard s, f X = g X) :
    layer G s f = layer G s g := by rw [layer,layer,sum_congr rfl h]

omit [DecidableEq V] in
lemma layer_post (G : Finset V) (s : ℕ) (v : ℝ) (f : Finset V → ℝ) :
    layer G s (fun X => f X * v) = layer G s f * v := by
  rw [layer,layer,← sum_mul,div_mul_eq_mul_div]

omit [DecidableEq V] in
lemma layer_avg {ι : Type} [Fintype ι] (G : Finset V) (s : ℕ) (f : Finset V → ι → ℝ) :
    layer G s (fun U => avg (f U)) = avg (fun i => layer G s (fun U => f U i)) := by
  unfold layer BranchingDraw.avg
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

lemma push_layer (p : ↥(perms G)) (S : Finset V) (s : ℕ) (f : Finset V → ℝ) :
    layer S s (fun X => f (push p X)) = layer (push p S) s f := by
  have hh (X : Finset V) : push p X = X.map p.val.toEmbedding := by rw [map_eq_image]; rfl
  simp only [layer,hh,powersetCard_map,sum_map,card_map]
  rfl

def triple (G : Finset V) (s m a : ℕ) (f : Finset V → Finset V → Finset V → ℝ) :=
  layer G m (fun U => layer U s (fun S => layer G a (f S U)))

omit [DecidableEq V] in
lemma triple_mono {f g : Finset V → Finset V → Finset V → ℝ}
    (h : ∀ U ∈ G.powersetCard m, ∀ S ∈ U.powersetCard s, ∀ C ∈ G.powersetCard a,
      f S U C ≤ g S U C) :
    triple G s m a f ≤ triple G s m a g :=
  layer_mono fun U hu => layer_mono fun S hs => layer_mono (h U hu S hs)

lemma triple_avg [Fintype V] (G : Finset V) (s m a : ℕ)
    (f : Finset V → Finset V → Finset V → ℝ) :
    triple G s m a (fun S U C => avg (fun p : ↥(perms G) =>
        f (push p S) (push p U) (push p C))) = triple G s m a f := by
  unfold triple
  simp_rw [layer_avg]
  apply avg_one
  intro p
  simp_rw [push_layer p G a,push_ground]
  have he (U : Finset V) : layer U s (fun S =>
      layer G a (f (push p S) (push p U))) =
      layer (push p U) s (fun S => layer G a (f S (push p U))) :=
    push_layer p U s (fun S => layer G a (f S (push p U)))
  simp_rw [he]
  rw [push_layer p G m (fun U => layer U s (fun S => layer G a (f S U))),push_ground]

lemma common_mean (hs : s ≤ m) (hm : m ≤ G.card) (f : Finset V → ℝ) :
    layer G m (fun U => layer U s f) = layer G s f := by
  rw [nested_average G hs (fun _ S => f S)]
  apply layer_congr
  intro S hS
  obtain ⟨hS,hc⟩ := mem_powersetCard.mp hS
  exact layer_const (by rw [card_sdiff_of_subset hS,hc]; omega) _

def density (G : Finset V) (s : ℕ) (B : Finset (Finset V)) :=
  layer G s (fun S => test (S ∈ B))

def riskAt (G : Finset V) (a : ℕ) (B : Finset (Finset V)) (U : Finset V) :=
  layer G a (fun C => test (Miss B U C))

lemma shadow [Fintype V] (hd : 0 < d) (hs : d*a+a ≤ s)
    (hm : s+d*a+a ≤ m) (hg : m ≤ G.card) (B : Finset (Finset V)) (K : ℕ) :
    layer G m (fun U => density U s B * riskAt G a B U) ≤
      density G s B * (K/(d:ℝ)) + (1/2:ℝ)^K := by
  have ha : a ≤ G.card := by omega
  have hsm : s ≤ m := by omega
  have h : triple G s m a (fun S U C =>
      avg (fun p : ↥(perms G) => loss B (push p S) (push p U) (push p C))) ≤
      triple G s m a (fun S _ _ =>
        avg (fun p : ↥(perms G) => test (push p S ∈ B)) * (K/(d:ℝ)) + (1/2:ℝ)^K) := by
    apply triple_mono
    intro U hu S hS C hc
    obtain ⟨hU,huc⟩ := mem_powersetCard.mp hu
    obtain ⟨hsub,hsc⟩ := mem_powersetCard.mp hS
    obtain ⟨hcg,hac⟩ := mem_powersetCard.mp hc
    have hh := card_union_le S C
    obtain ⟨b⟩ := board_exists (d := d) (le_trans (by rw [hac]; omega) (le_card_sdiff C S))
      (le_trans (by rw [hac]; omega) (le_card_sdiff (S ∪ C) U)) hsub hU hcg
    exact orbit_bound b hd K B
  have eq : triple G s m a (fun S _ _ => avg (fun p : ↥(perms G) =>
      test (push p S ∈ B)) * (K/(d:ℝ)) + (1/2:ℝ)^K) =
      density G s B * (K/(d:ℝ)) + (1/2:ℝ)^K := by
    have he := triple_avg G s m a (fun S _ _ => test (S ∈ B) * (K/(d:ℝ)) + (1/2:ℝ)^K)
    simp only [avg_add,avg_post,avg_const] at he
    rw [he]
    simp only [triple,layer_const ha]
    rw [common_mean hsm hg,layer_add,layer_post,layer_const (hsm.trans hg)]
    rfl
  rw [eq,triple_avg G s m a (loss B)] at h
  unfold triple loss at h
  simp only [test_both,layer_scale,layer_post] at h
  exact h

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound
