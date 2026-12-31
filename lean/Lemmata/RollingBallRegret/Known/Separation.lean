module

public import Lemmata.RollingBallRegret.Known.Prefix
public import Mathlib.Tactic

/-! A future atom either loses to the public points, or loses to the
front atom by the full support tolerance of the spindle. -/

@[expose] public section
noncomputable section
namespace Lemmata.RollingBallRegret.Known.Setup
open Minimax Real
open scoped RealInnerProductSpace
variable {k Q : ℕ} {D r : ℝ} {kind : PublicSet} (P : Setup k D r kind) {F G : Labels k Q}

theorem agree_answer {i : ℕ} (hi : i < k*k) (h : Agree F G (2*i+1)) :
    (P.oracle F (i+1)).answer = (P.oracle G (i+1)).answer := by
  have he : prefixAtoms F P.w P.hk (i+1) = prefixAtoms G P.w P.hk (i+1) := by
    apply List.map_congr_left
    intro s hs
    have := List.mem_range.mp hs
    exact agree_atom _ (h.mono (by rw [stamp_slot P.hk (by omega)]; omega)) _
  have eq : P.points F (i+1) = P.points G (i+1) := by unfold points; rw [he]
  funext q
  exact (P.data G _).answer_stable P.width P.hr (P.data F _) _ _ eq.ge
    (fun _ _ hy hn => (hn (eq.le hy)).elim)

theorem half_margin {x y z : ℝ} {i j : Slot k} (h : stamp i < stamp j)
    (hi : |x - decay i * z| ≤ P.δ) (hj : |y - decay j * z| ≤ P.δ) :
    y + P.δ ≤ P.β / 2 ∨ y + P.δ ≤ x := by
  by_cases hb : y + P.δ ≤ P.β / 2
  · exact .inl hb
  right
  have hd := P.delta_pos
  have hu := P.delta_le
  have hz : P.β / 2 - 2 * P.δ ≤ decay j * z := by linarith [(abs_le.mp hj).2]
  have hz' : 0 ≤ z := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ decay j * z)
    (by linarith [(decay_bounds j).1])
  have hl := hz.trans (mul_le_of_le_one_left hz' (decay_bounds j).2)
  have he : P.δ * (100 * (k : ℝ) ^ 2) = P.β := div_mul_cancel₀ _ (by have := P.hk; positivity)
  have hg : 3 * P.δ ≤ 1 / (16 * (k : ℝ) ^ 2) * z := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by have := P.hk; positivity)]
    linarith
  linarith only [hg.trans (mul_le_mul_of_nonneg_right (decay_gap h) hz'),
    (abs_le.mp hi).1, (abs_le.mp hj).2]

theorem margin {x y z : ℝ} {i j : Slot k} (h : stamp i < stamp j)
    (hi : |x - decay i * z| ≤ P.δ) (hj : |y - decay j * z| ≤ P.δ) :
    y + P.δ ≤ P.β ∨ y + P.δ ≤ x := by
  exact (P.half_margin h hi hj).imp_left fun he => by linarith [P.beta_pos]

theorem stable {i c : ℕ} (hi : i < c) (hc : c ≤ k*k) {q : Space (dimension k Q)}
    (clean : ∀ h, 2*i < arrival h →
      |(-unitDirection q) (coordBlock k Q h (F h))| ≤ P.η) :
    (P.oracle F c).answer q = (P.oracle F (i+1)).answer q := by
  apply (P.data F (i+1)).answer_stable P.width P.hr (P.data F c)
  · intro y hy
    rw [P.mem_points] at hy ⊢
    exact hy.imp_right fun h => h.imp_right fun h => h.imp_right fun ⟨j,hj,he⟩ =>
      ⟨j,hj.trans_le hi,he⟩
  intro hq y hy hn
  rw [P.mem_points] at hy hn
  rcases hy with h | h | h | ⟨j,hj,rfl⟩
  · exact (hn (.inl h)).elim
  · exact (hn (.inr (.inl h))).elim
  · exact (hn (.inr (.inr (.inl h)))).elim
  have hij : i < j := by
    by_contra! h
    exact hn (.inr (.inr (.inr ⟨j,by omega,rfl⟩)))
  let v := -unitDirection q
  have hv : ‖v‖ = 1 := by rw [norm_neg,norm_unitDirection hq]
  let I := slotAt P.hk i
  have hs : stamp I = i := stamp_slot P.hk (hi.trans_le hc)
  let z := P.a * ⟪v,signalPart (directionFrame F) I.1⟫
  have err (l : Slot k) (hl : stamp I ≤ stamp l) :
      |⟪v,atom (directionFrame F) P.w l⟫ - decay l * z| ≤ P.δ := by
    apply (tail_approx_of_coords P.w_pos hl (E := P.η) ?_).trans_eq
    · exact mul_div_cancel₀ _ (by have := P.a_pos; have := P.w_pos; positivity :
        1 + P.a * k + P.w ≠ 0)
    intro h hh
    rw [block_value]
    exact clean h (hs ▸ hh)
  have lt : stamp I < stamp (slotAt P.hk j) := by rw [hs,stamp_slot P.hk (hj.trans_le hc)]; exact hij
  rcases P.half_margin lt (err I le_rfl) (err _ lt.le) with h | h
  · obtain ⟨y,hy,he,_⟩ := kind.support P.beta_pos.le hv
    exact ⟨y,(P.mem_points F).mpr (.inl hy),h.trans he⟩
  exact ⟨_,(P.mem_points F).mpr (.inr (.inr (.inr ⟨i,by omega,rfl⟩))),h⟩

end Lemmata.RollingBallRegret.Known.Setup
end
