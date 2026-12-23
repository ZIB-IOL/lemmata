module

public import Lemmata.TspBounds.TspKit.PrismMarkedDecay

@[expose] public section

namespace Lemmata.TspBounds

/-! Transfer any verified population inequality for these marks to
the integer and general symmetric metric formulation bounds. -/
noncomputable section
namespace Prism.Strata
open Filter Gain
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {l n : ℕ} {a g : ℝ}

def Covered := ∀ {L : Type} [Fintype L] [Nonempty L] (w : L → Scalar.Label), Enough w

lemma plan_exists [NeZero n] (h : Covered) : Nonempty (Schedule l n) := by
  have hh (z : Kinds l n) := Plan.exists_ready (h (Scalar.label ∘ z))
  choose p hp using hh
  exact ⟨p,hp⟩

theorem of_marked (h : Covered) (ha : AllowsMarked a) (hg : Budget a g) : Both g := by
  obtain ⟨l,hl,c,hc,hr⟩ := Decay.choose Link.Grid
  have : NeZero l := ⟨hl.ne'⟩
  apply of_rare hg hl
  filter_upwards [Decay.fast hc hr,eventually_gt_atTop (0:ℕ)] with n he hn
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s⟩ := plan_exists (l := l) (n := n) h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (s.first_moment ha) (by positivity)) he

end Prism.Strata
