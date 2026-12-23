module

public import Lemmata.TspBounds.TspKit.Ten.Menu
public import Lemmata.TspBounds.TspKit.Ten.Price
public import Lemmata.TspBounds.TspKit.Ten.Adaptive
public import Lemmata.TspBounds.TspKit.PrismStrataMoments

@[expose] public section

namespace Lemmata.TspBounds

/-! Interpretation of the shared recipe in each price regime. -/
noncomputable section
namespace Prism.Strata.Shared
open TspKit TspKit.Directed
open Tensor.Pack.Ten
open Chart (Input Menu Recipe Corner sign spacing)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def phase (d : Stage) : Phase := ⟨index d,by cases d <;> simp [index]⟩
lemma data (d : Stage) : Menu.Data (menu d) Warp.logX Chart.logY (rate (phase d)) := by
  refine ⟨fun a => Warp.tx_le a.1,fun a => Chart.cx_le a.2,fun a => ?_⟩
  change (Q:ℝ) * (rate (phase d) a - ((15:ℤ):ℝ)/100000000) ≤
    (billAt (index d) a.1.val a.2.val : ℝ)
  norm_num [Q,rate,Tensor.Pack.gap,bill,phase]
  linarith

lemma pays_mono {w n g u} (hg : g ≤ u) (h : pays w n u = true) : pays w n g = true := by
  apply decide_eq_true
  exact le_trans (Int.mul_le_mul_of_nonneg_right
    (add_le_add (Int.mul_le_mul_of_nonneg_right hg (by decide : 0 ≤ Q)) le_rfl)
    (by decide : 0 ≤ spacing)) (of_decide_eq_true h)

lemma test_of {d : Stage} {w : Recipe} {t b g}
    (h : shared w t b = true) (p : pays w (index d) g = true) :
    (menu d).test w t b g = true := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨ha,hb,hc,hd,he,hf,of_decide_eq_true p⟩

lemma select {d : Stage} (hd : d ≠ .plain) (w : Recipe) (g : Stage → ℤ)
    (hi : pays w 0 (g .internal) = true)
    (hl : pays w 1 (max (g (.lo false)) (g (.lo true))) = true)
    (hu : pays w 2 (max (g (.hi false)) (g (.hi true))) = true)
    (hm : pays w 3 (g .marked) = true) : pays w (index d) (g d) = true := by
  cases d with
  | plain => exact False.elim (hd rfl)
  | internal => exact hi
  | lo j =>
    cases j
    · exact pays_mono (le_max_left _ _) hl
    exact pays_mono (le_max_right _ _) hl
  | hi j =>
    cases j
    · exact pays_mono (le_max_left _ _) hu
    exact pays_mono (le_max_right _ _) hu
  | marked => exact hm

lemma same_offer (d : Stage) : (menu d).offer = (menu .internal).offer := by
  unfold Menu.offer Menu.picksT Menu.picksB menu
  rfl
lemma sameT (d : Stage) : (menu d).T = (menu .internal).T := by
  have he : (menu d).internal = (menu .internal).internal := by unfold menu; rfl
  exact congrArg (fun (f : Input → Form) i u v => -(f i).upper u v) he
lemma sameB (d : Stage) : (menu d).B = (menu .internal).B := by
  have he : (menu d).external = (menu .internal).external := by unfold menu; rfl
  exact congrArg (fun (f : Input → Bool → Form) i u v =>
    -max ((f i false).upper u v) ((f i true).upper u v)) he

lemma one_corner {i : Input} {d : Stage} (hd : d ≠ .plain) (a : Corner)
    (h : check i (sign a.1) (sign a.2) = true) : (menu d).proposal i a = true := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hc,hi⟩,hl⟩,hu⟩,hm⟩ := h
  rw [Menu.proposal]
  simp only [same_offer d,sameT d,sameB d]
  exact test_of hc (select hd _ (fun j => (Stage.fee i j).upper (sign a.1) (sign a.2)) hi hl hu hm)

lemma accepted {i : Input} {d : Stage} (hd : d ≠ .plain) (h : accept i = true) :
    (menu d).accepted i = true := by
  simp only [accept,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp,h0⟩,h1⟩,h2⟩,h3⟩ := h
  have hb := Stage.valid_base .internal hp
  simp only [Menu.accepted,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,one_corner hd _ h0⟩,one_corner hd _ h1⟩,one_corner hd _ h2⟩,one_corner hd _ h3⟩
  cases d <;> first | exact hb | exact hp

end Prism.Strata.Shared
