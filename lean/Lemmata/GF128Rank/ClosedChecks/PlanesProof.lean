module

public import Lemmata.GF128Rank.ProjectedRank13
public import Lemmata.GF128Rank.ClosedChecks.PlanesCompute

@[expose] public section

namespace Lemmata.GF128Rank.ClosedChecks

def coversPlaneTasks (tasks : List PlaneTask) : Bool :=
  (List.range anchorRecords.length).all fun i =>
    tasks.contains (.thirteen, i) && tasks.contains (.three, i) && tasks.contains (.five, i)

private theorem checkedPlaneTasks {tasks : List PlaneTask}
    (hcover : coversPlaneTasks tasks = true) (hcheck : tasks.all PlaneTask.check = true)
    (i : Nat) (hi : i < anchorRecords.length) :
    PlaneTask.check (.thirteen, i) = true ∧ PlaneTask.check (.three, i) = true ∧
      PlaneTask.check (.five, i) = true := by
  have h := List.all_eq_true.mp hcover i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨List.all_eq_true.mp hcheck _ h.1.1,List.all_eq_true.mp hcheck _ h.1.2,
    List.all_eq_true.mp hcheck _ h.2⟩

theorem planeCatalogue_of_tasks {tasks : List PlaneTask}
    (hcover : coversPlaneTasks tasks = true) (hcheck : tasks.all PlaneTask.check = true) :
    ∀ a ∈ rank13Agenda, ∀ t ∈ rank13Triangles a, Rank13StarCertificate ExcludesStar13 a t := by
  intro a ha
  rw [rank13Agenda_records] at ha
  obtain ⟨row,hr,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  have hc := (checkedPlaneTasks hcover hcheck i hi).1
  obtain ⟨⟨b,c⟩,rows⟩ := row
  simp only [PlaneTask.check, List.getElem?_eq_getElem hi, he] at hc
  exact checkRank13ProjectedAnchor_sound a (List.all_eq_true.mp hc a ha)

theorem planeRank14_of_tasks {tasks : List PlaneTask}
    (hcover : coversPlaneTasks tasks = true) (hcheck : tasks.all PlaneTask.check = true) :
    TypeThreeCheckedBoxes ∧ TypeFiveCheckedBoxes := by
  have both (b c : BitVec 7) (h : (b,c) ∈ planeRepresentatives) :
      typeThreeProjectedPlane (wordPlane b c) = true ∧ typeFiveProjectedPlane (wordPlane b c) = true := by
    rw [← anchorRecords_keys] at h
    obtain ⟨row,hr,hrow⟩ := List.mem_map.mp h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
    have hc := (checkedPlaneTasks hcover hcheck i hi).2
    obtain ⟨⟨b',c'⟩,rows⟩ := row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hrow
    simpa only [PlaneTask.check, List.getElem?_eq_getElem hi, he, wordPlane] using hc
  exact ⟨typeThreeCheckedBoxes_of_projected (fun b c h => (both b c h).1),
    typeFiveCheckedBoxes_of_projected (fun b c h => (both b c h).2)⟩

end Lemmata.GF128Rank.ClosedChecks
