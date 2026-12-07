module

public import Lemmata.GF128Rank.AnchorAgenda
public import Lemmata.GF128Rank.AnchorAgendaDataCompute

@[expose] public section

namespace Lemmata.GF128Rank

def rank13Agenda : List Rank13Anchor :=
  planeRepresentatives.flatMap fun (b,c) => generatedAnchorAgenda b c

theorem rank13Agenda_records : rank13Agenda = anchorRecords.flatMap Prod.snd := by
  simp [rank13Agenda, anchorRecords, List.flatMap_map, Function.comp_def]

theorem anchorRecords_keys : anchorRecords.map Prod.fst = planeRepresentatives := by
  simp [anchorRecords, Function.comp_def]

/-- Every eligible common form occurs in the generated agenda. -/
theorem rank13Agenda_covers : Rank13AnchorCoverage rank13Agenda := by
  intro b c hb f hf
  let a : Rank13Anchor := ⟨1,b,c,1 ^^^ b ^^^ c,f⟩
  have ha : a ∈ generatedAnchorAgenda b c := by
    refine List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨mem_allFieldWords f, ?_⟩,rfl⟩
    exact (checkAnchorCommon_iff (wordPlane b c) f).mpr hf
  refine ⟨a, ?_, rfl, List.Perm.refl (wordPlane b c)⟩
  unfold rank13Agenda
  rw [List.mem_flatMap]
  refine ⟨(b,c),hb,?_⟩
  simpa only using ha

end Lemmata.GF128Rank
