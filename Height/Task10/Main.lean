module

public import Height.Round3
public import Height.Round2Results
public import Height.Task10.Extraction
public import Height.Task10.Temporary

@[expose] public section

namespace Height.Work10

theorem extraction : Removal.ExtractionGoal :=
  extraction_of_strips Height.strips

theorem result : Height.Task10 := ⟨extraction, temporary⟩

end Height.Work10
