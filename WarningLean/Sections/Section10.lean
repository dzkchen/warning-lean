import WarningLean.Incident

/-- 10.1 Cleaning, p. 13: "You are responsible for maintaining an acceptable level of cleanliness in
  your residence space. This responsibility applies not only to your individual bedroom but also to
  all common areas you use within the residence, including TV lounges, game rooms, washrooms,
  cafeterias, and other shared spaces." -/
def leftACommonAreaMessy (n : Night) : Prop := n.place.commonArea = true ∧ n.leftMessy = true

/-- 10.2 Pest control, p. 13: "Students who suspect a case of bedbugs should immediately notify
  their Residence Front Desk or Residence Facility Coordinator. Students should not move to a
  friend's room, floor lounge, or take their belongings anywhere else." -/
def broughtBedbugsToTheLounge (n : Night) : Prop := n.bedbugs = true ∧ n.place = .floorLounge

theorem the_lounge_was_left_as_found (n : Night) (lounge_left_as_found : n.leftMessy = false) :
    ¬ leftACommonAreaMessy n := by
  simp [leftACommonAreaMessy, lounge_left_as_found]

theorem nobody_brought_bedbugs_to_the_lounge (n : Night) (no_bedbugs : n.bedbugs = false) :
    ¬ broughtBedbugsToTheLounge n := by
  simp [broughtBedbugsToTheLounge, no_bedbugs]

example : ¬ leftACommonAreaMessy night ∧ ¬ broughtBedbugsToTheLounge night :=
  ⟨the_lounge_was_left_as_found night rfl, nobody_brought_bedbugs_to_the_lounge night rfl⟩

example : leftACommonAreaMessy { night with leftMessy := true } ∧
    broughtBedbugsToTheLounge { night with bedbugs := true } :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
