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

def leftASharedSpaceUnwelcoming (n : Night) : Prop :=
  n.place.commonArea = true ∧ (n.leftMessy = true ∨ n.damage = true)

inductive PestDuty where
  | reportSuspectedBedbugs | reportHouseholdPests | reportSeriousPests | joinTheTreatment
  deriving DecidableEq, Repr

def brokeAPestDuty (broken : PestDuty → Night → Prop) (n : Night) : Prop := ∃ d, broken d n

theorem the_lounge_was_kept_sanitary_and_nothing_was_billed (n : Night)
    (lounge_left_as_found : n.leftMessy = false) (nothing_damaged : n.damage = false) :
    ¬ leftASharedSpaceUnwelcoming n := by
  simp [leftASharedSpaceUnwelcoming, lounge_left_as_found, nothing_damaged]

theorem every_pest_duty_was_kept (n : Night) (broken : PestDuty → Night → Prop)
    (no_pest_duty_broken : ∀ d, ¬ broken d n) : ¬ brokeAPestDuty broken n :=
  fun ⟨d, h⟩ => no_pest_duty_broken d h

example : ¬ leftACommonAreaMessy night ∧ ¬ broughtBedbugsToTheLounge night :=
  ⟨the_lounge_was_left_as_found night rfl, nobody_brought_bedbugs_to_the_lounge night rfl⟩

example : leftACommonAreaMessy { night with leftMessy := true } ∧
    broughtBedbugsToTheLounge { night with bedbugs := true } :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

example : ¬ leftASharedSpaceUnwelcoming night ∧ ¬ brokeAPestDuty (fun _ _ => False) night :=
  ⟨the_lounge_was_kept_sanitary_and_nothing_was_billed night rfl rfl,
    every_pest_duty_was_kept night _ (fun _ h => h)⟩

example : leftASharedSpaceUnwelcoming { night with damage := true } ∧
    brokeAPestDuty (fun d _ => d = .reportHouseholdPests) night :=
  ⟨⟨rfl, Or.inr rfl⟩, ⟨_, rfl⟩⟩
