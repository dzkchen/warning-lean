import WarningLean.Incident

/-- 8.1 Room, p. 10: "Students are not permitted to relocate shared community furniture into their
  own unit or bedroom." -/
def movedCommunityFurniture (n : Night) : Prop := n.furnitureMoved = true

/-- 8.4 Air-conditioning, p. 11: "Air-conditioning units are not permitted in residence." -/
def installedAnAirConditioner (n : Night) : Prop := n.airConditioner = true

/-- 8.5 Damage and loss, p. 11: "In some circumstances, you and other students in your building or
  area may be held accountable for damage to that building or area." -/
def damagedTheArea (n : Night) : Prop := n.damage = true

/-- 8.7 Mold, p. 11: "Should a student believe mold is present in the room or common spaces,
  students must report this information to their residence facilities staff who will work towards
  resolving the issue." Whether a report was made is the parameter reported, and the result holds
  for every value of it. -/
def unreportedMold (reported : Night → Prop) (n : Night) : Prop :=
  n.moldSeen = true ∧ ¬ reported n

theorem the_lounge_furniture_stayed_put (n : Night)
    (furniture_stayed_in_the_lounge : n.furnitureMoved = false) : ¬ movedCommunityFurniture n := by
  simp [movedCommunityFurniture, furniture_stayed_in_the_lounge]

theorem no_air_conditioner_was_installed (n : Night)
    (no_air_conditioner : n.airConditioner = false) : ¬ installedAnAirConditioner n := by
  simp [installedAnAirConditioner, no_air_conditioner]

theorem nothing_was_damaged (n : Night) (nothing_damaged : n.damage = false) :
    ¬ damagedTheArea n := by
  simp [damagedTheArea, nothing_damaged]

theorem no_mold_report_was_owed (n : Night) (reported : Night → Prop)
    (no_mold_seen : n.moldSeen = false) : ¬ unreportedMold reported n := by
  simp [unreportedMold, no_mold_seen]

example : ¬ movedCommunityFurniture night ∧ ¬ installedAnAirConditioner night ∧
    ¬ damagedTheArea night ∧ ∀ reported, ¬ unreportedMold reported night :=
  ⟨the_lounge_furniture_stayed_put night rfl, no_air_conditioner_was_installed night rfl,
    nothing_was_damaged night rfl, fun reported => no_mold_report_was_owed night reported rfl⟩

example : movedCommunityFurniture { night with furnitureMoved := true } ∧
    installedAnAirConditioner { night with airConditioner := true } ∧
    damagedTheArea { night with damage := true } ∧
    unreportedMold (fun _ => False) { night with moldSeen := true } :=
  ⟨rfl, rfl, rfl, rfl, fun h => h⟩
