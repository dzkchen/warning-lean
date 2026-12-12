import WarningLean.Incident

/-- 5.3 Subletting, p. 7: "Your room and any other space in residence cannot be shared with, or
  sublet to, another person." We leave "shared" open: read literally, any two people in one space
  share it, and read as occupancy, someone else has to live there. -/
def breaksSubletting (shared : Night → Prop) (n : Night) : Prop := shared n

def sharedLiterally (n : Night) : Prop := 2 ≤ n.players

def sharedAsAHome (n : Night) : Prop := n.sleptOver = true

theorem subletting_clause_is_independent (n : Night)
    (more_than_one : 2 ≤ n.players) (nobody_slept_over : n.sleptOver = false) :
    independentOfTheFacts breaksSubletting sharedLiterally sharedAsAHome n := by
  simp [independentOfTheFacts, breaksSubletting, sharedLiterally, sharedAsAHome, more_than_one,
    nobody_slept_over]

def occupiedByOthers (occupies : Night → Prop) (n : Night) : Prop :=
  n.place.residenceRoom n.repurposed = true ∧ occupies n

theorem nobody_else_occupied_a_residence_room (n : Night) (occupies : Night → Prop)
    (in_the_lounge : n.place = .floorLounge) (ordinary_lounge : n.repurposed = false) :
    ¬ occupiedByOthers occupies n := by
  simp [occupiedByOthers, in_the_lounge, ordinary_lounge, Space.residenceRoom]

example : independentOfTheFacts breaksSubletting sharedLiterally sharedAsAHome night :=
  subletting_clause_is_independent night (by decide) rfl

example : breaksSubletting sharedAsAHome { night with sleptOver := true } := rfl

example : ∀ occupies, ¬ occupiedByOthers occupies night :=
  fun occupies => nobody_else_occupied_a_residence_room night occupies rfl rfl

example : occupiedByOthers (fun _ => True) { night with place := .bedroom } := ⟨rfl, trivial⟩
