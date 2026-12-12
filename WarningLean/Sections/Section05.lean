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

example : independentOfTheFacts breaksSubletting sharedLiterally sharedAsAHome night :=
  subletting_clause_is_independent night (by decide) rfl

example : breaksSubletting sharedAsAHome { night with sleptOver := true } := rfl
