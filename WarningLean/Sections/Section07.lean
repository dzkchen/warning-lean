import WarningLean.Incident

/-- 7.1 Keys, p. 10: "You are prohibited from lending your assigned key(s) to any individual
  (including family members) under any circumstance." -/
def lentAKey (n : Night) : Prop := n.keysLent = true

/-- 7.4 Locks, p. 10: "Extra locks of any kind are not permitted on doors, windows, or
  furnishings." -/
def addedALock (n : Night) : Prop := n.extraLocks = true

def leftKeysWhereTheyMayBeTaken (n : Night) : Prop := n.keysLeftOut = true

def lockingTheDoorIsRequired : Bool := false

def unreportedHazard (reported : Night → Prop) (n : Night) : Prop :=
  n.hazardSeen = true ∧ ¬ reported n

theorem no_key_was_left_out (n : Night) (keys_kept_safe : n.keysLeftOut = false) :
    ¬ leftKeysWhereTheyMayBeTaken n ∧ lockingTheDoorIsRequired = false := by
  simp [leftKeysWhereTheyMayBeTaken, lockingTheDoorIsRequired, keys_kept_safe]

theorem no_hazard_report_was_owed (n : Night) (reported : Night → Prop)
    (no_hazard_seen : n.hazardSeen = false) : ¬ unreportedHazard reported n := by
  simp [unreportedHazard, no_hazard_seen]

theorem nobody_lent_a_key (n : Night) (no_keys_lent : n.keysLent = false) : ¬ lentAKey n := by
  simp [lentAKey, no_keys_lent]

theorem nobody_added_a_lock (n : Night) (no_extra_locks : n.extraLocks = false) :
    ¬ addedALock n := by
  simp [addedALock, no_extra_locks]

example : ¬ lentAKey night ∧ ¬ addedALock night ∧ ¬ leftKeysWhereTheyMayBeTaken night ∧
    ∀ reported, ¬ unreportedHazard reported night :=
  ⟨nobody_lent_a_key night rfl, nobody_added_a_lock night rfl, (no_key_was_left_out night rfl).1,
    fun reported => no_hazard_report_was_owed night reported rfl⟩

example : lentAKey { night with keysLent := true } ∧
    addedALock { night with extraLocks := true } ∧
    leftKeysWhereTheyMayBeTaken { night with keysLeftOut := true } ∧
    unreportedHazard (fun _ => False) { night with hazardSeen := true } :=
  ⟨rfl, rfl, rfl, rfl, fun h => h⟩
