import WarningLean.Incident

/-- 7.1 Keys, p. 10: "You are prohibited from lending your assigned key(s) to any individual
  (including family members) under any circumstance." -/
def lentAKey (n : Night) : Prop := n.keysLent = true

/-- 7.4 Locks, p. 10: "Extra locks of any kind are not permitted on doors, windows, or
  furnishings." -/
def addedALock (n : Night) : Prop := n.extraLocks = true

theorem nobody_lent_a_key (n : Night) (no_keys_lent : n.keysLent = false) : ¬ lentAKey n := by
  simp [lentAKey, no_keys_lent]

theorem nobody_added_a_lock (n : Night) (no_extra_locks : n.extraLocks = false) :
    ¬ addedALock n := by
  simp [addedALock, no_extra_locks]

example : ¬ lentAKey night ∧ ¬ addedALock night :=
  ⟨nobody_lent_a_key night rfl, nobody_added_a_lock night rfl⟩

example : lentAKey { night with keysLent := true } ∧
    addedALock { night with extraLocks := true } :=
  ⟨rfl, rfl⟩
