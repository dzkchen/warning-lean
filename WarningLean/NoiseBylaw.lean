import WarningLean.Incident

def inWindow (a b : Nat) (n : Night) : Prop := n.start < b ∧ a < n.finish

structure BylawCase where
  isNoise : Night → Prop
  clearlyAudibleAtReception : Night → Prop
  amplified : Night → Prop
  yelling : Night → Prop

def bylawBreach (r : BylawCase) (n : Night) : Prop :=
  r.isNoise n ∧ r.clearlyAudibleAtReception n ∧
    ((r.amplified n ∧ inWindow 17 31 n) ∨ (r.yelling n ∧ inWindow 23 31 n))

def inQuietHours (n : Night) : Prop := 23 ≤ n.start ∨ 23 < n.finish

theorem the_clock_does_not_help (r : BylawCase) (n : Night)
    (starts_at_eleven : n.start = 23) (ends_at_three : n.finish = 27) :
    bylawBreach r n ↔
      r.isNoise n ∧ r.clearlyAudibleAtReception n ∧ (r.amplified n ∨ r.yelling n) := by
  simp [bylawBreach, inWindow, starts_at_eleven, ends_at_three]

theorem the_game_was_in_quiet_hours (n : Night) (starts_at_eleven : n.start = 23) :
    inQuietHours n := by
  simp [inQuietHours, starts_at_eleven]

example : night.start = 23 ∧ night.finish = 27 := ⟨rfl, rfl⟩

example : ¬ bylawBreach ⟨fun _ => True, fun _ => True, fun _ => True, fun _ => True⟩
    { night with start := 12, finish := 16 } := by
  simp [bylawBreach, inWindow]

example : inWindow 23 31 { night with start := 22, finish := 24 } ∧
    inQuietHours { night with start := 22, finish := 24 } ∧
    ¬ inQuietHours { night with start := 12, finish := 16 } := by
  simp [inWindow, inQuietHours]
