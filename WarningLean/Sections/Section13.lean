import WarningLean.Incident

/-- 13.1 Enforcing the rules, p. 20: "When you accept your residence contract, you agree to abide by
  the direction and authority of Residence Life staff." -/
def defiedStaffDirection (n : Night) : Prop := n.compliedWithStaff = false

/-- 13.2 Resident responsibilities, p. 21: "Residents must comply with requests made by Campus
  Housing staff and University of Waterloo officials." -/
def ignoredARequest (n : Night) : Prop := n.compliedWithStaff = false

theorem staff_direction_was_followed (n : Night)
    (complied_with_staff : n.compliedWithStaff = true) :
    ¬ defiedStaffDirection n := by
  simp [defiedStaffDirection, complied_with_staff]

theorem every_request_was_met (n : Night) (complied_with_staff : n.compliedWithStaff = true) :
    ¬ ignoredARequest n := by
  simp [ignoredARequest, complied_with_staff]

example : ¬ defiedStaffDirection night ∧ ¬ ignoredARequest night :=
  ⟨staff_direction_was_followed night rfl, every_request_was_met night rfl⟩

example : defiedStaffDirection { night with compliedWithStaff := false } ∧
    ignoredARequest { night with compliedWithStaff := false } :=
  ⟨rfl, rfl⟩
