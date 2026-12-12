import WarningLean.Incident

/-- 13.1 Enforcing the rules, p. 20: "When you accept your residence contract, you agree to abide by
  the direction and authority of Residence Life staff." -/
def defiedStaffDirection (n : Night) : Prop := n.compliedWithStaff = false

/-- 13.2 Resident responsibilities, p. 21: "Residents must comply with requests made by Campus
  Housing staff and University of Waterloo officials." -/
def ignoredARequest (n : Night) : Prop := n.compliedWithStaff = false

def underminedAuthorityOrSkippedAMeeting (n : Night) : Prop :=
  n.compliedWithStaff = false ∨ n.respectfulToStaff = false

theorem nobody_undermined_staff_or_skipped_a_meeting (n : Night)
    (complied_with_staff : n.compliedWithStaff = true)
    (staff_treated_respectfully : n.respectfulToStaff = true) :
    ¬ underminedAuthorityOrSkippedAMeeting n := by
  simp [underminedAuthorityOrSkippedAMeeting, complied_with_staff, staff_treated_respectfully]

theorem staff_direction_was_followed (n : Night)
    (complied_with_staff : n.compliedWithStaff = true) :
    ¬ defiedStaffDirection n := by
  simp [defiedStaffDirection, complied_with_staff]

theorem every_request_was_met (n : Night) (complied_with_staff : n.compliedWithStaff = true) :
    ¬ ignoredARequest n := by
  simp [ignoredARequest, complied_with_staff]

example : ¬ defiedStaffDirection night ∧ ¬ ignoredARequest night ∧
    ¬ underminedAuthorityOrSkippedAMeeting night :=
  ⟨staff_direction_was_followed night rfl, every_request_was_met night rfl,
    nobody_undermined_staff_or_skipped_a_meeting night rfl rfl⟩

example : defiedStaffDirection { night with compliedWithStaff := false } ∧
    ignoredARequest { night with compliedWithStaff := false } ∧
    underminedAuthorityOrSkippedAMeeting { night with respectfulToStaff := false } :=
  ⟨rfl, rfl, Or.inr rfl⟩
