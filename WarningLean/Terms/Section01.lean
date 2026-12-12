import WarningLean.Terms.Basic

structure Applicant where
  creditTenths : Nat
  fullTimeByRegistrar : Bool
  coopOnApprovedWorkTerm : Bool
  notifiedOfPartTime : Bool
  metTheRlcBeforeDropping : Bool
  acceptedContract : Bool
  initialPayment : Money
  paidByContractDate : Bool
  previousChargesPaid : Bool
  previouslyEvictedOrBanned : Bool
  deriving Repr

/-- 1.1 Eligibility requirements, p. 2: "You must be registered as a full-time student with 1.5
  credits in each 4-month term or be considered full-time by the Registrar's Office or be a co-op
  student on an approved work-term." We count credits in tenths. -/
def fullTime (a : Applicant) : Prop :=
  15 ≤ a.creditTenths ∨ a.fullTimeByRegistrar = true ∨ a.coopOnApprovedWorkTerm = true

def partTimeNoticeGiven (a : Applicant) : Prop := fullTime a ∨ a.notifiedOfPartTime = true

def eligibilityInitialPayment : Money := dollars 500

def eligible (judgedSignificant : Bool) (a : Applicant) : Prop :=
  fullTime a ∧ a.acceptedContract = true ∧ eligibilityInitialPayment ≤ a.initialPayment ∧
    a.paidByContractDate = true ∧ a.previousChargesPaid = true ∧ judgedSignificant = false ∧
    a.previouslyEvictedOrBanned = false

theorem a_coop_work_term_counts_as_full_time (a : Applicant)
    (on_a_work_term : a.coopOnApprovedWorkTerm = true) : fullTime a ∧ partTimeNoticeGiven a := by
  simp [fullTime, partTimeNoticeGiven, on_a_work_term]

theorem meeting_the_rlc_before_dropping_a_course_is_advice (judged b : Bool) (a : Applicant) :
    eligible judged { a with metTheRlcBeforeDropping := b } ↔ eligible judged a := by
  simp [eligible, fullTime]

def anEligibleApplicant : Applicant where
  creditTenths := 25
  fullTimeByRegistrar := false
  coopOnApprovedWorkTerm := false
  notifiedOfPartTime := false
  metTheRlcBeforeDropping := false
  acceptedContract := true
  initialPayment := dollars 500
  paidByContractDate := true
  previousChargesPaid := true
  previouslyEvictedOrBanned := false

example : eligible false anEligibleApplicant := by unfold eligible fullTime; decide

example : fullTime { anEligibleApplicant with creditTenths := 0, coopOnApprovedWorkTerm := true } :=
  (a_coop_work_term_counts_as_full_time _ rfl).1
