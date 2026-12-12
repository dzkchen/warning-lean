import WarningLean.Terms.Section01

/-- 2.0 General terms of agreement, p. 2: "The Student must inform their Residence Life Coordinator
  (RLC) in advance if they intend to be away from residence for more than 14 consecutive days, so
  that appropriate safety and wellness checks can be arranged." -/
def absenceNeedsNotice (consecutiveDays : Nat) : Bool := 14 < consecutiveDays

def acceptanceIsAgreementToEveryAttestation : Bool := true

def complianceIsAConditionOfResiding (compliesWithEveryExpectation : Bool) : Bool :=
  compliesWithEveryExpectation

def reviewsAllTermsAndAsksWhenUnsure (reviewed askedWhenUnsure : Bool) : Bool :=
  reviewed && askedWhenUnsure

theorem fifteen_days_away_needs_notice_and_fourteen_do_not :
    absenceNeedsNotice 15 = true ∧ absenceNeedsNotice 14 = false := by decide

/-- 2.1 Contract period, p. 2: "In the winter and spring terms, the residence contract period is for
  one academic term. Your contract begins one day prior to the start of a term and terminates on the
  day that the academic exam period ends each term." -/
def contractTerms : Term → List (List Term)
  | .fall => [[.fall, .winter], [.fall, .spring]]
  | .winter => [[.winter]]
  | .spring => [[.spring]]

def contractPeriodIsSubjectTo : List (List Nat) := [[2, 4], [6, 0]]

structure TermDates where
  start : Date
  classesStart : Date
  lastClass : Date
  examsEnd : Date
  deriving Repr

def contractBegins (t : TermDates) : Date := t.start.prev

def contractEnds (t : TermDates) : Moment := t.examsEnd.close

theorem every_contract_starts_in_its_own_term_and_runs_one_or_two_terms :
    [Term.fall, .winter, .spring].all (fun t => (contractTerms t).all
      (fun c => c.head? == some t && 1 ≤ c.length && c.length ≤ 2)) = true := by decide

def returningTerm (coopInWinter : Bool) : Term := if coopInWinter then .spring else .winter

def sameRoomBothTermsIsLikely : Bool := true

def sameRoomBothTermsIsPromised : Bool := false

def secondTermRoomMayChange : Bool := true

def feeAfterAMove (newFacilityFee newMealPlan : Money) : Money := newFacilityFee + newMealPlan

theorem the_returning_term_completes_a_fall_contract (coopInWinter : Bool) :
    [Term.fall, returningTerm coopInWinter] ∈ contractTerms .fall := by
  cases coopInWinter <;> decide

def mayApplyForACoopContract : Term → Bool
  | .fall => false
  | _ => true

def mustLiveInTheCoopArea (permittedInWriting : Bool) : Bool := !permittedInWriting

theorem coop_contracts_are_the_one_term_contracts_of_2_1 :
    [Term.fall, .winter, .spring].all (fun t =>
      !mayApplyForACoopContract t || contractTerms t == [[t]]) = true := by decide

/-- 2.4 Winter and spring breaks, pp. 2-3: "All undergraduate residences are closed during the
  University of Waterloo’s winter holiday period and between the winter and spring terms; beginning
  at 10:00 a.m. the day after the last fall or winter exam and ending the day before winter or
  spring classes start." -/
def closureFollows : Term → Bool
  | .spring => false
  | _ => true

def closureBegins (lastExam : Date) : Moment := lastExam.dayAfterAt 10

def closureEnds (nextClassesStart : Date) : Date := nextClassesStart.prev

def accessDuringClosure : Bool := false

def bridgingProgramIsASeparateAgreement : Bool := true

def bridgingProgramIsGuaranteed : Bool := false

theorem the_closure_begins_ten_hours_after_the_contract_ends (t : TermDates) :
    contractEnds t < closureBegins t.examsEnd ∧
      hoursBetween (contractEnds t) (closureBegins t.examsEnd) = 10 := by
  constructor
  · show t.examsEnd.serial * 24 + 24 < t.examsEnd.serial * 24 + (24 + 10)
    omega
  · show t.examsEnd.serial * 24 + (24 + 10) - (t.examsEnd.serial * 24 + 24) = 10
    omega

/-- 2.5 Election note, p. 3: "If you do not wish to have your residence verified with such bodies,
  you must advise Campus Housing in writing within the first two weeks of the start of this
  contract." -/
def residenceVerifiedForElection (optedOutInWriting : Bool) (dayOfContract : Nat) : Bool :=
  !(optedOutInWriting && dayOfContract < 14)

theorem an_opt_out_after_two_weeks_comes_too_late :
    residenceVerifiedForElection true 13 = false ∧ residenceVerifiedForElection true 14 = true ∧
      residenceVerifiedForElection false 0 = true := by decide

/-- 2.6 Termination, p. 3: "In the event of such termination, the Student will be required to
  immediately move out of the residence room, and the Student shall forfeit any and all fees paid by
  the Student in accordance with this Agreement." -/
def mayTerminate (breachedAgreement breachedContract breachedUniversityRule : Prop)
    (judgedSignificant : Bool) (a : Applicant) : Prop :=
  breachedAgreement ∨ breachedContract ∨ breachedUniversityRule ∨ ¬ eligible judgedSignificant a

def feesForfeitedOnTermination (paid : Money) : Money := paid

def moveOutOnTerminationIsImmediate : Bool := true

theorem termination_needs_a_listed_ground (a : Applicant) (judged : Bool)
    (still_eligible : eligible judged a) : ¬ mayTerminate False False False judged a := by
  simp [mayTerminate, still_eligible]

example : ¬ mayTerminate False False False false anEligibleApplicant :=
  termination_needs_a_listed_ground _ _ (by unfold eligible fullTime; decide)

inductive Attestation where
  | accuracy | eligibility | understanding | financial | lawsAndPolicies | communication | updates
  | binding
  deriving DecidableEq, Repr

def attestations : List Attestation :=
  [.accuracy, .eligibility, .understanding, .financial, .lawsAndPolicies, .communication, .updates,
    .binding]

def madeOnAcceptance (accepted : Bool) (_ : Attestation) : Bool :=
  accepted && acceptanceIsAgreementToEveryAttestation

theorem accepting_the_contract_makes_eight_distinct_attestations :
    attestations.length = 8 ∧ attestations.eraseDups = attestations ∧
      attestations.all (madeOnAcceptance true) = true ∧
      attestations.any (madeOnAcceptance false) = false := by decide
