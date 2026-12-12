import WarningLean.Terms.Section12
import WarningLean.Index

def maySanction (violatedTheRules underminedAuthority : Prop) : Prop :=
  violatedTheRules ∨ underminedAuthority

def sanctionsWeigh : List String :=
  ["best for the student", "best for the community", "best for the University of Waterloo"]

def mayBeRequiredToLeave (needsExceedResources skipsSanctions wellbeingConcern : Bool) : Bool :=
  needsExceedResources || skipsSanctions || wellbeingConcern

theorem leaving_can_be_required_without_a_breach :
    mayBeRequiredToLeave false false true = true ∧ mayBeRequiredToLeave true false false = true ∧
      mayBeRequiredToLeave false false false = false := by decide

inductive OffCampusCase where
  | tripsEventsAndVolunteering | sponsoredResidenceActivity | propertyOrSafetyHarm
  deriving DecidableEq, Repr

/-- 13.3 Acceptable conduct, p. 21: "The expectation of acceptable conduct applies to the on-campus
  conduct of all residents and residence student organizations." The unnumbered last line is the
  parameter unnumberedLine. -/
def conductReached (onCampus : Bool) (offCampusCase : Option OffCampusCase)
    (unnumberedLine : Bool) : Bool :=
  onCampus || offCampusCase.isSome || unnumberedLine

def numberedOffCampusCases : List OffCampusCase :=
  [.tripsEventsAndVolunteering, .sponsoredResidenceActivity, .propertyOrSafetyHarm]

theorem on_campus_conduct_is_reached_on_any_reading (c : Option OffCampusCase) (line : Bool) :
    conductReached true c line = true ∧ numberedOffCampusCases.length = 3 ∧
      conductReached false none false = false := by
  simp [conductReached, numberedOffCampusCases]

inductive Sanction where
  | fine | communityService | mediation | educationalSanction | noticeOfBehaviour | relocation
  | eviction
  deriving DecidableEq, Repr

/-- 13.4 Sanctions, p. 21: "The residence reserves the right to determine appropriate sanctions even
  if the student withdraws from the residence, is no longer enrolled in classes, or subsequently
  fails to meet the definition of a student while a disciplinary matter is pending." We model
  every sanction but mediation and relocation as needing a breach, which 13.1 implies and 13.4
  does not state. -/
def sanctionsList13_4 : List Sanction :=
  [.fine, .communityService, .mediation, .educationalSanction, .noticeOfBehaviour, .relocation,
    .eviction]

def sanctionsSurviveWithdrawal (matterPending : Bool) : Bool := matterPending

def sanctionsMayAffectOtherResidences : Bool := true

structure Grounds where
  breach : Bool
  disturbance : Bool
  ongoingDispute : Bool
  noticeDelivered : Bool
  furtherViolation : Bool
  responsibilityUnassumed : Bool
  betterAlignment : Bool
  publicHealth : Bool
  deriving Repr

def mayImpose : Sanction → Grounds → Bool
  | .mediation, g => g.ongoingDispute
  | .relocation, g => g.disturbance || g.breach
  | _, g => g.breach

def floorFineApplies (g : Grounds) : Bool := g.breach && g.responsibilityUnassumed

def evictionAfterANotice (g : Grounds) : Bool := g.noticeDelivered && g.furtherViolation

def finesOftenFor : List String := ["tampering with fire safety equipment", "property damages"]

def finesAppliedThrough : String := "Quest"

def marksWithheldUntilFinesPaid : Bool := true

def mediationCooperationIsExpected : Bool := true

def relocation13_9 (g : Grounds) : Bool :=
  g.disturbance || g.breach || g.betterAlignment || g.publicHealth

def relocationMayCost : Bool := true

theorem the_sanction_type_matches_the_listed_headings :
    sanctionsList13_4.length = sanctionsList.length ∧
      sanctionsList13_4.eraseDups = sanctionsList13_4 := by decide

theorem every_sanction_but_mediation_and_relocation_needs_a_breach (s : Sanction) (g : Grounds)
    (not_mediation : s ≠ .mediation) (not_relocation : s ≠ .relocation)
    (imposed : mayImpose s g = true) : g.breach = true := by
  cases s <;> simp_all [mayImpose]

theorem any_breach_can_lead_to_eviction_at_the_full_fee (g : Grounds) (breached : g.breach = true) :
    mayImpose .eviction g = true ∧ owesTheFullFee .evicted = true := by
  simp [mayImpose, breached, owesTheFullFee]

theorem relocation_in_13_9_reaches_further_than_13_4_6 (g : Grounds)
    (relocated : mayImpose .relocation g = true) :
    relocation13_9 g = true ∧
      relocation13_9 ⟨false, false, false, false, false, false, true, false⟩ = true ∧
      mayImpose .relocation ⟨false, false, false, false, false, false, true, false⟩ = false := by
  simp [mayImpose] at relocated
  rcases relocated with h | h <;> simp [relocation13_9, mayImpose, h]

example : mayImpose .relocation ⟨false, true, false, false, false, false, false, false⟩ = true :=
  rfl

theorem mediation_appears_in_5_2_and_13_4_3 :
    "mediation" ∈ roommateChallengesExpect ∧ Sanction.mediation ∈ sanctionsList13_4 ∧
      mediationCooperationIsExpected = true := by decide

example : mayImpose .fine ⟨true, false, false, false, false, false, false, false⟩ = true ∧
    mayImpose .eviction ⟨true, false, false, false, false, false, false, false⟩ = true := by
  decide
