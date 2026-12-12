import WarningLean.Terms.Section04
import WarningLean.Contract

structure Requester where
  firstYear : Bool
  viaTheGuarantee : Bool
  genderOnRecord : Nat
  communityPreference : Nat
  academicStream : Nat
  deriving Repr

/-- 5.1 Roommates, p. 7: "Upper-year students have the opportunity to request roommates of
  different gender pairings, but the academic stream requirement still applies." -/
def validRoommateRequest (a b : Requester) : Prop :=
  a.academicStream = b.academicStream ∧
    (a.firstYear = true →
      a.viaTheGuarantee = true ∧ b.firstYear = true ∧ a.genderOnRecord = b.genderOnRecord ∧
        a.communityPreference = b.communityPreference)

def preferredRoommatesAllowed (firstYear : Bool) : Option Nat := if firstYear then some 1 else none

theorem every_roommate_request_needs_the_same_stream (a b : Requester)
    (valid : validRoommateRequest a b) : a.academicStream = b.academicStream := valid.1

example : validRoommateRequest ⟨false, false, 0, 0, 3⟩ ⟨false, false, 1, 2, 3⟩ ∧
    validRoommateRequest ⟨true, true, 0, 1, 3⟩ ⟨true, true, 0, 1, 3⟩ := by
  unfold validRoommateRequest; decide

inductive ChangeRoute where
  | request | conversationWithTheRlc
  deriving DecidableEq, Repr

/-- 5.2 Room changes, p. 7: "Requests for room changes will not be accepted after the University
  has completed room assignments." -/
def roomChangeRoute (assignmentsComplete : Bool) (monthsInResidence : Nat) : Option ChangeRoute :=
  if !assignmentsComplete then some .request
  else if 1 ≤ monthsInResidence then some .conversationWithTheRlc
  else none

def roomChangeObligation : Bool := false

def roommateChallengesExpect : List String := ["discussion", "mediation", "genuine attempts"]

def roomChangeMayCost : Bool := true

def failedRoomChangeMayCost : Bool := true

def swapPermitted (writtenPermission : Bool) : Bool := writtenPermission

theorem no_route_to_a_room_change_in_the_first_month :
    roomChangeRoute true 0 = none ∧ roomChangeRoute true 1 = some .conversationWithTheRlc ∧
      roomChangeRoute false 0 = some .request ∧ swapPermitted false = false := by decide

/-- 5.4 Accessible Housing Supports, p. 7: "If you require accommodation due to your height (taller
  than 6'5 or 198 cm). We will attempt to assign you a room with a longer mattress (subject to
  availability)." Heights are in tenths of a millimetre, so 6'5 is 77 inches of 254. -/
def tallByFeetAndInches (height : Nat) : Bool := 77 * 254 < height

def tallByCentimetres (height : Nat) : Bool := 1980 * 10 < height

def longerMattressIsGuaranteed : Bool := false

inductive Need where
  | nonLifeThreateningAllergy | glutenOrLactoseFree | specificAccommodation | chronicCondition
  deriving DecidableEq, Repr

def handledThrough : Need → String
  | .nonLifeThreateningAllergy => "room assignment"
  | .glutenOrLactoseFree => "menu planning with Food Services"
  | .specificAccommodation => "AccessAbility Services"
  | .chronicCondition => "AccessAbility Services with Campus Housing"

def accessibleHousingDocumentsDue : Date := ⟨2026, 6, 8⟩

def infrastructureChangesTakeLonger : Bool := true

def disabilityOrMedicalCondition (impairment : Bool) (majorLifeActivitiesLimited : Nat) : Bool :=
  impairment && 1 ≤ majorLifeActivitiesLimited

theorem heights_between_6_5_and_198_cm_meet_only_the_first_threshold (height : Nat)
    (above_6_5 : 77 * 254 < height) (at_most_198_cm : height ≤ 1980 * 10) :
    tallByFeetAndInches height = true ∧ tallByCentimetres height = false := by
  simp [tallByFeetAndInches, tallByCentimetres]
  omega

example : tallByFeetAndInches 19700 = true ∧ tallByCentimetres 19700 = false :=
  heights_between_6_5_and_198_cm_meet_only_the_first_threshold 19700 (by decide) (by decide)

theorem the_2026_deadlines_run_june_8_july_30_august_1 :
    accessibleHousingDocumentsDue < lastAppealDate ∧ lastAppealDate < deferralCutoff ∧
      daysBetween lastAppealDate deferralCutoff = 2 := by decide

inductive ContingencyPower where
  | makeAssignments | provideAlternatives | substituteServices | repurposeSpaces
  | followAuthorities | placeInAlternativeHousing | limitReassignments | changeAssignments
  | assignRoommates | consolidateVacancies
  deriving DecidableEq, Repr

/-- 5.5 Contingencies, p. 8: "This repurposing may include, but not limited to, use of lounges as
  self-contained residence rooms, increasing the initially intended occupancy for rooms, or using
  spaces not owned or operated by Campus Housing." -/
def contingencyPowers : List ContingencyPower :=
  [.makeAssignments, .provideAlternatives, .substituteServices, .repurposeSpaces,
    .followAuthorities, .placeInAlternativeHousing, .limitReassignments, .changeAssignments,
    .assignRoommates, .consolidateVacancies]

def contingencyPowersAreSubjectTo : List Nat := [10, 3]

def repurposedRoomsAreFurnished : Bool := true

def preferredBuildingWherePossible : Bool := true

def unhonouredPreferenceVoidsTheContract : Bool := false

theorem only_a_repurposed_lounge_is_a_residence_room :
    Space.floorLounge.residenceRoom true = true ∧ Space.floorLounge.residenceRoom false = false ∧
      unhonouredPreferenceVoidsTheContract = false ∧ contingencyPowers.length = 10 := by decide
