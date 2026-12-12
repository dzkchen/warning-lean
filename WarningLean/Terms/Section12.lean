import WarningLean.Terms.Section11

def rlcDecidesWhatIsUnsafe : Bool := true

def supportPersonsAtAMeeting : Nat := 1

def supportPersonIsAContractHolder : Bool := false

def fireSafetySanction (offence : Nat) (fine : Money) : Option String :=
  if offence ≤ 1 then (if dollars 100 ≤ fine then some "fine and sanctions" else none)
  else some "eviction"

theorem fire_fines_start_at_100_and_a_second_offence_may_evict :
    fireSafetySanction 1 (dollars 99) = none ∧
      fireSafetySanction 1 (dollars 100) = some "fine and sanctions" ∧
      fireSafetySanction 2 0 = some "eviction" := by decide

def conductClausesNamingEviction : List (List Nat) :=
  [[9, 1], [11, 1], [11, 3], [12, 3], [12, 7], [12, 8], [12, 11], [12, 13]]

theorem eight_conduct_clauses_name_eviction :
    conductClausesNamingEviction.length = 8 ∧
      conductClausesNamingEviction.eraseDups = conductClausesNamingEviction := by decide

def complaintsGoTo : List String :=
  ["the Don", "Residence Life Co-ordinator", "Human Rights, Equity and Inclusion Office"]

def legalAgeForAlcohol : Nat := 19

def legalAgeForCannabis : Nat := 19

def emergencyCostsFallOn : String := "the individual"

inductive Condition where
  | meetingWithStaff | noticeOfBehaviour | behaviouralContract | educationalSanction
  | privilegeRestrictions | eviction
  deriving DecidableEq, Repr

def alcoholConditions : List Condition :=
  [.meetingWithStaff, .noticeOfBehaviour, .educationalSanction, .privilegeRestrictions, .eviction]

def drugConditions : List Condition :=
  [.meetingWithStaff, .behaviouralContract, .educationalSanction, .privilegeRestrictions, .eviction]

theorem alcohol_and_drug_conditions_differ_only_in_the_second_item :
    (List.zip alcoholConditions drugConditions).filter (fun p => p.1 != p.2) =
      [(.noticeOfBehaviour, .behaviouralContract)] ∧ legalAgeForAlcohol = legalAgeForCannabis := by
  decide

def smokingMayBring : List String := ["fine", "notice of behaviour", "other sanctions"]

def smokingExceptions : List String := ["traditional Indigenous cultural or spiritual smudging"]

def smokingAccommodationThrough : String := "AccessAbility Services"

/-- 12.15 University liability, pp. 19-20: "The University of Waterloo shall not be liable for
  failure to provide accommodation when such failure is caused by fire, explosion, water, Acts of
  God, civil disobedience, disturbances, strikes or labour interruptions, vandalism, war, riot,
  sabotage, pandemic or epidemic, failure of public utility services, governmental action, or any
  other situation beyond the reasonable control of the University (“Emergencies”)." -/
inductive Emergency where
  | fire | explosion | water | actsOfGod | civilDisobedience | disturbances | strikes | vandalism
  | war | riot | sabotage | pandemicOrEpidemic | utilityFailure | governmentalAction
  | otherBeyondControl
  deriving DecidableEq, Repr

def listedEmergencies : List Emergency :=
  [.fire, .explosion, .water, .actsOfGod, .civilDisobedience, .disturbances, .strikes, .vandalism,
    .war, .riot, .sabotage, .pandemicOrEpidemic, .utilityFailure, .governmentalAction]

def compensationForAnEmergency (_ : Emergency) : Money := 0

def liableForPropertyLoss : Bool := false

def liableForInjury : Bool := false

def injuryCausesListed : List String :=
  ["conduct of students or guests", "dangerous activities", "fights", "contests", "games",
    "parties", "sporting activities", "assault", "impairment", "intoxication",
    "alcohol or drugs", "alcohol delivery", "entry to non-residential areas",
    "damage or alteration"]

def contentsInsuranceIsEncouraged : Bool := true

def substituteAccommodationOnThirdPartyClosure : String := "attempted, no obligation"

theorem the_contract_disclaims_property_loss_three_times_and_lists_14_emergencies :
    responsibleForAbandonedProperty = false ∧ universityLiableForPersonalProperty = false ∧
      liableForPropertyLoss = false ∧ listedEmergencies.length = 14 ∧
      "games" ∈ injuryCausesListed ∧ compensationForAnEmergency .pandemicOrEpidemic = 0 := by
  decide

/-- 12.16 Emergency Contact, p. 20: "If the Student’s emergency contact(s) changes during the Term
  of residency, then the Student agrees to notify the University of Waterloo immediately." -/
def emergencyContactUpdateIsDue : String := "immediately"

def emergencyContactMayBeCalledFor : List String :=
  ["an emergency", "conduct that risks safety or well-being", "incapacity"]

def emergencyContactConsentIsIrrevocable : Bool := true

def emergencyContactAgeLimit : Option Nat := none

theorem contact_changes_are_owed_under_2_7_and_12_16 :
    Attestation.updates ∈ attestations ∧ emergencyContactUpdateIsDue = "immediately" ∧
      emergencyContactAgeLimit = none := by decide
