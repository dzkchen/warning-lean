import WarningLean.Terms.Section14

inductive HealthRequirement where
  | masks | proofOfVaccination | testing
  deriving DecidableEq, Repr

/-- 15.0 Communicable Disease, p. 24: "Each resident has a responsibility to ensure that they act in
  a manner that contributes to and maintains a safe and healthy environment." -/
def possibleHealthRequirements : List HealthRequirement := [.masks, .proofOfVaccination, .testing]

def protocolsFollow : List String := ["provincial government", "public health authorities"]

def completeSafetyIsAssured : Bool := false

/-- 15.1.2 Proof of Vaccination, p. 24: "In the event that the University of Waterloo brings back or
  imposes requirements for proof of vaccination, all students living in residence must provide proof
  of vaccination in advance of their residence move-in date, or upon request of the University of
  Waterloo, in a form acceptable to the University" -/
def proofIsOwed (required : Bool) : Bool := required

/-- 15.1.3 Requests for Accommodation, p. 24: "In the event that the University of Waterloo brings
  back or imposes requirements for proof of vaccination, individuals who cannot be fully vaccinated
  as a result of a medical condition or other ground protected by the Ontario Human Rights Code may
  request an accommodation." -/
def mayRequestAnAccommodation (required medicalOrCodeGround : Bool) : Bool :=
  required && medicalOrCodeGround

/-- 15.1.4 Refusal to Get Vaccinated or Submit Proof of Vaccination, p. 24: "In the event that the
  University of Waterloo brings back or imposes requirements for proof of vaccination if you have
  not received your required vaccinations and have not been granted an exemption as the result of an
  accommodation, you will not be permitted to live in residence and your residence contract may be
  terminated." -/
def mayLiveInResidence (required vaccinated exempted : Bool) : Bool :=
  !required || vaccinated || exempted

theorem vaccination_rules_bind_only_once_a_requirement_is_imposed
    (vaccinated exempted ground : Bool) :
    proofIsOwed false = false ∧ mayRequestAnAccommodation false ground = false ∧
      mayLiveInResidence false vaccinated exempted = true ∧
      mayLiveInResidence true false false = false := by
  simp [proofIsOwed, mayRequestAnAccommodation, mayLiveInResidence]

inductive DiseaseReason where
  | prudentOrNecessary | publicHealthOrSafety | healthPolicyBreach | publicHealthLawBreach
  | closureRequiredByLaw
  deriving DecidableEq, Repr

def diseaseReasons : List DiseaseReason :=
  [.prudentOrNecessary, .publicHealthOrSafety, .healthPolicyBreach, .publicHealthLawBreach,
    .closureRequiredByLaw]

def diseasePowers : List String :=
  ["revoke an offer", "deny entry", "terminate immediately", "other necessary action"]

def diseaseActionComesWithNotice : Bool := true

def diseaseRefund (prepaid : Money) (totalNights nightsLeft : Nat) : Money :=
  prepaid * nightsLeft / totalNights

theorem five_reasons_and_each_comes_with_notice_and_a_refund :
    diseaseReasons.length = 5 ∧ diseaseActionComesWithNotice = true ∧
      diseaseRefund (dollars 4127) 120 60 = dollars 4127 / 2 := by decide
