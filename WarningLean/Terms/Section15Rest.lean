import WarningLean.Terms.Section15

/-- 15.3 Room Assignments, Fees and Adjustments, p. 25: "If you have already accepted your offer for
  a room type that is no longer available for occupancy due to health and safety measures, you will
  be reassigned to another room type at no additional cost, even if that room type typically has
  higher fees." -/
def feeAfterAHealthReassignment (acceptedFee newRoomFee : Money) (stayedAfterReopening : Bool) :
    Money :=
  if stayedAfterReopening then newRoomFee else acceptedFee

def mayDelayOccupancy : Bool := true

def obligedToFindAlternativeHousing : Bool := false

theorem a_health_reassignment_can_hold_a_fee_1781_dollars_below_the_room (stayed : Bool) :
    feeAfterAHealthReassignment (dollars 4127) (dollars 5908) false = dollars 4127 ∧
      feeAfterAHealthReassignment (dollars 4127) (dollars 5908) true = dollars 5908 ∧
      dollars 5908 - dollars 4127 = dollars 1781 ∧
      feeAfterAHealthReassignment (dollars 4127) (dollars 4127) stayed = dollars 4127 := by
  cases stayed <;> decide

def mayRequireAtAnyTime : List String :=
  ["vaccination status", "proof of vaccination", "test results"]

def collectionAuthority : List String :=
  ["University of Waterloo Act, 1972", "FIPPA, R.S.O. 1990, c. F. 31"]

theorem fippa_governs_13_8_and_15_4 :
    collectionAuthority.length = 2 ∧ releasable false true = true ∧
      mayRequireAtAnyTime.length = 3 := by decide

def maskingProvisionsMayChange : Bool := true

def sharedCommonSpaces : List String :=
  ["cafeterias and dining halls", "hallways", "lounges", "central complex areas", "study rooms",
    "laundry rooms", "other areas shared by a variety of residents"]

theorem the_masking_list_and_12_5_both_count_a_lounge :
    "lounges" ∈ sharedCommonSpaces ∧ Space.floorLounge.commonArea = true := by decide

/-- 15.6 Conflict, p. 25: "If there is a conflict between the provisions of Section 15 and other
  clauses of the Agreement, the provisions of this section will apply and take precedence." -/
def prevails {α : Type} (section15 : Option α) (otherClause : α) : α := section15.getD otherClause

theorem a_pandemic_closure_refunds_under_section_15_despite_12_15 (prepaid : Money)
    (totalNights nightsLeft : Nat) :
    prevails (some (diseaseRefund prepaid totalNights nightsLeft))
        (compensationForAnEmergency .pandemicOrEpidemic) =
      diseaseRefund prepaid totalNights nightsLeft ∧
      prevails none (compensationForAnEmergency .pandemicOrEpidemic) = 0 := ⟨rfl, rfl⟩

theorem a_section_15_termination_brings_the_notice_4_5_withholds :
    prevails (some diseaseActionComesWithNotice) noticeBeforeCancelling = true ∧
      noticeBeforeCancelling = false := by decide

/-- 15.7 Relationship to Residence Contract, p. 25: "The University shall not be liable or be deemed
  to be in breach of the Agreement for any failure or delay in rendering performance arising out of:
  the continued spread of communicable diseases; the governmental response or the ongoing
  governmental response to control the spread of communicable diseases; and/or a decision by the
  University made, to control the spread of communicable diseases, even if exceeding the then
  current specific government response or ongoing governmental response." -/
def universityInBreach (failedToPerform diseaseRelated : Bool) : Bool :=
  failedToPerform && !diseaseRelated

theorem a_disease_related_delay_is_never_a_breach (failed : Bool) :
    universityInBreach failed true = false := by
  cases failed <;> rfl

/-- 15.8 Changes to the Residence Contract, p. 26: "Any breach of any such policies shall be
  considered a breach of this Agreement." -/
def policyBreachIsAgreementBreach (policyBreached : Prop) : Prop := policyBreached

def changesNeedAdvanceNotice : Bool := false

def amenitiesMayBeAdjusted : Bool := true

def mayMoveIn (age : Nat) (studentSigned guardianSigned : Bool) : Bool :=
  studentSigned && (decide (18 ≤ age) || guardianSigned)

theorem every_policy_breach_is_a_ground_to_cancel_and_terminate (policyBreached : Prop)
    (judged : Bool) (a : Applicant) (breached : policyBreached) :
    mayCancel False (policyBreachIsAgreementBreach policyBreached) ∧
      mayTerminate (policyBreachIsAgreementBreach policyBreached) False False judged a :=
  ⟨Or.inr breached, Or.inl breached⟩

example : mayCancel False (policyBreachIsAgreementBreach True) :=
  (every_policy_breach_is_a_ground_to_cancel_and_terminate True false anEligibleApplicant
    trivial).1

theorem a_student_under_18_needs_a_guardian_to_sign_before_moving_in :
    mayMoveIn 17 true false = false ∧ mayMoveIn 17 true true = true ∧
      mayMoveIn 18 true false = true ∧ mayMoveIn 30 false true = false := by decide
