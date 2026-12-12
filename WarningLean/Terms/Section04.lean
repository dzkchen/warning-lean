import WarningLean.Terms.Section03Refunds

/-- 4.1 Financial responsibility, p. 6: "If you find your own qualified replacement who is not
  currently living in residence or has an active residence contract or a part of the first-year
  guarantee process, you will be eligible to receive a refund." We read the "not" as reaching all
  three. -/
structure Replacement where
  livingInResidence : Bool
  activeContract : Bool
  firstYearGuarantee : Bool
  deriving Repr

def qualifiedReplacement (r : Replacement) : Bool :=
  !r.livingInResidence && !r.activeContract && !r.firstYearGuarantee

def fullFeeOwed (fee : Money) : Money := fee

def insertByDate (c : Nat × Date) : List (Nat × Date) → List (Nat × Date)
  | [] => [c]
  | d :: ds => if c.2 ≤ d.2 then c :: d :: ds else d :: insertByDate c ds

def refundOrder (cancellations : List (Nat × Date)) : List Nat :=
  (cancellations.foldr insertByDate []).map (·.1)

def refundListActive (occupancyPercent : Nat) : Bool := 100 ≤ occupancyPercent

def refundsFollowTheVacancyNotTheRoomType : Bool := true

def obligedToFillAVacancy : Bool := false

def refundGuaranteed : Bool := false

theorem a_qualified_replacement_fills_the_space_as_3_6_requires (r : Replacement)
    (qualified : qualifiedReplacement r = true) : r.livingInResidence = false := by
  simp [qualifiedReplacement] at qualified
  exact qualified.1.1

example : qualifiedReplacement ⟨false, false, false⟩ = true := rfl

example :
    refundOrder [(1, ⟨2026, 9, 20⟩), (2, ⟨2026, 9, 3⟩), (3, ⟨2026, 9, 11⟩)] = [2, 3, 1] := by
  decide

inductive Exit where
  | offerRevoked | deferralApproved (on : Date) | acceptanceWithdrawn | repeatBeforeArrival
  | repeatAfterArrival | academicWithdrawalAfterArrival | offerChanged | cancelledWhileEnrolled
  | cancelledAfterMoveIn | evicted
  deriving DecidableEq, Repr

/-- 4.2 Academic withdrawal pre-arrival, p. 6: "Academic withdrawals do carry a $500
  administrative fee to cancel the contract. The exception is for academic offers being revoked for
  new incoming students and/or academic deferrals prior to August 1, 2026." -/
def exitFee : Exit → Money
  | .offerRevoked => 0
  | .deferralApproved d => if d < deferralCutoff then 0 else dollars 500
  | .acceptanceWithdrawn | .repeatBeforeArrival | .repeatAfterArrival
  | .academicWithdrawalAfterArrival | .offerChanged => dollars 500
  | .cancelledWhileEnrolled | .cancelledAfterMoveIn | .evicted => 0

/-- 4.4 Student cancellation, p. 6: "If you cancel your residence contract and remain academically
  enrolled or on an approved work term, you will be held financially responsible for your full
  residence fee." -/
def owesTheFullFee : Exit → Bool
  | .cancelledWhileEnrolled | .cancelledAfterMoveIn | .evicted => true
  | _ => false

/-- 4.3 Academic withdrawal post-arrival, p. 6: "Students must follow the cancellation process and
  vacate their residence room should they academically withdraw." -/
def mustFollowCancellationAndVacate : Exit → Bool
  | .repeatAfterArrival | .academicWithdrawalAfterArrival => true
  | _ => false

def reliefOnceCancellationIsComplete : Exit → Bool
  | .offerChanged => true
  | _ => false

def campusHousingMayCollect : Bool := true

def placedOnTheRefundList : Exit → Bool
  | .cancelledAfterMoveIn => true
  | _ => false

theorem only_revocation_and_an_early_deferral_exit_for_free (e : Exit) :
    (exitFee e = 0 ∧ owesTheFullFee e = false) ↔
      (e = .offerRevoked ∨ ∃ d, e = .deferralApproved d ∧ d < deferralCutoff) := by
  cases e with
  | deferralApproved d =>
    by_cases h : d < deferralCutoff <;> simp [exitFee, owesTheFullFee, h, dollars]
  | _ => simp [exitFee, owesTheFullFee, dollars]

theorem a_free_deferral_is_one_whose_initial_payment_may_be_refunded (d : Date) :
    exitFee (.deferralApproved d) = 0 ↔ initialPaymentMayBeRefunded false (some d) = true := by
  by_cases h : d < deferralCutoff <;> simp [exitFee, initialPaymentMayBeRefunded, h, dollars]

example : exitFee (.deferralApproved ⟨2026, 7, 31⟩) = 0 ∧
    exitFee (.deferralApproved ⟨2026, 8, 1⟩) = dollars 500 ∧
    exitFee .acceptanceWithdrawn = dollars 500 ∧ exitFee .evicted = 0 ∧
    owesTheFullFee .evicted = true := by decide

theorem every_academic_withdrawal_fee_is_the_refund_administration_fee :
    [Exit.acceptanceWithdrawn, .repeatBeforeArrival, .repeatAfterArrival,
      .academicWithdrawalAfterArrival, .offerChanged].all
      (fun e => exitFee e == refundAdministrationFee && !owesTheFullFee e) = true := by decide

theorem cancelling_while_enrolled_owes_the_full_fee :
    owesTheFullFee .cancelledWhileEnrolled = true ∧ owesTheFullFee .cancelledAfterMoveIn = true ∧
      placedOnTheRefundList .cancelledAfterMoveIn = true ∧
      placedOnTheRefundList .cancelledWhileEnrolled = false := by decide

/-- 4.5 University termination of contract, p. 6: "Campus Housing reserves the right to cancel a
  residence contract at any time for a breach of the residence contract or breach of any term or
  condition of this Agreement. No notice or opportunity to cure such breach shall be provided." -/
def mayCancel (breachedContract breachedAgreement : Prop) : Prop :=
  breachedContract ∨ breachedAgreement

def noticeBeforeCancelling : Bool := false

def chanceToCure : Bool := false

theorem every_ground_to_cancel_is_a_ground_to_terminate (breachedContract breachedAgreement
    breachedRule : Prop) (judged : Bool) (a : Applicant)
    (cancel : mayCancel breachedContract breachedAgreement) :
    mayTerminate breachedAgreement breachedContract breachedRule judged a ∧
      owesTheFullFee .evicted = true := by
  refine ⟨?_, rfl⟩
  rcases cancel with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

example : mayTerminate True False False false anEligibleApplicant :=
  (every_ground_to_cancel_is_a_ground_to_terminate False True False false _ (Or.inr trivial)).1

/-- 4.6 Exceptional circumstances, p. 7: "You will remain responsible for the administrative fee
  should an appeal be approved." -/
def feeAfterAnExceptionalAppeal (approved : Bool) (fee : Money) : Money :=
  if approved then refundAdministrationFee else fee

def exceptionalAppealNeeds : List String := ["written appeal", "supporting documentation"]

theorem an_approved_appeal_still_costs_500 (fee : Money) :
    feeAfterAnExceptionalAppeal true fee = dollars 500 := rfl

/-- 4.7 Grounds for appeals, p. 7: "The appeal must be submitted within ten days of submitting the
  Withdrawal Form and/or vacating your residence room. The last date to submit an appeal for
  2026-2027 academic terms is July 30, 2026." -/
def lastAppealDate : Date := ⟨2026, 7, 30⟩

def appealOnTime (leftOn submittedOn : Date) : Prop :=
  leftOn ≤ submittedOn ∧ daysBetween leftOn submittedOn ≤ 10 ∧ submittedOn ≤ lastAppealDate

def appealGrounds : List String := ["medical", "compassionate"]

theorem no_appeal_window_opens_after_july_30_2026 (leftOn submittedOn : Date)
    (left_later : lastAppealDate < leftOn) : ¬ appealOnTime leftOn submittedOn := by
  intro ⟨h1, _, h3⟩
  have : leftOn.serial ≤ submittedOn.serial := h1
  have : submittedOn.serial ≤ lastAppealDate.serial := h3
  have : lastAppealDate.serial < leftOn.serial := left_later
  omega

example : appealOnTime ⟨2026, 7, 25⟩ ⟨2026, 7, 30⟩ ∧ lastAppealDate < ⟨2026, 8, 1⟩ := by
  unfold appealOnTime; decide
