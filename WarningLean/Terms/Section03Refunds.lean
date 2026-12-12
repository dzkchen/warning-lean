import WarningLean.Terms.Section03

/-- 3.4 Deposits and initial payments, p. 5: "Deposits are initial payments received by Campus
  Housing and are non-refundable and cannot be applied to a later application." -/
def initialPaymentRefundable : Bool := false

def initialPaymentCarriesToALaterApplication : Bool := false

def appliedTowardResidenceFee (amount : Money) (withNewStudentApplication : Bool) : Money :=
  if withNewStudentApplication then amount else 0

def deferralCutoff : Date := ⟨2026, 8, 1⟩

def initialPaymentMayBeRefunded (offerRevoked : Bool) (deferralApprovedOn : Option Date) : Bool :=
  offerRevoked || match deferralApprovedOn with
    | some d => decide (d < deferralCutoff)
    | none => false

def initialPaymentAppealable : Bool := false

theorem a_deferral_approved_on_august_1_is_too_late :
    initialPaymentMayBeRefunded false (some ⟨2026, 7, 31⟩) = true ∧
      initialPaymentMayBeRefunded false (some ⟨2026, 8, 1⟩) = false ∧
      initialPaymentMayBeRefunded false none = false := by decide

/-- 3.5 Payment of fees, p. 5: "Residence and meal plan fees (if applicable) along with other
  University of Waterloo charges are paid prior to the start of each term." -/
def paidOnTime (paidOn : Date) (t : TermDates) : Prop := paidOn < t.start

def lastDayToPay (t : TermDates) : Date := t.start.prev

def feesArePostedToQuest : Bool := true

theorem the_last_day_to_pay_is_the_first_day_of_the_contract (t : TermDates) :
    lastDayToPay t = contractBegins t := rfl

/-- 3.6 Refunds, p. 5: "A non‑refundable $500 administration fee is deducted from any residence fee
  refund. This fee applies to all approved cancellations, regardless of when the cancellation request
  is submitted." -/
def refundAdministrationFee : Money := dollars 500

def proratedRefund (fee : Money) (termNights nightsUntilFilled : Nat) : Money :=
  fee - fee * nightsUntilFilled / termNights - refundAdministrationFee

def refundAllowed (daysLeftInTerm : Nat) (outstandingCharges : Money) : Bool :=
  30 < daysLeftInTerm && outstandingCharges == 0

def residenceFeeRefund (fee : Money) (termNights nightsUntilFilled daysLeftInTerm : Nat)
    (outstandingCharges : Money) : Money :=
  if refundAllowed daysLeftInTerm outstandingCharges then
    proratedRefund fee termNights nightsUntilFilled
  else 0

def refundsAreCreditedToTheStudentAccount : Bool := true

def mealPlanRefundsFollowFoodServices : Bool := true

theorem a_refund_never_exceeds_the_fee_less_500 (fee : Money) (termNights nightsUntilFilled
    daysLeftInTerm : Nat) (outstanding : Money) :
    residenceFeeRefund fee termNights nightsUntilFilled daysLeftInTerm outstanding ≤
      fee - dollars 500 := by
  unfold residenceFeeRefund proratedRefund refundAdministrationFee dollars
  generalize fee * nightsUntilFilled / termNights = used
  simp only [Money] at *
  split <;> omega

theorem no_refund_in_the_last_30_days (fee : Money) (termNights nightsUntilFilled : Nat)
    (outstanding : Money) (daysLeftInTerm : Nat) (in_the_last_30 : daysLeftInTerm ≤ 30) :
    residenceFeeRefund fee termNights nightsUntilFilled daysLeftInTerm outstanding = 0 := by
  have : ¬ 30 < daysLeftInTerm := by omega
  simp [residenceFeeRefund, refundAllowed, this]

example : residenceFeeRefund (dollars 4127) 120 30 90 0 = 259525 ∧
    residenceFeeRefund (dollars 4127) 120 30 30 0 = 0 := by decide

/-- 3.7 Tax receipts, p. 5: "Residence fees cannot be claimed as rent for income tax purposes." -/
def claimableAsRent (_ : Money) : Money := 0

def universitiesPayMunicipalPropertyTax : Bool := false

def occupancyCostForTheTaxCredit : Money := dollars 25

def maximumTaxClaim : Money := dollars 25

theorem the_25_dollar_tax_claim_is_under_one_percent_of_every_fee :
    feeChart.all (fun r => 100 * maximumTaxClaim < r.fee && claimableAsRent r.fee == 0) = true := by
  decide
