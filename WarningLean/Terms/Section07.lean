import WarningLean.Terms.Section06

/-- 7.2 Lost keys, p. 10: "If after 7 days your key(s) have not been returned, you will be assessed
  a $100 fee to cover the cost of a lock change. Roommates will receive a new key free of
  charge." -/
def lostKeyFee (daysMissing : Nat) : Money := if 7 < daysMissing then dollars 100 else 0

def spareKeyDays : Nat := 7

def roommateNewKeyFee : Money := 0

def lostKeysAreReportedTo : String := "Front Desk"

def repeatLossIsAtTheRlcsDiscretion : Bool := true

/-- 7.3 Returning keys, p. 10: "If you fail to return your keys at move out, you will be assessed a
  $100 fee to cover the cost of a lock change." -/
def unreturnedKeyFee (returned : Bool) : Money := if returned then 0 else dollars 100

theorem a_lost_key_and_an_unreturned_key_cost_the_same :
    lostKeyFee 8 = unreturnedKeyFee false ∧ lostKeyFee spareKeyDays = 0 ∧
      roommateNewKeyFee = 0 := by decide

theorem the_move_out_and_key_charges_are_each_100_dollars :
    [lateMoveOutFine 1, cleaningCharge 0, latePackingCharge 0, lostKeyFee 8,
      unreturnedKeyFee false].all (· == dollars 100) = true := by decide

inductive Discipline where
  | none | meetingWithTheRlc | disciplinaryAction | fine
  deriving DecidableEq, Repr

/-- 7.5 Room lockout, p. 10: "If being locked out becomes a pattern of behaviour, you will be
  expected to meet with your Residence Life Co-ordinator and disciplinary action, up to and
  including a fine, is possible." Whether lockouts form a pattern is left to the parameter
  pattern. -/
def lockoutMayLeadTo (pattern : Bool) : List Discipline :=
  if pattern then [.meetingWithTheRlc, .disciplinaryAction, .fine] else [.none]

def keysKeptWithYouIsExpected : Bool := true

def frontDeskHelpsWithLockouts : Bool := true

theorem a_lockout_tops_out_at_a_fine (pattern : Bool) :
    (lockoutMayLeadTo pattern).getLast? = some (if pattern then .fine else .none) := by
  cases pattern <;> rfl

inductive EntryReason where
  | healthSafetyOrWelfare | repairs | inspection | silenceAlarmOrNoise | waterDamage
  | investigateCompliance | workOrder | emergency
  deriving DecidableEq, Repr

def enterableWithoutNotice : List EntryReason :=
  [.healthSafetyOrWelfare, .repairs, .inspection, .silenceAlarmOrNoise, .waterDamage,
    .investigateCompliance]

/-- 7.6 University personnel entering rooms/suites, p. 10: "Except in the event of an emergency or
  safety related concern, notice of entry, other than for a work order, will be provided at least 24
  hours in advance." We count health, safety, welfare and water damage as the emergency or safety
  cases. -/
def noticeHours : EntryReason → Nat
  | .emergency | .healthSafetyOrWelfare | .waterDamage | .workOrder => 0
  | _ => 24

def staffMayEnterAtAnyTimeOnDuty : Bool := true

def aWorkOrderAuthorizesEntry : Bool := true

def minorRepairsMayBeDelayedOrRejected : Bool := true

theorem the_two_entry_rules_differ_on_four_reasons :
    enterableWithoutNotice.filter (fun r => noticeHours r != 0) =
      [.repairs, .inspection, .silenceAlarmOrNoise, .investigateCompliance] := by decide
