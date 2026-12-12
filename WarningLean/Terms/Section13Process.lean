import WarningLean.Terms.Section13

theorem floor_fines_and_eviction_after_a_notice_each_need_two_facts :
    floorFineApplies ⟨true, false, false, false, false, false, false, false⟩ = false ∧
      floorFineApplies ⟨true, false, false, false, false, true, false, false⟩ = true ∧
      evictionAfterANotice ⟨false, false, false, true, false, false, false, false⟩ = false ∧
      evictionAfterANotice ⟨false, false, false, true, true, false, false, false⟩ = true := by
  decide

inductive CriminalOutcome where
  | none | pending | convicted | resolvedInTheStudentsFavour
  deriving DecidableEq, Repr

/-- 13.5 Legal proceedings, p. 22: "In such instances, the residence administration may proceed
  with disciplinary action independently of any criminal proceeding involving the same conduct and
  may impose sanctions for inappropriate conduct even if such criminal proceeding is not yet resolved
  or is resolved in the student's favour." -/
def mayDisciplineGiven (_ : CriminalOutcome) : Bool := true

theorem discipline_does_not_wait_for_a_criminal_result (o : CriminalOutcome) :
    mayDisciplineGiven o = true := rfl

def referralTargets : List String :=
  ["Waterloo Police", "University of Waterloo officials",
    "Residence Directors at the Federated University & Affiliated Colleges"]

def disciplinePolicy : Nat := 71

theorem referrals_go_three_ways_under_policy_71 :
    referralTargets.length = 3 ∧ disciplinePolicy = 71 := by decide

def isWorkingDay (holidays : List Nat) (serial : Nat) : Bool :=
  (serial - 1) % 7 < 5 && !holidays.contains serial

def nextWorkingDay (holidays : List Nat) (serial : Nat) : Nat :=
  match (List.range 366).find? (fun i => isWorkingDay holidays (serial + 1 + i)) with
  | some i => serial + 1 + i
  | none => serial + 367

def addWorkingDays (holidays : List Nat) (serial : Nat) : Nat → Nat
  | 0 => serial
  | k + 1 => addWorkingDays holidays (nextWorkingDay holidays serial) k

/-- 13.7 Disciplinary appeals process, p. 22: "In order to appeal disciplinary action and/or
  eviction from residence, a student must submit a Notice of Appeal to the Assistant Director,
  Student Development and Residence Experience or their designate, within 10 working days of the
  action and/or eviction being appealed." -/
def disciplinaryAppealDeadline (holidays : List Nat) (action : Date) : Nat :=
  addWorkingDays holidays action.serial 10

def anAppealDelaysTheSanction : Bool := false

theorem next_working_day_is_later (holidays : List Nat) (s : Nat) :
    s + 1 ≤ nextWorkingDay holidays s := by
  unfold nextWorkingDay
  split <;> omega

theorem ten_working_days_never_end_before_ten_days (holidays : List Nat) (action : Date) :
    action.serial + 10 ≤ disciplinaryAppealDeadline holidays action := by
  unfold disciplinaryAppealDeadline
  have key : ∀ k s, s + k ≤ addWorkingDays holidays s k := by
    intro k
    induction k with
    | zero => intro s; simp [addWorkingDays]
    | succ k ih =>
      intro s
      have h1 := next_working_day_is_later holidays s
      have h2 := ih (nextWorkingDay holidays s)
      simp only [addWorkingDays]
      omega
  exact key 10 action.serial

example : disciplinaryAppealDeadline [] ⟨2026, 9, 14⟩ = (⟨2026, 9, 28⟩ : Date).serial ∧
    daysBetween ⟨2026, 9, 14⟩ ⟨2026, 9, 24⟩ = 10 := by decide

def personalInformation : List String :=
  ["room numbers", "addresses", "phone numbers", "account balances", "student conduct history",
    "grades", "conformation of occupancy"]

/-- 13.8 Disclosure of Information, p. 22: "Staff who work in Residence are restricted from
  providing any private information regarding Students to third parties (including parents and/or
  guardians)." -/
def releasable (writtenPermission fippaExemption : Bool) : Bool :=
  writtenPermission || fippaExemption

theorem confirming_occupancy_needs_consent_in_13_8_and_is_opt_out_in_2_5 :
    "conformation of occupancy" ∈ personalInformation ∧ releasable false false = false ∧
      residenceVerifiedForElection false 0 = true := by decide

def relocationForPublicHealth : String := "physical distancing and individual space"

theorem relocation_13_9_adds_alignment_and_public_health :
    relocation13_9 ⟨false, false, false, false, false, false, false, true⟩ = true ∧
      relocationMayCost = true := by decide
