import WarningLean.Terms.Section09
import WarningLean.NoiseBylaw

def suitematesCleanSharedAreasJointly : Bool := true

def cleaningProductsSuppliedToSuites : Bool := false

def cleanBeforeLeaving (endOfTerm newRoommateAssigned : Bool) : Bool :=
  endOfTerm || newRoommateAssigned

def campusHousingCleansForANewRoommate : List String := ["vacated bedroom", "its furniture"]

def billedToResidents (damageBeyondWear excessCleaning : Money) : Money :=
  damageBeyondWear + excessCleaning

theorem cleaning_is_billed_in_6_5_and_10_1 (excess : Money) :
    billedToResidents 0 excess = excess ∧ dollars 100 ≤ cleaningCharge excess ∧
      cleaningProductsSuppliedToSuites = false := by
  refine ⟨by simp [billedToResidents], (cleaning_and_packing_each_cost_at_least_100 excess 0).1,
    rfl⟩

inductive Pest where
  | bedbugs | householdPests | seriousPests
  deriving DecidableEq, Repr

def pestNoticeIsDue : Pest → String
  | .bedbugs => "immediately"
  | .householdPests => "when activity is higher"
  | .seriousPests => "as soon as possible"

def relocatedForBedbugs : Bool := false

def bedbugProcedureIncludes : List String := ["testing", "treatment"]

theorem every_pest_must_be_reported_and_bedbugs_do_not_move_you :
    [Pest.bedbugs, .householdPests, .seriousPests].map pestNoticeIsDue =
      ["immediately", "when activity is higher", "as soon as possible"] ∧
      relocatedForBedbugs = false := by decide

/-- 10.3 Facility improvement/construction, p. 13: "Noise due to facility improvement and cleaning,
  that can be disruptive to residents, will typically not begin before 8:00 a.m." -/
def facilityNoiseStartHour : Nat := 8

def emergencyWorkMayStartEarlier : Bool := true

def workContinuesThroughExams : Bool := true

def compensationForDisruption : Money := 0

/-- 10.4 Noise and Vibration, p. 14: "The department attempts to ensure these activities do not
  begin before 7:00 a.m." -/
def outdoorServiceStartHour : Nat := 7

def liableForNoiseAboveTheObjectives : Bool := false

def millarHallUnitsHaveAirConditioning : Bool := true

def airConditioningUnitsPermitted : Bool := false

theorem work_noise_from_seven_is_outside_both_bylaw_windows (n : Night)
    (from_seven : 24 + outdoorServiceStartHour ≤ n.start) :
    ¬ inWindow 17 31 n ∧ ¬ inWindow 23 31 n ∧ outdoorServiceStartHour < facilityNoiseStartHour := by
  simp [inWindow, outdoorServiceStartHour, facilityNoiseStartHour] at *
  omega

example : ¬ inWindow 17 31 { night with start := 31, finish := 33 } :=
  (work_noise_from_seven_is_outside_both_bylaw_windows _ (by decide)).1

theorem one_residence_has_air_conditioning_and_residents_may_not_add_it :
    millarHallUnitsHaveAirConditioning = true ∧ airConditioningUnitsPermitted = false ∧
      mealPlanRequired .millarHall = true := by decide

/-- 10.5 Maintenance and repairs, p. 14: "Upon 24 hours’ written notice, the University may enter
  the unit to make repairs between the hours of 8:00 a.m. and 5:00 p.m. NOTE: In the case of
  emergency, 24 hours’ notice is not required." -/
def repairEntryAllowed (emergency : Bool) (noticeGiven hour : Nat) : Bool :=
  emergency || (decide (24 ≤ noticeGiven) && decide (8 ≤ hour) && decide (hour < 17))

def repairEmailIncludes : List String := ["name", "student number", "unit", "description"]

def aRepairEmailPermitsEntry : Bool := true

def mayRelocateForAMaintenanceEmergency : Bool := true

def noticedIssuesResolvedBefore : List String := ["move-out", "the start of a consecutive term"]

theorem repairs_keep_7_6s_notice_and_10_3s_start_hour :
    noticeHours .repairs = 24 ∧ repairEntryAllowed false 24 facilityNoiseStartHour = true ∧
      repairEntryAllowed false 23 9 = false ∧ repairEntryAllowed false 24 17 = false ∧
      repairEntryAllowed true 0 2 = true := by decide
