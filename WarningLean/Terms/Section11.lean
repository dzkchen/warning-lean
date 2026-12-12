import WarningLean.Terms.Section10

def guestStayAllowed (consecutiveHours : Nat) : Bool := consecutiveHours < 48

inductive Period where
  | orientationWeek | dayBeforeStPatricksDay | stPatricksDay | finalExamPeriod | otherwise
  deriving DecidableEq, Repr

def overnightGuestsAllowed : Period → Bool
  | .otherwise => true
  | _ => false

def guestRuleBreachMayBring : List String :=
  ["guest privileges suspended", "guest privileges revoked", "non-residents banned"]

theorem guests_leave_before_48_hours_and_four_periods_bar_overnights :
    guestStayAllowed 47 = true ∧ guestStayAllowed 48 = false ∧
      ([Period.orientationWeek, .dayBeforeStPatricksDay, .stPatricksDay, .finalExamPeriod,
        .otherwise].filter (fun p => !overnightGuestsAllowed p)).length = 4 := by decide

def rlcMayRequirePosterRemoval : Bool := true

def illnessDisclosureIsConfidentialWherePossible : Bool := true

def mayBeRequiredToSelfIsolate : Bool := true

def mayNotifyPublicHealthOnNonCompliance : Bool := true

def serviceAnimalsNeed : List String :=
  ["Accessible Housing registration", "Service Animal Verification"]

def cafeteriasHoldingDishes : List Residence := [.millarHall, .ronEydtVillage, .village1]

theorem dishes_stay_in_the_three_meal_plan_residences :
    cafeteriasHoldingDishes.all mealPlanRequired = true ∧
      cafeteriasHoldingDishes = [Residence.millarHall, .ronEydtVillage, .village1] := by decide

def staffPoliciesCited : List Nat := [33, 34]

def staffMayEndAnInteraction : Bool := true

def specialConstablesCalledFor : List String := ["aggressive behaviour", "threatening behaviour"]

theorem the_staff_clause_cites_two_policies :
    staffPoliciesCited = [33, 34] ∧ staffMayEndAnInteraction = true := by decide
