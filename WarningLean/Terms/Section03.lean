import WarningLean.Terms.Section02

inductive Residence where
  | village1 | ronEydtVillage | millarHall | mackenzieKingVillage | uwPlace
  | columbiaLakeVillageSouth | columbiaLakeVillageNorth | minotaHagey | newResidenceBuilding
  deriving DecidableEq, Repr

inductive Occupancy where
  | single | interconnecting | double
  deriving DecidableEq, Repr

structure FeeRow where
  residence : Residence
  occupancy : Occupancy
  unit : String
  fee : Money
  deriving DecidableEq, Repr

/-- 3.1 Residence fee chart*, p. 4: "*Note: Rates are for the 2026/27 academic term." Each row is a
  single-term fee in cents; the unit is the chart's text in parentheses. -/
def feeChart : List FeeRow := [
  ⟨.village1, .single, "", dollars 4600⟩,
  ⟨.village1, .interconnecting, "", dollars 4390⟩,
  ⟨.village1, .double, "", dollars 4127⟩,
  ⟨.ronEydtVillage, .double, "", dollars 4127⟩,
  ⟨.millarHall, .single, "", dollars 5046⟩,
  ⟨.millarHall, .double, "", dollars 4808⟩,
  ⟨.mackenzieKingVillage, .single, "in 4 bedroom suite", dollars 5492⟩,
  ⟨.uwPlace, .single, "in 2 bedroom suite", dollars 4962⟩,
  ⟨.uwPlace, .single, "in 3 bedroom suite", dollars 4697⟩,
  ⟨.uwPlace, .single, "in 4 bedroom suite", dollars 4697⟩,
  ⟨.uwPlace, .double, "in 3 bedroom suite", dollars 4334⟩,
  ⟨.columbiaLakeVillageSouth, .single, "in 3 or 4 bedroom townhouse", dollars 4387⟩,
  ⟨.columbiaLakeVillageNorth, .single, "in 2 bedroom townhouse", dollars 4387⟩,
  ⟨.minotaHagey, .single, "", dollars 4797⟩,
  ⟨.newResidenceBuilding, .single, "", dollars 5416⟩,
  ⟨.newResidenceBuilding, .double, "", dollars 5048⟩,
  ⟨.newResidenceBuilding, .single, "in 2 bedroom suite", dollars 5908⟩]

def ratesAreFor : List Nat := [2026, 2027]

def twoTermFee (r : FeeRow) : Money := 2 * r.fee

theorem the_fee_chart_has_17_rows_in_9_residences :
    feeChart.length = 17 ∧ (feeChart.map (·.residence)).eraseDups.length = 9 := by decide

theorem fees_run_from_4127_to_5908 :
    feeChart.all (fun r => dollars 4127 ≤ r.fee && r.fee ≤ dollars 5908) = true ∧
      (feeChart.filter (·.fee == dollars 4127)).map (·.residence) = [.village1, .ronEydtVillage] ∧
      (feeChart.filter (·.fee == dollars 5908)).map (·.residence) = [.newResidenceBuilding] := by
  decide

theorem a_single_costs_more_than_a_double_wherever_both_exist :
    feeChart.all (fun s => feeChart.all (fun d =>
      !(s.residence == d.residence && s.occupancy == .single && d.occupancy == .double) ||
        decide (d.fee < s.fee))) = true := by decide

/-- 3.2 Meal plan fees, p. 4: "You have a full cooking facility in your suite so you can prepare your
  own food in accordance with health and safety standards, all applicable laws, and University of
  Waterloo regulations and policies." The three residences that require a Traditional plan are
  listed as true. -/
def mealPlanRequired : Residence → Bool
  | .millarHall | .ronEydtVillage | .village1 => true
  | _ => false

inductive MealPlan where
  | traditionalA | traditionalB | traditionalC
  | advantageA | advantageB | advantageC | advantageD | advantageE
  deriving DecidableEq, Repr

def mealPlanFee : MealPlan → Money
  | .traditionalA | .advantageA => dollars 4600
  | .traditionalB | .advantageB => dollars 4020
  | .traditionalC | .advantageC => dollars 3440
  | .advantageD => dollars 2750
  | .advantageE => dollars 2220

def plansOnOffer (r : Residence) : List MealPlan :=
  if mealPlanRequired r then [.traditionalA, .traditionalB, .traditionalC]
  else [.advantageA, .advantageB, .advantageC, .advantageD, .advantageE]

def mealPlanIsOptional (r : Residence) : Bool := !mealPlanRequired r

def suiteHasFullCookingFacility (r : Residence) : Bool := !mealPlanRequired r

def cheapestTerm (r : FeeRow) : Money :=
  r.fee + if mealPlanRequired r.residence then mealPlanFee .traditionalC else 0

theorem traditional_plans_cost_what_advantage_a_to_c_cost :
    [MealPlan.traditionalA, .traditionalB, .traditionalC].map mealPlanFee =
      [MealPlan.advantageA, .advantageB, .advantageC].map mealPlanFee := by decide

theorem the_cheapest_term_with_a_required_plan_costs_7567 :
    ((feeChart.filter (fun r => mealPlanRequired r.residence)).map cheapestTerm).min? =
      some (dollars 7567) ∧
      feeChart.all (fun r => !mealPlanRequired r.residence || dollars 7567 ≤ cheapestTerm r) =
        true := by decide

/-- 3.3 Special dietary needs, p. 5: "Students with medical dietary restrictions must complete the
  Accessible Housing Application for residence-assignment accommodation requests." -/
def needsTheAccessibleHousingApplication (medicalDietaryRestriction : Bool) : Bool :=
  medicalDietaryRestriction

def contactingFoodServicesIsEncouraged : Bool := true

def placementWithSimilarDietsIsGuaranteed : Bool := false

theorem only_a_medical_restriction_needs_the_application :
    needsTheAccessibleHousingApplication true = true ∧
      needsTheAccessibleHousingApplication false = false ∧
      placementWithSimilarDietsIsGuaranteed = false := by decide
