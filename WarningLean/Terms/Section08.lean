import WarningLean.Terms.Section07

inductive Furnishing where
  | twinBed | mattress | desk | chair | studyLight | bookshelf | closet | dresser | wasteBasket
  | internetConnection
  deriving DecidableEq, Repr

def roomFurnishings : List Furnishing :=
  [.twinBed, .mattress, .desk, .chair, .studyLight, .bookshelf, .closet, .dresser, .wasteBasket,
    .internetConnection]

def mattressInches : Nat × Nat := (36, 78)

def otherBedSizesAreCommunicated : Bool := true

theorem the_mattress_is_longer_than_both_height_thresholds :
    roomFurnishings.length = 10 ∧ tallByFeetAndInches (mattressInches.2 * 254) = true ∧
      tallByCentimetres (mattressInches.2 * 254) = true ∧
      mattressInches.2 * 254 - 77 * 254 = 254 := by decide

/-- 8.2 Room Condition Guide, p. 11: "It is your responsibility to notify maintenance of any issue
  you find within your room. Left unaddressed an issue could worsen and you could be held
  accountable." -/
def mayBeHeldAccountable (issueFound maintenanceNotified : Bool) : Bool :=
  issueFound && !maintenanceNotified

def roomConditionGuideIsRequired : Bool := false

theorem notifying_maintenance_is_required_and_the_guide_is_not (issueFound : Bool) :
    mayBeHeldAccountable issueFound true = false ∧ mayBeHeldAccountable true false = true ∧
      roomConditionGuideIsRequired = false := by
  cases issueFound <;> decide

/-- 8.3 Property storage, p. 11: "We do not accept responsibility for the storage or safekeeping of
  property abandoned in residence rooms." -/
def responsibleForAbandonedProperty : Bool := false

theorem property_left_behind_is_never_kept_safe :
    responsibleForAbandonedProperty = false ∧ responsibleForItemsLeftBehind = false := by decide

def airConditionerRemovalCharge (removal repairs : Money) : Money := removal + repairs

def approvedAirConditioningMayMean : List String := ["special residence placement", "room change"]

def roomDamageCharge (damage loss cleaning : Money) : Money := damage + loss + cleaning

def suiteCommonAreaDamageIsJoint : Bool := true

def universityLiableForPersonalProperty : Bool := false

def universityLiableForInjury : Bool := false

theorem the_university_takes_on_neither_property_nor_injury :
    universityLiableForPersonalProperty = false ∧ universityLiableForInjury = false ∧
      roomDamageCharge 0 0 0 = 0 := by decide

/-- 8.6 Asbestos in buildings, p. 11: "Asbestos poses a health risk only when fibers are present in
  the air that people breathe." -/
def asbestosHealthRisk (fibresInTheAir : Bool) : Bool := fibresInTheAir

def asbestosProgramFollows : String := "Ontario Regulation 278/02"

def someResidenceBuildingsContainAsbestos : Bool := true

def asbestosInventoryIsComplete : Bool := true

theorem asbestos_in_a_building_is_no_risk_until_it_is_airborne :
    someResidenceBuildingsContainAsbestos = true ∧ asbestosHealthRisk false = false := by decide

def moldRequiresMoving : Bool := false

def moistureDuties : List String :=
  ["closets not jammed packed", "windows and blinds opened regularly", "no humidifiers"]

def periodicMoistureEntry : EntryReason := .inspection

theorem moisture_visits_are_inspections_under_7_6 :
    periodicMoistureEntry ∈ enterableWithoutNotice ∧ moldRequiresMoving = false := by decide

def accessibleHousingRoutes : List (List Nat × String) := [
  ([3, 3], "medical dietary restrictions"), ([5, 4], "accommodation requests"),
  ([8, 4], "air-conditioning for medical reasons"), ([8, 7], "a medically documented need"),
  ([11, 6], "service animals")]

theorem five_clauses_send_residents_to_accessible_housing :
    accessibleHousingRoutes.map (·.1) = [[3, 3], [5, 4], [8, 4], [8, 7], [11, 6]] ∧
      needsTheAccessibleHousingApplication true = true := by decide
