import WarningLean.Incident

/-- 12.1 Compliance, p. 16: "Residents shall comply with instructions given by the residence staff,
  Special Constable Services and other people in authority within residence. Residents shall
  accurately identify themselves if requested to do so." We model both duties as one fact,
  compliedWithStaff. -/
def ignoredAnInstruction (n : Night) : Prop := n.compliedWithStaff = false

/-- 12.2 Access to residence rooms, p. 16: "Residents must not prop doors open. You must not open
  doors for people or allow people into residence if they are not personally known to you." We model
  letting a stranger in as a player who is not a resident. -/
def breachedAccess (n : Night) : Prop := n.doorsPropped = true ∨ n.allResidents = false

/-- 12.3 Fire safety, pp. 16-17: "The discharging, tampering with or operating of any fire
  prevention or detection apparatus for any purpose other than the control of fire is strictly
  prohibited." -/
def tamperedWithFireEquipment (n : Night) : Prop := n.fireEquipmentTouched = true

/-- 12.4 Cooking/Appliances, p. 17: "Lighting/burning candles, incense, or oil lamps, or any
  appliance requiring combustible fuel is not permitted in any residence." -/
def litSomething (n : Night) : Prop := n.cookingOrCandles = true

/-- 12.5 Storage, p. 17: "Residents are not permitted to keep bicycles, e‑bikes, or large personal
  items in any stairwell, hallway, or common area of a residence." We leave "large personal items"
  open as large, and the result holds for every reading of it. -/
def storedALargeItem (large : Night → Prop) (n : Night) : Prop :=
  n.itemsLeft = true ∧ large n ∧ n.place.commonArea = true

/-- 12.6 Electrical equipment, p. 17: "Residents are not permitted to install or operate video
  surveillance equipment within Campus Housing buildings or units, including but not limited to
  video doorbells, cameras, or audio/video recording devices." -/
def operatedSurveillance (n : Night) : Prop := n.recorded = true

/-- 12.7 Weapons and physical violence, p. 18: "Firecrackers, firearms, weapons, or any object the
  Residence Life Co-ordinator considers dangerous to the health and/or wellbeing of fellow
  residents, are strictly prohibited." We count every object the clause lists as a weapon. -/
def broughtAWeapon (n : Night) : Prop := n.weapons = true

/-- 12.8 Dangerous behaviour, p. 18: "Residents must refrain from dangerous behaviour (i.e. sitting
  on window sills, being on the roof of any residence, throwing or dropping items from windows)."
  and "Pranks of any kind are deemed a threat to safety and security of other residents and are
  therefore prohibited." -/
def behavedDangerously (n : Night) : Prop := n.endangered = true ∨ n.pranks = true

/-- 12.9 Stolen property, p. 18: "Residents must refrain from using another student's property
  without prior permission." -/
def usedPropertyWithoutPermission (n : Night) : Prop := n.borrowedWithoutPermission = true

/-- 12.10 Harassment and abuse, p. 18: "Freedom from bodily harm, sexual assault, domestic violence,
  threats, harassment, or damage to personal property by others is a legislated right. Any resident
  who denies another resident or staff member of those rights will be in breach of the residence
  contract and may face criminal charges." We model the listed rights as freedom from harassment and
  from damage to property. -/
def deniedAListedRight (n : Night) : Prop := n.harassment = true ∨ n.damage = true

/-- 12.11 Alcohol, p. 18: "In residence, the consumption of alcoholic beverages is restricted to the
  bedrooms and suites. Open alcoholic beverages are not permitted in hallways, common areas or
  outside of residence buildings." -/
def openAlcoholInACommonArea (n : Night) : Prop :=
  n.openAlcohol = true ∧ n.place.commonArea = true

/-- 12.12 Drinking games, pp. 18-19: "Drinking games and the use of instruments and paraphernalia
  used in unsafe drinking practices (i.e. funnels) to maximize or accelerate the consumption of
  alcohol are prohibited in all areas of residence." and "Parties held without sanction by Residence
  Life staff are prohibited." We leave "parties" open: read broadly, any gathering is a party, and
  read in the context of this clause, a party involves drinking. -/
def breaksDrinkingGames (IsParty : Night → Prop) (n : Night) : Prop :=
  n.drinkingGame = true ∨ (IsParty n ∧ n.sanctioned = false)

def partyMeansAnyGathering (n : Night) : Prop := 2 ≤ n.players

def partyMeansDrinking (n : Night) : Prop := n.openAlcohol = true

/-- 12.13 Drugs, p. 19: "Students in residence are prohibited from trafficking, possessing, using,
  or consuming any illegal drug substance in residence or surrounding property." and "The
  University’s Tobacco and Smoke-Free Policy prohibits smoking and vaping, including smoking or
  vaping cannabis, and the use of any tobacco products on the University of Waterloo Campus." -/
def usedDrugs (n : Night) : Prop := n.cannabis = true ∨ n.otherDrugs = true

/-- 12.14 Smoking, p. 19: "Smoking and smoking related activities (including, but not limited to,
  vaping and e-cigarettes) are strictly prohibited in all residence buildings and immediate
  surrounding areas." -/
def smoked (n : Night) : Prop := n.smoking = true

theorem every_instruction_was_followed (n : Night)
    (complied_with_staff : n.compliedWithStaff = true) :
    ¬ ignoredAnInstruction n := by
  simp [ignoredAnInstruction, complied_with_staff]

theorem no_door_was_propped_and_nobody_was_let_in (n : Night)
    (no_doors_propped : n.doorsPropped = false) (all_players_residents : n.allResidents = true) :
    ¬ breachedAccess n := by
  simp [breachedAccess, no_doors_propped, all_players_residents]

theorem no_fire_equipment_was_touched (n : Night)
    (no_fire_equipment_touched : n.fireEquipmentTouched = false) :
    ¬ tamperedWithFireEquipment n := by
  simp [tamperedWithFireEquipment, no_fire_equipment_touched]

theorem nothing_was_lit (n : Night) (no_cooking_or_candles : n.cookingOrCandles = false) :
    ¬ litSomething n := by
  simp [litSomething, no_cooking_or_candles]

theorem storage_rule_holds_whatever_counts_as_large (n : Night) (large : Night → Prop)
    (no_items_left : n.itemsLeft = false) : ¬ storedALargeItem large n := by
  simp [storedALargeItem, no_items_left]

theorem nothing_was_recorded (n : Night) (nothing_recorded : n.recorded = false) :
    ¬ operatedSurveillance n := by
  simp [operatedSurveillance, nothing_recorded]

theorem nobody_brought_a_weapon (n : Night) (no_weapons : n.weapons = false) :
    ¬ broughtAWeapon n := by
  simp [broughtAWeapon, no_weapons]

theorem no_pranks_and_nothing_dangerous (n : Night) (nobody_endangered : n.endangered = false)
    (no_pranks : n.pranks = false) : ¬ behavedDangerously n := by
  simp [behavedDangerously, nobody_endangered, no_pranks]

theorem nothing_was_used_without_asking (n : Night)
    (borrowed_with_permission : n.borrowedWithoutPermission = false) :
    ¬ usedPropertyWithoutPermission n := by
  simp [usedPropertyWithoutPermission, borrowed_with_permission]

theorem nobody_was_harassed (n : Night) (nobody_harassed : n.harassment = false)
    (nothing_damaged : n.damage = false) : ¬ deniedAListedRight n := by
  simp [deniedAListedRight, nobody_harassed, nothing_damaged]

theorem no_open_alcohol_at_the_table (n : Night) (no_open_alcohol : n.openAlcohol = false) :
    ¬ openAlcoholInACommonArea n := by
  simp [openAlcoholInACommonArea, no_open_alcohol]

theorem party_clause_is_independent (n : Night) (no_drinking_game : n.drinkingGame = false)
    (not_sanctioned : n.sanctioned = false) (more_than_one : 2 ≤ n.players)
    (no_open_alcohol : n.openAlcohol = false) :
    independentOfTheFacts breaksDrinkingGames partyMeansAnyGathering partyMeansDrinking n := by
  simp [independentOfTheFacts, breaksDrinkingGames, partyMeansAnyGathering, partyMeansDrinking,
    no_drinking_game, not_sanctioned, more_than_one, no_open_alcohol]

theorem nobody_used_drugs (n : Night) (no_cannabis : n.cannabis = false)
    (no_other_drugs : n.otherDrugs = false) : ¬ usedDrugs n := by
  simp [usedDrugs, no_cannabis, no_other_drugs]

theorem nobody_smoked (n : Night) (no_smoking : n.smoking = false) : ¬ smoked n := by
  simp [smoked, no_smoking]

example : ¬ ignoredAnInstruction night ∧ ¬ breachedAccess night ∧
    ¬ tamperedWithFireEquipment night ∧ ¬ litSomething night ∧
    (∀ large, ¬ storedALargeItem large night) ∧ ¬ operatedSurveillance night ∧
    ¬ broughtAWeapon night ∧ ¬ behavedDangerously night ∧
    ¬ usedPropertyWithoutPermission night ∧ ¬ deniedAListedRight night ∧
    ¬ openAlcoholInACommonArea night ∧
    independentOfTheFacts breaksDrinkingGames partyMeansAnyGathering partyMeansDrinking night ∧
    ¬ usedDrugs night ∧ ¬ smoked night :=
  ⟨every_instruction_was_followed night rfl,
    no_door_was_propped_and_nobody_was_let_in night rfl rfl,
    no_fire_equipment_was_touched night rfl, nothing_was_lit night rfl,
    fun large => storage_rule_holds_whatever_counts_as_large night large rfl,
    nothing_was_recorded night rfl, nobody_brought_a_weapon night rfl,
    no_pranks_and_nothing_dangerous night rfl rfl, nothing_was_used_without_asking night rfl,
    nobody_was_harassed night rfl rfl, no_open_alcohol_at_the_table night rfl,
    party_clause_is_independent night rfl rfl (by decide) rfl, nobody_used_drugs night rfl rfl,
    nobody_smoked night rfl⟩

example : ignoredAnInstruction { night with compliedWithStaff := false } ∧
    breachedAccess { night with allResidents := false } ∧
    tamperedWithFireEquipment { night with fireEquipmentTouched := true } ∧
    litSomething { night with cookingOrCandles := true } ∧
    storedALargeItem (fun _ => True) { night with itemsLeft := true } ∧
    operatedSurveillance { night with recorded := true } ∧
    broughtAWeapon { night with weapons := true } ∧
    behavedDangerously { night with pranks := true } ∧
    usedPropertyWithoutPermission { night with borrowedWithoutPermission := true } ∧
    deniedAListedRight { night with harassment := true } ∧
    openAlcoholInACommonArea { night with openAlcohol := true } ∧
    breaksDrinkingGames partyMeansDrinking { night with openAlcohol := true } ∧
    usedDrugs { night with otherDrugs := true } ∧
    smoked { night with smoking := true } := by
  simp [ignoredAnInstruction, breachedAccess, tamperedWithFireEquipment, litSomething,
    storedALargeItem, operatedSurveillance, broughtAWeapon, behavedDangerously,
    usedPropertyWithoutPermission, deniedAListedRight, openAlcoholInACommonArea,
    breaksDrinkingGames, partyMeansDrinking, usedDrugs, smoked, night, anOrdinaryLounge,
    Space.commonArea, Space.exclusive]
