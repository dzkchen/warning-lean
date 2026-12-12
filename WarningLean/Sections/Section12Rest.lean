import WarningLean.Sections.Section12
import WarningLean.Sections.Section02

def brokeOneOf {R : Type} (broken : R → Night → Prop) (n : Night) : Prop := ∃ r, broken r n

theorem kept_when_none_is_broken {R : Type} (broken : R → Night → Prop) (n : Night)
    (none_broken : ∀ r, ¬ broken r n) : ¬ brokeOneOf broken n :=
  fun ⟨r, h⟩ => none_broken r h

def actedIrresponsiblyOrHidIdentity (n : Night) : Prop :=
  n.endangered = true ∨ n.compliedWithStaff = false

inductive AccessRule where
  | floorDoorsClosedAndLocked | noEnteringRoomsUninvited | noDisturbingProperty
  | noUnauthorizedEntry | reportSuspiciousPeople
  deriving DecidableEq, Repr

inductive FireRule where
  | evacuateWhenNotified | stayOutUntilPermitted | pullTheAlarm | calmAndOrderly
  | stairsNotElevators | closestExit | closeWindows | knowTheProcedures
  deriving DecidableEq, Repr

inductive ApplianceRule where
  | noCookingInBedrooms | appliancesInKitchens | noBarbecuesOrFires | noExtensionCords
  | safeSpaceHeaters | noOverloadedOutlets | noFullSizeAppliances
  deriving DecidableEq, Repr

inductive ElectricalRule where
  | certifiedEquipment | ratedWattage | suppliedBulbs | nothingUnattended
  | noDronesWithoutApproval | noVehicleCharging | certifiedEbikeChargers
  deriving DecidableEq, Repr

inductive DangerRule where
  | noViolence | screensStayOn | noCablesBetweenRooms | noStolenProperty
  deriving DecidableEq, Repr

inductive DrinkingRule where
  | drinkSafely | legalAgeNineteen | noServingMinors | noOverServing
  deriving DecidableEq, Repr

inductive BrewingRule where
  | noBrewing | noKegs
  deriving DecidableEq, Repr

def brokeADrinkingRule (broken : DrinkingRule → Night → Prop) (n : Night) : Prop :=
  n.openAlcohol = true ∧ brokeOneOf broken n

inductive DrugRule where
  | legalAgeNineteen | noTrafficking | noSubstanceAbuse | notWillfullyPresent
  | noReturningUnderTheInfluence
  deriving DecidableEq, Repr

def brokeTheRestOfTheDrugRules (broken : DrugRule → Night → Prop) (n : Night) : Prop :=
  (n.cannabis = true ∨ n.otherDrugs = true) ∧ brokeOneOf broken n

def brokePolicy29 (n : Night) : Prop := n.smoking = true ∨ n.cannabis = true

def breaksTheLegislationSentence (bylaw : BylawCase) (otherRule : Night → Prop) (n : Night) :
    Prop :=
  breaksLawAttestation bylaw otherRule n

theorem everyone_behaved_responsibly_and_identified_themselves (n : Night)
    (nobody_endangered : n.endangered = false) (complied_with_staff : n.compliedWithStaff = true) :
    ¬ actedIrresponsiblyOrHidIdentity n := by
  simp [actedIrresponsiblyOrHidIdentity, nobody_endangered, complied_with_staff]

theorem nobody_drank_so_no_drinking_rule_was_broken (n : Night)
    (broken : DrinkingRule → Night → Prop) (no_open_alcohol : n.openAlcohol = false) :
    ¬ brokeADrinkingRule broken n := by
  simp [brokeADrinkingRule, no_open_alcohol]

theorem the_rest_of_the_drug_and_smoking_rules_hold (n : Night) (no_cannabis : n.cannabis = false)
    (no_other_drugs : n.otherDrugs = false) (no_smoking : n.smoking = false) :
    (∀ broken, ¬ brokeTheRestOfTheDrugRules broken n) ∧ ¬ brokePolicy29 n := by
  simp [brokeTheRestOfTheDrugRules, brokePolicy29, no_cannabis, no_other_drugs, no_smoking]

theorem the_legislation_sentence_in_12_13_and_12_14_is_attestation_5 (n : Night)
    (otherRule : Night → Prop) (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (ends_at_three : n.finish = 27) (no_money : n.moneyAtStake = false) (no_bank : n.bank = false)
    (no_cut : n.cut = false) (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false)
    (no_other_rule_broken : ¬ otherRule n) :
    independentOfTheFacts (fun (R : NoiseReading) => breaksTheLegislationSentence R.bylaw otherRule)
      strictNoise lenientNoise n :=
  law_attestation_is_independent n otherRule not_silent starts_at_eleven ends_at_three no_money
    no_bank no_cut no_fee same_odds nobody_in_the_betting_business no_other_rule_broken

example : ¬ actedIrresponsiblyOrHidIdentity night ∧
    (∀ broken, ¬ brokeADrinkingRule broken night) ∧
    ((∀ broken, ¬ brokeTheRestOfTheDrugRules broken night) ∧ ¬ brokePolicy29 night) ∧
    ¬ brokeOneOf (fun (_ : AccessRule) _ => False) night ∧
    ¬ brokeOneOf (fun (_ : FireRule) _ => False) night ∧
    ¬ brokeOneOf (fun (_ : ApplianceRule) _ => False) night ∧
    ¬ brokeOneOf (fun (_ : ElectricalRule) _ => False) night ∧
    ¬ brokeOneOf (fun (_ : DangerRule) _ => False) night ∧
    ¬ brokeOneOf (fun (_ : BrewingRule) _ => False) night ∧
    independentOfTheFacts
      (fun (R : NoiseReading) => breaksTheLegislationSentence R.bylaw (fun _ => False))
      strictNoise lenientNoise night :=
  ⟨everyone_behaved_responsibly_and_identified_themselves night rfl rfl,
    fun broken => nobody_drank_so_no_drinking_rule_was_broken night broken rfl,
    the_rest_of_the_drug_and_smoking_rules_hold night rfl rfl rfl,
    kept_when_none_is_broken _ _ (fun _ h => h), kept_when_none_is_broken _ _ (fun _ h => h),
    kept_when_none_is_broken _ _ (fun _ h => h), kept_when_none_is_broken _ _ (fun _ h => h),
    kept_when_none_is_broken _ _ (fun _ h => h), kept_when_none_is_broken _ _ (fun _ h => h),
    the_legislation_sentence_in_12_13_and_12_14_is_attestation_5 night _ rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (fun h => h)⟩

example : actedIrresponsiblyOrHidIdentity { night with endangered := true } ∧
    brokeADrinkingRule (fun _ _ => True) { night with openAlcohol := true } ∧
    brokePolicy29 { night with smoking := true } ∧
    brokeOneOf (fun (r : ApplianceRule) _ => r = .noExtensionCords) night ∧
    brokeTheRestOfTheDrugRules (fun _ _ => True) { night with otherDrugs := true } :=
  ⟨Or.inl rfl, ⟨rfl, .drinkSafely, trivial⟩, Or.inl rfl, ⟨.noExtensionCords, rfl⟩,
    Or.inr rfl, .noTrafficking, trivial⟩
