import WarningLean.Sections.Section11

def overstayedAsAGuest (IsGuest : Night → Prop) (n : Night) : Prop :=
  IsGuest n ∧ 48 ≤ n.finish - n.start

def hadAnOvernightGuestInABarredPeriod (IsGuest : Night → Prop) (barred : Night → Prop)
    (n : Night) : Prop :=
  IsGuest n ∧ n.sleptOver = true ∧ barred n

def leftAStrangerUnreported (reported : Night → Prop) (n : Night) : Prop :=
  n.allResidents = false ∧ ¬ reported n

inductive HostDuty where
  | answerForGuests | guestsFollowTheRules | noPossessionsKept | occasionalVisitsOnly
  | noFrequentOvernights | informRoommatesInAdvance | noSalespersonsOrCanvassers
  deriving DecidableEq, Repr

def brokeAHostDuty (broken : HostDuty → Night → Prop) (n : Night) : Prop := ∃ d, broken d n

inductive PosterRule where
  | twoSidedMounts | removedWhenRequired | detectorsUnobstructed
  deriving DecidableEq, Repr

def brokeAPosterRule (broken : PosterRule → Night → Prop) (n : Night) : Prop :=
  n.posters = true ∧ ∃ r, broken r n

def skippedSelfIsolation (isolated : Night → Prop) (n : Night) : Prop :=
  n.illness = true ∧ ¬ isolated n

def keptAnUnregisteredAnimal (registered : Night → Prop) (n : Night) : Prop :=
  n.pets = true ∧ ¬ registered n

inductive EatingRule where
  | courteous | foodInContainers | prepackagedOutsideCafeterias
  deriving DecidableEq, Repr

def brokeAnEatingRule (broken : EatingRule → Night → Prop) (n : Night) : Prop := ∃ r, broken r n

def mistreatedStaffOrLetGuestsDoSo (n : Night) : Prop :=
  n.respectfulToStaff = false ∨ n.harassment = true

theorem the_game_was_shorter_than_any_guest_stay (n : Night) (IsGuest : Night → Prop)
    (starts_at_eleven : n.start = 23) (ends_at_three : n.finish = 27) :
    ¬ overstayedAsAGuest IsGuest n := by
  simp [overstayedAsAGuest, starts_at_eleven, ends_at_three]

theorem no_overnight_guest_in_any_barred_period (n : Night) (IsGuest barred : Night → Prop)
    (nobody_slept_over : n.sleptOver = false) :
    ¬ hadAnOvernightGuestInABarredPeriod IsGuest barred n := by
  simp [hadAnOvernightGuestInABarredPeriod, nobody_slept_over]

theorem nobody_needed_reporting (n : Night) (reported : Night → Prop)
    (all_players_residents : n.allResidents = true) : ¬ leftAStrangerUnreported reported n := by
  simp [leftAStrangerUnreported, all_players_residents]

theorem every_host_duty_was_kept (n : Night) (broken : HostDuty → Night → Prop)
    (none_broken : ∀ d, ¬ broken d n) : ¬ brokeAHostDuty broken n :=
  fun ⟨d, h⟩ => none_broken d h

theorem the_rest_of_11_4_to_11_6_and_11_9_holds (n : Night) (no_posters : n.posters = false)
    (nobody_was_ill : n.illness = false) (no_pets : n.pets = false)
    (staff_treated_respectfully : n.respectfulToStaff = true)
    (nobody_harassed : n.harassment = false) :
    (∀ broken, ¬ brokeAPosterRule broken n) ∧ (∀ isolated, ¬ skippedSelfIsolation isolated n) ∧
      (∀ registered, ¬ keptAnUnregisteredAnimal registered n) ∧
      ¬ mistreatedStaffOrLetGuestsDoSo n := by
  simp [brokeAPosterRule, skippedSelfIsolation, keptAnUnregisteredAnimal,
    mistreatedStaffOrLetGuestsDoSo, no_posters, nobody_was_ill, no_pets,
    staff_treated_respectfully, nobody_harassed]

theorem every_eating_rule_was_kept (n : Night) (broken : EatingRule → Night → Prop)
    (none_broken : ∀ r, ¬ broken r n) : ¬ brokeAnEatingRule broken n :=
  fun ⟨r, h⟩ => none_broken r h

example : (∀ IsGuest barred reported, ¬ overstayedAsAGuest IsGuest night ∧
      ¬ hadAnOvernightGuestInABarredPeriod IsGuest barred night ∧
      ¬ leftAStrangerUnreported reported night) ∧
    ¬ brokeAHostDuty (fun _ _ => False) night ∧ ¬ brokeAnEatingRule (fun _ _ => False) night ∧
    ((∀ broken, ¬ brokeAPosterRule broken night) ∧
      (∀ isolated, ¬ skippedSelfIsolation isolated night) ∧
      (∀ registered, ¬ keptAnUnregisteredAnimal registered night) ∧
      ¬ mistreatedStaffOrLetGuestsDoSo night) :=
  ⟨fun IsGuest barred reported => ⟨the_game_was_shorter_than_any_guest_stay night IsGuest rfl rfl,
      no_overnight_guest_in_any_barred_period night IsGuest barred rfl,
      nobody_needed_reporting night reported rfl⟩,
    every_host_duty_was_kept night _ (fun _ h => h),
    every_eating_rule_was_kept night _ (fun _ h => h),
    the_rest_of_11_4_to_11_6_and_11_9_holds night rfl rfl rfl rfl rfl⟩

example : overstayedAsAGuest (fun _ => True) { night with finish := 71 } ∧
    hadAnOvernightGuestInABarredPeriod (fun _ => True) (fun _ => True)
      { night with sleptOver := true } ∧
    leftAStrangerUnreported (fun _ => False) { night with allResidents := false } := by
  simp [overstayedAsAGuest, hadAnOvernightGuestInABarredPeriod, leftAStrangerUnreported, night,
    anOrdinaryLounge]

example : brokeAPosterRule (fun _ _ => True) { night with posters := true } ∧
    skippedSelfIsolation (fun _ => False) { night with illness := true } ∧
    keptAnUnregisteredAnimal (fun _ => False) { night with pets := true } ∧
    mistreatedStaffOrLetGuestsDoSo { night with harassment := true } :=
  ⟨⟨rfl, .twoSidedMounts, trivial⟩, ⟨rfl, fun h => h⟩, ⟨rfl, fun h => h⟩, Or.inr rfl⟩
