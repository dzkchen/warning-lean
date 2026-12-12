import WarningLean.CommercialUse
import WarningLean.Nuisance

/-- 11.2 Guests, pp. 14-15: "Guests must be accompanied by their host at all times." and "Overnight
  stays are limited and must respect the comfort and consent of all roommates/suitemates." We leave
  "guest" open as IsGuest, and the result holds whoever counts as one. -/
def breaksGuestRules (IsGuest : Night → Prop) (n : Night) : Prop :=
  IsGuest n ∧ (n.guestUnaccompanied = true ∨ n.sleptOver = true)

/-- 11.4 Posters, p. 15: "Posters or promotional materials must be approved in writing by Campus
  Housing before posting." We count every poster as unapproved. -/
def putUpAPoster (n : Night) : Prop := n.posters = true

/-- 11.5 Illness, p. 15: "Due to the communal nature of residence living, people suspected of being
  infected with a communicable disease with a potential to infect other residents or University
  community members are required to seek medical attention and inform the University of Waterloo’s
  Residence Life staff." Whether the illness was reported is the parameter informed, and the result
  holds for every value of it. -/
def unreportedIllness (informed : Night → Prop) (n : Night) : Prop :=
  n.illness = true ∧ ¬ informed n

/-- 11.6 Pets, p. 15: "Residents are prohibited from keeping non-service pets/animals of any kind in
  their rooms or common areas." -/
def keptAPet (n : Night) : Prop := n.pets = true

/-- 11.7 Food and cafeteria dishes, p. 15: "Bringing cafeteria dishes onto the residences floors is
  not permitted and will result in sanctions. Inappropriate or disruptive behaviour in a University
  of Waterloo cafeteria or residence dining room is not permitted and may result in disciplinary
  action." We leave "inappropriate or disruptive" open as disruptive, and the result holds for every
  reading of it. -/
def breaksFoodRules (disruptive : Night → Prop) (n : Night) : Prop :=
  n.cafeteriaDishes = true ∨ (n.place = .diningRoom ∧ disruptive n)

/-- 11.9 Interactions with staff, p. 16: "It is expected that all residents, guests of residents,
  and support persons, interact with Campus Housing staff respectfully." -/
def disrespectedStaff (n : Night) : Prop := n.respectfulToStaff = false

theorem guest_rules_hold_whoever_counts_as_a_guest (n : Night) (IsGuest : Night → Prop)
    (guests_stayed_with_their_hosts : n.guestUnaccompanied = false)
    (nobody_slept_over : n.sleptOver = false) :
    ¬ breaksGuestRules IsGuest n := by
  simp [breaksGuestRules, guests_stayed_with_their_hosts, nobody_slept_over]

theorem nothing_was_posted (n : Night) (no_posters : n.posters = false) : ¬ putUpAPoster n := by
  simp [putUpAPoster, no_posters]

theorem no_illness_went_unreported (n : Night) (informed : Night → Prop)
    (nobody_was_ill : n.illness = false) : ¬ unreportedIllness informed n := by
  simp [unreportedIllness, nobody_was_ill]

theorem no_pets_were_kept (n : Night) (no_pets : n.pets = false) : ¬ keptAPet n := by
  simp [keptAPet, no_pets]

theorem food_rules_hold_however_disruptive_is_read (n : Night) (disruptive : Night → Prop)
    (in_the_lounge : n.place = .floorLounge) (no_cafeteria_dishes : n.cafeteriaDishes = false) :
    ¬ breaksFoodRules disruptive n := by
  simp [breaksFoodRules, in_the_lounge, no_cafeteria_dishes]

theorem everyone_was_respectful_to_staff (n : Night)
    (staff_treated_respectfully : n.respectfulToStaff = true) : ¬ disrespectedStaff n := by
  simp [disrespectedStaff, staff_treated_respectfully]

example : (∀ IsGuest, ¬ breaksGuestRules IsGuest night) ∧ ¬ putUpAPoster night ∧
    (∀ informed, ¬ unreportedIllness informed night) ∧ ¬ keptAPet night ∧
    (∀ disruptive, ¬ breaksFoodRules disruptive night) ∧ ¬ disrespectedStaff night :=
  ⟨fun IsGuest => guest_rules_hold_whoever_counts_as_a_guest night IsGuest rfl rfl,
    nothing_was_posted night rfl, fun informed => no_illness_went_unreported night informed rfl,
    no_pets_were_kept night rfl,
    fun disruptive => food_rules_hold_however_disruptive_is_read night disruptive rfl rfl,
    everyone_was_respectful_to_staff night rfl⟩

example : breaksGuestRules (fun _ => True) { night with sleptOver := true } ∧
    putUpAPoster { night with posters := true } ∧
    unreportedIllness (fun _ => False) { night with illness := true } ∧
    keptAPet { night with pets := true } ∧
    breaksFoodRules (fun _ => True) { night with place := .diningRoom } ∧
    disrespectedStaff { night with respectfulToStaff := false } := by
  simp [breaksGuestRules, putUpAPoster, unreportedIllness, keptAPet, breaksFoodRules,
    disrespectedStaff]
