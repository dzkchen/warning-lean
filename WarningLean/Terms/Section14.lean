import WarningLean.Terms.Section13Process

def donsAre : List String := ["upper-year students", "graduate students"]

def donsLiveInTheBuilding : Bool := true

def donsAreOnCall : String := "daily"

def tutoringOffers : List String :=
  ["regular tutoring hours", "midterm exam prep", "final exam prep"]

theorem dons_live_in_and_tutoring_covers_both_exam_seasons :
    donsLiveInTheBuilding = true ∧ tutoringOffers.length = 3 := by decide

inductive DeskService where
  | lockoutHelp | questions | pool
  deriving DecidableEq, Repr

/-- 14.3 Desk Services, p. 23: "Who do you see if you've locked yourself out of your room, have a
  question, or just want to play pool? Your residence Front Desk Assistant (FDA)." -/
def deskServices : List DeskService := [.lockoutHelp, .questions, .pool]

def deskHours : Residence → Option (Nat × Nat)
  | .ronEydtVillage | .village1 | .uwPlace => some (0, 24)
  | .columbiaLakeVillageSouth | .columbiaLakeVillageNorth | .mackenzieKingVillage => some (8, 24)
  | _ => none

def deskOpenAt (r : Residence) (hour : Nat) : Option Bool :=
  (deskHours r).map (fun h => decide (h.1 ≤ hour) && decide (hour < h.2))

def deskHoursMayChange : Bool := true

theorem the_front_desk_offers_pool_and_lockout_help :
    DeskService.pool ∈ deskServices ∧ DeskService.lockoutHelp ∈ deskServices ∧
      frontDeskHelpsWithLockouts = true := by decide

theorem at_two_in_the_morning_three_desks_are_open_and_three_are_closed :
    [Residence.ronEydtVillage, .village1, .uwPlace].all (deskOpenAt · 2 == some true) = true ∧
      [Residence.columbiaLakeVillageSouth, .columbiaLakeVillageNorth,
        .mackenzieKingVillage].all (deskOpenAt · 2 == some false) = true ∧
      deskOpenAt .minotaHagey 2 = none := by decide

def itDeskLocations : List Residence := [.village1, .uwPlace]

def itDeskServices : List String :=
  ["general troubleshooting", "wireless troubleshooting", "reformatting and OS installation",
    "Office 365 support", "malware removal", "data recovery"]

def itDeskServicesAreFree : Bool := true

theorem both_it_desks_sit_behind_24_hour_front_desks :
    itDeskLocations.all (fun r => deskHours r == some (0, 24)) = true ∧
      itDeskServices.length = 6 := by decide

def hospitalityStaffClean : List String :=
  ["public washrooms", "kitchenettes", "common lounges/studies", "elevator lobbies", "stairwells",
    "entranceways"]

def residentsKeepBasicCleanliness : Bool := true

theorem lounges_are_cleaned_by_staff_and_kept_clean_by_residents :
    "common lounges/studies" ∈ hospitalityStaffClean ∧ Space.floorLounge.commonArea = true ∧
      residentsKeepBasicCleanliness = true := by decide

def housingOfficeIn : Residence := .ronEydtVillage

def housingOfficeHelpsWith : List String :=
  ["special accommodation needs", "applications", "important deadlines", "residence tours"]

theorem the_housing_office_sits_in_a_24_hour_desk_residence :
    deskHours housingOfficeIn = some (0, 24) ∧ housingOfficeHelpsWith.length = 4 := by decide
