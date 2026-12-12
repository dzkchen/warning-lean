import WarningLean.Noise
import WarningLean.CriminalCode

structure NuisanceReading where
  interferes : Night → Prop
  nuisance : Night → Prop

/-- 11.8 Compliance with Laws, pp. 15-16: "The following activities are prohibited in and around
  the room and residence: behaviour by the Student that (a) interferes with the rights of another
  individual(s) to the peaceful use and enjoyment of such individual’s room or the common areas in
  residence; (b) creates a nuisance and/or disturbance to an individual or community; (c)
  endangers the safety and security of the Student or another individual(s), (d) compromises any
  personal or University of Waterloo property, (e) attacks the dignity/integrity of an individual,
  and/or (f) breaks the laws of the Province of Ontario or the laws of Canada applicable therein."
  We model (a) and (b) as the fields of a NuisanceReading, (c) to (e) as facts about the night,
  and (f) as Criminal Code Part VII plus otherLaw, about which we prove nothing. -/
def breaksLawsClause (R : NuisanceReading) (otherLaw : Night → Prop) (n : Night) : Prop :=
  R.interferes n ∨ R.nuisance n ∨ n.endangered = true ∨ n.damage = true ∨
    n.dignityAttacked = true ∨ illegalGamingOperation n ∨ otherLaw n

def strictNuisance : NuisanceReading := ⟨soundInQuietHours, soundInQuietHours⟩

def lenientNuisance : NuisanceReading := ⟨complained, complained⟩

theorem nuisance_clause_is_independent (n : Night)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false) :
    independentOfTheFacts NuisanceReading.nuisance strictNuisance lenientNuisance n := by
  simp [independentOfTheFacts, strictNuisance, lenientNuisance, soundInQuietHours, complained,
    inQuietHours, not_silent, starts_at_eleven, no_complaint]

theorem peaceful_use_clause_is_independent (n : Night)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false) :
    independentOfTheFacts NuisanceReading.interferes strictNuisance lenientNuisance n := by
  simp [independentOfTheFacts, strictNuisance, lenientNuisance, soundInQuietHours, complained,
    inQuietHours, not_silent, starts_at_eleven, no_complaint]

theorem laws_clause_is_kept_on_gaming (n : Night)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false) :
    ¬ illegalGamingOperation n :=
  poker_night_was_not_an_illegal_gaming_operation n no_money no_bank no_cut no_fee same_odds
    nobody_in_the_betting_business

theorem laws_clause_comes_down_to_nuisance (R : NuisanceReading) (otherLaw : Night → Prop)
    (n : Night) (nobody_endangered : n.endangered = false) (nothing_damaged : n.damage = false)
    (nobody_attacked : n.dignityAttacked = false)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false) :
    breaksLawsClause R otherLaw n ↔ R.interferes n ∨ R.nuisance n ∨ otherLaw n := by
  have kept := laws_clause_is_kept_on_gaming n no_money no_bank no_cut no_fee same_odds
    nobody_in_the_betting_business
  simp [breaksLawsClause, nobody_endangered, nothing_damaged, nobody_attacked, kept]

theorem laws_clause_is_independent (n : Night) (otherLaw : Night → Prop)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false)
    (nobody_endangered : n.endangered = false) (nothing_damaged : n.damage = false)
    (nobody_attacked : n.dignityAttacked = false) (no_other_law_broken : ¬ otherLaw n) :
    independentOfTheFacts (fun R => breaksLawsClause R otherLaw) strictNuisance lenientNuisance
      n := by
  have kept := laws_clause_is_kept_on_gaming n no_money no_bank no_cut no_fee same_odds
    nobody_in_the_betting_business
  simp [independentOfTheFacts, breaksLawsClause, strictNuisance, lenientNuisance,
    soundInQuietHours, complained, inQuietHours, not_silent, starts_at_eleven, no_complaint,
    nobody_endangered, nothing_damaged, nobody_attacked, kept, no_other_law_broken]

example : independentOfTheFacts NuisanceReading.nuisance strictNuisance lenientNuisance night ∧
    independentOfTheFacts NuisanceReading.interferes strictNuisance lenientNuisance night ∧
    ∀ R otherLaw, breaksLawsClause R otherLaw night ↔
      R.interferes night ∨ R.nuisance night ∨ otherLaw night :=
  ⟨nuisance_clause_is_independent night rfl rfl rfl,
    peaceful_use_clause_is_independent night rfl rfl rfl,
    fun R otherLaw => laws_clause_comes_down_to_nuisance R otherLaw night
      rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

example : independentOfTheFacts (fun R => breaksLawsClause R (fun _ => False)) strictNuisance
    lenientNuisance night :=
  laws_clause_is_independent night _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h)

example : lenientNuisance.nuisance { night with complaint := true } := rfl

example : breaksLawsClause lenientNuisance (fun _ => False) { night with damage := true } := by
  simp [breaksLawsClause]
