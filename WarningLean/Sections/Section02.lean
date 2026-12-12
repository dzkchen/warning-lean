import WarningLean.Noise
import WarningLean.CriminalCode

/-- 2.7 Contract attestations, p. 3, attestation 5: "Compliance With Laws and Policies - the student
  agrees to abide by all applicable municipal, provincial, and federal laws, as well as all
  university and Campus Housing policies, including those related to safety, conduct, and community
  living." We model the municipal laws as the noise bylaw and the federal laws as Criminal Code Part
  VII, and every other law or policy as otherRule. -/
def breaksLawAttestation (bylaw : BylawCase) (otherRule : Night → Prop) (n : Night) : Prop :=
  bylawBreach bylaw n ∨ illegalGamingOperation n ∨ otherRule n

theorem law_attestation_is_independent (n : Night) (otherRule : Night → Prop)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (ends_at_three : n.finish = 27)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false)
    (no_other_rule_broken : ¬ otherRule n) :
    independentOfTheFacts (fun (R : NoiseReading) => breaksLawAttestation R.bylaw otherRule)
      strictNoise lenientNoise n := by
  have no_gaming := poker_night_was_not_an_illegal_gaming_operation n no_money no_bank no_cut
    no_fee same_odds nobody_in_the_betting_business
  simp [independentOfTheFacts, breaksLawAttestation, strictNoise, lenientNoise, bylawBreach,
    soundInQuietHours, inQuietHours, inWindow, not_silent, starts_at_eleven, ends_at_three,
    no_gaming, no_other_rule_broken]

example : independentOfTheFacts
    (fun (R : NoiseReading) => breaksLawAttestation R.bylaw (fun _ => False))
    strictNoise lenientNoise night :=
  law_attestation_is_independent night _ rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h)

example : breaksLawAttestation lenientNoise.bylaw (fun _ => False) { night with fee := true } := by
  simp [breaksLawAttestation, illegalGamingOperation, commonGamingHouse, forGain]
