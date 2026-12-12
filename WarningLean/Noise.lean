import WarningLean.NoiseBylaw

structure NoiseReading where
  infringes : Night → Prop
  quietForbids : Night → Prop
  bylaw : BylawCase

def uwBreach (R : NoiseReading) (n : Night) : Prop := inQuietHours n ∧ R.quietForbids n

/-- 11.1 Noise, p. 14: "The University of Waterloo takes reasonable care to ensure that the
  environment in its residences is conducive to university life and studying but cannot be
  responsible for unreasonable or unavoidable noise or disturbance caused by others or by matters
  outside its control. For consideration of other residents, subwoofers are prohibited in
  residence. Excessive noise is considered irresponsible behaviour especially in a community where
  every resident expects to be able to work and sleep in peace and quiet. Noise levels must not
  infringe on someone else's reasonable expectations and shall conform to the University’s rules
  on noise or the municipality’s noise bylaws. Failure to comply with reasonable noise
  requirements shall constitute grounds for eviction from residence." We read "conform to A or B"
  literally, so a breach of that sentence needs both rules broken, and the undefined terms are the
  fields of a NoiseReading. -/
def breaksNoise (R : NoiseReading) (n : Night) : Prop :=
  n.subwoofer = true ∨ R.infringes n ∨ (uwBreach R n ∧ bylawBreach R.bylaw n)

def breaksNoiseAnd (R : NoiseReading) (n : Night) : Prop :=
  n.subwoofer = true ∨ R.infringes n ∨ uwBreach R n ∨ bylawBreach R.bylaw n

def soundInQuietHours (n : Night) : Prop := n.notSilent = true ∧ inQuietHours n

def complained (n : Night) : Prop := n.complaint = true

def strictNoise : NoiseReading where
  infringes := soundInQuietHours
  quietForbids := soundInQuietHours
  bylaw :=
    { isNoise := soundInQuietHours, clearlyAudibleAtReception := fun _ => True,
      amplified := soundInQuietHours, yelling := soundInQuietHours }

def lenientNoise : NoiseReading where
  infringes := complained
  quietForbids := complained
  bylaw :=
    { isNoise := complained, clearlyAudibleAtReception := fun _ => False,
      amplified := soundInQuietHours, yelling := soundInQuietHours }

theorem quiet_hours_forbid_whatever_they_forbid (R : NoiseReading) (n : Night)
    (starts_at_eleven : n.start = 23) :
    uwBreach R n ↔ R.quietForbids n := by
  simp [uwBreach, the_game_was_in_quiet_hours n starts_at_eleven]

theorem noise_clause_is_independent (n : Night)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false) (no_subwoofer : n.subwoofer = false) :
    independentOfTheFacts breaksNoise strictNoise lenientNoise n := by
  simp [independentOfTheFacts, breaksNoise, strictNoise, lenientNoise, soundInQuietHours,
    complained, inQuietHours, uwBreach, bylawBreach, inWindow, not_silent, starts_at_eleven,
    no_complaint, no_subwoofer]

theorem noise_clause_is_independent_either_way (n : Night)
    (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false) (no_subwoofer : n.subwoofer = false) :
    independentOfTheFacts breaksNoiseAnd strictNoise lenientNoise n := by
  simp [independentOfTheFacts, breaksNoiseAnd, strictNoise, lenientNoise, soundInQuietHours,
    complained, inQuietHours, uwBreach, bylawBreach, not_silent, starts_at_eleven,
    no_complaint, no_subwoofer]

example : independentOfTheFacts breaksNoise strictNoise lenientNoise night ∧
    independentOfTheFacts breaksNoiseAnd strictNoise lenientNoise night :=
  ⟨noise_clause_is_independent night rfl rfl rfl rfl,
    noise_clause_is_independent_either_way night rfl rfl rfl rfl⟩

example : breaksNoise lenientNoise { night with complaint := true } := by
  simp [breaksNoise, lenientNoise, complained]

example : ¬ breaksNoiseAnd strictNoise { night with notSilent := false } := by
  simp [breaksNoiseAnd, strictNoise, soundInQuietHours, uwBreach, bylawBreach, night,
    notSilentNoComplaint]
