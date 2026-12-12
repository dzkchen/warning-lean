import WarningLean.Incident

/-- 15.2 Compliance with Communicable Disease Residence Policies, p. 24: "Compliance with any
  Communicable Disease Residence Policies is mandatory." -/
def brokeADiseasePolicy (n : Night) : Prop := n.diseasePolicyBroken = true

/-- 15.5 Masking, p. 25: "In the event that the University of Waterloo brings back or imposes
  requirements for masking, residents may be required to wear mask or face covering while in shared
  common spaces in residence. Shared common spaces are defined as: cafeterias and dining halls,
  hallways, lounges, central complex areas, study rooms, laundry rooms, and other areas shared by a
  variety of residents." Whether everyone wore a mask is the parameter masked, and the result holds
  for every value of it. -/
def unmaskedInASharedSpace (masked : Night → Prop) (n : Night) : Prop :=
  n.maskingRequired = true ∧ n.place.commonArea = true ∧ ¬ masked n

def skippedPublicHealthMeasures (n : Night) : Prop := n.diseasePolicyBroken = true

def actedUnsafelyInADisease (n : Night) : Prop := n.diseasePolicyBroken = true ∨ n.illness = true

theorem public_health_measures_were_followed (n : Night)
    (no_disease_policy_broken : n.diseasePolicyBroken = false)
    (nobody_was_ill : n.illness = false) :
    ¬ skippedPublicHealthMeasures n ∧ ¬ actedUnsafelyInADisease n := by
  simp [skippedPublicHealthMeasures, actedUnsafelyInADisease, no_disease_policy_broken,
    nobody_was_ill]

theorem no_disease_policy_was_broken (n : Night)
    (no_disease_policy_broken : n.diseasePolicyBroken = false) : ¬ brokeADiseasePolicy n := by
  simp [brokeADiseasePolicy, no_disease_policy_broken]

theorem nobody_owed_a_mask (n : Night) (masked : Night → Prop)
    (no_masking_requirement : n.maskingRequired = false) : ¬ unmaskedInASharedSpace masked n := by
  simp [unmaskedInASharedSpace, no_masking_requirement]

example : ¬ brokeADiseasePolicy night ∧ (∀ masked, ¬ unmaskedInASharedSpace masked night) ∧
    ¬ skippedPublicHealthMeasures night ∧ ¬ actedUnsafelyInADisease night :=
  ⟨no_disease_policy_was_broken night rfl, fun masked => nobody_owed_a_mask night masked rfl,
    public_health_measures_were_followed night rfl rfl⟩

example : brokeADiseasePolicy { night with diseasePolicyBroken := true } ∧
    unmaskedInASharedSpace (fun _ => False) { night with maskingRequired := true } :=
  ⟨rfl, rfl, rfl, fun h => h⟩
