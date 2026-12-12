import WarningLean.Structure
import WarningLean.Sections.Section02
import WarningLean.Sections.Section05
import WarningLean.Sections.Section07
import WarningLean.Sections.Section08
import WarningLean.Sections.Section09
import WarningLean.Sections.Section10
import WarningLean.Sections.Section11
import WarningLean.Sections.Section11Rest
import WarningLean.Sections.Section12
import WarningLean.Sections.Section12Rest
import WarningLean.Sections.Section13
import WarningLean.Sections.Section15

structure Ruling where
  clause : List Nat
  statement : Prop
  proof : statement

def kept : List Ruling := [
  ⟨[7, 1], _, nobody_lent_a_key night rfl⟩, ⟨[7, 4], _, nobody_added_a_lock night rfl⟩,
  ⟨[8, 1], _, the_lounge_furniture_stayed_put night rfl⟩,
  ⟨[8, 4], _, no_air_conditioner_was_installed night rfl⟩,
  ⟨[8, 5], _, nothing_was_damaged night rfl⟩,
  ⟨[8, 7], _, fun reported => no_mold_report_was_owed night reported rfl⟩,
  ⟨[9, 1], _, fun onTheList slows usedLine => the_network_was_not_misused night onTheList slows
    usedLine rfl rfl rfl rfl rfl rfl⟩,
  ⟨[9, 2], _, devices_were_secure night rfl⟩,
  ⟨[10, 1], _, the_lounge_was_left_as_found night rfl⟩,
  ⟨[10, 2], _, nobody_brought_bedbugs_to_the_lounge night rfl⟩,
  ⟨[11, 2], _, fun IsGuest => guest_rules_hold_whoever_counts_as_a_guest night IsGuest rfl rfl⟩,
  ⟨[11, 3], _, fun usedLine => commercial_use_clause_is_kept night usedLine rfl rfl rfl rfl rfl
    rfl⟩,
  ⟨[11, 4], _, nothing_was_posted night rfl⟩,
  ⟨[11, 5], _, fun informed => no_illness_went_unreported night informed rfl⟩,
  ⟨[11, 6], _, no_pets_were_kept night rfl⟩,
  ⟨[11, 7], _, fun disruptive => food_rules_hold_however_disruptive_is_read night disruptive rfl
    rfl⟩,
  ⟨[11, 9], _, everyone_was_respectful_to_staff night rfl⟩,
  ⟨[12, 1], _, every_instruction_was_followed night rfl⟩,
  ⟨[12, 2], _, no_door_was_propped_and_nobody_was_let_in night rfl rfl⟩,
  ⟨[12, 3], _, no_fire_equipment_was_touched night rfl⟩, ⟨[12, 4], _, nothing_was_lit night rfl⟩,
  ⟨[12, 5], _, fun large => storage_rule_holds_whatever_counts_as_large night large rfl⟩,
  ⟨[12, 6], _, nothing_was_recorded night rfl⟩, ⟨[12, 7], _, nobody_brought_a_weapon night rfl⟩,
  ⟨[12, 8], _, no_pranks_and_nothing_dangerous night rfl rfl⟩,
  ⟨[12, 9], _, nothing_was_used_without_asking night rfl⟩,
  ⟨[12, 10], _, nobody_was_harassed night rfl rfl⟩,
  ⟨[12, 11], _, no_open_alcohol_at_the_table night rfl⟩,
  ⟨[12, 13], _, nobody_used_drugs night rfl rfl⟩, ⟨[12, 14], _, nobody_smoked night rfl⟩,
  ⟨[13, 1], _, staff_direction_was_followed night rfl⟩,
  ⟨[13, 2], _, every_request_was_met night rfl⟩,
  ⟨[15, 2], _, no_disease_policy_was_broken night rfl⟩,
  ⟨[15, 5], _, fun masked => nobody_owed_a_mask night masked rfl⟩]

def independent : List Ruling := [
  ⟨[2, 7], _, fun otherRule => law_attestation_is_independent night otherRule rfl rfl rfl rfl rfl
    rfl rfl rfl rfl⟩,
  ⟨[5, 3], _, subletting_clause_is_independent night (by decide) rfl⟩,
  ⟨[11, 1], _, noise_clause_is_independent night rfl rfl rfl rfl⟩,
  ⟨[11, 8], _, fun otherLaw => laws_clause_is_independent night otherLaw rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl⟩,
  ⟨[12, 12], _, party_clause_is_independent night rfl rfl (by decide) rfl⟩]

def moreKept : List Ruling := [
  ⟨[5, 3], _, fun occupies => nobody_else_occupied_a_residence_room night occupies rfl rfl⟩,
  ⟨[7, 1], _, no_key_was_left_out night rfl⟩,
  ⟨[7, 4], _, fun reported => no_hazard_report_was_owed night reported rfl⟩,
  ⟨[8, 1], _, fun added => no_room_furniture_was_added_or_taken night added rfl rfl rfl⟩,
  ⟨[8, 7], _, fun duty => moisture_duties_stop_at_the_bedroom_door night duty rfl rfl⟩,
  ⟨[9, 1], _, fun broken h => every_network_duty_was_kept night broken h⟩,
  ⟨[10, 1], _, the_lounge_was_kept_sanitary_and_nothing_was_billed night rfl rfl⟩,
  ⟨[10, 2], _, fun broken h => every_pest_duty_was_kept night broken h⟩,
  ⟨[11, 2], _, fun IsGuest barred reported =>
    And.intro (the_game_was_shorter_than_any_guest_stay night IsGuest rfl rfl)
      (And.intro (no_overnight_guest_in_any_barred_period night IsGuest barred rfl)
        (nobody_needed_reporting night reported rfl))⟩,
  ⟨[11, 2], _, fun broken h => every_host_duty_was_kept night broken h⟩,
  ⟨[11, 4], _, (the_rest_of_11_4_to_11_6_and_11_9_holds night rfl rfl rfl rfl rfl).1⟩,
  ⟨[11, 5], _, (the_rest_of_11_4_to_11_6_and_11_9_holds night rfl rfl rfl rfl rfl).2.1⟩,
  ⟨[11, 6], _, (the_rest_of_11_4_to_11_6_and_11_9_holds night rfl rfl rfl rfl rfl).2.2.1⟩,
  ⟨[11, 7], _, fun broken h => every_eating_rule_was_kept night broken h⟩,
  ⟨[11, 9], _, (the_rest_of_11_4_to_11_6_and_11_9_holds night rfl rfl rfl rfl rfl).2.2.2⟩,
  ⟨[12, 1], _, everyone_behaved_responsibly_and_identified_themselves night rfl rfl⟩,
  ⟨[12, 2], _, fun (broken : AccessRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 3], _, fun (broken : FireRule → Night → Prop) h => kept_when_none_is_broken broken night h⟩,
  ⟨[12, 4], _, fun (broken : ApplianceRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 6], _, fun (broken : ElectricalRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 7], _, fun (broken : DangerRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 8], _, fun (broken : DangerRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 9], _, fun (broken : DangerRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 11], _, fun broken => nobody_drank_so_no_drinking_rule_was_broken night broken rfl⟩,
  ⟨[12, 12], _, fun (broken : BrewingRule → Night → Prop) h =>
    kept_when_none_is_broken broken night h⟩,
  ⟨[12, 13], _, (the_rest_of_the_drug_and_smoking_rules_hold night rfl rfl rfl).1⟩,
  ⟨[12, 14], _, (the_rest_of_the_drug_and_smoking_rules_hold night rfl rfl rfl).2⟩,
  ⟨[13, 1], _, nobody_undermined_staff_or_skipped_a_meeting night rfl rfl⟩,
  ⟨[13, 2], _, nobody_undermined_staff_or_skipped_a_meeting night rfl rfl⟩,
  ⟨[15, 2], _, public_health_measures_were_followed night rfl rfl⟩]

def repeatsAttestation5 : List Ruling := [
  ⟨[12, 13], _, fun otherRule => the_legislation_sentence_in_12_13_and_12_14_is_attestation_5 night
    otherRule rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩,
  ⟨[12, 14], _, fun otherRule => the_legislation_sentence_in_12_13_and_12_14_is_attestation_5 night
    otherRule rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩]
