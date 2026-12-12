import WarningLean.Structure
import WarningLean.Sections.Section02
import WarningLean.Sections.Section05
import WarningLean.Sections.Section07
import WarningLean.Sections.Section08
import WarningLean.Sections.Section09
import WarningLean.Sections.Section10
import WarningLean.Sections.Section11
import WarningLean.Sections.Section12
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
