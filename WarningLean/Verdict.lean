import WarningLean.Tally
import WarningLean.Coverage

theorem noise_is_open_and_commercial_use_is_kept (n : Night) (usedLine : Bool)
    (otherLaw : Night → Prop) (not_silent : n.notSilent = true) (starts_at_eleven : n.start = 23)
    (no_complaint : n.complaint = false) (no_subwoofer : n.subwoofer = false)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false)
    (nobody_endangered : n.endangered = false) (nothing_damaged : n.damage = false)
    (nobody_attacked : n.dignityAttacked = false) (no_other_law_broken : ¬ otherLaw n) :
    independentOfTheFacts breaksNoise strictNoise lenientNoise n ∧
      independentOfTheFacts (fun R => breaksLawsClause R otherLaw) strictNuisance lenientNuisance
        n ∧
      ¬ breaksCommercialUse n usedLine :=
  ⟨noise_clause_is_independent n not_silent starts_at_eleven no_complaint no_subwoofer,
    laws_clause_is_independent n otherLaw not_silent starts_at_eleven no_complaint no_money no_bank
      no_cut no_fee same_odds nobody_in_the_betting_business nobody_endangered nothing_damaged
      nobody_attacked no_other_law_broken,
    commercial_use_clause_is_kept n usedLine no_money no_bank no_cut no_fee same_odds
      nobody_in_the_betting_business⟩

example (usedLine : Bool) :=
  noise_is_open_and_commercial_use_is_kept night usedLine (fun _ => False) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h)

theorem conduct_clauses_split_34_kept_5_independent :
    kept.length = 34 ∧ independent.length = 5 ∧
      ((kept ++ independent).map (·.clause)).eraseDups.length = 39 ∧
      (kept ++ independent).all (fun r => (numbers body).contains r.clause) ∧
      (moreKept ++ repeatsAttestation5).all
        (fun r => ((kept ++ independent).map (·.clause)).contains r.clause) := by
  decide

theorem the_rest_of_the_contract_is_formalized :
    coverage.map (·.number) = numbers body ∧ formalizedClauses.length = 115 :=
  every_heading_is_formalized

theorem the_document_has_seven_irregularities :
    usedTwice (numbers body) = [[2, 0]] ∧
      skipped (numbers body) = [[15, 1, 1], [15, 1]] ∧
      (references.filter (fun r => r.target == some r.source)).map (·.source) =
        [[6, 5], [12, 8]] ∧
      (references.filter (·.target.isNone)).map (·.source) = [[12, 14]] ∧
      (titleMismatches contents).map (·.1) = [[15, 0]] ∧
      (titleMismatches sanctionsList).map (·.1) = [[13, 4, 2], [13, 4, 4]] ∧
      usedTwice (body.map (·.title)) = ["Relocation"] :=
  ⟨number_2_0_is_used_twice, numbering_skips_15_1_1_and_15_1, clauses_6_5_and_12_8_cite_themselves,
    clause_12_14_points_below_without_a_number,
    by rw [contents_differ_from_the_body_only_at_15_0]; rfl,
    by rw [sanctions_list_differs_from_its_headings_only_in_case.1]; rfl,
    relocation_is_the_only_title_used_twice⟩

#print axioms noise_is_open_and_commercial_use_is_kept
#print axioms conduct_clauses_split_34_kept_5_independent
#print axioms the_rest_of_the_contract_is_formalized
#print axioms the_document_has_seven_irregularities
