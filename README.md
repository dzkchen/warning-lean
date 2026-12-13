# warning-lean

A Lean 4 formalization of the University of Waterloo 2026-2027 undergraduate residence contract, every clause of it, with clauses 11.1 and 11.3 as the focus.

[![CI](https://github.com/dzkchen/warning-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/dzkchen/warning-lean/actions/workflows/ci.yml)

A warning email cited clauses 11.1 (noise) and 11.3 (commercial use) after a poker game in a residence lounge. We formalized the [contract](https://uwaterloo.ca/campus-housing/sites/default/files/uploads/documents/2026-2027-undergraduate-tc-remediated.pdf) to see what its text says.

## Results

The text does not decide the noise clause. If any sound during quiet hours breaks clause 11.1, the night breaks it; if only a complaint or a subwoofer does, the night keeps it. Clause 11.8 splits the same way. Clause 11.3 is kept: nobody gained anything, so there was no commercial purpose or business, and the game was not an illegal gaming operation as we model the Criminal Code.

| Clause | Theorem | Verdict |
|---|---|---|
| 11.1 Noise | `noise_clause_is_independent` | Independent of the facts |
| 11.3 Commercial use | `commercial_use_clause_is_kept` | Kept |
| 11.8 Compliance with laws | `laws_clause_is_independent` | Independent of the facts |

`noise_is_open_and_commercial_use_is_kept` states all three at once.

Of the 39 clauses we classify as restricting conduct, the night kept 34, and 5 are independent of the facts (`conduct_clauses_split_34_kept_5_independent`). The five are 2.7 (abide by all laws, the noise bylaw included), 5.3 (read literally, two people share a lounge), 11.1, 11.8 and 12.12 (whether any gathering counts as a party). Clauses 12.13 and 12.14 repeat the duty in 2.7, and we count it once.

We formalize the other 76 clauses too (`every_heading_is_formalized`). Lean checks, for example, that the building closes ten hours after the contract ends, that no refund exceeds the fee less $500, and that ten working days never end before ten calendar days.

Lean finds seven irregularities in the document (`the_document_has_seven_irregularities`): 2.0 is used twice, 15.1.1 and 15.1 are skipped, and 6.5 and 12.8 cite themselves, among others. Every numbered cross-reference resolves.

## Assumptions

Facts about the night enter each theorem as named hypotheses.

- `not_silent`, `no_complaint`, `no_subwoofer`: the game made sound, nobody complained, and there was no subwoofer.
- `starts_at_eleven`, `ends_at_three`: it ran from 23:00 to 03:00 on a weeknight.
- `no_money`, `no_bank`, `no_cut`, `no_fee`, `same_odds`, `nobody_in_the_betting_business`: the chips were worth no money, nobody banked the game, took a cut or charged a fee, the odds were equal, and every bet was private.
- `in_the_lounge`, `ordinary_lounge`, `more_than_one`, `not_sanctioned`: several people played in a floor lounge not repurposed as a residence room, and Residence Life had not sanctioned the game.
- `nobody_slept_over`, `no_open_alcohol`, `no_drinking_game`, `no_cannabis`, `no_smoking`: none of these happened.
- `lounge_left_as_found`, `complied_with_staff`, `all_players_residents`: the lounge was left as found, every staff instruction was met, and every player lived in residence.

Everything else is assumed innocent (`nothingElseHappened` in `Incident.lean`), with three facts named `nobody_endangered`, `nothing_damaged` and `nobody_attacked`. `no_other_law_broken` and `no_other_rule_broken` say the night broke no law or policy we did not model. Whether anyone used a phone line or the network (`usedLine`) is left open, and clause 9.1 also needs `nothing_on_the_list` and `network_not_slowed`. For the rule lists in sections 9 to 12 that we do not model one by one, `none_broken` says none was broken.

## Build

`lean-toolchain` pins Lean 4.36.0, and there are no dependencies.

`lake build` prints the axioms used in `Verdict.lean` (`propext`, `Quot.sound`, `Classical.choice`) and ends with `Build completed successfully`.

`scripts/audit.sh` fails on any `sorry`, any `axiom` declaration, or any clause that names no theorem.

## Limits

We model the night as a record of yes-or-no facts and each clause as a predicate on it. Undefined terms such as "nuisance" and "party" are parameters; a verdict holds for every value or is reported as independent. Outside the focus clauses we quote at most two sentences per clause.

We model Part VII of the [Criminal Code](https://laws-lois.justice.gc.ca/eng/acts/C-46/section-197.html) through its common gaming house and common betting house (ss. 197, 201, 204), the City of Waterloo [noise bylaw](https://www.waterloo.ca/bylaws-and-enforcement/bylaw-directory/noise-bylaw/) as two time windows with the sounds left open, and the University's [quiet hours](https://uwaterloo.ca/campus-housing/academics) as starting at 11 p.m. on weeknights. We make no claim about the laws of Ontario, which clause 11.8(f) also names.

This is a joke and not legal advice.
