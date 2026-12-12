# warning-lean

A Lean 4 formalization of the University of Waterloo 2026-2027 undergraduate residence contract, with clauses 11.1 and 11.3 in detail.

[![CI](https://github.com/dzkchen/warning-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/dzkchen/warning-lean/actions/workflows/ci.yml)

A warning email cited clauses 11.1 (noise) and 11.3 (commercial use) after a poker game in a residence lounge. We formalized the [contract](https://uwaterloo.ca/campus-housing/sites/default/files/uploads/documents/2026-2027-undergraduate-tc-remediated.pdf) to see what its text says about that night, under the assumptions listed below.

## Results

The text does not decide the noise clause. Under a strict reading any sound during quiet hours breaks clause 11.1, and under a lenient reading only a complaint or a subwoofer does. The night breaks clause 11.1 under the strict reading only, and clause 11.8 splits the same way. Clause 11.3 is kept: nobody gained anything, so there was no commercial purpose or business, and the game was not an illegal gaming operation as we model the Criminal Code.

| Clause | Theorem | Verdict |
|---|---|---|
| 11.1 Noise | `noise_clause_is_independent` | Independent of the facts |
| 11.3 Commercial use | `commercial_use_clause_is_kept` | Kept |
| 11.8 Compliance with laws | `laws_clause_is_independent` | Independent of the facts |

`noise_is_open_and_commercial_use_is_kept` states all three at once.

Of the 39 clauses that restrict conduct, the night kept 34, and 5 are independent of the facts (`conduct_clauses_split_34_kept_5_independent`). The five are 2.7 (abide by all laws, which brings in the noise bylaw), 5.3 (read literally, two people in one lounge share it), 11.1, 11.8 and 12.12 (whether any gathering counts as a party). Clauses 12.13 and 12.14 repeat the duty to follow all laws, and we count it once, under 2.7.

In the document itself (`the_document_has_seven_irregularities`), two headings carry the number 2.0, 15.1.1 and 15.1 are skipped, 6.5 and 12.8 cite themselves, 12.14 refers to sanctions "as outlined below" without a number, the contents page titles 15.0 differently, two entries in the 13.4 sanctions list differ from their headings in capitalization, and two clauses are titled "Relocation". Every numbered cross-reference resolves (`every_numbered_reference_resolves`).

## Assumptions

Facts about the night enter each theorem as named hypotheses.

- `not_silent`, `no_complaint`, `no_subwoofer`: the game made sound, nobody complained, and there was no subwoofer.
- `starts_at_eleven`, `ends_at_three`: it ran from 23:00 to 03:00 on a weeknight.
- `no_money`, `no_bank`, `no_cut`, `no_fee`, `same_odds`, `nobody_in_the_betting_business`: players bet chips worth no money, nobody banked the game, took a cut or charged a fee, every player had the same odds, and every bet was private.
- `in_the_lounge`, `ordinary_lounge`, `more_than_one`, `not_sanctioned`: several people played in a floor lounge not repurposed as a residence room, and Residence Life had not sanctioned the game.
- `nobody_slept_over`, `no_open_alcohol`, `no_drinking_game`, `no_cannabis`, `no_smoking`: nobody slept over, had open alcohol, played a drinking game, used cannabis or smoked.
- `lounge_left_as_found`, `complied_with_staff`, `all_players_residents`: the lounge was left as it was found, no instruction or request from staff went unmet, and every player lived in residence.

Everything else is assumed innocent. `nobody_endangered`, `nothing_damaged`, `nobody_attacked` and `nothingElseHappened` in `Incident.lean` say that nobody was endangered or attacked, nothing was damaged, nobody lent a key or kept a pet, and so on. `no_other_law_broken` and `no_other_rule_broken` say the night broke no law or policy we did not model. Every result holds whether or not anyone used a phone line or network connection (`usedLine`), and clause 9.1 also needs `nothing_on_the_list` and `network_not_slowed`.

## Build

Run `lake build`. It prints the axioms of the theorems in `Verdict.lean` (`propext`, `Quot.sound`, `Classical.choice`) and ends with `Build completed successfully`.

## Limits

We model the night as a record of yes-or-no facts and each clause as a predicate on it. Undefined terms such as "nuisance", "party" and "guest" are parameters, and a verdict either holds for every value or is reported as independent of the facts. Outside clauses 11.1, 11.3 and 11.8 we model only the sentences quoted above each definition. The count of 39 is our classification of the 129 numbered headings.

The legal models are simple. We model Part VII of the [Criminal Code](https://laws-lois.justice.gc.ca/eng/acts/C-46/section-197.html) through its common gaming house and common betting house (ss. 197, 201, 204), the City of Waterloo [noise bylaw](https://www.waterloo.ca/bylaws-and-enforcement/bylaw-directory/noise-bylaw/) as two time windows with the sounds left open, and the University's [quiet hours](https://uwaterloo.ca/campus-housing/academics) as starting at 11 p.m. on weeknights. Clause 11.8(f) also names the laws of Ontario, and we make no claim about them.

This is a joke and not legal advice.
