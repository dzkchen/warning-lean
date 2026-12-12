import WarningLean.Index

set_option maxRecDepth 10000

def numbers (headings : List Heading) : List (List Nat) := headings.map (·.number)

def usedTwice {α : Type} [BEq α] (xs : List α) : List α :=
  (xs.filter (fun x => xs.count x > 1)).eraseDups

def previous : List Nat → Option (List Nat)
  | [s + 2, 0] => some [s + 1, 0]
  | [s, k + 1] => some [s, k]
  | [s, k, 1] => some [s, k]
  | [s, k, j + 2] => some [s, k, j + 1]
  | _ => none

def skipped (ns : List (List Nat)) : List (List Nat) :=
  ((ns.filterMap previous).filter (fun n => !ns.contains n)).eraseDups

theorem the_contract_has_129_numbered_headings : body.length = 129 := by decide

theorem number_2_0_is_used_twice : usedTwice (numbers body) = [[2, 0]] := by decide

theorem numbering_skips_15_1_1_and_15_1 : skipped (numbers body) = [[15, 1, 1], [15, 1]] := by
  decide
