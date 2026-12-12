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

def resolves (target : List Nat) : Bool := (numbers body).any (target.isPrefixOf ·)

def bodyTitle (n : List Nat) : Option String := (body.find? (·.number == n)).map (·.title)

def titleMismatches (list : List Heading) : List (List Nat × String × Option String) :=
  list.filterMap fun h =>
    if bodyTitle h.number == some h.title then none else some (h.number, h.title, bodyTitle h.number)

def foldCase (s : String) : List Char :=
  s.toList.map fun c => if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

theorem the_contract_has_129_numbered_headings : body.length = 129 := by decide

theorem number_2_0_is_used_twice : usedTwice (numbers body) = [[2, 0]] := by decide

theorem numbering_skips_15_1_1_and_15_1 : skipped (numbers body) = [[15, 1, 1], [15, 1]] := by
  decide

theorem every_numbered_reference_resolves :
    references.filter (fun r => !r.target.all resolves) = [] := by decide

theorem clauses_6_5_and_12_8_cite_themselves :
    (references.filter (fun r => r.target == some r.source)).map (·.source) = [[6, 5], [12, 8]] := by
  decide

theorem clause_12_14_points_below_without_a_number :
    (references.filter (·.target.isNone)).map (·.source) = [[12, 14]] := by decide

theorem contents_differ_from_the_body_only_at_15_0 :
    titleMismatches contents =
      [([15, 0], "Information & Communicable Disease", some "Communicable Disease")] := by decide

theorem contents_pages_match_the_body :
    contents.filter (fun h => !body.any (fun b => b.number == h.number && b.page == h.page)) = [] := by
  decide

theorem sanctions_list_differs_from_its_headings_only_in_case :
    titleMismatches sanctionsList =
      [([13, 4, 2], "Community Service", some "Community service"),
        ([13, 4, 4], "Educational Sanction", some "Educational sanction")] ∧
    sanctionsList.all (fun h => (bodyTitle h.number).map foldCase == some (foldCase h.title)) := by
  decide

theorem relocation_is_the_only_title_used_twice :
    usedTwice (body.map (·.title)) = ["Relocation"] := by decide
