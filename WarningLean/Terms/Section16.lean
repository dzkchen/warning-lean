import WarningLean.Terms.Section15Rest

inductive Channel where
  | address | phone | fax | email | website
  deriving DecidableEq, Repr

def contactChannels : List Channel := [.address, .phone, .fax, .email, .website]

def streetAddress : String := "200 University Avenue West, Waterloo, ON"

theorem the_contact_block_gives_five_channels :
    contactChannels.length = 5 ∧ contactChannels.eraseDups = contactChannels := by decide

def linkTitles : List String :=
  ["Campus Housing", "Off Campus Housing", "Visiting the campus", "Meal Plans",
    "Waterloo Important Dates Calendar", "Waterloo Policies and Regulations",
    "Ontario Human Rights Commission", "Canadian Charter of Rights and Freedoms",
    "Smoke-Free Campus", "Ethical Behaviour",
    "Gender-Based and Sexual Violence Alleged Against Students",
    "Student Petitions and Grievances", "Student Discipline", "Student Appeals"]

def linkedPolicies : List Nat := [29, 33, 42, 70, 71, 72]

def policiesCitedInTheText : List Nat := [29, 33, 34, 71]

theorem every_policy_the_text_cites_is_linked_except_34 :
    linkTitles.length = 14 ∧ linkedPolicies.length = 6 ∧
      policiesCitedInTheText.filter (fun p => !linkedPolicies.contains p) = [34] ∧
      staffPoliciesCited.contains 34 = true ∧ disciplinePolicy ∈ linkedPolicies := by decide
