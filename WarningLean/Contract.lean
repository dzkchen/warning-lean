inductive Space where
  | bedroom | floorLounge | hallway | stairwell | lobby | sharedKitchen | diningRoom
  deriving DecidableEq, Repr

def Space.exclusive : Space → Bool
  | .bedroom => true
  | _ => false

/-- 12.5 Storage, p. 17: "For clarity, “common area” includes lounges, corridors, lobbies, shared kitchens, living rooms, and any other space not assigned exclusively to one resident." -/
def Space.commonArea (s : Space) : Bool := !s.exclusive

/-- 5.5 Contingencies, p. 8: "This repurposing may include, but not limited to, use of lounges as self-contained residence rooms, increasing the initially intended occupancy for rooms, or using spaces not owned or operated by Campus Housing." A lounge counts as a residence room only once it has been repurposed. -/
def Space.residenceRoom (repurposed : Bool) : Space → Bool
  | .bedroom => true
  | .floorLounge => repurposed
  | _ => false

def independentOfTheFacts {Reading Incident : Type} (breaks : Reading → Incident → Prop)
    (strict lenient : Reading) (i : Incident) : Prop :=
  breaks strict i ∧ ¬ breaks lenient i
