import WarningLean.CriminalCode

def commercial (n : Night) : Prop := forGain n

def business (n : Night) : Prop := forGain n

/-- 11.3 Commercial use, p. 15: "The use of a residence room, mailbox, phone line, or network
  connection for any commercial purposes is prohibited." We model the mailbox, phone line and
  network connection as one unknown, usedLine, and every result below holds for both of its
  values. -/
def firstSentence (n : Night) (usedLine : Bool) : Prop :=
  commercial n ∧ (n.place.residenceRoom n.repurposed = true ∨ usedLine = true)

/-- 11.3 Commercial use, p. 15: "A business may not be operated in or from a residence." Every space
  is in a residence, so this sentence reaches the lounge. -/
def secondSentence (n : Night) : Prop := business n

/-- 11.3 Commercial use, p. 15: "Students found to be participating in and/or running an illegal
  gaming/ gambling operation in residence will be subject to sanctions, at the discretion of the
  Residence Life Co-ordinator, which could include a notice of behaviour, eviction, and/or
  reporting to Special Constables Services, depending on the severity of the situation." We model
  the operation as a common gaming house, or a common betting house whose bets are not private. -/
def thirdSentence (n : Night) : Prop := illegalGamingOperation n

def breaksCommercialUse (n : Night) (usedLine : Bool) : Prop :=
  firstSentence n usedLine ∨ secondSentence n ∨ thirdSentence n

theorem lounge_is_not_a_residence_room (n : Night)
    (in_the_lounge : n.place = .floorLounge) (ordinary_lounge : n.repurposed = false) :
    n.place.residenceRoom n.repurposed = false := by
  simp [in_the_lounge, ordinary_lounge, Space.residenceRoom]

theorem poker_night_is_not_a_business (n : Night)
    (no_money : n.moneyAtStake = false) (no_cut : n.cut = false) (no_fee : n.fee = false) :
    ¬ business n := by
  simp [business, forGain, no_money, no_cut, no_fee]

theorem commercial_use_clause_is_kept (n : Night) (usedLine : Bool)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false) :
    ¬ breaksCommercialUse n usedLine := by
  have not_a_business := poker_night_is_not_a_business n no_money no_cut no_fee
  rintro (⟨for_gain, _⟩ | for_gain | operation)
  · exact not_a_business for_gain
  · exact not_a_business for_gain
  · exact poker_night_was_not_an_illegal_gaming_operation n no_money no_bank no_cut no_fee
      same_odds nobody_in_the_betting_business operation

example : night.place.residenceRoom night.repurposed = false ∧
    ∀ usedLine, ¬ breaksCommercialUse night usedLine :=
  ⟨lounge_is_not_a_residence_room night rfl rfl,
    fun usedLine => commercial_use_clause_is_kept night usedLine rfl rfl rfl rfl rfl rfl⟩

example : Space.floorLounge.residenceRoom true = true := rfl

example : firstSentence { night with place := .bedroom, moneyAtStake := true } false := by
  simp [firstSentence, commercial, forGain, Space.residenceRoom]

example : breaksCommercialUse { night with cut := true } false := by
  simp [breaksCommercialUse, secondSentence, business, forGain]
