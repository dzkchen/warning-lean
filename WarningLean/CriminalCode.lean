import WarningLean.Incident

def forGain (n : Night) : Prop :=
  n.moneyAtStake = true ∨ n.cut = true ∨ n.fee = true

def commonGamingHouse (n : Night) : Prop :=
  forGain n ∨ n.bank = true ∨ n.cut = true ∨ n.fee = true ∨ n.equalOdds = false

def commonBettingHouse (n : Night) : Prop := n.chipsBet = true

def privateBetsOnly (n : Night) : Prop := n.bettingBusiness = false

def illegalGamingOperation (n : Night) : Prop :=
  commonGamingHouse n ∨ (commonBettingHouse n ∧ ¬ privateBetsOnly n)

theorem poker_night_was_not_a_gaming_house (n : Night)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true) :
    ¬ commonGamingHouse n := by
  simp [commonGamingHouse, forGain, no_money, no_bank, no_cut, no_fee, same_odds]

theorem private_bets_are_exempt (n : Night)
    (nobody_in_the_betting_business : n.bettingBusiness = false) :
    ¬ (commonBettingHouse n ∧ ¬ privateBetsOnly n) := by
  simp [privateBetsOnly, nobody_in_the_betting_business]

theorem poker_night_was_not_an_illegal_gaming_operation (n : Night)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false) :
    ¬ illegalGamingOperation n := by
  rintro (house | betting)
  · exact poker_night_was_not_a_gaming_house n no_money no_bank no_cut no_fee same_odds house
  · exact private_bets_are_exempt n nobody_in_the_betting_business betting

example : ¬ illegalGamingOperation night :=
  poker_night_was_not_an_illegal_gaming_operation night rfl rfl rfl rfl rfl rfl

example : commonGamingHouse { night with fee := true } := by
  simp [commonGamingHouse, forGain]

example : illegalGamingOperation { night with bettingBusiness := true } := by
  simp [illegalGamingOperation, commonBettingHouse, privateBetsOnly, night, chipsOnly]
