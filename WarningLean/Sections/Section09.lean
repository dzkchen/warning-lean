import WarningLean.CommercialUse

/-- 9.1 Misuse, p. 12: "The following are specific items that are considered misuse." and
  "Commercial or criminal use of network resources is strictly prohibited, as is any use that may
  impact the performance of the network." We take the nine listed items together as onTheList. As
  in 11.3, usedLine says whether the network was used at all, and the result holds for both of its
  values. -/
def misusesNetwork (onTheList slowsTheNetwork : Night → Prop) (usedLine : Bool) (n : Night) :
    Prop :=
  usedLine = true ∧ (onTheList n ∨ forGain n ∨ illegalGamingOperation n ∨ slowsTheNetwork n)

/-- 9.2 Security, p. 12: "You are expected to ensure that your network-connected device is secure
  and does not pose a risk to yourself or others." -/
def leftADeviceInsecure (n : Night) : Prop := n.devicesSecured = false

theorem the_network_was_not_misused (n : Night) (onTheList slowsTheNetwork : Night → Prop)
    (usedLine : Bool)
    (no_money : n.moneyAtStake = false) (no_bank : n.bank = false) (no_cut : n.cut = false)
    (no_fee : n.fee = false) (same_odds : n.equalOdds = true)
    (nobody_in_the_betting_business : n.bettingBusiness = false)
    (nothing_on_the_list : ¬ onTheList n) (network_not_slowed : ¬ slowsTheNetwork n) :
    ¬ misusesNetwork onTheList slowsTheNetwork usedLine n := by
  have no_gaming := poker_night_was_not_an_illegal_gaming_operation n no_money no_bank no_cut
    no_fee same_odds nobody_in_the_betting_business
  simp [misusesNetwork, forGain, no_money, no_cut, no_fee, no_gaming, nothing_on_the_list,
    network_not_slowed]

theorem devices_were_secure (n : Night) (devices_secured : n.devicesSecured = true) :
    ¬ leftADeviceInsecure n := by
  simp [leftADeviceInsecure, devices_secured]

inductive NetworkDuty where
  | copyrightAndPatents | intendedPurposes | virusProtection | changingItPolicies
  deriving DecidableEq, Repr

def brokeANetworkDuty (broken : NetworkDuty → Night → Prop) (n : Night) : Prop := ∃ d, broken d n

theorem every_network_duty_was_kept (n : Night) (broken : NetworkDuty → Night → Prop)
    (no_network_duty_broken : ∀ d, ¬ broken d n) : ¬ brokeANetworkDuty broken n :=
  fun ⟨d, h⟩ => no_network_duty_broken d h

example : (∀ usedLine, ¬ misusesNetwork (fun _ => False) (fun _ => False) usedLine night) ∧
    ¬ leftADeviceInsecure night :=
  ⟨fun usedLine => the_network_was_not_misused night _ _ usedLine rfl rfl rfl rfl rfl rfl
    (fun h => h) (fun h => h), devices_were_secure night rfl⟩

example : misusesNetwork (fun _ => False) (fun _ => False) true { night with cut := true } ∧
    misusesNetwork (fun _ => True) (fun _ => False) true night ∧
    leftADeviceInsecure { night with devicesSecured := false } := by
  simp [misusesNetwork, forGain, leftADeviceInsecure]

example : ¬ brokeANetworkDuty (fun _ _ => False) night ∧
    brokeANetworkDuty (fun d _ => d = .virusProtection) night :=
  ⟨every_network_duty_was_kept night _ (fun _ h => h), ⟨.virusProtection, rfl⟩⟩
