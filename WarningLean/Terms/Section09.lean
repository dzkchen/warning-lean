import WarningLean.Terms.Section08

/-- 9.0 Residence network, p. 12: "The wireless signal strength should be no less than -75 dBm on
  either wireless band." -/
def signalAcceptable (dBm : Int) : Bool := decide (-75 ≤ dBm)

def wirelessBandsMHz : List Nat := [2400, 5000]

def networkIssuesGoTo : String := "Residence IT Service Desk"

def networkFollowsUniversityComputingGuidelines : Bool := true

theorem minus_75_dbm_passes_and_minus_76_does_not :
    signalAcceptable (-75) = true ∧ signalAcceptable (-76) = false ∧
      wirelessBandsMHz.length = 2 := by decide

inductive Misuse where
  | copyrightedMaterial | server | scanning | maliciousHacking | offensiveMaterial
  | tamperingWithAccessPoints | degradingPerformanceOrSecurity | broadcastingANetwork
  | spoofingOfficialNetworks
  deriving DecidableEq, Repr

def misuseList : List Misuse :=
  [.copyrightedMaterial, .server, .scanning, .maliciousHacking, .offensiveMaterial,
    .tamperingWithAccessPoints, .degradingPerformanceOrSecurity, .broadcastingANetwork,
    .spoofingOfficialNetworks]

def misuseMayBring : List String :=
  ["disconnection without notice", "sanctions", "eviction", "academic disciplinary referral"]

def mayDisconnectAPortOnSuspicion : Bool := true

def outsideIspAtOwnExpense : Bool := true

def consultTheItDeskBeforeAnOutsideIsp : Bool := true

def officialNetworks : List String := ["eduroam", "uw-wifi-setup-no-encryption"]

theorem nine_distinct_items_count_as_misuse :
    misuseList.length = 9 ∧ misuseList.eraseDups = misuseList ∧
      "eviction" ∈ misuseMayBring := by decide

def virusProtectionIsEssential : Bool := true

def responsibleForVulnerableDevices : Bool := false

def itPoliciesMayChange : Bool := true

theorem a_vulnerable_device_is_its_owners_risk :
    responsibleForVulnerableDevices = false ∧ virusProtectionIsEssential = true := by decide

inductive InterClientDevice where
  | chromecast | wirelessPrinter | wirelessSpeaker | smartHomeAccessory
  deriving DecidableEq, Repr

def devicesThatWillNotFunction : List InterClientDevice :=
  [.chromecast, .wirelessPrinter, .wirelessSpeaker, .smartHomeAccessory]

/-- 9.3 Network Limitations, p. 13: "Devices that do not support WPA2-Enterprise encryption can be
  whitelisted to connect to uw-wifi-setup-no-encryption on a case-by-case basis." -/
def setupNetwork : String := "uw-wifi-setup-no-encryption"

def setupNetworkIsEncrypted : Bool := false

def responsibleForSetupNetworkLosses : Bool := false

theorem the_whitelisted_network_is_one_that_9_1_forbids_imitating :
    setupNetwork ∈ officialNetworks ∧ Misuse.spoofingOfficialNetworks ∈ misuseList ∧
      setupNetworkIsEncrypted = false := by decide
