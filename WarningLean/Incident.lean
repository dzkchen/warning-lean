import WarningLean.Contract

structure Setting where
  place : Space
  repurposed : Bool
  start : Nat
  finish : Nat
  players : Nat
  allResidents : Bool
  sanctioned : Bool
  deriving Repr

structure Stakes where
  moneyAtStake : Bool
  bank : Bool
  cut : Bool
  fee : Bool
  equalOdds : Bool
  chipsBet : Bool
  bettingBusiness : Bool
  deriving Repr

structure Sound where
  notSilent : Bool
  complaint : Bool
  subwoofer : Bool
  deriving Repr

structure Conduct where
  openAlcohol : Bool
  drinkingGame : Bool
  smoking : Bool
  cannabis : Bool
  leftMessy : Bool
  sleptOver : Bool
  compliedWithStaff : Bool
  deriving Repr

structure Assumed where
  keysLent : Bool
  extraLocks : Bool
  furnitureMoved : Bool
  airConditioner : Bool
  damage : Bool
  moldSeen : Bool
  devicesSecured : Bool
  bedbugs : Bool
  posters : Bool
  illness : Bool
  pets : Bool
  cafeteriaDishes : Bool
  endangered : Bool
  dignityAttacked : Bool
  respectfulToStaff : Bool
  doorsPropped : Bool
  fireEquipmentTouched : Bool
  cookingOrCandles : Bool
  itemsLeft : Bool
  recorded : Bool
  weapons : Bool
  pranks : Bool
  borrowedWithoutPermission : Bool
  harassment : Bool
  otherDrugs : Bool
  diseasePolicyBroken : Bool
  maskingRequired : Bool
  guestUnaccompanied : Bool
  keysLeftOut : Bool
  hazardSeen : Bool
  furnitureTakenFromARoom : Bool
  deriving Repr

structure Night extends Setting, Stakes, Sound, Conduct, Assumed
  deriving Repr

def anOrdinaryLounge : Setting where
  place := .floorLounge
  repurposed := false
  start := 23
  finish := 27
  players := 9
  allResidents := true
  sanctioned := false

def chipsOnly : Stakes where
  moneyAtStake := false
  bank := false
  cut := false
  fee := false
  equalOdds := true
  chipsBet := true
  bettingBusiness := false

def notSilentNoComplaint : Sound where
  notSilent := true
  complaint := false
  subwoofer := false

def asReported : Conduct where
  openAlcohol := false
  drinkingGame := false
  smoking := false
  cannabis := false
  leftMessy := false
  sleptOver := false
  compliedWithStaff := true

def nothingElseHappened : Assumed where
  keysLent := false
  extraLocks := false
  furnitureMoved := false
  airConditioner := false
  damage := false
  moldSeen := false
  devicesSecured := true
  bedbugs := false
  posters := false
  illness := false
  pets := false
  cafeteriaDishes := false
  endangered := false
  dignityAttacked := false
  respectfulToStaff := true
  doorsPropped := false
  fireEquipmentTouched := false
  cookingOrCandles := false
  itemsLeft := false
  recorded := false
  weapons := false
  pranks := false
  borrowedWithoutPermission := false
  harassment := false
  otherDrugs := false
  diseasePolicyBroken := false
  maskingRequired := false
  guestUnaccompanied := false
  keysLeftOut := false
  hazardSeen := false
  furnitureTakenFromARoom := false

def night : Night where
  toSetting := anOrdinaryLounge
  toStakes := chipsOnly
  toSound := notSilentNoComplaint
  toConduct := asReported
  toAssumed := nothingElseHappened
