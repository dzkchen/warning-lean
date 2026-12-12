abbrev Money := Nat

def dollars (d : Nat) : Money := d * 100

inductive Term where
  | fall | winter | spring
  deriving DecidableEq, Repr

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

def leapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if leapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

def Date.valid (d : Date) : Bool :=
  1 ≤ d.month && d.month ≤ 12 && 1 ≤ d.day && d.day ≤ daysInMonth d.year d.month

def Date.serial (d : Date) : Nat :=
  let y := d.year - 1
  365 * y + y / 4 - y / 100 + y / 400 +
    ((List.range (d.month - 1)).map (fun i => daysInMonth d.year (i + 1))).sum + d.day

instance : LE Date := ⟨fun a b => a.serial ≤ b.serial⟩
instance : LT Date := ⟨fun a b => a.serial < b.serial⟩
instance (a b : Date) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.serial ≤ b.serial))
instance (a b : Date) : Decidable (a < b) := inferInstanceAs (Decidable (a.serial < b.serial))

def Date.next (d : Date) : Date :=
  if d.day < daysInMonth d.year d.month then { d with day := d.day + 1 }
  else if d.month < 12 then { d with month := d.month + 1, day := 1 }
  else ⟨d.year + 1, 1, 1⟩

def Date.prev (d : Date) : Date :=
  if 1 < d.day then { d with day := d.day - 1 }
  else if 1 < d.month then { d with month := d.month - 1, day := daysInMonth d.year (d.month - 1) }
  else ⟨d.year - 1, 12, 31⟩

def daysBetween (a b : Date) : Nat := b.serial - a.serial

structure Moment where
  date : Date
  hour : Nat
  deriving DecidableEq, Repr

def Moment.serial (m : Moment) : Nat := m.date.serial * 24 + m.hour

instance : LE Moment := ⟨fun a b => a.serial ≤ b.serial⟩
instance : LT Moment := ⟨fun a b => a.serial < b.serial⟩
instance (a b : Moment) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.serial ≤ b.serial))
instance (a b : Moment) : Decidable (a < b) := inferInstanceAs (Decidable (a.serial < b.serial))

def hoursBetween (a b : Moment) : Nat := b.serial - a.serial

def Date.at (d : Date) (hour : Nat) : Moment := ⟨d, hour⟩

def Date.dayAfterAt (d : Date) (hour : Nat) : Moment := ⟨d, 24 + hour⟩

def Date.close (d : Date) : Moment := ⟨d, 24⟩

example : (Date.dayAfterAt ⟨2026, 12, 31⟩ 10).serial = (Date.at ⟨2027, 1, 1⟩ 10).serial := by decide
