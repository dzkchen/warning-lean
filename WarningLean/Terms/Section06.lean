import WarningLean.Terms.Section05

/-- 6.1 Move-in, p. 8: "Please arrive on campus on your assigned date. It is important that you
  adhere to your schedule for move-in." -/
def arrivalOnSchedule (assigned arrived : Date) : Prop := arrived = assigned

def moveInScheduledBeforeArrival : Bool := true

/-- 6.2 Early arrival, p. 9: "Students are not permitted to arrive early and should arrive at their
  scheduled time." -/
def earlyArrival (assigned arrived : Date) : Prop := arrived < assigned

def earlyMoveInIsGuaranteed : Bool := false

theorem an_early_arrival_is_never_on_schedule (assigned arrived : Date)
    (early : earlyArrival assigned arrived) : ¬ arrivalOnSchedule assigned arrived := by
  intro h
  rw [arrivalOnSchedule] at h
  subst h
  exact Nat.lt_irrefl _ early

example : earlyArrival ⟨2026, 9, 1⟩ ⟨2026, 8, 31⟩ := by unfold earlyArrival; decide

/-- 6.3 Late arrival, p. 9: "Failure to check into your room by 12:00 p.m. (noon) on the first day
  of classes will result in the cancellation of your residence booking." -/
def bookingKept (classesStart refundDeadline : Date) (formFiledOn : Option Date)
    (checkIn : Option Moment) : Prop :=
  ∃ m, checkIn = some m ∧ (m ≤ classesStart.at 12 ∨
    ∃ f, formFiledOn = some f ∧ f < classesStart ∧ m ≤ refundDeadline.close)

def initialPaymentForfeited (classesStart : Date) (formFiledOn : Option Date)
    (checkIn : Option Moment) : Prop :=
  (∀ m, checkIn = some m → classesStart.at 12 < m) ∧ ∀ f, formFiledOn = some f → ¬ f < classesStart

theorem checking_in_by_noon_on_day_one_keeps_the_booking (classesStart refundDeadline : Date)
    (formFiledOn : Option Date) (m : Moment) (by_noon : m ≤ classesStart.at 12) :
    bookingKept classesStart refundDeadline formFiledOn (some m) ∧
      ¬ initialPaymentForfeited classesStart formFiledOn (some m) := by
  refine ⟨⟨m, rfl, Or.inl by_noon⟩, fun ⟨late, _⟩ => ?_⟩
  have h1 := late m rfl
  have h2 : m.serial ≤ (classesStart.at 12).serial := by_noon
  have h3 : (classesStart.at 12).serial < m.serial := h1
  omega

theorem a_late_arrival_without_a_form_loses_the_booking (classesStart refundDeadline : Date)
    (m : Moment) (after_noon : classesStart.at 12 < m) :
    ¬ bookingKept classesStart refundDeadline none (some m) ∧
      initialPaymentForfeited classesStart none (some m) := by
  refine ⟨fun ⟨m', hm, h⟩ => ?_, fun m' hm => ?_, fun f hf => nomatch hf⟩
  · cases hm
    rcases h with h | ⟨f, hf, _⟩
    · have h2 : m.serial ≤ (classesStart.at 12).serial := h
      have h3 : (classesStart.at 12).serial < m.serial := after_noon
      omega
    · cases hf
  · cases hm
    exact after_noon

example : bookingKept ⟨2026, 9, 8⟩ ⟨2026, 9, 20⟩ (some ⟨2026, 9, 1⟩) (some ⟨⟨2026, 9, 15⟩, 9⟩) := by
  exact ⟨_, rfl, Or.inr ⟨_, rfl, by decide, by decide⟩⟩

inductive Audience where
  | firstYearWithExams | firstYearWithoutExams | upperYear | examOnTheLastDay | coopWorkTerm
  deriving DecidableEq, Repr

structure TermEnd where
  finalCommitment : Moment
  finalEmergencyExam : Date
  lastClass : Date
  lastExamDay : Date
  workTermEnd : Date
  deriving Repr

def Moment.addHours (m : Moment) (h : Nat) : Moment := ⟨m.date, m.hour + h⟩

def Moment.earlier (a b : Moment) : Moment := if a ≤ b then a else b

/-- 6.4 Move-out, p. 9: "Failure to move out of residence by the assigned date could result in a
  $100 fine per additional hour." We count 24 hours after the last day of classes from the end of
  that day. -/
def moveOutDeadline (e : TermEnd) : Audience → Moment
  | .firstYearWithExams => (e.finalCommitment.addHours 24).earlier e.finalEmergencyExam.close
  | .firstYearWithoutExams => e.lastClass.dayAfterAt 24
  | .upperYear => e.lastExamDay.at 10
  | .examOnTheLastDay => e.lastExamDay.dayAfterAt 10
  | .coopWorkTerm => e.workTermEnd.dayAfterAt 10

def lateMoveOutFine (hoursLate : Nat) : Money := dollars 100 * hoursLate

def roomCheckConfirms : List String :=
  ["damages recorded", "everything unplugged", "garbage emptied", "windows closed"]

theorem the_last_exam_day_deadline_is_the_closing_time (e : TermEnd) :
    moveOutDeadline e .examOnTheLastDay = closureBegins e.lastExamDay := rfl

theorem one_move_out_deadline_falls_after_the_contract_ends (e : TermEnd) (t : TermDates)
    (same_exam_period : t.examsEnd = e.lastExamDay) :
    moveOutDeadline e .upperYear < contractEnds t ∧
      contractEnds t < moveOutDeadline e .examOnTheLastDay := by
  unfold moveOutDeadline contractEnds
  rw [same_exam_period]
  constructor
  · show e.lastExamDay.serial * 24 + 10 < e.lastExamDay.serial * 24 + 24
    omega
  · show e.lastExamDay.serial * 24 + 24 < e.lastExamDay.serial * 24 + (24 + 10)
    omega

theorem a_day_late_could_cost_2400_dollars : lateMoveOutFine 24 = dollars 2400 := by decide

def cleaningCharge (assessed : Money) : Money := max assessed (dollars 100)

def latePackingCharge (assessed : Money) : Money := max assessed (dollars 100)

/-- 6.5 Move-out (all students), p. 9: "Students accept financial responsibility for any missing
  furniture/fixtures, or any damages found in the student’s personal or shared residence space
  (billed to student account)." A cleaning or packing charge is owed only when one is assessed. -/
def payableAtMoveOut (missing damages : Money) (cleaning packing : Option Money) : Money :=
  missing + damages + (cleaning.map cleaningCharge).getD 0 +
    (packing.map latePackingCharge).getD 0

def accessDisabledWhenBelongingsRemain (belongingsLeft : Bool) : Bool := belongingsLeft

def responsibleForItemsLeftBehind : Bool := false

def leftItemsMayBe : List String := ["removed", "disposed of", "donated"]

theorem cleaning_and_packing_each_cost_at_least_100 (cleaning packing : Money) :
    dollars 100 ≤ cleaningCharge cleaning ∧ dollars 100 ≤ latePackingCharge packing := by
  simp only [cleaningCharge, latePackingCharge, Money] at *
  omega

example : payableAtMoveOut 0 0 none none = 0 ∧
    payableAtMoveOut 0 0 (some 0) none = dollars 100 ∧
    payableAtMoveOut (dollars 40) 0 (some (dollars 150)) (some 0) = dollars 290 := by decide

example : (⟨⟨2026, 9, 8⟩, 9⟩ : Moment) ≤ Date.at ⟨2026, 9, 8⟩ 12 ∧
    Date.at ⟨2026, 9, 8⟩ 12 < (⟨⟨2026, 9, 8⟩, 13⟩ : Moment) := by decide

example : moveOutDeadline ⟨⟨⟨2026, 12, 20⟩, 12⟩, ⟨2026, 12, 23⟩, ⟨2026, 12, 8⟩, ⟨2026, 12, 23⟩,
    ⟨2026, 12, 23⟩⟩ .upperYear < contractEnds ⟨⟨2026, 9, 9⟩, ⟨2026, 9, 9⟩, ⟨2026, 12, 8⟩,
    ⟨2026, 12, 23⟩⟩ :=
  (one_move_out_deadline_falls_after_the_contract_ends _ _ rfl).1
