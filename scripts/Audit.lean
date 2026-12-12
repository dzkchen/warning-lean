import Lean
import WarningLean

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let lines ← IO.FS.lines "scripts/headline.txt"
  for line in lines do
    let s := line.trimAscii
    unless s.isEmpty do
      let n := s.toName
      unless (← getEnv).contains n do
        throwError "{n} is listed in scripts/headline.txt but does not exist"
      let axs ← collectAxioms n
      logInfo m!"{n}: {axs.toList}"
      let bad := axs.toList.filter (fun a => !allowedAxioms.contains a)
      unless bad.isEmpty do
        logError m!"{n} depends on {bad}"
