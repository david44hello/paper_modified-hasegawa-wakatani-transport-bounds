/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
import Lean
open Lean

/-- Escape each string separately, including parts in a hygienic name.
The exporter reads name literals, while its JSON retains component types. -/
def describeName (name : Name) : Except String (String × Json) := do
  let parts ← name.componentsRev.reverse.mapM fun
    | .str _ part => do
      let some escaped := Name.escapePart part | throw s!"unprintable name {name}"
      pure (escaped, Json.str part)
    | .num _ index => pure (toString index, toJson index)
    | .anonymous => throw "unexpected anonymous name component"
  let literal := ".".intercalate (parts.map Prod.fst)
  unless Syntax.decodeNameLit ("`" ++ literal) == some name do
    throw s!"cannot round-trip name {name}"
  return (literal, Json.arr (parts.map Prod.snd).toArray)

/-- All project files use module mode. The deepest part contains both the
exported and private declarations. Keep the regions live through listing. -/
def main (files : List String) : IO Unit := do
  for file in files do
    let path : System.FilePath := file
    let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
      OLeanLevel.private.adjustFileName path]
    let some (data, _) := parts.back? | throw (IO.userError s!"empty module {file}")
    unless data.isModule do throw (IO.userError s!"expected a split module at {file}")
    for info in data.constants do
      let (literal, components) ← IO.ofExcept (describeName info.name)
      IO.println <| (Json.mkObj [("file", toJson file), ("name", components),
        ("literal", toJson literal), ("skipped", toJson (info.isUnsafe || info.isPartial))]).compress
