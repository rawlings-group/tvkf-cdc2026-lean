import VersoManual
import VersoBlueprint.PreviewManifest
import CDCBlueprint.Blueprint
import CDCBlueprint.ApiDocs

open Verso Doc
open Verso.Genre Manual
open Verso.Output

/-- The Lean panels show each declaration's signature; its docstring is
written for readers of the Lean source, so the blueprint hides it. -/
def hideDocstrings : Html :=
  .tag "style" #[] (.text false "pre.docstring { display: none; }")

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc CDCBlueprint.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
    (config := { extraHead := #[hideDocstrings] })
    (extraSteps := [CDCBlueprint.ApiDocs.emit])
