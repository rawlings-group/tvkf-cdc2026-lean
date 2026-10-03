import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import CDCBlueprint.Chapters.Main
import CDCBlueprint.Chapters.Optimization
import CDCBlueprint.Chapters.QFunctions
import CDCBlueprint.Chapters.Facts
import CDCBlueprint.Chapters.Support
import CDCBlueprint.Chapters.Notation

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective" =>

A companion to the paper by James B. Rawlings, Titus Quah, and Matthias A. Müller (submitted to the 2026 IEEE Conference on Decision and Control), for a
reader who wants to see how its results fit together and how each one is
proved in Lean.

Each result appears with the paper's own statement, followed by the Lean
declaration that states it and then the paper's proof. A few results are
split into their parts, one per Lean theorem; these are marked with the
result they come from. Facts the paper uses without stating them, such as
the definition of detectability, are marked as supporting.

The dependency graph shows how the Lean proofs depend on one another: an
arrow from one result to another means that the Lean statement or proof of
the second uses the first. The paper's notation is collected on the next
page.

The [Lean API documentation](api/) has a page for every Lean declaration named here, with its type, its docstring and a link to its source; each node links to the pages of its own declarations.

{include 0 CDCBlueprint.Chapters.Notation}
{include 0 CDCBlueprint.Chapters.Main}
{include 0 CDCBlueprint.Chapters.Optimization}
{include 0 CDCBlueprint.Chapters.QFunctions}
{include 0 CDCBlueprint.Chapters.Facts}
{include 0 CDCBlueprint.Chapters.Support}

{blueprint_graph}
{blueprint_summary}
