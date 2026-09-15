import TVKF.Estimation.Arrival

/-! The axioms behind the paper's main theorem. Expected for each:
`[propext, Classical.choice, Quot.sound]` — Lean's three primitives and
nothing else (the Jordan normal form is proved, from the pinned Linear
Algebra Done Right dependency). -/

#print axioms Estimation.GeneralSystem.prop_tvkf
#print axioms Estimation.GeneralSystem.prop_tvkf_kl
