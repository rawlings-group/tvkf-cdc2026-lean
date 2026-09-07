import TVKF.Estimation.Arrival

/-! The axioms behind the paper's main theorem. Expected for each:
`[propext, Classical.choice, Quot.sound,
  LinearSystems.JordanNormalForm.jordan_normal_form_axiom]` — Lean's three
primitives and the assumed Jordan normal form. -/

#print axioms Estimation.GeneralSystem.prop_tvkf
#print axioms Estimation.GeneralSystem.prop_tvkf_kl
