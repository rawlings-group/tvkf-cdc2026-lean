---
usemathjax: true
---

# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, CDC 2026.

* [Documentation of the Lean declarations](https://sites.engineering.ucsb.edu/~jbraw/software/lean/tvkf-cdc2026-lean/docs/)
* [Source](https://github.com/rawlings-group/tvkf-cdc2026-lean) — the blueprint (the paper's statements next to their Lean declarations, with the dependency graph) builds locally from `blueprint/`; see the README

No assumptions: every result admits only Lean's three primitive axioms.

The repository holds the paper's own Lean; the general results come from the group's [RawLeans](https://github.com/rawlings-group/RawLeans) library.
