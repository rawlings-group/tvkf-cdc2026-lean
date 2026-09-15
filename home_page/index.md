---
usemathjax: true
---

# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, submitted to the 2026 IEEE Conference on Decision and Control.

* [Blueprint]({{ site.url }}/blueprint/) — the statements in the paper's notation, one node per result, each linked to its Lean declaration
* [Dependency graph]({{ site.url }}/blueprint/dep_graph_document.html)
* [Documentation of the Lean declarations]({{ site.url }}/docs/)
* [Source](https://github.com/rawlings-group/tvkf-cdc2026-lean)

No assumptions: every result admits only Lean's three primitive axioms. The Jordan normal form, which Mathlib lacks, is proved from the Linear Algebra Done Right formalization, a pinned dependency.
