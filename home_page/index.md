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

One assumption: the Jordan normal form, declared as the Lean axiom `LinearSystems.JordanNormalForm.jordan_normal_form_axiom`; every result resting on it says so.

Generated from the development repository at commit `b40b476`.
