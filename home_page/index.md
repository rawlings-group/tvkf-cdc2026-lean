---
usemathjax: true
---

# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, submitted to the 2026 IEEE Conference on Decision and Control.

* [Documentation of the Lean declarations]({{ site.url }}/docs/)
* [Source](https://github.com/rawlings-group/tvkf-cdc2026-lean) — the blueprint (the paper's statements next to their Lean declarations, with the dependency graph) builds locally from `blueprint/`; see the README

No assumptions: every result admits only Lean's three primitive axioms. The Jordan normal form, which Mathlib lacks, is proved from the Linear Algebra Done Right formalization, a pinned dependency of the LeanForControl library.

The repository holds the paper's own Lean; the general results come from the LeanForControl library, which it requires at tag v0.4.0. LeanForControl is not yet public, so until it is published the repository builds only for people with access to it. The repository also carries an entry for the [Palomar registry](https://palomar-registry.org), which passes the comparator check and will be submitted once LeanForControl is public.
