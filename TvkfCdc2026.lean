import TvkfCdc2026.Headline
import TvkfCdc2026.IOSS
import TvkfCdc2026.Infhor
import TvkfCdc2026.QFunction
import TvkfCdc2026.StabilizingCost

/-!
# tvkf-cdc2026-lean

Lean 4 formalization of

James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, CDC 2026.

**Main result** (proposition `prop:tvkf`): The time-varying linear optimal estimator is asymptotically stable if and only if C1 and C2 hold --- def:GAS on the estimator x̂(T|T) of ℙ_T: a KL function β with ‖x(T) − x̂(T|T)‖ ≤ β(‖x(0) − x̄₀‖, T) for all x(0), x̄₀, T and every solution of ℙ_T.

In Lean: `Estimation.GeneralSystem.prop_tvkf_PT`.

* Blueprint (the paper's statements next to their Lean declarations): <https://rawlings-group.github.io/tvkf-cdc2026-lean/>
* Source: <https://github.com/rawlings-group/tvkf-cdc2026-lean>
* The general results come from the RawLeans library: <https://github.com/rawlings-group/RawLeans>, at `v0.7.1`
-/
