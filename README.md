# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, CDC 2026.

For every theorem-level claim in the paper, there is a corresponding theorem in Lean. The Lean statement matches the hypotheses used in the paper, and the proof follows the same argument. Lean then checks the completed proof with its kernel.

## What is proved

The main theorem is the paper's Proposition on the time-varying Kalman
filter: it is asymptotically stable if and only if conditions C1
(detectability of (A, C), `IsDetectable`) and C2 (the kernel of Σ₀ meets
the unstable, uncontrollable subspace of (A, G) only at the origin,
`PriorKerDisjointUUC`) hold.

```lean
#check @Estimation.GeneralSystem.prop_tvkf_PT
```

| paper | result | Lean |
|---|---|---|
| `prop:tvkf` | proposition: Time-varying estimator stability | `Estimation.GeneralSystem.prop_tvkf_PT` |
| `lem:semiPT` | lemma: Semidefinite initial variance | `Estimation.GeneralSystem.optTerm_eq_kfErrTrans_mulVec` |
| `lem:exist` | lemma: Existence and Uniqueness of Solution to ℙ_T | `Estimation.GeneralSystem.exists_isMinOn_cost`, `Estimation.GeneralSystem.eq_opt_of_cost_eq_value` |
| `lem:unibounded` | lemma: Uniformly bounded value function and convergence | `Estimation.GeneralSystem.exists_value_bound_C2`, `Estimation.GeneralSystem.tendsto_value`, `Estimation.GeneralSystem.tendsto_lastStage` |
| `prop:modQgas` | proposition: Modified Q-function and GAS | `Estimation.GeneralSystem.isGAS_of_modQ_kinf` |
| `prop:tvkfQuns` | proposition: Modified Q-function exists under C1 and C2 | `Estimation.GeneralSystem.modQfun_isModQ` |
| `prop:infhor` | proposition: Infinite horizon state estimation with C1, C2 and Σ₀ ≥ 0 | `Estimation.GeneralSystem.tendsto_optInit`, `Estimation.GeneralSystem.tendsto_optCtrl`, `Estimation.GeneralSystem.tendsto_optTerm_sub_limTraj`, `Estimation.GeneralSystem.prop_infhor_Vlim` |
| `eq:quadmin` | fact: Minimum of a strictly convex quadratic | `Matrix.PosDef.quadratic_min_le_and_eq_iff`, `Matrix.PosDef.quadratic_eq_min_add` |
| `eq:quadbound` | fact: Two-sided quadratic form bounds | `Matrix.quadForm_le_eigMax_dotProduct`, `Matrix.eigMin_dotProduct_le_quadForm` |
| `eq:rangebound` | fact: Pseudoinverse range bound | `Matrix.PosSemidef.dotProduct_le_eigMax_mul_quadForm_symmPinv` |
| `eq:cc` | fact: Stabilizing feedback with bounded infinite-horizon cost | `LinearSystems.exists_isSchurStable_add_mul`, `LinearSystems.LQSystem.eq_cc` |
| `eq:iioss-bounds` | fact: Quadratic IOSS-Lyapunov function from detectability | `LinearSystems.exists_ioss_lyapunov_euclid` |
| `eq:cayley-hamilton` | fact: Cayley--Hamilton theorem | `LinearSystems.CayleyHamilton.cayley_hamilton` |
| `eq:gramian` | fact: Gramian growth for spectrum outside the open unit disk | `LinearSystems.gramian_growth_complex` |


## Axioms

`Check.lean` prints the axioms used by the root theorem. The expected output is `[propext, Classical.choice, Quot.sound]`: Lean's three primitive axioms and nothing else.

**The Cayley–Hamilton theorem.** The paper's proof of `eq:gramian` uses the Cayley–Hamilton theorem, which the paper cites from Horn and Johnson (2013); the formalization takes it from Mathlib (`Matrix.aeval_self_charpoly`).

## Palomar

The repository carries an entry for the [Palomar registry](https://palomar-registry.org) at its root:

* `Challenge.lean` states the main theorem, `KalmanStability.GeneralSystem.prop_tvkf`, together with every definition it needs, over Mathlib alone and under the formalization's names: the estimator is the solution of the paper's problem ℙ_T, and stability is the paper's KL definition;
* `Solution.lean` proves it by transporting it to the formalization's `Estimation.GeneralSystem.prop_tvkf_PT`;
* `comparator.json` selects the theorem and permits only Lean's three primitive axioms;
* `formalization.yaml` is the registry metadata.

The entry is being brought up to date with the RawLeans library and has not been submitted yet. Until then these files are not part of `lake build`.

## Where the Lean differs from the paper

The formalization follows the paper's arguments closely, but the two presentations are not literally identical. Some differences are only choices of coordinates or representation. In a few places, the paper cites a result from the literature while the Lean development proves the needed result directly.

## Build

Lean `leanprover/lean4:v4.33.1`, Mathlib `0df444a360` (v4.33.1).

This repository holds the paper's own Lean: its statements, in the paper's notation, and the proofs that follow the paper's arguments. The general results those proofs use (linear systems, the estimation problem, the matrix facts) come from the group's [RawLeans](https://github.com/rawlings-group/RawLeans) library, which `lakefile.toml` requires at tag `v0.7.1` (commit `20f63c90b3`).

```sh
lake exe cache get               # Mathlib's prebuilt artifacts
lake build                       # RawLeans and the 5 modules here; minutes
lake env lean Check.lean         # prints the axioms of the root theorem
```

`lake build` also compiles RawLeans from source (it has no prebuilt cache); this adds a few minutes the first time.

## Documentation

* **Blueprint:** https://rawlings-group.github.io/tvkf-cdc2026-lean/
* **Lean API documentation (doc-gen4):** https://sites.engineering.ucsb.edu/~jbraw/software/lean/tvkf-cdc2026-lean/docs/

Both can also be built locally:

* **Blueprint:** a companion to the paper. Each result appears with the paper's own statement, the Lean declaration that states it, and the paper's proof; the dependency graph shows how the Lean proofs depend on one another. Most readers will want this one.
* **doc-gen4:** the full Lean API documentation. It is much slower to build because it documents the repository's entire import closure.

### Building the blueprint locally

The blueprint is a [Verso Blueprint](https://github.com/leanprover/verso-blueprint) in `blueprint/`, its own Lake workspace. From that directory, run

```sh
lake exe cache get          # once: the Mathlib build cache
for m in Main Optimization QFunctions Facts Support Notation; do lake build CDCBlueprint.Chapters.$m; done
lake exe vbp build          # the site, in _out/site/html-multi/
lake exe vbp check          # the generated site is consistent
lake exe vbp build --serve  # build, then serve it locally
```

The loop builds the chapters one at a time: each takes 5–10 GB to
elaborate, and `vbp build` alone would build them all in parallel.

Serve the site rather than opening the generated files directly: the dependency graph and the previews are JavaScript. The graph records the Lean dependencies: an arrow means that a node's Lean statement or proof uses the other node's Lean declaration. Every Lean name a node points at is resolved at build time, so a missing declaration fails the build.

A PDF version is `lake exe vbp build --pdf` (needs `lualatex`).


### Building doc-gen4 pages locally (hours the first time)

The API documentation is built by the nested Lake project `docbuild/`, which
depends on this repository by path and on `doc-gen4`. It renders every
declaration of the import closure — these 5 modules, RawLeans **and all of Mathlib** —
into static pages: the declaration's type, its docstring, a link to the
source line, and cross-references, exactly as on
[mathlib4_docs](https://leanprover-community.github.io/mathlib4_docs/).

```sh
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update TvkfCdc2026   # 1. sync the nested manifest with ../ (once)
lake build TvkfCdc2026:docs                            # 2. build: ~19,000 jobs the first time, hours
python3 -m http.server -d .lake/build/doc 8000
```

The first build can take a while because doc-gen4 also generates documentation for Lean core and Mathlib. It uses the copies already present in `.lake/packages`, so no additional download is required; subsequent builds reuse the generated output and are much faster. Once the build finishes, open:


- `http://localhost:8000/` — the index over all modules;
- `http://localhost:8000/TvkfCdc2026/Headline.html` — one module,
  every declaration in file order;
- `http://localhost:8000/find/#doc/Estimation.GeneralSystem.prop_tvkf_PT` — one declaration by name.

The pages need a web server: the search and the `find` redirect are
JavaScript.


## License

Apache 2.0; see `LICENSE`.
