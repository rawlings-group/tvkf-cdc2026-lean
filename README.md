# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, submitted to the 2026 IEEE Conference on Decision and Control.

Every theorem-level claim of the paper has a Lean theorem whose statement
carries the paper's hypotheses and no others, proved by the paper's own
argument, and checked by Lean's kernel. This repository is a generated
snapshot of the private development repository, containing only the Lean
that those theorems need and its documentation. The paper is cited, not
reproduced.

## What is proved

The main theorem is the paper's Proposition on the time-varying Kalman
filter: it is asymptotically stable if and only if conditions C1
(detectability) and C2 (the kernel of the prior meets the unstable,
uncontrollable subspace only at the origin) hold.

```lean
#check @Estimation.GeneralSystem.prop_tvkf
#check @Estimation.GeneralSystem.prop_tvkf_kl
```

| paper | result | Lean |
|---|---|---|
| `prop:tvkf` | proposition: Time-varying estimator stability | `Estimation.GeneralSystem.prop_tvkf`, `Estimation.GeneralSystem.prop_tvkf_kl` |
| `lem:semiPT` | lemma: Semidefinite initial variance | `Estimation.GeneralSystem.semiPT_error` |
| `lem:exist` | lemma: Existence and Uniqueness of Solution to ℙ_T | `Estimation.GeneralSystem.value_isLeast`, `Estimation.GeneralSystem.chiOpt_unique` |
| `lem:unibounded` | lemma: Uniformly bounded value function and convergence | `Estimation.GeneralSystem.exists_value_bound_C2`, `Estimation.GeneralSystem.tendsto_value`, `Estimation.GeneralSystem.tendsto_lastStage` |
| `prop:modQgas` | proposition: Modified Q-function and GAS | `Estimation.GeneralSystem.isGAS_of_modQ_kinf` |
| `prop:tvkfQuns` | proposition: Modified Q-function exists under C1 and C2 | `Estimation.GeneralSystem.modQfun_isModQ` |
| `prop:infhor` | proposition: Infinite horizon state estimation with C1, C2 and Σ₀ ≥ 0 | `Estimation.GeneralSystem.prop_infhor_zlim`, `Estimation.GeneralSystem.prop_infhor_xTT`, `Estimation.GeneralSystem.prop_infhor_Vlim` |
| `eq:quadmin` | fact: Minimum of a strictly convex quadratic | `LinearSystems.quadmin`, `LinearSystems.quadmin_expand` |
| `eq:quadbound` | fact: Two-sided quadratic form bounds | `LinearSystems.quadForm_le_eigMax_dotProduct`, `LinearSystems.eigMin_dotProduct_le_quadForm` |
| `eq:rangebound` | fact: Pseudoinverse range bound | `LinearSystems.dotProduct_le_eigMax_quadForm_symmPinv` |
| `eq:cc` | fact: Stabilizing feedback with bounded infinite-horizon cost | `LinearSystems.LQSystem.exists_schur_gain`, `LinearSystems.LQSystem.eq_cc` |
| `eq:iioss-bounds` | fact: Quadratic IOSS-Lyapunov function from detectability | `LinearSystems.exists_ioss_lyapunov_euclid` |
| `eq:polysample` | fact: Polynomial sampling lower bound | `LinearSystems.sum_sq_norm_eval_ge_lagrange` |
| `eq:gramian` | fact: Gramian growth for spectrum outside the open unit disk | `LinearSystems.gramian_growth_jordan_norm₂` |
| `jordan-normal-form` | fact: Jordan normal form (invoked by the proof of eq:gramian; ASSUMED) | `LinearSystems.JordanNormalForm.jordan_normal_form` (assumed) |


## Assumed

**The Jordan normal form.** Mathlib has no Jordan normal form. The statement
(a Jordan-chain basis of ℂⁿ for an endomorphism, with blocks, sizes and
eigenvalues) is declared as the named axiom
`LinearSystems.JordanNormalForm.jordan_normal_form_axiom` in `TVKF/LinearSystems/JordanNormalForm.lean`;
the paper invokes it inside the proof of `eq:gramian`. Every result resting on
it — `eq:gramian`, and the main theorem through the necessity of C2 — admits
exactly this axiom and Lean's three primitives.
`Check.lean` prints the axioms of the two root theorems; the expected output is
`[propext, Classical.choice, Quot.sound, LinearSystems.JordanNormalForm.jordan_normal_form_axiom]` for each.

## Where the Lean differs from the paper

The formalization follows the paper's arguments closely, but the two presentations are not literally identical. Some differences are only choices of coordinates or representation. In a few places, the paper cites a result from the literature while the Lean development proves the needed result directly. Finally, the paper uses the Jordan normal form as a standard background result; because Mathlib does not currently provide the version we need, the formalization records it explicitly as an axiom.

## Build

Lean `leanprover/lean4:v4.30.0-rc2`, Mathlib `5450b53e5d` (v4.30.0-rc2).

```sh
lake exe cache get               # Mathlib's prebuilt artifacts
lake build                       # the 32 modules; minutes
lake env lean Check.lean         # prints the axioms of the two root theorems
```

## Documentation

The documentation is available at

`https://rawlings-group.github.io/tvkf-cdc2026-lean/`

For local builds:

* **Blueprint:** the lightweight, paper-facing view. It shows the paper's results and their dependency graph, and is the one most users will want to build first.
* **doc-gen4:** the full Lean API documentation. It is much slower to build because it documents the repository's entire import closure.
* The blueprint works on its own, but its **Lean** links will only work locally after the doc-gen4 pages have also been built and served.
### Building the blueprint locally

Install the Python dependencies once:

```sh
pip install -r blueprint/requirements.txt
```

Then, from the repository root, run

```sh
lake build :blueprint
leanblueprint web
leanblueprint checkdecls
```

The generated site is written to `blueprint/web/`. To view it,

```sh
python3 -m http.server -d blueprint/web 8001
```

and open `http://localhost:8001`.

Serve the site rather than opening the generated files directly, since the dependency graph does not load correctly from `file://` URLs.

The graph records the dependencies extracted from the Lean development: an arrow from A to B means that B uses A, with dashed arrows for dependencies in statements and solid arrows for dependencies in proofs. The remaining notation is explained by the legend on the site.

A PDF version can also be built with

```sh
leanblueprint pdf
```

which requires `xelatex`.


### Building doc-gen4 pages locally (hours the first time)

The API documentation is built by the nested Lake project `docbuild/`, which
depends on this repository by path and on `doc-gen4`. It renders every
declaration of the import closure — these 32 modules **and all of Mathlib** —
into static pages: the declaration's type, its docstring, a link to the
source line, and cross-references, exactly as on
[mathlib4_docs](https://leanprover-community.github.io/mathlib4_docs/).

```sh
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update TVKF   # 1. sync the nested manifest with ../ (once)
lake build TVKF:docs                            # 2. build: ~19,000 jobs the first time, hours
python3 -m http.server -d .lake/build/doc 8000
```

The first build can take a while because doc-gen4 also generates documentation for Lean core and Mathlib. It uses the copies already present in `.lake/packages`, so no additional download is required; subsequent builds reuse the generated output and are much faster. Once the build finishes, open:


- `http://localhost:8000/` — the index over all modules;
- `http://localhost:8000/TVKF/Estimation/Arrival.html` — one module,
  every declaration in file order;
- `http://localhost:8000/find/#doc/Estimation.GeneralSystem.prop_tvkf` — one declaration by name;
  this is the form the blueprint links use.

Like the blueprint, the pages need a web server: the search and the `find`
redirect are JavaScript.


## License

Apache 2.0; see `LICENSE`.
