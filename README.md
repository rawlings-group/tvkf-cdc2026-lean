# tvkf-cdc2026-lean

Lean 4 formalization of the results of

> James B. Rawlings, Titus Quah, and Matthias A. Müller, *On asymptotic stability of the time-varying Kalman filter for unstabilizable linear systems: an optimization perspective*, submitted to the 2026 IEEE Conference on Decision and Control.

For every theorem-level claim in the paper, there is a corresponding theorem in Lean. The Lean statement matches the hypotheses used in the paper, and the proof follows the same argument. Lean then checks the completed proof with its kernel.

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
| `jordan-normal-form` | fact: Jordan normal form (invoked by the proof of eq:gramian) | `LinearSystems.JordanNormalForm.jordan_normal_form` |


## Axioms

`Check.lean` prints the axioms used by the two root theorems. For each, the expected output is `[propext, Classical.choice, Quot.sound]`: Lean's three primitive axioms and nothing else.

**The Jordan normal form.** Mathlib does not currently provide a Jordan normal form. The paper uses it in the proof of `eq:gramian`; the formalization states it as the Lean language evaluation suite's accepted statement (a Jordan-chain basis of ℂⁿ for an endomorphism, with block sizes and eigenvalues) and proves it from the [Linear Algebra Done Right formalization](https://github.com/rkirov/linear-algebra-done-right-lean) (Axler, Theorem 8.46), which `lakefile.toml` pins as a git dependency. The statement and the bridge proof are in `TVKF/LinearSystems/JordanNormalForm.lean`.

## Palomar

`Challenge.lean` states the main result over Mathlib alone — the system, the filter, C1, C2 and asymptotic stability, then `prop_tvkf` and `prop_tvkf_kl` with `sorry` — and `Solution.lean` proves both from the library. `comparator.json` selects the two theorems and permits only Lean's three primitive axioms; `formalization.yaml` is the registry metadata. To check locally, with [comparator](https://github.com/leanprover/comparator), `lean4export` (built at this Lean version) and `landrun` available, `lake env comparator comparator.json` must print `Your solution is okay!`.

## Where the Lean differs from the paper

The formalization follows the paper's arguments closely, but the two presentations are not literally identical. Some differences are only choices of coordinates or representation. In a few places, the paper cites a result from the literature while the Lean development proves the needed result directly. Finally, the paper uses the Jordan normal form as a standard background result; because Mathlib does not currently provide it, the formalization proves it from a pinned external formalization (see above).

## Build

Lean `leanprover/lean4:v4.30.0-rc2`, Mathlib `5450b53e5d` (v4.30.0-rc2).

```sh
lake exe cache get               # Mathlib's prebuilt artifacts
lake build                       # the 32 modules; minutes
lake env lean Check.lean         # prints the axioms of the two root theorems
```

`lake build` also compiles the pinned Linear Algebra Done Right dependency from source (it has no prebuilt cache); this adds a few minutes the first time.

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
