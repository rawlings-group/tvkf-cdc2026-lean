import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TvkfCdc2026.Headline

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "Supporting Lean results" =>

:::group "support"
Standard facts about linear systems that the paper uses without statement.
:::

:::definition "def:isDetectable" (lean := "LinearSystems.IsDetectable") (parent := "support") (tags := "supporting")
*Detectability.*
_Supporting: not stated in the paper._

The pair $`(A,C)` is detectable if every eigenvector $`v` of $`A` whose eigenvalue $`\mu` satisfies $`|\mu| \geq 1` has $`Cv \neq 0`: every mode on or outside the unit circle is observable.

_API docs:_ [`LinearSystems.IsDetectable`](api/#doc/LinearSystems.IsDetectable)

:::

:::definition "def:isStabilizable" (lean := "LinearSystems.IsStabilizable") (uses := "def:isDetectable") (parent := "support") (tags := "supporting")
*Stabilizability.*
_Supporting: not stated in the paper._

The pair $`(A,B)` is stabilizable if $`(A',B')` is detectable: no left eigenvector $`w` of $`A` whose eigenvalue $`\mu` satisfies $`|\mu| \geq 1` has $`w'B = 0`.

_API docs:_ [`LinearSystems.IsStabilizable`](api/#doc/LinearSystems.IsStabilizable)

:::

:::definition "def:isSchurStable" (lean := "LinearSystems.IsSchurStable") (parent := "support") (tags := "supporting")
*Schur matrices.*
_Supporting: not stated in the paper._

A square matrix $`A` is Schur if every eigenvalue $`\mu` of $`A` satisfies $`|\mu| < 1`.

_API docs:_ [`LinearSystems.IsSchurStable`](api/#doc/LinearSystems.IsSchurStable)

:::

:::theorem "lem:isSchurStable-iff-spectralRadius" (lean := "LinearSystems.isSchurStable_iff_spectralRadius_lt_one") (uses := "def:isSchurStable") (parent := "support") (tags := "supporting")
*Schur matrices and the spectral radius.*
_Supporting: not stated in the paper._

A square matrix is Schur if and only if its spectral radius is less than one.

_API docs:_ [`LinearSystems.isSchurStable_iff_spectralRadius_lt_one`](api/#doc/LinearSystems.isSchurStable_iff_spectralRadius_lt_one)

:::

:::proof "lem:isSchurStable-iff-spectralRadius"
The spectral radius is the largest $`|\mu|` over the eigenvalues $`\mu`, and there are finitely many.

:::

:::theorem "thm:schur-pow-decay" (lean := "LinearSystems.IsSchurStable.exists_norm_pow_le") (uses := "def:isSchurStable") (parent := "support") (tags := "supporting")
*Powers of a Schur matrix decay geometrically.*
_Supporting: not stated in the paper._

If $`A` is Schur, there are $`c > 0` and $`\rho \in (0,1)` with $`\norm{A^k} \leq c\,\rho^k` for all $`k \geq 0`.

_API docs:_ [`LinearSystems.IsSchurStable.exists_norm_pow_le`](api/#doc/LinearSystems.IsSchurStable.exists_norm_pow_le)

:::

:::proof "thm:schur-pow-decay"
Pick $`\rho` with $`\rho(A) < \rho < 1`. By Gelfand's formula $`\norm{A^k}^{1/k} \to \rho(A)`, so $`\norm{A^k} \leq \rho^k` for all large $`k`; a larger constant $`c` covers the finitely many remaining $`k`.

:::

:::theorem "fact:detect-inj" (lean := "LinearSystems.exists_isSchurStable_sub_mul") (uses := "def:isDetectable, def:isSchurStable") (parent := "support") (tags := "supporting")
*Stabilizing output injection.*
_Supporting: not stated in the paper._

If $`(A,C)` is detectable, there is $`L` such that $`A - LC` is Schur.

_API docs:_ [`LinearSystems.exists_isSchurStable_sub_mul`](api/#doc/LinearSystems.exists_isSchurStable_sub_mul)

:::

:::proof "fact:detect-inj" (uses := "def:isStabilizable, eq:cc:gain")
The pair $`(A',C')` is stabilizable because $`(A,C)` is detectable. Apply {bpref "eq:cc:gain"}[] to it and set $`L = -K'`; then $`A - LC = (A'+C'K)'` is Schur.

:::
