import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TvkfCdc2026.Headline

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "Appendix: facts and the infinite-horizon problem" =>

:::group "facts"
The preliminary facts of the paper's appendix, and the infinite-horizon problem.
:::

:::lemma_ "eq:quadmin" (lean := "Matrix.PosDef.quadratic_min_le_and_eq_iff") (parent := "facts") (tags := "paper")
*Preliminary fact (21) (Minimum of a strictly convex quadratic).*

Let $`V(x) = \tfrac12 x'Hx + x'd + f` with $`H > 0`. Then $`\min_x V(x)` has the unique solution $`x^0 = -H^{-1}d`, and for all $`x \in \bbR^n` $$`V(x) = V(x^0) + \tfrac12\norm{x - x^0}_H^2 \tag{21}`

_API docs:_ [`Matrix.PosDef.quadratic_min_le_and_eq_iff`](api/#doc/Matrix.PosDef.quadratic_min_le_and_eq_iff)

:::

:::proof "eq:quadmin" (uses := "eq:quadmin:expand")
_The paper states this without proof._

Since $`Hx^0 = -d`, completing the square gives $`V(x) = V(x^0) + \tfrac12 (x-x^0)'H(x-x^0)`, and the last term is positive for $`x \neq x^0` because $`H > 0`.

:::

:::lemma_ "eq:quadmin:expand" (lean := "Matrix.PosDef.quadratic_eq_min_add") (parent := "facts") (tags := "paper")
*Expansion about the minimizer.*
_From {bpref "eq:quadmin"}[Preliminary fact (21)]._

$$`V(x) = V(x^0) + \tfrac12\norm{x - x^0}_H^2 \tag{21}`

_API docs:_ [`Matrix.PosDef.quadratic_eq_min_add`](api/#doc/Matrix.PosDef.quadratic_eq_min_add)

:::

:::proof "eq:quadmin:expand"
See the proof of {bpref "eq:quadmin"}[Preliminary fact (21)].

:::

:::lemma_ "eq:quadbound" (lean := "Matrix.quadForm_le_eigMax_dotProduct") (parent := "facts") (tags := "paper")
*Preliminary fact (22) (Quadratic form bound, upper).*

A semidefinite matrix $`P \in \bbR^{n \times n}`, denoted, $`P \geq 0`, has a factorization $`P = U\Lambda U'` in which $`U` is orthogonal and $`\Lambda` is diagonal with real, non-negative elements. For all $`x \in \bbR^n` $$`\tag{22} \ulambda(P) \norm{x}^2 \leq x'Px \leq \olambda(P) \norm{x}^2` where $`\ulambda(P), \olambda(P) \geq 0` denote the smallest and largest eigenvalues of $`P`, respectively.

_API docs:_ [`Matrix.quadForm_le_eigMax_dotProduct`](api/#doc/Matrix.quadForm_le_eigMax_dotProduct)

:::

:::proof "eq:quadbound"
_The paper states this without proof._

Write $`x = Uz`. Then $`x'Px = \sum_i \Lambda_{ii} z_i^2` lies between $`\ulambda(P)\norm{z}^2` and $`\olambda(P)\norm{z}^2`, and $`\norm{z} = \norm{x}` because $`U` is orthogonal.

:::

:::lemma_ "eq:quadbound:lower" (lean := "Matrix.eigMin_dotProduct_le_quadForm") (parent := "facts") (tags := "paper")
*Quadratic form bound, lower.*
_From {bpref "eq:quadbound"}[Preliminary fact (22)]._

$$`\tag{22} \ulambda(P) \norm{x}^2 \leq x'Px \leq \olambda(P) \norm{x}^2`

_API docs:_ [`Matrix.eigMin_dotProduct_le_quadForm`](api/#doc/Matrix.eigMin_dotProduct_le_quadForm)

:::

:::proof "eq:quadbound:lower"
See the proof of {bpref "eq:quadbound"}[Preliminary fact (22)].

:::

:::lemma_ "eq:rangebound" (lean := "Matrix.PosSemidef.dotProduct_le_eigMax_mul_quadForm_symmPinv") (parent := "facts") (tags := "paper")
*Preliminary fact (23) (Pseudoinverse range bound).*

The pseudoinverse of $`P \geq 0` is $`P^\dagger = U \Lambda^\dagger U'`, in which $`\Lambda^\dagger` is diagonal with $`\Lambda^\dagger_{ii} = 1/\Lambda_{ii}` if $`\Lambda_{ii} > 0` and $`\Lambda^\dagger_{ii} = 0` otherwise, so that the range of $`P^\dagger` is the same as the range of $`P`, i.e., $`\mc{R}(P^\dagger) = \mc{R}(P)`. For all $`x \in \mc{R}(P)` $$`\tag{23} \norm{x}^2 \leq \olambda(P) \, x' P^\dagger x`

_API docs:_ [`Matrix.PosSemidef.dotProduct_le_eigMax_mul_quadForm_symmPinv`](api/#doc/Matrix.PosSemidef.dotProduct_le_eigMax_mul_quadForm_symmPinv)

:::

:::proof "eq:rangebound"
{bpref "eq:rangebound"}[(23)], write $`x = U \beta`, so that membership in $`\mc{R}(P)` gives $`\beta_i = 0` whenever $`\Lambda_{ii} = 0`. Since $`\Lambda_{ii} \leq \olambda(P)` for every $`i`, $$`\olambda(P) \, x'P^\dagger x = \olambda(P) \sum_{\Lambda_{ii} > 0} \beta_i^2 / \Lambda_{ii} \geq \sum_{\Lambda_{ii} > 0} \beta_i^2 = \norm{x}^2`

:::

:::lemma_ "eq:cc" (lean := "LinearSystems.LQSystem.eq_cc") (uses := "def:isSchurStable, def:isStabilizable") (parent := "facts") (tags := "paper")
*Preliminary fact (24) (Stabilizing feedback with bounded infinite-horizon cost).*

An infinite horizon linear-quadratic problem for the system $`x^+ = Ax + Bu`, $`x(0)=x_0` with $`(A,B)` stabilizable and stage cost $`\ell_R(x,u)=\tfrac12(\norm{x}_{\tQ}^2 + \norm{u}_{\tR}^2)` with $`\tQ \geq 0`, $`\tR>0`, admits a stabilizing feedback law $`u=Kx`, i.e., $`A+BK` is Schur, and this feedback has bounded infinite horizon cost $$`V_{R,\infty}^0 \eqbyd \sum_{j=0}^\infty \ell_R(x(j), u(j)) = \tfrac12 x_0' S x_0 \leq c_c \norm{x_0}^2 \tag{24}` for all $`x_0 \in \bbR^n`, with $`c_c = \tfrac12 \olambda(S)`, where $`S \geq 0` is the unique solution of the Lyapunov equation $$`S - (A+BK)'S(A+BK) = \tQ + K'\tR K` which exists because $`A+BK` is Schur.

_API docs:_ [`LinearSystems.LQSystem.eq_cc`](api/#doc/LinearSystems.LQSystem.eq_cc)

:::

:::proof "eq:cc" (uses := "eq:cc:gain, eq:quadbound, thm:schur-pow-decay")
_The paper states this without proof._

By {bpref "eq:cc:gain"}[] there is $`K` with $`A+BK` Schur. By {bpref "thm:schur-pow-decay"}[] the series $`S \eqbyd \sum_{k \geq 0} \big((A+BK)^k\big)'(\tQ + K'\tR K)(A+BK)^k` converges; it solves the Lyapunov equation and is its only solution. The cost of the feedback from $`x_0` is $`\tfrac12 x_0'Sx_0`, and {bpref "eq:quadbound"}[(22)] gives the bound with $`c_c = \tfrac12\olambda(S)`.

:::

:::lemma_ "eq:cc:gain" (lean := "LinearSystems.exists_isSchurStable_add_mul") (uses := "def:isSchurStable, def:isStabilizable") (parent := "facts") (tags := "paper")
*A stabilizing feedback law exists.*
_From {bpref "eq:cc"}[Preliminary fact (24)]._

An infinite horizon linear-quadratic problem for the system $`x^+ = Ax + Bu`, $`x(0)=x_0` with $`(A,B)` stabilizable and stage cost $`\ell_R(x,u)=\tfrac12(\norm{x}_{\tQ}^2 + \norm{u}_{\tR}^2)` with $`\tQ \geq 0`, $`\tR>0`, admits a stabilizing feedback law $`u=Kx`, i.e., $`A+BK` is Schur

_API docs:_ [`LinearSystems.exists_isSchurStable_add_mul`](api/#doc/LinearSystems.exists_isSchurStable_add_mul)

:::

:::proof "eq:cc:gain"
_The paper states this without proof._

Let $`S_0 = \{0\}` and $`S_{j+1} = \{x : Ax \in S_j + \mc{R}(B)\}`, the states that can be steered to the origin in $`j+1` steps. By the Cayley–Hamilton theorem $`\mc{R}(B) \subseteq S_n`. Choosing $`K` on a basis adapted to $`S_0 \subseteq S_1 \subseteq \cdots` gives $`(A+BK)S_{j+1} \subseteq S_j`, hence $`(A+BK)^n B = 0`. If $`w'(A+BK) = \mu w'` with $`|\mu| \geq 1`, then $`\mu^n w'B = w'(A+BK)^nB = 0`, so $`w'B = 0` and $`w'A = \mu w'`, and stabilizability forces $`w = 0`.

:::

:::lemma_ "eq:iioss-bounds" (lean := "LinearSystems.exists_ioss_lyapunov_euclid") (uses := "def:isDetectable") (parent := "facts") (tags := "paper")
*Preliminary fact (25) (Quadratic IOSS-Lyapunov function from detectability).*

If $`(A,C)` is detectable, then for the linear system $`\tx^+ = A\tx + G\tw`, $`\ty = C\tx`, there exists a quadratic IOSS-Lyapunov function $`V_\io(\tx)=\tfrac12\tx'P\tx` with $`P>0` and constants $`a_1,a_2,a_3,c_1,c_2>0` satisfying (Cai and Teel, 2008) $$`a_1\|\tx\|^2 \leq V_\io(\tx) \leq a_2\|\tx\|^2 \tag{25}` and $$`V_\io(\tx^+) - V_\io(\tx) \leq -a_3\|\tx\|^2 + c_1\|\tw\|^2 + c_2\|\ty\|^2 \tag{26}`

_API docs:_ [`LinearSystems.exists_ioss_lyapunov_euclid`](api/#doc/LinearSystems.exists_ioss_lyapunov_euclid)

:::

:::proof "eq:iioss-bounds" (uses := "def:isSchurStable, fact:detect-inj, thm:schur-pow-decay")
_The paper states this without proof._

The paper cites Cai and Teel (2008). The formalization takes $`L` with $`A - LC` Schur ({bpref "fact:detect-inj"}[]) and $`P \eqbyd \sum_{k \geq 0} \big((A-LC)^k\big)'(A-LC)^k`, which converges by {bpref "thm:schur-pow-decay"}[] and satisfies $`P - (A-LC)'P(A-LC) = I`. The bounds {bpref "eq:iioss-bounds"}[(25)] follow from {bpref "eq:quadbound"}[(22)], and writing $`\tx^+ = (A-LC)\tx + G\tw + L\ty` gives the decrease (26).

:::

:::lemma_ "eq:cayley-hamilton" (lean := "LinearSystems.CayleyHamilton.cayley_hamilton") (parent := "facts") (tags := "paper")
*Preliminary fact (27) (Cayley–Hamilton theorem).*

The Cayley-Hamilton theorem states that every square matrix satisfies its characteristic polynomial. If $`\tilde B\in\bbC^{n\times n}` has eigenvalues $`\tilde\lambda_1,\dots,\tilde\lambda_n`, listed with multiplicity, and $`\chi(s)\eqbyd\prod_{i=1}^{n}(s-\tilde\lambda_i)` is its characteristic polynomial, then $$`\chi(\tilde B) = 0 \tag{27}` (Horn and Johnson, 2013, Theorem 2.4.3.2).

_API docs:_ [`LinearSystems.CayleyHamilton.cayley_hamilton`](api/#doc/LinearSystems.CayleyHamilton.cayley_hamilton)

:::

:::proof "eq:cayley-hamilton"
_The paper states this without proof._

The paper cites Horn and Johnson (2013), Theorem 2.4.3.2. The formalization takes it from Mathlib, with the eigenvalues listed with multiplicity as the roots of the characteristic polynomial.

:::

:::lemma_ "eq:gramian" (lean := "LinearSystems.gramian_growth_complex") (parent := "facts") (tags := "paper")
*Preliminary fact (28) (Gramian growth for spectrum outside the open unit disk).*

Let $`B` be a complex $`n\times n` matrix with every eigenvalue satisfying $`|\lambda|\geq1`. Then $$`W_T \eqbyd \sum_{k=0}^{T-1}(B^k)^*B^k \geq c_B T I, \qquad T \geq 1 \tag{28}` with $`c_B \eqbyd (2^n n)^{-2}`, which depends only on $`n`. In particular, $`\ulambda(W_T)\to\infty`.

_API docs:_ [`LinearSystems.gramian_growth_complex`](api/#doc/LinearSystems.gramian_growth_complex)

:::

:::proof "eq:gramian" (uses := "eq:cayley-hamilton")
Since $`v^*W_Tv=\sum_{k=0}^{T-1}\norm{B^kv}^2`, it suffices to show $`\sum_{k=0}^{T-1}\norm{B^kv}^2\geq c_BT\norm{v}^2` for every $`v\in\bbC^n`. We do so by writing the identity matrix as a polynomial in $`B`, of degree less than $`T`, whose coefficients all have modulus at most $`2^n n/T`.

We construct polynomials $`\varphi_\lambda(s)` with small coefficients that equal one at an eigenvalue $`\lambda` of $`B`, then combine them into polynomials $`q_i(s)` whose sum evaluates to $`I` at $`B`. Let $`h\eqbyd\lfloor(T-1)/n\rfloor`, where $`\lfloor\cdot\rfloor` is the floor function. This is the largest integer with $`nh\leq T-1`, so $`nh+1\leq T\leq n(h+1)`. List the eigenvalues $`\lambda_1,\dots,\lambda_n` with multiplicity, so the characteristic polynomial is $`\chi(s)=\prod_{i=1}^{n}(s-\lambda_i)`, and define $$`\begin{align*}\varphi_\lambda(s) &\eqbyd \frac{1}{h+1}\sum_{j=0}^{h}\lambda^{-j}s^j \\ q_i(s) &\eqbyd \varphi_{\lambda_i}(s)\prod_{l=1}^{i-1} \bigl(1-\varphi_{\lambda_l}(s)\bigr)\end{align*}` Each $`q_i(s)` is the difference $`\prod_{l=1}^{i-1}(1-\varphi_{\lambda_l}(s))-\prod_{l=1}^{i}(1-\varphi_{\lambda_l}(s))`, so the sum telescopes to $`\sum_{i=1}^{n}q_i(s)=1-\prod_{i=1}^{n}(1-\varphi_{\lambda_i}(s))`. Since $`\varphi_{\lambda_i}(\lambda_i)=1`, each factor $`1-\varphi_{\lambda_i}(s)` is divisible by $`s-\lambda_i`, so the product is a polynomial multiple of $`\chi(s)`, and the Cayley–Hamilton theorem {bpref "eq:cayley-hamilton"}[(27)] with $`\tilde B=B` gives $`\sum_{i=1}^{n}q_i(B)=I`.

To bound the coefficients of $`q_i(s)`, we first bound those of its factors. The coefficients of $`\varphi_\lambda(s)` have modulus at most $`1/(h+1)` because $`|\lambda|\geq1`, and the coefficient moduli of $`1-\varphi_\lambda(s)` sum to at most $`2`. Each coefficient of $`q_i(s)` is a sum of products of one coefficient from each of its $`i` factors. Bounding the coefficient from $`\varphi_{\lambda_i}(s)` by $`1/(h+1)` and summing over the choices from the other $`i-1` factors shows that each coefficient of $`q_i(s)` has modulus at most $`2^{i-1}/(h+1)`. So the coefficients $`c_k` of $`\sum_{i=1}^{n}q_i(s)` satisfy $$`|c_k| \leq \sum_{i=1}^{n}\frac{2^{i-1}}{h+1} < \frac{2^n}{h+1} \leq \frac{2^n n}{T}` the last step because $`T\leq n(h+1)`. Since $`q_i(s)` has degree at most $`ih`, the sum has degree at most $`nh\le T-1`. Setting $`c_k\eqbyd0` for $`nh<k\leq T-1` and applying $`\sum_{i=1}^{n}q_i(B)=I` to $`v`, $$`\begin{align*}\norm{v} &= \norm{\sum_{k=0}^{T-1}c_kB^kv} \leq \frac{2^n n}{T}\sum_{k=0}^{T-1}\norm{B^kv} \\ &\leq \frac{2^n n}{\sqrt{T}} \Bigl(\sum_{k=0}^{T-1}\norm{B^kv}^2\Bigr)^{1/2}\end{align*}` The first inequality is the triangle inequality with the coefficient bound, and the second is Cauchy–Schwarz. Squaring gives the bound with $`c_B=(2^n n)^{-2}`.

:::

:::proposition "it:zlim" (lean := "Estimation.GeneralSystem.tendsto_optInit") (uses := "def:C2, def:PT:cost, def:PT:feasible, lem:exist") (parent := "facts") (tags := "paper")
*Proposition 12, item 1 (Infinite horizon state estimation with C1, C2 and $`\Sigma_0\geq 0`).*

Consider state estimation problem $`\bbP_T` in {bpref "lem:semiPT"}[Lemma 4] with $`\Sigma_0\geq 0`. {bpref "it:zlim"}[item 1] and {bpref "it:Vlim"}[item 3] hold under assumption C2 alone; {bpref "it:xTT"}[item 2] additionally requires detectability (C1).

The following limits exist $$`\begin{align*}\xhat(0 \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \xhat(0 \mid T) \\ \what(j \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \what(j \mid T)\end{align*}` the second for every fixed $`j \geq 0`, with the limit taken over $`T \geq j+1`. Define $`\whatseq_\infty \eqbyd (\what(j\mid\infty))_{j\geq 0}`.

_API docs:_ [`Estimation.GeneralSystem.tendsto_optInit`](api/#doc/Estimation.GeneralSystem.tendsto_optInit)

:::

:::proof "it:zlim" (uses := "def:PT:value, eq:quadbound:lower, eq:quadmin, eq:quadmin:expand, eq:rangebound, lem:unibounded, lem:unibounded:conv")
From {bpref "lem:exist"}[Lemma 5] the optimizer $`(\xhat(0\mid T), \whatseq_T)` of $`\bbP_T` exists for all $`T \geq 0` with $`V^0_T = V_T(\xhat(0\mid T), \whatseq_T)`. Set $`\chi(0)-\ox_0 = U \alpha = U_1\alpha_1`, since the constraint renders $`\alpha_2 = 0` (for $`\Sigma_0=0`, $`U_1` is vacuous, $`\chi(0)=\ox_0`, and every $`\alpha_1` term below is absent). With $`z \eqbyd (\alpha_1, \omegaseq_T)`, $$`V_T(z) = \tfrac12 z'H_Tz + z'd_T + f_T` Here $`d_T` and $`f_T` collect the linear and constant terms, respectively; their explicit expressions are not needed. The Hessian $`H_T` is the sum of the block diagonal $`\diag(\tSigma_0^{-1}, Q^{-1}, \ldots, Q^{-1})` contributed by the prior and process terms, and the matrix representing the second-degree part of the output term $`\tfrac12\sum_{j=0}^{T-1}\norm{\nu(j)}_{R^{-1}}^2`, in which $`\chi` is generated by $`z` and $`\nu(j) = y(j)-C\chi(j)`. Since $`\chi` depends affinely on $`z`, each residual $`\nu(j)` is affine in $`z`, so each $`\norm{\nu(j)}_{R^{-1}}^2` is quadratic in $`z` with positive semidefinite second-degree part, the remaining terms being linear and constant in $`z`. Since $`\tSigma_0 > 0` and $`Q > 0`, the block diagonal is positive definite and hence $`H_T > 0`, so the minimizer $`\hat z_T \eqbyd (\hat\alpha_{1,T}, \whatseq_T)` exists and is unique; its first component defines $`\hat\alpha_{1,T}`, so that $`\xhat(0\mid T) = \ox_0 + U_1\hat\alpha_{1,T}`. For every $`z` write $`\delta z \eqbyd z - \hat z_T`, with components $`\delta\alpha_1 \eqbyd \alpha_1-\hat\alpha_{1,T}` and $`\delta\omegaseq_T \eqbyd \omegaseq_T-\whatseq_T`. Then {bpref "eq:quadmin"}[(21)], expanded along the two contributions to $`H_T`, gives $$`\begin{aligned} V_T(z)&-V_T^0 = \tfrac12\norm{\delta z}_{H_T}^2 \\ &= \tfrac12\left(\norm{\delta\alpha_1}_{\tSigma_0^{-1}}^2 +\sum_{j=0}^{T-1}\big(\norm{\delta\omega(j)}_{Q^{-1}}^2+\norm{\delta\nu(j)}_{R^{-1}}^2\big)\right) \end{aligned} \tag{29}` with $`\delta\nu(j) \eqbyd -C\delta\chi(j)`, $`\delta\chi(0) = U_1\delta\alpha_1`, and $`\delta\chi^+ = A\delta\chi+G\delta\omega`.

For horizons $`p > m`, the truncation $`\tz_{m\mid p} \eqbyd (\hat\alpha_{1,p}, \what(0\mid p), \ldots, \what(m-1\mid p))` is feasible for $`\bbP_m` with $`V_m(\tz_{m\mid p}) = V_p^0-\sum_{j=m}^{p-1}\ell(\what(j\mid p), \vhat(j\mid p)) \leq V_p^0`. Since $`\ell(\cdot) \geq 0`, $`(V_T^0)_{T\geq0}` is nondecreasing; bounded above by {bpref "lem:unibounded"}[Lemma 6], it converges to $`V_\infty^0`, and for every $`\eps > 0` there is $`T_\eps` with $`V_p^0-V_m^0 \leq \eps` for all $`p > m \geq T_\eps`. Applying (29) at horizon $`m` to $`z = \tz_{m\mid p}` and writing the optimizer differences as $`\delta\hat\alpha_{1|_m^p} \eqbyd \hat\alpha_{1,p}-\hat\alpha_{1,m}, \quad \delta\what(j\mid_m^p) \eqbyd \what(j\mid p)-\what(j\mid m), \quad \delta\vhat(j\mid_m^p) \eqbyd \vhat(j\mid p)-\vhat(j\mid m)` gives $$`\begin{aligned} &\tfrac12\left(\norm{\delta\hat\alpha_{1|_m^p}}_{\tSigma_0^{-1}}^2 +\sum_{j=0}^{m-1}\big(\norm{\delta\what(j\mid_m^p)}_{Q^{-1}}^2+\norm{\delta\vhat(j\mid_m^p)}_{R^{-1}}^2\big)\right) \\ &\quad = V_m(\tz_{m\mid p})-V_m^0 \leq \eps \end{aligned} \tag{30}` Each term is bounded by the sum; with $`\ulambda(\tSigma_0^{-1}) > 0` and $`\norm{U_1\delta\hat\alpha_{1|_m^p}} = \norm{\delta\hat\alpha_{1|_m^p}}`, the sequences $`(\xhat(0\mid T))_{T\geq0}` and, for every fixed $`j\geq0`, $`(\what(j\mid T))_{T\geq j+1}` are Cauchy, hence converge, establishing {bpref "it:zlim"}[item 1]. Denote the limits $`\xhat(0\mid\infty)` and $`\whatseq_\infty`. By {bpref "it:zlim"}[item 1] and linearity, for every fixed $`j` the optimal trajectory converges pointwise, $`\xhat(j\mid T) \rightarrow \xhat(j\mid\infty)`, in which $`\xhat(\cdot\mid\infty)` is the trajectory generated by $`(\xhat(0\mid\infty), \whatseq_\infty)`. The residuals converge as well, with $`\vhat(j\mid\infty) \eqbyd y(j)-C\xhat(j\mid\infty) = \lim_{T\rightarrow\infty}\vhat(j\mid T)`.

Passing $`p\rightarrow\infty` in (30)—each summand converges pointwise by {bpref "it:zlim"}[item 1]—gives, for all $`T \geq T_\eps`, $$`\norm{\delta\hat\alpha_{1|_T^\infty}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^{T-1}\big(\norm{\delta\what(j\mid_T^\infty)}_{Q^{-1}}^2+\norm{\delta\vhat(j\mid_T^\infty)}_{R^{-1}}^2\big) \leq 2\eps` in which $`\hat\alpha_{1,\infty} \eqbyd U_1'(\xhat(0\mid\infty)-\ox_0)` is the limit of $`\hat\alpha_{1,T}` by {bpref "it:zlim"}[item 1]. By the eigenvalue bounds for $`\tSigma_0, Q, R` and $`\norm{U_1\delta\hat\alpha_{1|_T^\infty}} = \norm{\delta\hat\alpha_{1|_T^\infty}}`, there is a $`c_z > 0` with $$`\norm{\delta\xhat(0\mid_T^\infty)}^2+\sum_{j=0}^{T-1}\norm{\delta\what(j\mid_T^\infty)}^2+\sum_{j=0}^{T-1}\norm{\delta\vhat(j\mid_T^\infty)}^2 \leq c_z\eps` Since the system is detectable (C1), the difference $`\delta\xhat(j\mid_T^\infty)` satisfies (26) with $`\tx(j)=\delta\xhat(j\mid_T^\infty)`, $`\tw(j)=\delta\what(j\mid_T^\infty)`, and $`\ty(j)=-\delta\vhat(j\mid_T^\infty)`. Summing (26) over $`j=0,\ldots,T-1`, discarding the nonpositive $`-a_3` terms, and applying {bpref "eq:iioss-bounds"}[(25)] on both ends gives $$`\begin{align*}a_1\norm{\delta\xhat(T\mid_T^\infty)}^2 &\leq a_2\norm{\delta\xhat(0\mid_T^\infty)}^2\\ &\phantom{\leq} + \sum_{j=0}^{T-1}c_1\norm{\delta\what(j\mid_T^\infty)}^2 + c_2 \norm{\delta\vhat(j\mid_T^\infty)}^2 \\ &\leq \max(a_2,c_1,c_2)\,c_z\eps\end{align*}` for all $`T \geq T_\eps`. Given $`\eps' > 0`, choosing $`\eps \leq a_1\eps'^2/(\max(a_2,c_1,c_2)\,c_z)` gives $`\norm{\xhat(T\mid T)-\xhat(T\mid\infty)} = \norm{\delta\xhat(T\mid_T^\infty)} \leq \eps'`

for all $`T \geq T_\eps`, establishing {bpref "it:xTT"}[item 2].

Finally, by definition of $`V_T`, $$`2V_T^0 = \norm{\hat\alpha_{1,T}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^{T-1}\big(\norm{\what(j\mid T)}_{Q^{-1}}^2+\norm{\vhat(j\mid T)}_{R^{-1}}^2\big)` For finite $`N` and $`T \geq N+1`, dropping the tail gives $`\sum_{j=0}^{N-1}(\norm{\what(j\mid T)}_{Q^{-1}}^2+\norm{\vhat(j\mid T)}_{R^{-1}}^2) \leq 2V_T^0-\norm{\hat\alpha_{1,T}}_{\tSigma_0^{-1}}^2`. Letting $`T\rightarrow\infty` (pointwise, using the convergence of $`\what(j\mid T)` and $`\vhat(j\mid T)` established above, with $`\norm{\hat\alpha_{1,T}} \rightarrow \norm{\hat\alpha_{1,\infty}}`) and then $`N\rightarrow\infty` (monotone convergence), $$`\norm{\hat\alpha_{1,\infty}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^\infty\big(\norm{\what(j\mid\infty)}_{Q^{-1}}^2+\norm{\vhat(j\mid\infty)}_{R^{-1}}^2\big) \leq 2V_\infty^0` Since $`\Sigma_0^\dagger = U_1\tSigma_0^{-1}U_1'` gives $`\norm{\xhat(0\mid\infty)-\ox_0}_{\Sigma_0^\dagger}^2 = \norm{\hat\alpha_{1,\infty}}_{\tSigma_0^{-1}}^2`, this is $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) \leq V_\infty^0`.

Conversely, $`U_2'(\xhat(0\mid T)-\ox_0) = 0` for every $`T` and $`\xhat(0\mid T) \rightarrow \xhat(0\mid\infty)` by {bpref "it:zlim"}[item 1], so $`U_2'(\xhat(0\mid\infty)-\ox_0) = 0` and $`(\xhat(0\mid\infty), \whatseq_\infty[0:T-1])` is feasible for $`\bbP_T`; hence $`V_T(\xhat(0\mid\infty), \whatseq_\infty[0:T-1]) \geq V_T^0`. The left side increases to $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty)` and the right to $`V_\infty^0`, so $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) \geq V_\infty^0`. Hence $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) = V_\infty^0`. The same truncation argument applies to every pair satisfying the constraints of $`V_\infty`, so $`V_\infty \geq V_\infty^0` on its feasible set, and the limit pair is a minimizer. As in {bpref "lem:exist"}[Lemma 5], $`V_\infty` is strictly convex in $`(\alpha_1, \omegaseq_\infty)` on this set, since $`\tSigma_0 > 0` and $`Q > 0`, so the minimizer is unique. This establishes {bpref "it:Vlim"}[item 3], which completes the proof.

:::

:::proposition "it:zlim:ctrl" (lean := "Estimation.GeneralSystem.tendsto_optCtrl") (uses := "def:C2, def:PT:cost, def:PT:feasible, lem:exist") (parent := "facts") (tags := "paper")
*Infinite horizon estimation: the limits of the noises exist.*
_From {bpref "it:zlim"}[Proposition 12, item 1]._

Consider state estimation problem $`\bbP_T` in {bpref "lem:semiPT"}[Lemma 4] with $`\Sigma_0\geq 0`. {bpref "it:zlim"}[item 1] and {bpref "it:Vlim"}[item 3] hold under assumption C2 alone; {bpref "it:xTT"}[item 2] additionally requires detectability (C1).

The following limits exist $$`\begin{align*}\xhat(0 \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \xhat(0 \mid T) \\ \what(j \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \what(j \mid T)\end{align*}` the second for every fixed $`j \geq 0`, with the limit taken over $`T \geq j+1`. Define $`\whatseq_\infty \eqbyd (\what(j\mid\infty))_{j\geq 0}`.

_API docs:_ [`Estimation.GeneralSystem.tendsto_optCtrl`](api/#doc/Estimation.GeneralSystem.tendsto_optCtrl)

:::

:::proof "it:zlim:ctrl" (uses := "def:PT:value, eq:quadbound:lower, eq:quadmin, eq:quadmin:expand, eq:rangebound, lem:unibounded, lem:unibounded:conv")
The paper proves Proposition 12 as a whole; its proof is under {bpref "it:zlim"}[Proposition 12, item 1].

:::

:::proposition "it:xTT" (lean := "Estimation.GeneralSystem.tendsto_optTerm_sub_limTraj") (uses := "def:C1, def:C2, def:PT:cost, def:PT:feasible, lem:exist") (parent := "facts") (tags := "paper")
*Proposition 12, item 2 (Infinite horizon state estimation with C1, C2 and $`\Sigma_0\geq 0`).*

Consider state estimation problem $`\bbP_T` in {bpref "lem:semiPT"}[Lemma 4] with $`\Sigma_0\geq 0`. {bpref "it:zlim"}[item 1] and {bpref "it:Vlim"}[item 3] hold under assumption C2 alone; {bpref "it:xTT"}[item 2] additionally requires detectability (C1).

$`\xhat(T \mid T) - \xhat(T \mid \infty) \rightarrow 0` as $`T \rightarrow \infty`, where $`\xhat(\cdot \mid \infty)` is the trajectory generated by $`(\xhat(0 \mid \infty), \whatseq_\infty)`.

_API docs:_ [`Estimation.GeneralSystem.tendsto_optTerm_sub_limTraj`](api/#doc/Estimation.GeneralSystem.tendsto_optTerm_sub_limTraj)

:::

:::proof "it:xTT" (uses := "def:PT:value, eq:iioss-bounds, eq:quadbound:lower, eq:quadmin, eq:quadmin:expand, eq:rangebound, it:zlim, it:zlim:ctrl, lem:unibounded:conv")
The paper proves Proposition 12 as a whole; its proof is under {bpref "it:zlim"}[Proposition 12, item 1].

:::

:::proposition "it:Vlim" (lean := "Estimation.GeneralSystem.prop_infhor_Vlim") (uses := "def:C2, def:PT:cost, def:PT:feasible, def:PT:value, lem:exist") (parent := "facts") (tags := "paper")
*Proposition 12, item 3 (Infinite horizon state estimation with C1, C2 and $`\Sigma_0\geq 0`).*

Consider state estimation problem $`\bbP_T` in {bpref "lem:semiPT"}[Lemma 4] with $`\Sigma_0\geq 0`. {bpref "it:zlim"}[item 1] and {bpref "it:Vlim"}[item 3] hold under assumption C2 alone; {bpref "it:xTT"}[item 2] additionally requires detectability (C1).

The infinite horizon cost function defined by $$`\begin{gather*}V_\infty(\chi(0), \omegaseq_\infty) \eqbyd \tfrac12\norm{\chi(0)-\ox_0}_{\Sigma_0^{\dagger}}^2 \\ \qquad + \tfrac12\sum_{j=0}^\infty \big(\norm{\omega(j)}_{Q^{-1}}^2 + \norm{\nu(j)}_{R^{-1}}^2\big) \\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}` has the unique minimizer $`(\xhat(0\mid\infty), \whatseq_\infty)` subject to its constraints, and $$`\min V_\infty = V_\infty(\xhat( 0\mid \infty), \whatseq_\infty) = V^0_\infty` where $`V^0_\infty \eqbyd \lim_{T\rightarrow \infty} V^0_T`.

_API docs:_ [`Estimation.GeneralSystem.prop_infhor_Vlim`](api/#doc/Estimation.GeneralSystem.prop_infhor_Vlim)

:::

:::proof "it:Vlim" (uses := "eq:quadbound:lower, eq:rangebound, it:zlim, it:zlim:ctrl, lem:unibounded")
The paper proves Proposition 12 as a whole; its proof is under {bpref "it:zlim"}[Proposition 12, item 1].

:::
