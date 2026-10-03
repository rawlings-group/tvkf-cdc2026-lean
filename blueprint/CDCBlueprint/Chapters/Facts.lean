import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TVKF.Headline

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

:::lemma_ "eq:polysample" (lean := "Polynomial.polySamplingConst_mul_le_sum_sq_norm_eval") (parent := "facts") (tags := "paper")
*Preliminary fact (27) (Polynomial sampling lower bound).*

Let $`q` be a polynomial of degree at most $`d` with complex coefficients. Then $$`\begin{gather*}\sum_{k=0}^{T-1}|q(k)|^2 \geq \gamma_d\,T\,|q(0)|^2, \quad T\geq1 \tag{27} \\ \gamma_d:=\frac{1}{2^{2d+2}(2d+1)^2}\end{gather*}`

_API docs:_ [`Polynomial.polySamplingConst_mul_le_sum_sq_norm_eval`](api/#doc/Polynomial.polySamplingConst_mul_le_sum_sq_norm_eval)

:::

:::proof "eq:polysample"
Write $`q=q_{\mathrm re}+iq_{\mathrm im}` with real-coefficient $`q_{\mathrm re},q_{\mathrm im}`, and set $`p:=q_{\mathrm re}^2+q_{\mathrm im}^2`, a real polynomial of degree at most $`D:=2d`, nonnegative on $`\mathbb R`, and equal to $`|q|^2` at every real argument.

We compare $`p(0)` with samples of $`p` along strides. Fix $`h\geq1`. Lagrange interpolation at the $`D+1` nodes $`\{h,2h,\dots,(D+1)h\}` reproduces every polynomial of degree at most $`D`, so $$`\begin{gather*}p(0) = \sum_{r=1}^{D+1}\beta_r\,p(rh)\\ \beta_r = \prod_{\substack{1\leq s\leq D+1\\s\ne r}} \frac{0-sh}{rh-sh} = \prod_{\substack{1\leq s\leq D+1\\s\ne r}} \frac{-s}{r-s}\end{gather*}`

Evaluating the product gives $`\beta_r=(-1)^{r-1}\binom{D+1}{r}`, so $`\sum_{r=1}^{D+1}|\beta_r|=2^{D+1}-1<2^{D+1}`. Since $`p\geq0`, replacing each coefficient by its magnitude can only increase the sum, and $$`p(0) \leq 2^{D+1}\sum_{r=1}^{D+1}p(rh) \tag{28}`

Now sum (28) over the strides $`h=1,\dots,H`, in which $`H:=\lfloor(T-1)/(D+1)\rfloor` and $`\lfloor\cdot\rfloor` is the floor function. Every term of the resulting double sum is $`p(k)` for an integer $`k=rh` with $`1\leq k\leq(D+1)H\leq T-1`, and each such $`k` arises for at most one stride per $`r`, hence at most $`D+1` times in all. The double sum is therefore at most $`(D+1)\sum_{k=0}^{T-1}p(k)`, and $$`\sum_{k=0}^{T-1}p(k) \geq \frac{H\,p(0)}{2^{D+1}(D+1)} \tag{29}`

It remains to convert $`H` into $`T`. For $`T\geq2(D+2)` we have $`2(T-D-2)\geq T`, so $`H\geq\frac{T-1}{D+1}-1=\frac{T-D-2}{D+1} \geq\frac{T}{2(D+1)}`, and (29) gives $`\sum_{k=0}^{T-1}p(k)\geq T\,p(0)/\bigl(2^{D+2}(D+1)^2\bigr)`. For $`1\leq T<2(D+2)` the $`k=0` term alone gives $`\sum_{k=0}^{T-1}p(k)\geq p(0)\geq T\,p(0)/\bigl(2(D+2)\bigr)`, which is the stronger bound since $`2(D+2)\leq2^{D+2}(D+1)^2`. With $`D=2d`, both ranges give {bpref "eq:polysample"}[(27)].

:::

:::lemma_ "eq:gramian" (lean := "LinearSystems.gramian_growth_jordan_norm₂") (parent := "facts") (tags := "paper")
*Preliminary fact (30) (Gramian growth for spectrum outside the open unit disk).*

Let $`B` be a complex square matrix with every eigenvalue satisfying $`|\lambda|\geq1`. Then there exists $`c_B>0`, depending only on $`B`, such that $$`W_T := \sum_{k=0}^{T-1}(B^k)^*B^k \succeq c_B\,T I, \qquad T\geq1 \tag{30}` In particular, $`\ulambda(W_T)\to\infty`.

_API docs:_ [`LinearSystems.gramian_growth_jordan_norm₂`](api/#doc/LinearSystems.gramian_growth_jordan_norm₂)

:::

:::proof "eq:gramian" (uses := "eq:polysample, jordan-normal-form")
Write $`B=\Xi J\Xi^{-1}` in Jordan form and let $`\usigma(\Xi)` denote the smallest singular value of $`\Xi`. Since $`B^k=\Xi J^k\Xi^{-1}`, for arbitrary $`v` we set $`w:=\Xi^{-1}v` and obtain $`\|B^kv\|=\|\Xi J^kw\|\geq\usigma(\Xi)\,\|J^kw\|`, so that $$`\sum_{k=0}^{T-1}\|B^kv\|^2 \;\geq\; \usigma(\Xi)^2\sum_{k=0}^{T-1}\|J^kw\|^2` Partition $`w=(w_1,\dots,w_p)` conformally with the Jordan blocks $`J=\operatorname{diag}(J_1,\dots,J_p)`. The blocks act independently, so $`\|J^kw\|^2=\sum_{i=1}^{p}\|J_i^kw_i\|^2`, and the right side becomes $`\sum_{i=1}^{p}\sum_{k=0}^{T-1}\|J_i^kw_i\|^2`. It therefore suffices to establish, for a single Jordan block of size $`m` at an eigenvalue $`\lambda` with $`|\lambda|\geq1`, a constant $`c>0` such that $$`\sum_{k=0}^{T-1}\|J^kz\|^2 \;\geq\; c\,T\,\|z\|^2 \qquad\text{for all }z\text{ and }T\geq1.`

_Blocks with $`|\lambda|>1`._ The inverse $`J^{-1}` has spectral radius $`1/|\lambda|<1`, so its powers converge to zero and $`c_\lambda:=\sup_{k\geq0}\|J^{-k}\|` is finite. For every $`k` we have $`\|z\|=\|J^{-k}J^kz\|\leq c_\lambda\|J^kz\|`, and summing from $`k=0` to $`T-1` gives $$`\sum_{k=0}^{T-1}\|J^kz\|^2 \;\geq\; c_\lambda^{-2}\,T\,\|z\|^2`

_Blocks with $`|\lambda|=1`._ Write $`J=\lambda I+N`, where $`N` is the nilpotent shift with $`N^m=0`. The binomial theorem gives $$`J^kz \;=\; \sum_{j=0}^{m-1}\binom{k}{j}\lambda^{k-j}N^jz` Since $`|\lambda|=1`, the $`r`-th coordinate of $`J^kz` has modulus $`|q_r(k)|`, where $$`q_r(k) \;:=\; \sum_{j=0}^{m-r}\binom{k}{j}\lambda^{-j}(N^jz)_r, \quad r=1,\dots,m` is a polynomial in $`k` of degree at most $`m-1`. The upper limit is $`m-r` because $`(N^jz)_r` vanishes for $`j>m-r`. Since $`q_r(0)=z_r` and $`\sum_{r=1}^{m}|q_r(0)|^2=\|z\|^2`, applying {bpref "eq:polysample"}[(27)] to each coordinate and summing over $`r` gives $$`\sum_{k=0}^{T-1}\|J^kz\|^2 \;=\; \sum_{r=1}^{m}\sum_{k=0}^{T-1}|q_r(k)|^2 \;\geq\; \gamma_{m-1}\,T\,\|z\|^2` so the constant for this block is $`c=\gamma_{m-1}`.

_Assembly._ Writing $`\underline c_J:=\min_i c_i` for the smallest block constant and summing the per-block bounds gives $`\sum_{k=0}^{T-1}\|J^kw\|^2\geq\underline c_J\,T\,\|w\|^2`. Since $`\|w\|=\|\Xi^{-1}v\|\geq\|v\|/\|\Xi\|`, we obtain {bpref "eq:gramian"}[(30)] with $`c_B=\usigma(\Xi)^2\,\underline c_J/\|\Xi\|^2`.

:::

:::theorem "jordan-normal-form" (lean := "LinearSystems.JordanNormalForm.jordan_normal_form") (parent := "facts") (tags := "supporting")
*Jordan normal form.*
_Supporting: not stated in the paper._

Every complex square matrix $`B` can be written $`B = \Xi J \Xi^{-1}` with $`\Xi` invertible and $`J` block diagonal, each block of the form $`\lambda I + N` with $`N` the nilpotent shift.

_API docs:_ [`LinearSystems.JordanNormalForm.jordan_normal_form`](api/#doc/LinearSystems.JordanNormalForm.jordan_normal_form)

:::

:::proof "jordan-normal-form"
A standard result of linear algebra, used in the paper's proof of {bpref "eq:gramian"}[(30)]. The formalization takes it from the Linear Algebra Done Right formalization (Axler, Theorem 8.46).

:::

:::proposition "it:zlim" (lean := "Estimation.GeneralSystem.tendsto_optInit") (uses := "def:C2, def:PT:cost, def:PT:feasible, lem:exist") (parent := "facts") (tags := "paper")
*Proposition 12, item 1 (Infinite horizon state estimation with C1, C2 and $`\Sigma_0\geq 0`).*

Consider state estimation problem $`\bbP_T` in {bpref "lem:semiPT"}[Lemma 4] with $`\Sigma_0\geq 0`. {bpref "it:zlim"}[item 1] and {bpref "it:Vlim"}[item 3] hold under assumption C2 alone; {bpref "it:xTT"}[item 2] additionally requires detectability (C1).

The following limits exist $$`\begin{align*}\xhat(0 \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \xhat(0 \mid T) \\ \what(j \mid \infty) &\eqbyd \lim_{T \rightarrow \infty} \what(j \mid T)\end{align*}` the second for every fixed $`j \geq 0`, with the limit taken over $`T \geq j+1`. Define $`\whatseq_\infty \eqbyd (\what(j\mid\infty))_{j\geq 0}`.

_API docs:_ [`Estimation.GeneralSystem.tendsto_optInit`](api/#doc/Estimation.GeneralSystem.tendsto_optInit)

:::

:::proof "it:zlim" (uses := "def:PT:value, eq:quadbound:lower, eq:quadmin, eq:quadmin:expand, eq:rangebound, lem:unibounded, lem:unibounded:conv")
From {bpref "lem:exist"}[Lemma 5] the optimizer $`(\xhat(0\mid T), \whatseq_T)` of $`\bbP_T` exists for all $`T \geq 0` with $`V^0_T = V_T(\xhat(0\mid T), \whatseq_T)`. Set $`\chi(0)-\ox_0 = U \alpha = U_1\alpha_1`, since the constraint renders $`\alpha_2 = 0` (for $`\Sigma_0=0`, $`U_1` is vacuous, $`\chi(0)=\ox_0`, and every $`\alpha_1` term below is absent). With $`z \eqbyd (\alpha_1, \omegaseq_T)`, $$`V_T(z) = \tfrac12 z'H_Tz + z'd_T + f_T` Here $`d_T` and $`f_T` collect the linear and constant terms, respectively; their explicit expressions are not needed. The Hessian $`H_T` is the sum of the block diagonal $`\diag(\tSigma_0^{-1}, Q^{-1}, \ldots, Q^{-1})` contributed by the prior and process terms, and the matrix representing the second-degree part of the output term $`\tfrac12\sum_{j=0}^{T-1}\norm{\nu(j)}_{R^{-1}}^2`, in which $`\chi` is generated by $`z` and $`\nu(j) = y(j)-C\chi(j)`. Since $`\chi` depends affinely on $`z`, each residual $`\nu(j)` is affine in $`z`, so each $`\norm{\nu(j)}_{R^{-1}}^2` is quadratic in $`z` with positive semidefinite second-degree part, the remaining terms being linear and constant in $`z`. Since $`\tSigma_0 > 0` and $`Q > 0`, the block diagonal is positive definite and hence $`H_T > 0`, so the minimizer $`\hat z_T \eqbyd (\hat\alpha_{1,T}, \whatseq_T)` exists and is unique; its first component defines $`\hat\alpha_{1,T}`, so that $`\xhat(0\mid T) = \ox_0 + U_1\hat\alpha_{1,T}`. For every $`z` write $`\delta z \eqbyd z - \hat z_T`, with components $`\delta\alpha_1 \eqbyd \alpha_1-\hat\alpha_{1,T}` and $`\delta\omegaseq_T \eqbyd \omegaseq_T-\whatseq_T`. Then {bpref "eq:quadmin"}[(21)], expanded along the two contributions to $`H_T`, gives $$`\begin{aligned} V_T(z)&-V_T^0 = \tfrac12\norm{\delta z}_{H_T}^2 \\ &= \tfrac12\left(\norm{\delta\alpha_1}_{\tSigma_0^{-1}}^2 +\sum_{j=0}^{T-1}\big(\norm{\delta\omega(j)}_{Q^{-1}}^2+\norm{\delta\nu(j)}_{R^{-1}}^2\big)\right) \end{aligned} \tag{31}` with $`\delta\nu(j) \eqbyd -C\delta\chi(j)`, $`\delta\chi(0) = U_1\delta\alpha_1`, and $`\delta\chi^+ = A\delta\chi+G\delta\omega`.

For horizons $`p > m`, the truncation $`\tz_{m\mid p} \eqbyd (\hat\alpha_{1,p}, \what(0\mid p), \ldots, \what(m-1\mid p))` is feasible for $`\bbP_m` with $`V_m(\tz_{m\mid p}) = V_p^0-\sum_{j=m}^{p-1}\ell(\what(j\mid p), \vhat(j\mid p)) \leq V_p^0`. Since $`\ell(\cdot) \geq 0`, $`(V_T^0)_{T\geq0}` is nondecreasing; bounded above by {bpref "lem:unibounded"}[Lemma 6], it converges to $`V_\infty^0`, and for every $`\eps > 0` there is $`T_\eps` with $`V_p^0-V_m^0 \leq \eps` for all $`p > m \geq T_\eps`. Applying (31) at horizon $`m` to $`z = \tz_{m\mid p}` and writing the optimizer differences as $`\delta\hat\alpha_{1|_m^p} \eqbyd \hat\alpha_{1,p}-\hat\alpha_{1,m}, \quad \delta\what(j\mid_m^p) \eqbyd \what(j\mid p)-\what(j\mid m), \quad \delta\vhat(j\mid_m^p) \eqbyd \vhat(j\mid p)-\vhat(j\mid m)` gives $$`\begin{aligned} &\tfrac12\left(\norm{\delta\hat\alpha_{1|_m^p}}_{\tSigma_0^{-1}}^2 +\sum_{j=0}^{m-1}\big(\norm{\delta\what(j\mid_m^p)}_{Q^{-1}}^2+\norm{\delta\vhat(j\mid_m^p)}_{R^{-1}}^2\big)\right) \\ &\quad = V_m(\tz_{m\mid p})-V_m^0 \leq \eps \end{aligned} \tag{32}` Each term is bounded by the sum; with $`\ulambda(\tSigma_0^{-1}) > 0` and $`\norm{U_1\delta\hat\alpha_{1|_m^p}} = \norm{\delta\hat\alpha_{1|_m^p}}`, the sequences $`(\xhat(0\mid T))_{T\geq0}` and, for every fixed $`j\geq0`, $`(\what(j\mid T))_{T\geq j+1}` are Cauchy, hence converge, establishing {bpref "it:zlim"}[item 1]. Denote the limits $`\xhat(0\mid\infty)` and $`\whatseq_\infty`. By {bpref "it:zlim"}[item 1] and linearity, for every fixed $`j` the optimal trajectory converges pointwise, $`\xhat(j\mid T) \rightarrow \xhat(j\mid\infty)`, in which $`\xhat(\cdot\mid\infty)` is the trajectory generated by $`(\xhat(0\mid\infty), \whatseq_\infty)`. The residuals converge as well, with $`\vhat(j\mid\infty) \eqbyd y(j)-C\xhat(j\mid\infty) = \lim_{T\rightarrow\infty}\vhat(j\mid T)`.

Passing $`p\rightarrow\infty` in (32)—each summand converges pointwise by {bpref "it:zlim"}[item 1]—gives, for all $`T \geq T_\eps`, $$`\norm{\delta\hat\alpha_{1|_T^\infty}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^{T-1}\big(\norm{\delta\what(j\mid_T^\infty)}_{Q^{-1}}^2+\norm{\delta\vhat(j\mid_T^\infty)}_{R^{-1}}^2\big) \leq 2\eps` in which $`\hat\alpha_{1,\infty} \eqbyd U_1'(\xhat(0\mid\infty)-\ox_0)` is the limit of $`\hat\alpha_{1,T}` by {bpref "it:zlim"}[item 1]. By the eigenvalue bounds for $`\tSigma_0, Q, R` and $`\norm{U_1\delta\hat\alpha_{1|_T^\infty}} = \norm{\delta\hat\alpha_{1|_T^\infty}}`, there is a $`c_z > 0` with $$`\norm{\delta\xhat(0\mid_T^\infty)}^2+\sum_{j=0}^{T-1}\norm{\delta\what(j\mid_T^\infty)}^2+\sum_{j=0}^{T-1}\norm{\delta\vhat(j\mid_T^\infty)}^2 \leq c_z\eps` Since the system is detectable (C1), the difference $`\delta\xhat(j\mid_T^\infty)` satisfies (26) with $`\tx(j)=\delta\xhat(j\mid_T^\infty)`, $`\tw(j)=\delta\what(j\mid_T^\infty)`, and $`\ty(j)=-\delta\vhat(j\mid_T^\infty)`. Summing (26) over $`j=0,\ldots,T-1`, discarding the nonpositive $`-a_3` terms, and applying {bpref "eq:iioss-bounds"}[(25)] on both ends gives $$`\begin{align*}a_1\norm{\delta\xhat(T\mid_T^\infty)}^2 &\leq a_2\norm{\delta\xhat(0\mid_T^\infty)}^2\\ &\phantom{\leq} + \sum_{j=0}^{T-1}c_1\norm{\delta\what(j\mid_T^\infty)}^2 + c_2 \norm{\delta\vhat(j\mid_T^\infty)}^2 \\ &\leq \max(a_2,c_1,c_2)\,c_z\eps\end{align*}` for all $`T \geq T_\eps`. Given $`\eps' > 0`, choosing $`\eps \leq a_1\eps'^2/(\max(a_2,c_1,c_2)\,c_z)` gives $`\norm{\xhat(T\mid T)-\xhat(T\mid\infty)} = \norm{\delta\xhat(T\mid_T^\infty)} \leq \eps'`

for all $`T \geq T_\eps`, establishing {bpref "it:xTT"}[item 2].

Finally, by definition of $`V_T`, $$`2V_T^0 = \norm{\hat\alpha_{1,T}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^{T-1}\big(\norm{\what(j\mid T)}_{Q^{-1}}^2+\norm{\vhat(j\mid T)}_{R^{-1}}^2\big)` For finite $`N` and $`T \geq N+1`, dropping the tail gives $`\sum_{j=0}^{N-1}(\norm{\what(j\mid T)}_{Q^{-1}}^2+\norm{\vhat(j\mid T)}_{R^{-1}}^2) \leq 2V_T^0-\norm{\hat\alpha_{1,T}}_{\tSigma_0^{-1}}^2`. Letting $`T\rightarrow\infty` (pointwise, using the convergence of $`\what(j\mid T)` and $`\vhat(j\mid T)` established above, with $`\norm{\hat\alpha_{1,T}} \rightarrow \norm{\hat\alpha_{1,\infty}}`) and then $`N\rightarrow\infty` (monotone convergence), $$`\norm{\hat\alpha_{1,\infty}}_{\tSigma_0^{-1}}^2 + \sum_{j=0}^\infty\big(\norm{\what(j\mid\infty)}_{Q^{-1}}^2+\norm{\vhat(j\mid\infty)}_{R^{-1}}^2\big) \leq 2V_\infty^0` Since $`\Sigma_0^\dagger = U_1\tSigma_0^{-1}U_1'` gives $`\norm{\xhat(0\mid\infty)-\ox_0}_{\Sigma_0^\dagger}^2 = \norm{\hat\alpha_{1,\infty}}_{\tSigma_0^{-1}}^2`, this is $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) \leq V_\infty^0`.

Conversely, $`U_2'(\xhat(0\mid T)-\ox_0) = 0` for every $`T` and $`\xhat(0\mid T) \rightarrow \xhat(0\mid\infty)` by {bpref "it:zlim"}[item 1], so $`U_2'(\xhat(0\mid\infty)-\ox_0) = 0` and $`(\xhat(0\mid\infty), \whatseq_\infty[0:T-1])` is feasible for $`\bbP_T`; hence $`V_T(\xhat(0\mid\infty), \whatseq_\infty[0:T-1]) \geq V_T^0`. The left side increases to $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty)` and the right to $`V_\infty^0`, so $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) \geq V_\infty^0`. Hence $`V_\infty(\xhat(0\mid\infty), \whatseq_\infty) = V_\infty^0`, establishing {bpref "it:Vlim"}[item 3], which completes the proof.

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

The infinite horizon cost function defined by $$`\begin{gather*}V_\infty(\chi(0), \omegaseq_\infty) \eqbyd \tfrac12\norm{\chi(0)-\ox_0}_{\Sigma_0^{\dagger}}^2 \\ \qquad + \tfrac12\sum_{j=0}^\infty \big(\norm{\omega(j)}_{Q^{-1}}^2 + \norm{\nu(j)}_{R^{-1}}^2\big) \\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}` satisfies $$`V_\infty(\xhat( 0\mid \infty), \whatseq_\infty) = V^0_\infty` where $`V^0_\infty \eqbyd \lim_{T\rightarrow \infty} V^0_T`.

_API docs:_ [`Estimation.GeneralSystem.prop_infhor_Vlim`](api/#doc/Estimation.GeneralSystem.prop_infhor_Vlim)

:::

:::proof "it:Vlim" (uses := "it:zlim, it:zlim:ctrl, lem:unibounded")
The paper proves Proposition 12 as a whole; its proof is under {bpref "it:zlim"}[Proposition 12, item 1].

:::
