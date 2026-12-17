import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TvkfCdc2026.Headline

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "The estimation problem and its value function" =>

:::group "opt"
The optimization problem the time-varying Kalman filter solves, and its value function.
:::

:::definition "def:PT:cost" (lean := "Estimation.GeneralSystem.cost") (parent := "opt") (tags := "paper")
*The cost of $`\bbP_T`.*
_From {bpref "lem:semiPT"}[Lemma 4]._

$$`\begin{gather*}\min_{\chi(0), \omegaseq_T} V_T \eqbyd \ell_x(\chi(0)-\ox_0) + \sum_{k=0}^{T-1} \ell(\omega(k),\nu(k))\\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}`

_API docs:_ [`Estimation.GeneralSystem.cost`](api/#doc/Estimation.GeneralSystem.cost)

:::

:::definition "def:PT:feasible" (lean := "Estimation.GeneralSystem.Feasible") (parent := "opt") (tags := "paper")
*The constraint of $`\bbP_T`.*
_From {bpref "lem:semiPT"}[Lemma 4]._

$$`\begin{gather*}\min_{\chi(0), \omegaseq_T} V_T \eqbyd \ell_x(\chi(0)-\ox_0) + \sum_{k=0}^{T-1} \ell(\omega(k),\nu(k))\\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}`

_API docs:_ [`Estimation.GeneralSystem.Feasible`](api/#doc/Estimation.GeneralSystem.Feasible)

:::

:::definition "def:PT:value" (lean := "Estimation.GeneralSystem.value") (uses := "def:PT:cost, def:PT:feasible, lem:exist") (parent := "opt") (tags := "paper")
*The optimal value $`V_T^0`.*
_From {bpref "lem:semiPT"}[Lemma 4]._

$$`\begin{gather*}\min_{\chi(0), \omegaseq_T} V_T \eqbyd \ell_x(\chi(0)-\ox_0) + \sum_{k=0}^{T-1} \ell(\omega(k),\nu(k))\\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}`

_API docs:_ [`Estimation.GeneralSystem.value`](api/#doc/Estimation.GeneralSystem.value)

:::

:::lemma_ "lem:semiPT" (lean := "Estimation.GeneralSystem.optTerm_eq_kfErrTrans_mulVec") (uses := "def:Mk, def:PT:cost, def:PT:feasible, lem:exist") (parent := "opt") (tags := "paper")
*Lemma 4 (Semidefinite initial variance).*

The time-varying Kalman filter with semidefinite initial variance $`\Sigma_0 \geq 0` has a one-to-one correspondence with the optimization problem $`\bbP_T` defined as $$`\begin{gather*}\min_{\chi(0), \omegaseq_T} V_T \eqbyd \ell_x(\chi(0)-\ox_0) + \sum_{k=0}^{T-1} \ell(\omega(k),\nu(k))\\ \text{subject to~} \chi^+ = A \chi + G \omega, \quad y = C\chi + \nu,\\ U_2'(\chi(0)-\ox_0) = 0\end{gather*}`

_API docs:_ [`Estimation.GeneralSystem.optTerm_eq_kfErrTrans_mulVec`](api/#doc/Estimation.GeneralSystem.optTerm_eq_kfErrTrans_mulVec)

:::

:::proof "lem:semiPT" (uses := "def:PT:value, lem:arrival")
_The paper states this without proof._

The paper cites Rawlings et al. (2020) for this correspondence. The formalization proves it with the arrival-cost recursion, {bpref "lem:arrival"}[]: the least cost of $`\bbP_T` with the terminal state fixed at $`\xi` is $`V_T^0 + \tfrac12 z'\Sigma(T)z` for $`\xi = \xhat(T) + \Sigma(T)z`, so the optimal terminal estimate is $`\xhat(T)`, the estimate of the time-varying Kalman filter.

:::

:::lemma_ "lem:arrival" (lean := "Estimation.GeneralSystem.isLeast_arrivalCosts") (uses := "def:PT:cost, def:PT:feasible") (parent := "opt") (tags := "supporting")
*Arrival-cost recursion.*
_Supporting: not stated in the paper._

Fix a horizon $`T` and add to $`\bbP_T` the terminal constraint $`\chi(T) = \xi`. The problem is feasible exactly when $`\xi = \xhat(T) + \Sigma(T) z` for some $`z`, where $`\xhat(T)` and $`\Sigma(T)` are the estimate and variance of the time-varying Kalman filter, and its optimal value is then $`V_T^0 + \tfrac12 z'\Sigma(T) z`.

_API docs:_ [`Estimation.GeneralSystem.isLeast_arrivalCosts`](api/#doc/Estimation.GeneralSystem.isLeast_arrivalCosts)

:::

:::proof "lem:arrival"
By induction on $`T`. The cost at horizon $`T+1` with $`\chi(T+1) = \xi` is the least cost at horizon $`T` with $`\chi(T) = \eta`, plus one stage, minimized over $`\eta` and $`\omega(T)` with $`A\eta + G\omega(T) = \xi`. Completing the square in the measurement update and in the propagation gives the filter's update of the estimate and the Riccati recursion for the variance.

:::

:::lemma_ "lem:exist" (lean := "Estimation.GeneralSystem.exists_isMinOn_cost") (uses := "def:PT:cost, def:PT:feasible") (parent := "opt") (tags := "paper")
*Lemma 5 (Existence and Uniqueness of Solution to $`\bbP_T`).*

The optimal value $`V_T^0` of $`\bbP_T` exists and its minimizer is unique for all $`A,G,C` and $`Q>0`, $`R>0`, $`\Sigma_0\geq0`.

_API docs:_ [`Estimation.GeneralSystem.exists_isMinOn_cost`](api/#doc/Estimation.GeneralSystem.exists_isMinOn_cost)

:::

:::proof "lem:exist"
Note that the cost function $`V_T(\chi(0), \omegaseq_T)` is a continuous function of its arguments. Given $`Q>0`, $`V_T` is radially unbounded in the $`\omegaseq_T` argument. Since $`\Sigma_0^\dagger` is only semidefinite, consider the variable transformation $`\alpha = U' (\chi(0)-\ox_0)`, partitioned conformably with $`U = [\,U_1\ U_2\,]` as $`\alpha = (\alpha_1,\alpha_2)`, which gives $$`\norm{\chi(0)-\ox_0}^2_{\Sigma_0^\dagger} = \norm{\alpha_1}^2_{\tSigma_0^{-1}}` and the constraint in $`\bbP_T` gives $`\alpha_2 = 0`. We then have that $`V_T` is radially unbounded in its free variable, $`\alpha_1`, since $`\tSigma_0 >0`, and $`\alpha_2=0`. So $`V_T` can be considered a continuous function of $`(\alpha_1, \omegaseq_T)`, and is radially unbounded in this argument, so the solution to $`\bbP_T` exists for all $`T \geq 0`. Moreover, in the variables $`(\alpha_1,\omegaseq_T)` the cost is a quadratic function whose second-degree terms include $`\norm{\alpha_1}^2_{\tSigma_0^{-1}}` and $`\sum_j\norm{\omega(j)}^2_{Q^{-1}}` with $`\tSigma_0>0` and $`Q>0`, while the output terms contribute nonnegative second-degree terms since each residual is affine in $`(\alpha_1,\omegaseq_T)`; hence $`V_T` is strictly convex and the minimizer is unique.

:::

:::lemma_ "lem:exist:unique" (lean := "Estimation.GeneralSystem.eq_opt_of_cost_eq_value") (uses := "def:PT:cost, def:PT:feasible, def:PT:value, lem:exist") (parent := "opt") (tags := "paper")
*Uniqueness of the solution to $`\bbP_T`.*
_From {bpref "lem:exist"}[Lemma 5]._

The optimal value $`V_T^0` of $`\bbP_T` exists and its minimizer is unique for all $`A,G,C` and $`Q>0`, $`R>0`, $`\Sigma_0\geq0`.

_API docs:_ [`Estimation.GeneralSystem.eq_opt_of_cost_eq_value`](api/#doc/Estimation.GeneralSystem.eq_opt_of_cost_eq_value)

:::

:::proof "lem:exist:unique" (uses := "eq:quadmin, eq:quadmin:expand")
See the proof of {bpref "lem:exist"}[Lemma 5].

:::

:::definition "def:Mk" (lean := "Estimation.GeneralSystem.kfErrTrans") (parent := "opt") (tags := "paper")
*Equation (8) (The filter error transition $`M(k)`).*

$$`\begin{align*}\ehat(k) &= M(k) \ehat(0) \tag{7}\\ M(k) &= \big(A-L(k-1)C\big) \cdots \big(A-L(0)C\big),\, M(0) = I_n \tag{8}\end{align*}`

_API docs:_ [`Estimation.GeneralSystem.kfErrTrans`](api/#doc/Estimation.GeneralSystem.kfErrTrans)

:::

:::lemma_ "lem:unibounded" (lean := "Estimation.GeneralSystem.exists_value_bound_C2") (uses := "def:C2, def:PT:value") (parent := "opt") (tags := "paper")
*Lemma 6 (Uniformly bounded value function and convergence).*

Given C2 and nominal measurements, the solution of $`\bbP_T` exists and its optimal value is uniformly bounded above for all $`T \geq 0`, i.e., there exists $`c_v \geq 0` such that the following holds for all $`x(0), \ox_0 \in \bbR^n` and $`T \geq 0` $$`V_T^0 \leq c_v \norm{x(0) - \ox_0}^2` The sequence $`\big(V_T^0\big)_{T \geq 0}` converges, $`V_\infty^0` exists, and $$`\lim_{T \rightarrow \infty} \ell(\what(T \mid T+1), \vhat(T \mid T+1)) = 0 \tag{10}`

_API docs:_ [`Estimation.GeneralSystem.exists_value_bound_C2`](api/#doc/Estimation.GeneralSystem.exists_value_bound_C2)

:::

:::proof "lem:unibounded" (uses := "def:PT:cost, def:PT:feasible, def:isSchurStable, def:isStabilizable, eq:cc, eq:quadbound, lem:exist")
For $`\Sigma_0 > 0`, a uniform upper bound for $`V^0_T` for all $`T\geq 0` is immediate using the feasible decision variables $`\chi(0) = x(0), \omegaseq_T = 0`, yielding $`V_T^0 \leq \tfrac12\norm{x(0)-\ox_0}_{\Sigma_0^{-1}}^2`. Using {bpref "eq:quadbound"}[(22)] of Section VI then gives $`V_T^0 \leq c_v \norm{x(0)-\ox_0}^2` with $`c_v = \tfrac12\olambda(\Sigma_0^{-1})`.

So the first issue is to extend this easy upper bound to handle the semidefinite case $`\Sigma_0 \geq 0` under condition C2. To do that we require extensive use of properties of linear systems, so we defer that part of the proof to Section VI.

To establish convergence, note that the optimal solution of the estimation problem at $`T+1` gives feasible, but possibly suboptimal, decision variables at $`T`, so we have the inequality $$`V_T^0 \leq V_{T+1}^0 - \ell(\what(T \mid T+1), \vhat(T \mid T+1))` Therefore the sequence $`\big(V_T^0\big)_{T \geq 0}` is nondecreasing and bounded above, and hence converges, so $`V_\infty^0` exists. Rearranging the inequality gives $$`\ell(\what(T \mid T+1), \vhat(T \mid T+1)) \leq V_{T+1}^0 - V_T^0` and the convergence of sequence $`(V_T^0)` implies that the right-hand side converges to zero. Since $`\ell(\cdot) \geq 0`, so does the left-hand side, and the result is proven.

Here we finish the deferred proof of {bpref "lem:unibounded"}[Lemma 6] by finding a uniform upper bound for $`V_T^0` with $`\Sigma_0 \geq 0` under assumption C2. Assume without loss of generality that the unstabilizable system is partitioned into stabilizability canonical form as in (3).

First we establish that all $`\chi_2(0) \in \bbR^{n_2}` are feasible for problem $`\bbP_T`. Recall that the columns of $`U_2` are a basis for the null space of $`\Sigma_0` from the SVD in (4). Partition $`U_2` and $`\ox_0` conformably with (3) as $`U_2 = [\,U_{12}'\ U_{22}'\,]',\, \ox_0=(\ox_{10}, \ox_{20})` and define $$`E_2 \eqbyd \begin{bmatrix} 0 \\ I_{n_2} \end{bmatrix}` whose columns are a basis for the unstable, uncontrollable modes of $`(A,G)` in the coordinates of (3). Let $`\xi \in \bbR^n` belong to the intersection of these two subspaces, so that $`\xi=U_2 \alpha = E_2 \beta`, or $$`0 = \begin{bmatrix} U_2 & E_2 \end{bmatrix} \begin{bmatrix} \alpha \\ -\beta \end{bmatrix} = \begin{bmatrix} U_{12} & 0 \\ U_{22} & I \end{bmatrix} \begin{bmatrix} \alpha \\ -\beta \end{bmatrix}.` Under C2, $`\xi=0` is the only element of the intersection, which requires $`\alpha=0, \beta=0` as the only solution, and hence the columns of $`\begin{bmatrix} U_2 & E_2 \end{bmatrix}` are linearly independent. Given the $`0` and $`I` blocks in $`E_2`, these columns are linearly independent if and only if the columns of $`U_{12}` are linearly independent. The constraint on the initial condition in $`\bbP_T` is $`U_2'(\chi(0)-\ox_0) =0`, or in partitioned form $$`\begin{bmatrix} U_{12}' & U_{22}' \end{bmatrix} \begin{bmatrix} \chi_1(0) - \ox_{10} \\ \chi_2(0) - \ox_{20} \end{bmatrix} = 0` or $$`U_{12}' (\chi_1(0) - \ox_{10}) = -U_{22}' (\chi_2(0) - \ox_{20} )` Since $`U_{12}` has linearly independent columns, $`U_{12}'` has linearly independent rows, and this constraint has a solution $`\chi_1(0)` for all $`\chi_2(0) \in \bbR^{n_2}` and $`\ox_0 \in \bbR^n`. Therefore all $`\chi_2(0)` are feasible in $`\bbP_T`.

In particular $`\chi_2(0) = x_2(0)` is feasible in $`\bbP_T`, and we choose $`\chi_1(0) = \ox_{10} - (U_{12}')^\dagger U_{22}'(x_2(0)-\ox_{20})`, which satisfies the constraint. Defining the candidate error $`e \eqbyd x - \chi` gives the candidate error system $`e^+ = Ae - G \omega`, $`\nu = Ce`. Since $`e_2(0)= x_2(0)-\chi_2(0) = 0`, we have $`e_2(j) = 0`, all $`0 \leq j \leq T-1`, which gives the remaining system $$`e_1^+ = A_1 e_1 - G_1 \omega \qquad \nu = C_1 e_1` with $`e_1(0) = x_1(0) - \chi_1(0)`. With $`\chi_1(0)` specified, the optimization over $`\omega` in problem $`\bbP_T` becomes a linear-quadratic problem for the system $`(A_1, G_1)` with state weight $`C_1'R^{-1}C_1 \geq 0` and input weight $`Q^{-1} > 0`. Since $`(A_1,G_1)` is stabilizable, the bound {bpref "eq:cc"}[(24)] applies. Problem $`\bbP_T` sums only $`T` stages, but its stage costs are nonnegative, so the optimal $`T`-stage $`\omega` cost is bounded above by the first $`T` stage costs of the stabilizing feedback of {bpref "eq:cc"}[(24)], and therefore by that feedback's infinite horizon cost, for every $`T \geq 0`. Applying the bound in {bpref "eq:cc"}[(24)],

$$`\begin{align*}V_{R,\infty}^0 &\leq c_c \norm{e_1(0)}^2 \\ &\qquad= c_c \norm{x_1(0) - \ox_{10} + (U_{12}')^\dagger U_{22}'(x_2(0)-\ox_{20})}^2 \\ &\qquad= c_c \norm{ \begin{bmatrix} I & (U_{12}')^\dagger U_{22}'\end{bmatrix} (x(0) - \ox_0) }^2 \\ &\qquad\leq c_d \norm{x(0) - \ox_0}^ 2\end{align*}` with $`c_d = c_c \norm{ \begin{bmatrix} I & (U_{12}')^\dagger U_{22}'\end{bmatrix} }^2`. The cost of the initial stage is zero if $`\Sigma_0=0`; otherwise, $`\tSigma_0 > 0` and the cost of the initial stage has an upper bound $$`\begin{align*}\ell_x(\chi(0) - \ox_0) &= \frac{1}{2}\norm{ \begin{bmatrix} -(U_{12}')^\dagger U_{22}'(x_2(0)-\ox_{20}) \\ x_2(0) -\ox_{20} \end{bmatrix} }_{\Sigma_0^\dagger}^2 \\ &\leq \frac{1}{2\ulambda(\tSigma_0)} \norm{ \begin{bmatrix} -(U_{12}')^\dagger U_{22}'\\ I \end{bmatrix}}^2 \norm{x_2(0) -\ox_{20}}^2\\ &\leq c_e \norm{x_2(0) -\ox_{20}}^2\end{align*}` with $`c_e = \frac{1}{2\ulambda(\tSigma_0)} \norm{ \begin{bmatrix} -(U_{12}')^\dagger U_{22}' \\ I \end{bmatrix}}^2`, and $`c_e \eqbyd 0` if $`\Sigma_0 = 0`.

Adding these two costs gives the uniform upper bound for $`\bbP_T` $$`V_T^0 \leq c_v \norm{x(0) - \ox_0}^2 \qquad c_v \eqbyd c_d + c_e` which holds for all $`T \geq 0`.

:::

:::lemma_ "lem:unibounded:conv" (lean := "Estimation.GeneralSystem.tendsto_value") (uses := "def:C2, def:PT:value") (parent := "opt") (tags := "paper")
*Convergence of the value function.*
_From {bpref "lem:unibounded"}[Lemma 6]._

The sequence $`\big(V_T^0\big)_{T \geq 0}` converges, $`V_\infty^0` exists

_API docs:_ [`Estimation.GeneralSystem.tendsto_value`](api/#doc/Estimation.GeneralSystem.tendsto_value)

:::

:::proof "lem:unibounded:conv" (uses := "def:PT:cost, def:PT:feasible, lem:exist, lem:unibounded")
See the proof of {bpref "lem:unibounded"}[Lemma 6].

:::

:::lemma_ "eq:ellT" (lean := "Estimation.GeneralSystem.tendsto_lastStage") (uses := "def:C2, def:PT:cost, def:PT:feasible, lem:exist") (parent := "opt") (tags := "paper")
*The last stage cost vanishes.*
_From {bpref "lem:unibounded"}[Lemma 6]._

$$`\lim_{T \rightarrow \infty} \ell(\what(T \mid T+1), \vhat(T \mid T+1)) = 0 \tag{10}`

_API docs:_ [`Estimation.GeneralSystem.tendsto_lastStage`](api/#doc/Estimation.GeneralSystem.tendsto_lastStage)

:::

:::proof "eq:ellT" (uses := "def:PT:value, lem:unibounded:conv")
See the proof of {bpref "lem:unibounded"}[Lemma 6].

:::
