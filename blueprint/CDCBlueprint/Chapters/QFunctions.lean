import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TvkfCdc2026.Headline

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "Modified Q-functions and stability" =>

:::group "qfun"
Modified Q-functions, the notions of stability, and how a modified Q-function gives stability.
:::

:::definition "def:Kinf" (lean := "LinearSystems.KinfFun") (parent := "qfun") (tags := "supporting")
*Class-$`\mc{K}_\infty` functions.*
_Supporting: not stated in the paper._

A function $`\mu : [0,\infty) \to [0,\infty)` is a $`\mc{K}_\infty`-function if it is continuous, strictly increasing, zero at zero and unbounded.

_API docs:_ [`LinearSystems.KinfFun`](api/#doc/LinearSystems.KinfFun)

:::

:::definition "def:modQ" (lean := "Estimation.GeneralSystem.IsModQ") (uses := "def:Kinf, def:PT:cost, def:PT:feasible, lem:exist") (parent := "qfun") (tags := "paper")
*Definition 7 (Modified $`Q`-function).*

A function $`Q(j~\mid~k)` is a modified $`Q`-function if there exist $`\mc{K}_\infty`-functions $`\mu_0,\mu_1, \mu_3` such that $$`\begin{align*}& \mathrel{\phantom{\leq}} Q(0 \mid k) \leq \mu_0(\norm{x(0)-\ox_0}) \tag{11} \\ \mu_1(\norm{x(j)-\xhat(j\mid k)}) &\leq Q(j \mid k) \tag{12} \\ Q(j+1\mid k) &\leq Q(j\mid k) - \mu_3(\norm{x(j)-\xhat(j\mid k)}) \tag{13}\end{align*}`

for all $`x(0)`, $`\ox_0`, and $`k\in\bbI_{\geq0}`, with $`0\leq j\leq k` in (12) and $`0\leq j\leq k-1` in (13).

_API docs:_ [`Estimation.GeneralSystem.IsModQ`](api/#doc/Estimation.GeneralSystem.IsModQ)

:::

:::proposition "prop:modQgas" (lean := "Estimation.GeneralSystem.isGAS_of_modQ_kinf") (uses := "def:C1, def:C2, def:GAS, def:Kinf, def:modQ") (parent := "qfun") (tags := "paper")
*Proposition 8 (Modified $`Q`-function and GAS).*

Suppose C1 and C2 hold. If the optimal linear time-varying state estimator admits a modified $`Q`-function for which the horizon limits $`Q(j\mid\infty)\eqbyd \lim_{k\tends\infty}Q(j\mid k)` exist for all $`j\ge0`, then it is GAS.

_API docs:_ [`Estimation.GeneralSystem.isGAS_of_modQ_kinf`](api/#doc/Estimation.GeneralSystem.isGAS_of_modQ_kinf)

:::

:::proof "prop:modQgas" (uses := "def:GAS:sigma, def:Mk, def:PT:cost, def:PT:feasible, def:PT:value, eq:quadbound, it:xTT, it:zlim, it:zlim:ctrl, lem:exist, lem:exist:unique, lem:semiPT")
_Proof (classical case)._

We can establish Uniform Global Stability, which is stronger than the local stability (Lyapunov stability) required in classical GAS. From repeated use of (13) we know that $`Q(j\mid k) \leq Q(0\mid k)` for all $`j\leq k, k \in \bbI_{\geq 0}`. Therefore, applying $`\mu_1^{-1}` to (12) and substituting (11), we have that $$`\begin{align*}\norm{x(j)-\xhat(j\mid k)} &\leq \mu_1^{-1}(Q(j\mid k)) \leq \mu_1^{-1}(Q(0\mid k)) \\ &\leq \mu_1^{-1}\circ \mu_0(\norm{x(0)-\ox_0})\end{align*}` for all $`j \leq k`, $`k \in \bbI_{\geq 0}`, $`x(0), \ox_0 \in \bbR^n`, meeting the definition of Uniform Global Stability, which implies local stability (McAllister and Rawlings, 2020, Remark 7).

To address convergence, we require the limits of the state estimation solutions as the horizon grows, established in Proposition 12 of Section VI under C1 and C2. The limit $`Q(j\mid\infty) \eqbyd \lim_{k\tends\infty}Q(j\mid k)` exists for all $`j\geq0` by hypothesis; by Proposition 12.{bpref "it:zlim"}[1] and the continuity of $`\mu_1`, $`\mu_3`, (12) and (13) are preserved in the limit. Proposition 12.{bpref "it:xTT"}[2] further gives $`\xhat(j\mid j) \tends \xhat(j\mid\infty)` as $`j\tends\infty`. With those facts in hand, we proceed as follows: (13) implies that $`Q(j\mid \infty)` is a nonincreasing sequence that is bounded below by zero, and therefore converges for all $`x(0), \ox_0 \in \bbR^n`. Rearranging (13) for $`k=\infty` gives $$`\norm{x(j)-\xhat(j\mid \infty)} \leq \mu_3^{-1}(Q(j \mid \infty) - Q(j+1\mid \infty))` for all $`j \geq 0`. Since $`Q(j\mid \infty) - Q(j+1\mid \infty)` converges to zero as $`j \tends \infty`, we have that $`\xhat(j\mid \infty) \tends x(j)` as $`j \tends \infty`, and therefore $`\xhat(j \mid j) \tends x(j)` as $`j \tends \infty`, and convergence has been established.

_Proof (KL version)._

We first establish that $`M(k)` is uniformly bounded for all $`k \geq 0`. Consider first the DRE (2) with index $`k = 0`. Since $`\Sigma(0) \geq 0` and $`R>0`, $`(C\Sigma(0)C' +R)^{-1}` is well defined and positive definite. We next note that $`\Sigma(0) - \Sigma(0)C'(C\Sigma(0)C' +R)^{-1}C\Sigma(0)` remains positive semidefinite because it is the variance of a state $`x` conditioned on a measurement $`Cx + v` where $`v` has variance $`R`. Multiplying from left and right by $`A` and $`A'` and adding the semidefinite $`GQG'` shows that $`\Sigma(1)` is also semidefinite. Iterating this argument gives $`\Sigma(k)` is well defined and positive semidefinite for all $`k \geq 0`. Therefore $`L(k)` in (6) is well defined, and therefore $`M(k)` in (8) is well defined for all $`k \geq 0`. Recall that $`\ehat(k) = M(k) \ehat(0)`. Since we have shown that $`\lim_{k\tends \infty} \ehat(k) = 0` for all $`\ehat(0)`, we can choose $`\ehat(0)` to be the unit vectors in $`\bbR^n`, $`\ehat(0) = \ehat_i`, for $`i =1, 2, \ldots, n` to conclude that each column of matrix $`M(k)` tends to zero and thus $`\lim_{k\tends \infty} M(k) = 0`. Therefore, choose an arbitrary $`\eps>0`, and we have an integer $`K(\eps)` such that $`\norm{M(j)} \leq \eps` for all $`j \geq K(\eps)`. To compute a uniform upper bound for $`M(k)`, note that $$`\begin{align*}\sup_{j \geq 0} \norm{M(j)} &= \max (\max_{0 \leq j \leq K-1} \norm{M(j)}, \sup_{j \geq K} \norm{M(j)})\\ &\leq \max(\norm{M(j^*)}, \eps) \bydeq \oM\end{align*}` where $`j^*` is some integer $`0 \leq j^* \leq K-1`. Since $`M(j^*)` and $`\eps` are some finite constants, $`\oM` is a finite uniform upper bound for $`\norm{M(k)}` for all $`k \geq 0`.

To establish GAS, define a function, $`\alpha(\cdot)` $$`\alpha(k) = \sup_{j \geq k} \norm{M(j)}` which exists for all $`k \geq 0` because $`\norm{M(j)}` is bounded above for all $`j \geq 0`, and converges to zero as $`k \tends \infty`. We have that $`\alpha(\cdot)` is an $`\mc{L}`-function because it is nonincreasing by construction and converges to zero. Then define the $`\mc{KL}`-function $`\beta(\cdot)` as the product of $`\mc{K}`- and $`\mc{L}`-functions, $`\beta(r,k) = r \alpha(k)`. We then have that for all $`\ehat(0) \in \bbR^n` and $`k \geq 0`, $`\norm{\ehat(k)} = \norm{M(k) \ehat(0)} \leq \norm{M(k)} \norm{\ehat(0)} \leq \alpha(k) \norm{\ehat(0)} = \beta(\norm{\ehat(0)}, k)` and the time-varying Kalman filter is GAS.

:::

:::definition "def:classicalGAS" (lean := "Estimation.GeneralSystem.IsClassicalGAS") (uses := "def:PT:cost, def:PT:feasible, lem:exist") (parent := "qfun") (tags := "paper")
*Definition 9 (GAS estimation (classical)).*

An estimator is GAS (classical) if

1. For every $`\eps>0`, there exists $`\delta>0` such that for all $`x(0)` and $`\ox_0` satisfying $`\norm{x(0) - \ox_0} \leq \delta` the following holds for all $`k \geq 0` $$`\norm{x(k)-\xhat(k)} \leq \eps`
2. For all $`x(0)` and $`\ox_0` $$`\lim_{k \tends \infty} \norm{x(k)-\xhat(k)} = 0`

_API docs:_ [`Estimation.GeneralSystem.IsClassicalGAS`](api/#doc/Estimation.GeneralSystem.IsClassicalGAS)

:::

:::definition "def:GAS" (lean := "Estimation.GeneralSystem.IsGASPT, Estimation.GeneralSystem.IsGAS") (uses := "def:PT:cost, def:PT:feasible, lem:exist") (parent := "qfun") (tags := "paper")
*Definition 10 (GAS estimation).*

An estimator is GAS if there exists a $`\mc{KL}`-function $`\beta(\cdot)` such that $$`\norm{x(k)-\xhat(k)} \leq \beta(\norm{x(0) - \ox_0}, k)` for all $`x(0), \ox_0 \in \bbR^n` and all $`k \geq 0`.

_API docs:_ [`Estimation.GeneralSystem.IsGASPT`](api/#doc/Estimation.GeneralSystem.IsGASPT), [`Estimation.GeneralSystem.IsGAS`](api/#doc/Estimation.GeneralSystem.IsGAS)

:::

:::definition "def:GAS:sigma" (lean := "Estimation.GeneralSystem.IsGASsigma") (uses := "def:PT:cost, def:PT:feasible, lem:exist") (parent := "qfun") (tags := "supporting")
*GAS, $`\sigma`-form.*
_Supporting: not stated in the paper._

An estimator is GAS in $`\sigma`-form if there is a sequence $`\sigma(k) \tends 0` with $`\norm{x(k)-\xhat(k)} \leq \sigma(k)\norm{x(0)-\ox_0}` for all $`x(0)`, $`\ox_0` and $`k \geq 0`. For a linear estimator this is equivalent to {bpref "def:GAS"}[Definition 10].

_API docs:_ [`Estimation.GeneralSystem.IsGASsigma`](api/#doc/Estimation.GeneralSystem.IsGASsigma)

:::

:::definition "def:GAS:kl" (lean := "Estimation.GeneralSystem.IsGASkl") (uses := "def:PT:cost, def:PT:feasible, lem:exist") (parent := "qfun") (tags := "supporting")
*GAS, KL form with a linear rate.*
_Supporting: not stated in the paper._

For a linear estimator, the $`\mc{KL}`-function of {bpref "def:GAS"}[Definition 10] can be taken as $`\beta(r,k) = \alpha(k)\,r` with $`\alpha` nonincreasing and $`\alpha(k) \tends 0`.

_API docs:_ [`Estimation.GeneralSystem.IsGASkl`](api/#doc/Estimation.GeneralSystem.IsGASkl)

:::

:::definition "def:GAS:kf" (lean := "Estimation.GeneralSystem.IsGASkf") (uses := "def:Mk") (parent := "qfun") (tags := "supporting")
*GAS of the Kalman filter.*
_Supporting: not stated in the paper._

The time-varying Kalman filter is GAS if there is a sequence $`\sigma(k) \tends 0` with $`\norm{M(k)\ehat(0)} \leq \sigma(k)\norm{\ehat(0)}` for all $`k \geq 0` and every initial estimate error $`\ehat(0) = x(0)-\ox_0`, where $`M(k)` is the error transition (8). The formalization also states {bpref "prop:tvkf"}[Proposition 1] in this form, through {bpref "lem:semiPT"}[Lemma 4].

_API docs:_ [`Estimation.GeneralSystem.IsGASkf`](api/#doc/Estimation.GeneralSystem.IsGASkf)

:::

:::proposition "prop:tvkfQuns" (lean := "Estimation.GeneralSystem.modQfun_isModQ") (uses := "def:C1, def:C2, def:Kinf, def:PT:cost, def:PT:feasible, def:PT:value, def:modQ, lem:exist") (parent := "qfun") (tags := "paper")
*Proposition 11.*

The time-varying Kalman filter admits a modified $`Q`-function if C1 and C2 hold. Moreover, the $`\mc{K}_\infty`-functions $`\mu_0(\cdot)`, $`\mu_1(\cdot)`, $`\mu_3(\cdot)` may be taken as quadratic functions.

_API docs:_ [`Estimation.GeneralSystem.modQfun_isModQ`](api/#doc/Estimation.GeneralSystem.modQfun_isModQ)

:::

:::proof "prop:tvkfQuns" (uses := "eq:iioss-bounds, eq:quadbound, eq:quadbound:lower, eq:rangebound, lem:unibounded")
Here we establish (11), (12), and (13).

To build the $`Q(j\mid k)` function with cost decrease rather than cost increase as in $`V_T^0`, define the partial costs $$`V^0(j \mid k) \eqbyd \ell_x(\xhat(0 \mid k) -\ox_0) + \sum_{i=0}^{j-1} \ell(\what(i \mid k), \vhat(i \mid k))` for $`j \leq k`, and flip the cost via $`Z(j\mid k) \eqbyd V_\infty^0 - V^0(j \mid k)`, where $`V_\infty^0` exists by {bpref "lem:unibounded"}[Lemma 6] under C2. With this definition we have the properties $$`\begin{align*}0 &\leq Z(j \mid k) \\ Z(j+1 \mid k) &= Z(j \mid k) - \ell(\what(j \mid k), \vhat(j \mid k))\end{align*}` Notice that $`Z(j\mid k)` does not have its usual upper bound since the system is not necessarily stabilizable. Next, by detectability (C1), there exists a quadratic IOSS-Lyapunov function $`V_\io(\tx)=\tfrac12\tx'P\tx`, with $`P\succ0` and $`a_1,a_2,a_3,c_1,c_2>0` satisfying {bpref "eq:iioss-bounds"}[(25)]–(26), and we can rescale $`V_\io` by any scalar $`\rho > 0` to rescale its constants. Under (9), the difference $`\tx(j) \eqbyd \xhat(j\mid k) - x(j)` satisfies (26) with $`\tw(j) = \what(j\mid k)` and $`\ty(j) = -\vhat(j\mid k)`. Defining $$`Q(j \mid k) \eqbyd Z(j \mid k) + V_\io(\xhat(j \mid k) - x(j))` gives $`Q` with these properties $$`\begin{align*}a_1\norm{x(j)-\xhat(j \mid k)}^2 & \leq Q(j \mid k) \\ Q(j+1\mid k) &\leq Q(j\mid k) - a_3\norm{x(j)-\xhat(j\mid k)}^2\end{align*}` where we have rescaled $`V_\io` if necessary so that $`0 < c_1 \leq \tfrac12 \ulambda(Q^{-1})` and $`0< c_2 \leq \tfrac12 \ulambda(R^{-1})`. Note that we have established the lower bound in (12), (13), and require only (11), the upper bound for $`Q(0 \mid k)`, to complete the proof.

Towards that end, we start with $$`\begin{align*}Q(0 \mid k) &\eqbyd V_\infty^0 - V^0(0 \mid k) + V_\io(\xhat(0\mid k)-x(0)) \\ &\leq c_v \norm{x(0) - \ox_0}^2 - \tfrac12\norm{\xhat(0 \mid k)-\ox_0}_{\Sigma_0^\dagger}^2 \\ &\qquad + \tfrac12\norm{\xhat(0\mid k)-x(0)}_{P}^2 \\ &\leq c_v \norm{x(0) - \ox_0}^2 - \tfrac12\norm{\xhat(0 \mid k)-\ox_0}_{\Sigma_0^\dagger}^2 \\ &\qquad + \olambda(P) \bigl(\norm{\xhat(0\mid k)- \ox_0}^2 + \norm{\ox_0 - x(0)}^2\bigr) \\ &= c_0 \norm{x(0) - \ox_0}^2 + \olambda(P) \norm{\xhat(0\mid k)- \ox_0}^2 \\ &\qquad - \tfrac12\norm{\xhat(0 \mid k)-\ox_0}_{\Sigma_0^\dagger}^2\end{align*}` where $`c_0 \eqbyd c_v + \olambda(P)`, which is positive since $`P \succ 0`, and we have used {bpref "lem:unibounded"}[Lemma 6], which requires C2, and {bpref "eq:quadbound"}[(22)] and the fact that $`\norm{a + b}^2 \leq 2 (\norm{a}^2 + \norm{b}^2)` for $`a, b \in \bbR^n`.

We would like to rescale the IOSS-Lyapunov function $`V_\io` again if necessary, by rescaling matrix $`P`, so that $`\olambda(P) \norm{\xhat(0\mid k)- \ox_0}^2 \leq \tfrac12\norm{\xhat(0 \mid k)-\ox_0}_{\Sigma_0^\dagger}^2`, but recall that $`\Sigma_0^\dagger` is only semidefinite so that is not possible for arbitrary vectors. Instead we again use the SVD of $`\Sigma_0` to express $`\xhat(0 \mid k)-\ox_0 = U_1 \alpha_1 + U_2 \alpha_2`, which gives $`\alpha_2 = 0` because of the constraint in $`\bbP_k`, so $`\xhat(0 \mid k) - \ox_0` lies in $`\mc{R}(\Sigma_0)`. Rescaling $`V_\io` if necessary so that $`2\olambda(P) \olambda(\Sigma_0) \leq 1` and applying {bpref "eq:rangebound"}[(23)] gives $$`\olambda(P) \norm{\xhat(0\mid k)- \ox_0}^2 - \tfrac12\norm{\xhat(0 \mid k)-\ox_0}_{\Sigma_0^\dagger}^2 \leq 0` for all feasible $`\xhat(0 \mid k)` in $`\bbP_k`. Using this fact in the previous inequality for $`Q(0 \mid k)` gives $$`Q(0 \mid k) \leq c_0 \norm{x(0) - \ox_0}^2` verifying (11). We have therefore established (11), the lower bound in (12), and (13). Notice that we have produced quadratic $`\mc{K}_\infty`-functions verifying the final claim in the proposition.

:::
