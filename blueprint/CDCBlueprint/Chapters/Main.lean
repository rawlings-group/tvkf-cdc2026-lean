import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros
import TVKF.Headline

open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "The setting and the main result" =>

:::group "main"
The system, the two conditions on it, and the main result.
:::

:::definition "def:C1" (lean := "Estimation.GeneralSystem.IsDetectable") (uses := "def:isDetectable") (parent := "main") (tags := "paper")
*Condition C1.*

$`(A,C)` is detectable.

:::

:::definition "def:C2" (lean := "Estimation.GeneralSystem.PriorKerDisjointUUC") (parent := "main") (tags := "paper")
*Condition C2.*

The intersection of the null space of $`\Sigma_0` and the unstable, uncontrollable subspace of $`(A,G)` is zero.

:::

:::proposition "prop:tvkf" (lean := "Estimation.GeneralSystem.prop_tvkf") (uses := "def:C1, def:C2, def:GAS:kf") (parent := "main") (tags := "paper")
*Proposition 1 (Time-varying estimator stability).*

The time-varying linear optimal estimator is asymptotically stable if and only if C1 and C2 hold.

:::

:::proof "prop:tvkf" (uses := "def:GAS, def:GAS:sigma, def:Kinf, def:Mk, def:PT:cost, def:PT:feasible, def:PT:value, def:isDetectable, def:isSchurStable, def:modQ, eq:gramian, eq:quadbound, eq:quadbound:lower, eq:rangebound, fact:detect-inj, it:zlim, it:zlim:ctrl, lem:exist, lem:exist:unique, lem:semiPT, prop:modQgas, prop:tvkfQuns, thm:schur-pow-decay")
Taken together {bpref "prop:modQgas"}[Proposition 8] and {bpref "prop:tvkfQuns"}[Proposition 11] establish that the time-varying linear estimator is asymptotically stable if C1 and C2 hold, establishing their sufficiency. The hypotheses of {bpref "prop:modQgas"}[Proposition 8] hold for the $`Q`-function constructed in the proof of {bpref "prop:tvkfQuns"}[Proposition 11] in Section VI: for each $`j`, $`Q(j\mid k)` is a continuous function of $`\xhat(0\mid k), \what(0\mid k), \ldots, \what(j-1\mid k)`, which converge as $`k\tends\infty` by Proposition 12.{bpref "it:zlim"}[1], so the horizon limits $`Q(j\mid\infty)` exist. To establish necessity of C1, note that (Allan et al., 2021, Proposition 2.6) establishes that detectability (C1) is necessary for asymptotic stability, even for general nonlinear systems, subsuming the linear case considered here.

Next we show that not C2 also implies that the time-varying Kalman filter is not asymptotically stable. Consider an unstabilizable system partitioned into orthogonal stabilizability canonical form as in (3). Not C2 implies there exists a witness $`\xi = (0,\xi_2)`, $`\xi_2 \neq 0` lying in the intersection between the null space of $`\Sigma_0` and the unstable, uncontrollable subspace of $`(A,G)`. Choose $`x(0)=0` and $`\ox_0=-\xi`, so the prior error $`x(0)-\ox_0` is the witness itself. Note also that C1 and not C2 force $`C\neq0`. Failure of C2 implies $`n_2\ge1`, while $`C=0` would make every mode of the nonempty block $`A_2` unobservable. Since the eigenvalues of $`A_2` lie on or outside the unit circle, this contradicts C1. For the considered nominal case, the choice $`x(0)=0` gives $`x(k)=0` and $`y(k)=0` for all $`k`, so the estimate error is $`x(k)-\xhat(k)=-\xhat(k)` and the residuals of $`\mathbb{P}_T` are $`\vhat(k\mid T)=-C\xhat(k\mid T)`. The estimator is asymptotically stable only if $`\xhat(k)\rightarrow0`. We show that the pinned component forces $`V_T^0` to grow at least linearly, while $`V_T^0` is bounded above by the cumulative squared estimate. It follows that $`\xhat(k)` has nonvanishing average energy.

First, we show that at every horizon $`T`, the unstabilizable component of the optimizer's initial estimate $`\xhat_2(0\mid T)` remains bounded below in norm by the witness $`\xi`. The constraint of $`\mathbb{P}_T` gives $`U_2'(\xhat(0\mid T)-\ox_0)=0` for all $`T\geq0`, so the prior deviation $`\xhat(0\mid T)-\ox_0` lies in the range of $`\Sigma_0`. Since $`\xi` lies in the null space of $`\Sigma_0`, i.e. in the range of $`U_2`, it is orthogonal to that deviation, and $`\langle \xi,\xhat(0\mid T)\rangle=-\|\xi\|^2`. Only the second block participates because $`\xi` has no stabilizable component, and Cauchy–Schwarz gives

$$`\|\xhat_2(0\mid T)\| \geq \|\xi\| \tag{14}`

for all $`T\geq0`. Thus the constraint does not fix $`\xhat_2(0\mid T)`, but it prevents the optimizer from removing its component along the witness.

Next, we show that the pinned component forces $`V_T^0` to grow linearly. Since C1 holds, let $`V_\io(\tx)=\tfrac12\tx'P\tx`, $`P\succ0`, and $`a_1,a_2,a_3,c_1,c_2>0` be as in {bpref "eq:iioss-bounds"}[(25)]–(26). Applying (26) along the optimal trajectory of $`\mathbb{P}_T`, with $`\tx=\xhat(k\mid T)`, $`\tw=\what(k\mid T)`, and $`\ty=C\xhat(k\mid T)= -\vhat(k\mid T)`, summing over $`k=0,\ldots,T-1`, and discarding $`V_\io(\xhat(T\mid T))\ge0` gives

$$`\begin{aligned} a_3\sum_{k=0}^{T-1}\|\xhat(k\mid T)\|^2 &\leq V_\io(\xhat(0\mid T))\\ &\phantom{\leq} +\sum_{k=0}^{T-1}c_1\|\what(k\mid T)\|^2 +c_2\|\vhat(k\mid T)\|^2 \end{aligned} \tag{15}`

The right-hand side of (15) contains exactly the initial-error, process-residual, and output-residual terms penalized in $`\mathbb{P}_T`, but in Euclidean rather than weighted norms. Since $`\ox_0=-\xi`, {bpref "eq:quadbound"}[(22)] with $`\|x+y\|^2\leq2(\|x\|^2+\|y\|^2)` gives $`V_\io(\xhat(0\mid T)) \leq \overline{\lambda}(P) \bigl(\|\xi\|^2+\|\xhat(0\mid T)-\ox_0\|^2\bigr)`, {bpref "eq:rangebound"}[(23)] converts $`\|\xhat(0\mid T)-\ox_0\|^2 \leq \overline{\lambda}(\Sigma_0) \|\xhat(0\mid T)-\ox_0\|_{\Sigma_0^\dagger}^2`, and {bpref "eq:quadbound"}[(22)] converts $`\|\what\|^2 \leq \|\what\|_{Q^{-1}}^2/\ulambda(Q^{-1})` and likewise for $`\vhat` with $`R^{-1}`. Hence the right-hand side of (15) is bounded by the optimal cost:

$$`\begin{aligned} V_\io(\xhat(0\mid T)) &+ \sum_{k=0}^{T-1}c_1\|\what(k\mid T)\|^2 +c_2\|\vhat(k\mid T)\|^2 \\ &\leq \overline{\lambda}(P)\|\xi\|^2 + 2c_\ell V_T^0 \end{aligned} \tag{16}`

where $$`c_\ell \eqbyd \max\left\{ \overline{\lambda}(P)\overline{\lambda}(\Sigma_0),\; \frac{c_1}{\ulambda(Q^{-1})},\; \frac{c_2}{\ulambda(R^{-1})} \right\} >0`

On the left of (15), each term is at least as large as the contribution of the unstabilizable block, which evolves autonomously as $`\xhat_2(k+1\mid T)=A_2\xhat_2(k\mid T)` so $`\xhat_2(k\mid T)=A_2^k\xhat_2(0\mid T)`. Every eigenvalue of $`A_2` has modulus at least one, so applying {bpref "eq:gramian"}[(30)] with $`B=A_2` and using (14) gives

$$`\begin{aligned} \sum_{k=0}^{T-1}\|\xhat(k\mid T)\|^2 &\geq \sum_{k=0}^{T-1} \|A_2^{\,k}\xhat_2(0\mid T)\|^2 \\ &\geq c_B T\|\xhat_2(0\mid T)\|^2 \geq c_B T\|\xi\|^2 \end{aligned} \tag{17}`

for $`T\geq1`. Chaining (17) and (16) through (15) gives $`a_3c_BT\|\xi\|^2 \leq \overline{\lambda}(P)\|\xi\|^2+2c_\ell V_T^0`, and dividing by $`T` and the positive denominator,

$$`\liminf_{T\to\infty}\frac{V_T^0}{T} \geq c_g, \qquad c_g \eqbyd \frac{a_3c_B\|\xi\|^2}{2c_\ell} >0 \tag{18}`

Now we upper bound $`V_T^0` with the cumulative squared estimate. Note that at $`T=0` the estimator has no stages and $`\xhat(0\mid0)=\ox_0` is feasible at zero cost, so $`V_0^0=0`. The optimal solution at horizon $`T`, extended by the single stage $`\omega(T)=0`, is feasible at horizon $`T+1`: the constraint and the first $`T` stages are unchanged and the cost increases by the one new stage $`\ell(0,\vhat(T\mid T))`. Since $`\xhat(T)=\xhat(T\mid T)`, that residual is $`-C\xhat(T)`, so by optimality of $`V_{T+1}^0` and {bpref "eq:quadbound"}[(22)], $`V_{T+1}^0 \leq V_T^0+ (1/2)\|C\xhat(T)\|_{R^{-1}}^2 \leq V_T^0+c_y\|\xhat(T)\|^2` with $`c_y\eqbyd\|C\|^2/(2\ulambda(R))>0`, and summing from $`V_0^0=0` gives

$$`V_T^0 \leq c_y\sum_{k=0}^{T-1}\|\xhat(k)\|^2 \tag{19}`

Combining (18) and (19) gives

$$`\liminf_{T\to\infty} \frac{1}{T} \sum_{k=0}^{T-1}\|\xhat(k)\|^2 \geq \frac{c_g}{c_y} \tag{20}`

i.e., the running average of $`\|\xhat(k)\|^2` is bounded away from zero. By Cesàro convergence, $`\|\xhat(k)\|^2\rightarrow0 \Rightarrow (1/T)\sum_{k=0}^{T-1}\|\xhat(k)\|^2\rightarrow0`. However, (20) gives $`(1/T)\sum_{k=0}^{T-1}\|\xhat(k)\|^2\not\rightarrow0`, hence $`\xhat(k)\not\rightarrow0`. Since $`x(k)=0`, the estimate error $`x(k)-\xhat(k)` does not converge to zero, and C2 is therefore also necessary for asymptotic stability, and we have established {bpref "prop:tvkf"}[Proposition 1].

:::

:::proposition "prop:tvkf:kl" (lean := "Estimation.GeneralSystem.prop_tvkf_kl") (uses := "def:C1, def:C2, def:Mk") (parent := "main") (tags := "paper")
*Time-varying estimator stability, KL form.*
_From {bpref "prop:tvkf"}[Proposition 1]._

The time-varying linear optimal estimator is asymptotically stable if and only if C1 and C2 hold.

:::

:::proof "prop:tvkf:kl" (uses := "def:GAS, def:GAS:kf, def:GAS:kl, def:GAS:sigma, def:Kinf, def:PT:cost, def:PT:feasible, def:PT:value, def:isDetectable, def:isSchurStable, def:modQ, eq:gramian, eq:quadbound, eq:quadbound:lower, eq:rangebound, fact:detect-inj, it:zlim, it:zlim:ctrl, lem:exist, lem:exist:unique, lem:semiPT, prop:modQgas, prop:tvkf, prop:tvkfQuns, thm:schur-pow-decay")
See the proof of {bpref "prop:tvkf"}[Proposition 1].

:::
