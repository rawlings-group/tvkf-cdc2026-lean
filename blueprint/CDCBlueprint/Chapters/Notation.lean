import Verso
import VersoManual
import VersoBlueprint
import CDCBlueprint.Macros


open Verso.Genre
open Verso.Genre.Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Notation" =>

The paper's symbols and the Lean names that stand for them.

:::table +header
*
  * Symbol
  * Meaning
  * Lean
*
  * $`A,\ G,\ C`
  * the system matrices, fields of the structure that holds the system
  * `Estimation.GeneralSystem`
*
  * $`\Sigma_0 \geq 0`
  * the initial variance, positive semidefinite
  * `Matrix.PosSemidef`
*
  * $`Q^{-1},\ R^{-1}`
  * the noise penalties, positive definite (fields Qi and Ri)
  * `Estimation.GeneralSystem.Qi`
*
  * $`\Sigma(k)`
  * the variance of the time-varying Kalman filter
  * `Estimation.GeneralSystem.dre`
*
  * $`L(k)`
  * the estimator gain
  * `Estimation.GeneralSystem.kfGain`
*
  * $`M(k)`
  * the estimate error transition
  * `Estimation.GeneralSystem.kfErrTrans`
*
  * $`V_T`
  * the cost of the estimation problem
  * `Estimation.GeneralSystem.cost`
*
  * $`V_T^0`
  * its optimal value
  * `Estimation.GeneralSystem.value`
*
  * $`\norm{x}`
  * the Euclidean norm
  * `Matrix.norm₂`
*
  * $`\olambda(P),\ \ulambda(P)`
  * the largest and smallest eigenvalues (eigMax and eigMin)
  * `Matrix.eigMax`
*
  * $`P^\dagger`
  * the pseudoinverse
  * `Matrix.symmPinv`
*
  * $`\mc{K}_\infty`
  * class-K-infinity functions
  * `LinearSystems.KinfFun`
:::
