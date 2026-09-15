import TVKF.LinearSystems.Schur
import Architect

/-!
# Detectability and stabilizability

`(A, C)` is *detectable* when every eigenvector of `A` attached to an
eigenvalue on or outside the unit circle is seen by the output map `C`;
`(A, B)` is *stabilizable* when the transposed pair `(Aᵀ, Bᵀ)` is detectable.
These are the Hautus-style definitions, phrased directly in terms of
eigenpairs, matching the "unstable modes" reading of the estimation
papers (condition C1 and, dually, the stabilizability of the `(A₁, G₁)`
block).

Main results:

* `LinearSystems.IsDetectable`, `LinearSystems.IsStabilizable` — definitions.
* the classical implications (observability ⇒ detectability,
  controllability ⇒ stabilizability), the Hautus tests, and detectability
  of a Schur-stable matrix are in `LinearSystems.DetectabilityHautus`.

The `mem_spectrum_of_mulVec_eq_smul` helper bridges eigenpairs of a matrix to
membership in `spectrum ℂ`, which several later files also use.
-/

namespace LinearSystems

open Matrix

variable {n m p : ℕ}

section GeneralIndex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- An eigenpair of a complex matrix puts the eigenvalue in `spectrum ℂ`. -/
lemma mem_spectrum_of_mulVec_eq_smul {A : Matrix ι ι ℂ} {μ : ℂ}
    {v : ι → ℂ} (hv : v ≠ 0) (h : A *ᵥ v = μ • v) :
    μ ∈ spectrum ℂ A := by
  rw [← Matrix.spectrum_toLin']
  refine Module.End.hasEigenvalue_iff_mem_spectrum.mp ?_
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨?_, hv⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact h

/-- **Detectability** (condition C1): every
eigenvector of `A` whose eigenvalue satisfies `1 ≤ ‖μ‖` is detected by `C`.
Equivalently, all unobservable modes are strictly stable. -/
@[blueprint "def:isDetectable"
  (statement := /-- A pair $(A, C)$ is \emph{detectable} if for every $\mu \in \mathbb{C}$ with
    $|\mu| \ge 1$, the only vector $v$ with $A v = \mu v$ and $C v = 0$ is $v = 0$: unstable modes
    are observable. -/)]
def IsDetectable
    (A : Matrix ι ι ℂ) (C : Matrix κ ι ℂ) : Prop :=
  ∀ (μ : ℂ) (v : ι → ℂ), 1 ≤ ‖μ‖ → A *ᵥ v = μ • v → C *ᵥ v = 0 → v = 0

/-- **Stabilizability**: the dual of detectability. `(A, B)` is stabilizable
when `(Aᵀ, Bᵀ)` is detectable, i.e. every left eigenvector of `A` attached to
an eigenvalue with `1 ≤ ‖μ‖` is excited by the input map `B`. -/
@[blueprint "def:isStabilizable"
  (statement := /-- A pair $(A, B)$ is \emph{stabilizable} if $(A^{\mathsf T}, B^{\mathsf T})$ is
    detectable: every left eigenvector of $A$ at an eigenvalue with $|\mu| \ge 1$ satisfies $w' B
    \neq 0$. -/)]
def IsStabilizable
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) : Prop :=
  IsDetectable Aᵀ Bᵀ

omit [DecidableEq ι] [Fintype κ] in
/-- Stabilizability is insensitive to the sign of the input matrix. -/
lemma IsStabilizable.neg {A : Matrix ι ι ℂ} {B : Matrix ι κ ℂ}
    (h : IsStabilizable A B) : IsStabilizable A (-B) := by
  intro μ v hμ hAv hBv
  refine h μ v hμ hAv ?_
  rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_zero] at hBv
  exact hBv

end GeneralIndex

end LinearSystems
