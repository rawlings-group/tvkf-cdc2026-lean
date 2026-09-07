import Mathlib
import Architect

/-!
# Jordan normal form — the lean-eval problem statement, assumed

VERBATIM transplant of the Jordan-normal-form problem statement from
the Lean language evaluation suite, so that the statement is one the
community has accepted as a faithful formalization:

  https://lean-lang.org/eval/problems/jordan_normal_form/
  https://github.com/leanprover/lean-eval
    (LeanEval/LinearAlgebra/JordanNormalForm.lean, fetched 2026-09-03)

The namespace, the trusted helpers (`StdSpace`, `JordanChainBasis`),
and the theorem statement are copied character for character. The only
removals are the eval-harness tooling: `import EvalTools.Markers` and
the `@[eval_problem]` attribute, neither of which exists here.

The statement is ASSUMED: Mathlib has no Jordan normal form (only
Jordan–Chevalley), and this development assumes the accepted statement
rather than proving it, to run the paper's own proof of `eq:gramian`
(`GramianJordan.lean`). The assumption is a NAMED AXIOM,
`jordan_normal_form_axiom`, so that every theorem resting on it shows
that name in `#print axioms` (never `sorryAx`). The main theorems
`prop_tvkf`/`prop_tvkf_kl` rest on it through the necessity of C2.
-/

namespace LinearSystems.JordanNormalForm

/-- The vector space underlying `n × n` matrices' action: `Kⁿ`. -/
abbrev StdSpace (K : Type*) [Field K] (n : ℕ) := Fin n → K

/-- A Jordan-chain basis for an endomorphism `f`: blocks indexed by `ι`, block
`i` of size `size i` and eigenvalue `eigenvalue i`, with `f` acting as
`v_j ↦ λ v_j + v_{j-1}` (and `v_0` an eigenvector). -/
structure JordanChainBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) where
  ι : Type
  [finite : Fintype ι]
  [decidableEq : DecidableEq ι]
  size : ι → ℕ
  positive_size : ∀ i, 0 < size i
  eigenvalue : ι → K
  basis : Module.Basis (Σ i : ι, Fin (size i)) K V
  chain :
    ∀ (i : ι) (j : Fin (size i)),
      f (basis ⟨i, j⟩) =
        eigenvalue i • basis ⟨i, j⟩ +
          if j.val = 0 then 0
          else basis ⟨i, ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩⟩

attribute [instance] JordanChainBasis.finite JordanChainBasis.decidableEq

/-- **Jordan normal form, assumed.** Over an algebraically closed field,
every endomorphism of `Kⁿ` admits a Jordan-chain basis — the lean-eval
statement, verbatim, as a named axiom. -/
axiom jordan_normal_form_axiom {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ)
    (f : Module.End K (StdSpace K n)) :
    Nonempty (JordanChainBasis f)

/-- **Jordan normal form** (the assumed statement, as a theorem for use). -/
@[blueprint "jordan-normal-form"
  (title := "Jordan normal form (assumed)")
  (latexEnv := "theorem")
  (statement := /-- Let $K$ be algebraically closed and $B$ an endomorphism of $K^n$. There is a basis of $K^n$ in which $B$ is block diagonal with Jordan blocks $J = \diag(J_1, \ldots, J_p)$, each $J_i = \lambda_i I + N$ of size $m_i$ with $N$ the nilpotent shift. \textbf{Assumed:} this node is the Lean axiom \texttt{jordan\_normal\_form\_axiom}; Mathlib has no Jordan normal form and it is not proved here. Every node resting on it inherits the assumption. -/)]
theorem jordan_normal_form {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ)
    (f : Module.End K (StdSpace K n)) :
    Nonempty (JordanChainBasis f) :=
  jordan_normal_form_axiom n f

end LinearSystems.JordanNormalForm
