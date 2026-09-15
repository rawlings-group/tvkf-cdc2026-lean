import Mathlib
import Architect
import LinearAlgebraDoneRightLean.Section_8C

/-!
# Jordan normal form — the lean-eval problem statement, proved

The statement is a transplant of the Jordan-normal-form problem from
the Lean language evaluation suite, so that it is one the community
has accepted as a faithful formalization:

  https://lean-lang.org/eval/problems/jordan_normal_form/
  https://github.com/leanprover/lean-eval
    (LeanEval/LinearAlgebra/JordanNormalForm.lean, fetched 2026-09-03)

The namespace and the trusted helpers (`StdSpace`, `JordanChainBasis`)
are copied character for character; the theorem is the suite's with its
field `K` specialized to `ℂ` (the only use, `GramianJordan.lean`, is on
a complexified real matrix). Removed: the eval-harness tooling
(`import EvalTools.Markers`, `@[eval_problem]`).

Mathlib has no Jordan normal form (only Jordan–Chevalley). The proof
bridges from `LADR.Section_8C.hasJordanBasis` (Axler, *Linear Algebra
Done Right*, 8.46) of the Linear Algebra Done Right formalization, a
pinned git dependency (`lakefile.toml`): that theorem gives, per block
`i`, a vector `v i` with `(f - λ_i)^{M_i} v_i = 0` such that the family
`(f - λ_i)^j v_i` (`j < M_i`) is a basis. Reversing each chain
(`Fin.rev`) puts the eigenvector at `j = 0`, and `f = (f - λ) + λ`
gives the shift action `f v_j = λ v_j + v_{j-1}`.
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

open LADR.Section_8C in
private theorem nonempty_jordanChainBasis_of_hasJordanBasis
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (h : HasJordanBasis f) : Nonempty (JordanChainBasis f) := by
  classical
  obtain ⟨ι, instι, M, lam, v, hpos, hkill, hLI, hspan⟩ := h
  haveI : Fintype ι := instι
  -- LADR indexes each chain as j ↦ (f-λ)^j v; lean-eval wants v₀ to be the
  -- eigenvector, so reverse every block with `Fin.rev`.
  let rev : (Σ i : ι, Fin (M i)) ≃ (Σ i : ι, Fin (M i)) :=
    Equiv.sigmaCongrRight fun i => (Fin.revPerm : Equiv.Perm (Fin (M i)))
  let ladrChain := fun p : Σ i : ι, Fin (M i) => ((f - lam p.1 • 1) ^ (p.2 : ℕ)) (v p.1)
  have hLI_rev : LinearIndependent ℂ (ladrChain ∘ rev) := hLI.comp rev rev.injective
  have hspan_rev : ⊤ ≤ Submodule.span ℂ (Set.range (ladrChain ∘ rev)) := by
    rw [rev.surjective.range_comp]; exact hspan.ge
  let revBasis := Module.Basis.mk hLI_rev hspan_rev
  -- `(Fin.rev j).val = M i - (j.val + 1)` (`Fin.val_rev`), so the reversed block
  -- reads `v_j = N^(M i - (j+1)) v`, with `v_0 = N^(M i - 1) v` the eigenvector.
  have hrevBasis_eq : ∀ (i : ι) (j : Fin (M i)),
      revBasis ⟨i, j⟩ = ((f - lam i • 1) ^ (M i - (j.val + 1))) (v i) :=
    fun i j => Module.Basis.mk_apply hLI_rev hspan_rev ⟨i, j⟩
  refine ⟨⟨ι, M, hpos, lam, revBasis, fun i j => ?_⟩⟩
  rw [hrevBasis_eq]
  set N := f - lam i • (1 : Module.End ℂ V) with hN
  set k := M i - (j.val + 1) with hk
  -- f = N + λ, so f(Nᵏv) = Nᵏ⁺¹v + λ Nᵏv
  have hshift : f ((N ^ k) (v i)) = (N ^ (k + 1)) (v i) + lam i • (N ^ k) (v i) := by
    have hf_split : f = N + lam i • (1 : Module.End ℂ V) := by simp [N, sub_add_cancel]
    rw [hf_split, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
        ← Module.End.mul_apply, ← pow_succ']
  rw [hshift]
  have hjlt := j.isLt
  by_cases hj : j.val = 0
  · -- v₀ = N^(M-1) v is killed by one more N
    simp only [hj, ite_true, add_zero]
    rw [show k + 1 = M i by omega, hkill, zero_add]
  · -- one more N moves one place down the reversed chain: N^(k+1) v = v_{j-1}
    simp only [hj, ite_false, hrevBasis_eq, ← hN]
    rw [← show k + 1 = M i - (j.val - 1 + 1) by omega, add_comm]

/-- **Jordan normal form** (proved for `ℂ` via the LADR formalization). -/
@[blueprint "jordan-normal-form"
  (title := "Jordan normal form")
  (latexEnv := "theorem")
  (statement := /-- Let $B$ be an endomorphism of $\mathbb{C}^n$. There is a
    basis of $\mathbb{C}^n$ in which $B$ is block diagonal with Jordan blocks
    $J = \diag(J_1, \ldots, J_p)$, each $J_i = \lambda_i I + N$ of size $m_i$
    with $N$ the nilpotent shift.
    Proved from the LADR formalization (Axler 8.46). -/)]
theorem jordan_normal_form (n : ℕ)
    (f : Module.End ℂ (StdSpace ℂ n)) :
    Nonempty (JordanChainBasis f) :=
  nonempty_jordanChainBasis_of_hasJordanBasis f (LADR.Section_8C.hasJordanBasis f)

end LinearSystems.JordanNormalForm
