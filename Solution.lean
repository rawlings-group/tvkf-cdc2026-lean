import ChallengeDeps
import TVKF.Headline

/-!
# Solution: `prop_tvkf`

The Challenge statement is proved by transporting it to the formalization
(`Estimation.GeneralSystem.prop_tvkf_PT`, in `TVKF.Headline`). The
Challenge's definitions are those of the LeanForControl library and of
`TVKF.Headline`, restated over Mathlib alone, with these differences:

* the stable subspace is the kernel of the stable factor of the
  characteristic polynomial, where the library carries it as the range of a
  chosen real spectral projection; `stableSubspace_eq` identifies the two
  through the Bezout identity of the coprime stable and antistable factors;
* the reachability map sums over `Fin n`, where the library sums over
  `Fin (Fintype.card (Fin n))`; `reachableSubspace_eq` reindexes;
* `Σ₀† = U₁ Σ̃₀⁻¹ U₁'` sums over the nonzero eigenvalues, where the library's
  `symmPinv` inverts every eigenvalue with `0⁻¹ = 0`; `sig0Pinv_eq`
  drops the zero terms;
* the constraint is `U₂'(χ(0) − x̄₀) = 0`, where the library asks
  `χ(0) − x̄₀ ∈ range Σ₀`; `chiFeasible_iff` passes through the null space
  of `Σ₀`, spanned by the columns of `U₂`;
* a `KL` function is a predicate on `β : ℝ → ℕ → ℝ`, where the library
  bundles it as `LinearSystems.KLFun`.

`Matrix` is not opened: the library's `Matrix.norm₂`, `Matrix.complexify`
and `Matrix.stableSubspace` would clash with the Challenge's names.
-/

namespace KalmanStability

open scoped Matrix

/-! ### Definitions shared with the library, by unfolding -/

lemma norm₂_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) : norm₂ x = Matrix.norm₂ x := rfl

lemma complexify_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : complexify A = Matrix.complexify A := rfl

lemma complexifyVec_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    complexifyVec v = Matrix.complexifyVec v := rfl

lemma charpolyStable_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    charpolyStable M = Matrix.charpolyStable M := rfl

/-! ### The stable subspace: kernel of the stable factor = range of the projection -/

/-- A matrix commuting with `M` commutes with every polynomial in `M`. -/
lemma aeval_mul_comm_of_comm {d : ℕ} {M P : Matrix (Fin d) (Fin d) ℂ}
    (h : M * P = P * M) (q : Polynomial ℂ) :
    Polynomial.aeval M q * P = P * Polynomial.aeval M q := by
  have hc : Commute M P := h
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, mul_assoc, (hc.pow_left k).eq, ← mul_assoc,
      Algebra.commutes, mul_assoc]

lemma mem_stableSubspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ∈ stableSubspace A ↔
      Polynomial.aeval (Matrix.complexify A) (Matrix.charpolyStable (Matrix.complexify A)) *ᵥ
        Matrix.complexifyVec v = 0 := Iff.rfl

/-- The Challenge's stable subspace is the library's: a vector is killed by the
stable factor iff its antistable component vanishes, by the Bezout identity
`u·χˢ + w·χᵃ = 1` of the coprime factors. -/
lemma stableSubspace_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    stableSubspace A = Matrix.stableSubspace A := by
  ext v
  rw [mem_stableSubspace, Matrix.stableSubspace, LinearMap.mem_range]
  set M := Matrix.complexify A with hM
  set Pst := Polynomial.aeval M (Matrix.charpolyStable M) with hPst
  set Pan := Polynomial.aeval M (Matrix.charpolyAntistable M) with hPan
  set Ps := Matrix.stabProj A with hPs
  set Pa := Matrix.antiProj A with hPa
  have hstabPs : Pst * Matrix.complexify Ps = 0 := Matrix.aeval_charpolyStable_mul_stabProj A
  have hantiPa : Pan * Matrix.complexify Pa = 0 :=
    Matrix.aeval_charpolyAntistable_mul_antiProj A
  constructor
  · -- killed by the stable factor ⇒ the antistable component vanishes ⇒ `v = Ps v`
    intro hv
    refine ⟨v, ?_⟩
    -- `Pa v = 0`, read after complexification
    have hMPa : M * Matrix.complexify Pa = Matrix.complexify Pa * M := by
      rw [hM, ← Matrix.complexify_mul, ← Matrix.complexify_mul, Matrix.antiProj_comm]
    obtain ⟨u, w, huw⟩ := Matrix.isCoprime_charpolyFactor_not M (fun μ => ‖μ‖ < 1)
    have huw' : u * Matrix.charpolyStable M + w * Matrix.charpolyAntistable M = 1 := huw
    have hPav : Matrix.complexify Pa *ᵥ Matrix.complexifyVec v = 0 := by
      have h1 : (Polynomial.aeval M u * Pst) *ᵥ (Matrix.complexify Pa *ᵥ
          Matrix.complexifyVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, mul_assoc, aeval_mul_comm_of_comm hMPa, ← mul_assoc,
          ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
      have h2 : (Polynomial.aeval M w * Pan) *ᵥ (Matrix.complexify Pa *ᵥ
          Matrix.complexifyVec v) = 0 := by
        rw [Matrix.mulVec_mulVec, mul_assoc, hantiPa, mul_zero, Matrix.zero_mulVec]
      calc Matrix.complexify Pa *ᵥ Matrix.complexifyVec v
          = Polynomial.aeval M (u * Matrix.charpolyStable M + w * Matrix.charpolyAntistable M) *ᵥ
              (Matrix.complexify Pa *ᵥ Matrix.complexifyVec v) := by
            rw [huw', map_one, Matrix.one_mulVec]
        _ = 0 := by rw [map_add, map_mul, map_mul, Matrix.add_mulVec, h1, h2, add_zero]
    have hPav' : Pa *ᵥ v = 0 := by
      rw [← Matrix.complexifyVec_eq_zero_iff, ← Matrix.complexify_mulVec, hPav]
    have hsum : Ps *ᵥ v + Pa *ᵥ v = v := by
      rw [← Matrix.add_mulVec, hPs, hPa, Matrix.stabProj_add_antiProj, Matrix.one_mulVec]
    rw [hPav', add_zero] at hsum
    simpa [Matrix.mulVecLin_apply] using hsum
  · -- in the range of the stable projection ⇒ killed by the stable factor
    rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, ← Matrix.complexify_mulVec, Matrix.mulVec_mulVec, hstabPs,
      Matrix.zero_mulVec]

/-! ### The controllability subspaces -/

section Subspaces

variable {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin d) (Fin k) ℝ)

/-- The reachable subspace is the library's: the two reachability maps differ
only in indexing the `d` inputs by `Fin d` or by `Fin (Fintype.card (Fin d))`. -/
lemma reachableSubspace_eq :
    reachableSubspace A G = LinearSystems.reachableSubspace A G := by
  have hc : Fintype.card (Fin d) = d := Fintype.card_fin d
  ext v
  simp only [reachableSubspace, LinearSystems.reachableSubspace, LinearMap.mem_range]
  constructor
  · rintro ⟨us, rfl⟩
    refine ⟨fun j => us (Fin.cast hc j), ?_⟩
    rw [LinearSystems.reachMap_apply]
    exact Fintype.sum_equiv (finCongr hc) _ _ (fun j => rfl)
  · rintro ⟨us, rfl⟩
    refine ⟨fun j => us (Fin.cast hc.symm j), ?_⟩
    rw [LinearSystems.reachMap_apply]
    exact (Fintype.sum_equiv (finCongr hc) _ _ (fun j => rfl)).symm

lemma stabilizableSubspace_eq :
    stabilizableSubspace A G = LinearSystems.stabilizableSubspace A G := by
  rw [stabilizableSubspace, LinearSystems.stabilizableSubspace, reachableSubspace_eq,
    stableSubspace_eq]

lemma unstableUncontrollableSubspace_eq :
    unstableUncontrollableSubspace A G = LinearSystems.unstableUncontrollableSubspace A G := by
  ext v
  change (∀ u ∈ stabilizableSubspace A G, u ⬝ᵥ v = 0) ↔
    ∀ u ∈ LinearSystems.stabilizableSubspace A G, u ⬝ᵥ v = 0
  rw [stabilizableSubspace_eq]

end Subspaces

/-! ### The system bridge -/

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-- The Challenge's system data as the library's `Estimation.GeneralSystem`. -/
def toGeneral : Estimation.GeneralSystem n m p :=
  ⟨S.A, S.G, S.C, S.Sig0, S.Qi, S.Ri, S.hSig0, S.hQi, S.hRi⟩

lemma isDetectable_iff : S.IsDetectable ↔ S.toGeneral.IsDetectable := Iff.rfl

lemma priorKerDisjointUUC_iff :
    S.PriorKerDisjointUUC ↔ S.toGeneral.PriorKerDisjointUUC := by
  unfold PriorKerDisjointUUC
  rw [unstableUncontrollableSubspace_eq]
  rfl

/-! ### `Σ₀†` and the constraint, through the eigendecomposition -/

/-- `Σ̃₀⁻¹` inverts the nonzero eigenvalues entrywise. -/
lemma sig0Tilde_inv :
    S.sig0Tilde⁻¹ = Matrix.diagonal fun i : {i // S.sig0Eig i ≠ 0} => (S.sig0Eig i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [sig0Tilde, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun i => inv_mul_cancel₀ i.2)

/-- `U₁ Σ̃₀⁻¹ U₁'` is the library's `U diag(λ⁻¹) U'`: the columns of `U₂` carry
`0⁻¹ = 0` there. -/
lemma sig0Pinv_eq : S.sig0Pinv = Matrix.symmPinv S.toGeneral.hSig0.1 := by
  ext r s
  rw [sig0Pinv, sig0Tilde_inv, Matrix.symmPinv, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, U₁, Matrix.submatrix_apply, id,
    Matrix.star_apply, star_trivial]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => S.sig0Eig c ≠ 0)]
  have hzero : ∀ c : {c // ¬ S.sig0Eig c ≠ 0}, S.toGeneral.hSig0.1.eigenvalues c = 0 :=
    fun c => not_not.mp c.2
  simp only [hzero, inv_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- The `c`-th column of `U` is an eigenvector of `Σ₀` for `λ_c`. -/
lemma sig0_mulVec_col (c : Fin n) :
    S.Sig0 *ᵥ (fun r => S.sig0U r c) = S.sig0Eig c • fun r => S.sig0U r c :=
  S.hSig0.1.mulVec_eigenvectorBasis c

/-- `U U' = 1`. -/
lemma sig0U_mul_transpose : S.sig0U * S.sig0Uᵀ = 1 := by
  have h := Unitary.coe_mul_star_self S.hSig0.1.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

/-- `U₂'(χ(0) − x̄₀) = 0` is the library's constraint `χ(0) − x̄₀ ∈ range Σ₀`:
both say that `χ(0) − x̄₀` is orthogonal to the null space of `Σ₀`, which the
columns of `U₂` span. -/
lemma chiFeasible_iff (xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀ ↔ S.toGeneral.ChiFeasible xbar χ₀ := by
  rw [Estimation.GeneralSystem.chiFeasible_iff_ker]
  set d := χ₀ - xbar
  -- the `c`-th coordinate of `U' v` is the dot product with the `c`-th column
  have hcoord : ∀ (v : Fin n → ℝ) (c : Fin n),
      (S.sig0Uᵀ *ᵥ v) c = (fun r => S.sig0U r c) ⬝ᵥ v := fun v c => rfl
  constructor
  · intro h u hu
    -- `u ⬝ d = (U'u) ⬝ (U'd)`, and each term vanishes
    have hsplit : u ⬝ᵥ d = (S.sig0Uᵀ *ᵥ u) ⬝ᵥ (S.sig0Uᵀ *ᵥ d) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        S.sig0U_mul_transpose, Matrix.one_mulVec]
    rw [hsplit]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : S.sig0Eig c = 0
    · -- a zero eigenvalue: `(U'd)_c = (U₂'d)_c = 0`
      have hU₂ : (S.sig0Uᵀ *ᵥ d) c = (S.U₂ᵀ *ᵥ d) ⟨c, hc⟩ := rfl
      simp only [hU₂, show S.U₂ᵀ *ᵥ d = 0 from h, Pi.zero_apply, mul_zero]
    · -- a nonzero eigenvalue: `λ_c (U'u)_c = (Σ₀ u_c) ⬝ u = u_c ⬝ Σ₀u = 0`
      have hsym : S.Sig0ᵀ = S.Sig0 := by
        have h := S.hSig0.1.eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      have hEig : S.sig0Eig c * (S.sig0Uᵀ *ᵥ u) c = 0 := by
        rw [hcoord, ← smul_eq_mul, ← smul_dotProduct, ← S.sig0_mulVec_col, dotProduct_comm,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
        change (S.toGeneral.Sig0 *ᵥ u) ⬝ᵥ _ = 0
        rw [hu, zero_dotProduct]
      rw [(mul_eq_zero.mp hEig).resolve_left hc, zero_mul]
  · intro h
    funext c
    -- the column `u_c` for a zero eigenvalue lies in the null space of `Σ₀`
    have hker : S.toGeneral.Sig0 *ᵥ (fun r => S.sig0U r c.1) = 0 := by
      change S.Sig0 *ᵥ _ = 0
      rw [S.sig0_mulVec_col, c.2, zero_smul]
    exact h _ hker

/-! ### The problem `ℙ_T` -/

lemma chiTraj_eq (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) :
    ∀ k, S.chiTraj χ₀ ω k = S.toGeneral.chiTraj χ₀ ω k
  | 0 => rfl
  | k + 1 => by
    change S.A *ᵥ S.chiTraj χ₀ ω k + S.G *ᵥ ω k =
      S.toGeneral.A *ᵥ S.toGeneral.chiTraj χ₀ ω k + S.toGeneral.G *ᵥ ω k
    rw [chiTraj_eq χ₀ ω k]
    rfl

lemma chiCost_eq (x₀ xbar χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.chiCost x₀ xbar χ₀ ω T = S.toGeneral.chiCost x₀ xbar χ₀ ω T := by
  simp only [chiCost, Estimation.GeneralSystem.chiCost, chiResid,
    Estimation.GeneralSystem.chiResid, chiTraj_eq, sig0Pinv_eq]
  rfl

lemma solvesPT_iff (x₀ xbar : Fin n → ℝ) (T : ℕ) (χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) :
    S.SolvesPT x₀ xbar T χ₀ ω ↔ S.toGeneral.SolvesPT x₀ xbar T χ₀ ω := by
  simp only [SolvesPT, Estimation.GeneralSystem.SolvesPT, chiFeasible_iff, chiCost_eq]

/-! ### `KL` functions and GAS -/

/-- A `KL` predicate bundled as the library's `KLFun`. -/
noncomputable def toKLFun (β : ℝ → ℕ → ℝ) (hβ : IsKL β) : LinearSystems.KLFun where
  toK k :=
    { toFun := fun r => β r k
      map_zero' := (hβ.1 k).1
      strictMonoOn' := (hβ.1 k).2.1
      continuousOn' := (hβ.1 k).2.2 }
  antitone' r hr := (hβ.2 r hr).1
  tendsto_zero' r hr := (hβ.2 r hr).2

/-- The library's `KLFun`, applied, is `KL`. -/
lemma isKL_klFun (β : LinearSystems.KLFun) : IsKL fun r k => β r k :=
  ⟨fun k => ⟨(β.toK k).map_zero', (β.toK k).strictMonoOn', (β.toK k).continuousOn'⟩,
    fun r hr => ⟨β.antitone' r hr, β.tendsto_zero' r hr⟩⟩

lemma isGAS_iff : S.IsGAS ↔ S.toGeneral.IsGASPT := by
  simp only [IsGAS, Estimation.GeneralSystem.IsGASPT, solvesPT_iff, chiTraj_eq, norm₂_eq]
  constructor
  · rintro ⟨hex, β, hβ, hbound⟩
    exact ⟨hex, toKLFun β hβ, hbound⟩
  · rintro ⟨hex, β, hbound⟩
    exact ⟨hex, fun r k => β r k, isKL_klFun β, hbound⟩

/-- **`prop:tvkf`**: the time-varying linear optimal estimator, the solution
of `ℙ_T`, is globally asymptotically stable if and only if C1 and C2 hold. -/
theorem prop_tvkf : S.IsGAS ↔ S.IsDetectable ∧ S.PriorKerDisjointUUC := by
  rw [isGAS_iff, isDetectable_iff, priorKerDisjointUUC_iff]
  exact S.toGeneral.prop_tvkf_PT

end GeneralSystem

end KalmanStability
