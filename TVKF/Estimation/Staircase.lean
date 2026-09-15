import TVKF.Estimation.General
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
set_option linter.style.show false

/-!
# The stabilizability staircase

An adapted basis for `V₁ = reachable ⊔ stable` turns a general system
into the block-triangular canonical form of the paper — concretely, the
`Fin n₁ ⊕ Fin n₂`-indexed matrices that the reduced `FIESystem` layer
consumes. The structural facts (`A₂` completely unstable, `(A₁, G₁)`
stabilizable) fall to polynomial calculus with the spectral projections
(design note D1a).
-/

namespace Estimation

namespace GeneralSystem

open Matrix LinearSystems Filter Module

open scoped Matrix.Norms.Operator RealInnerProductSpace

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Invariance of the stabilizable subspace -/

/-- Powers applied to input columns stay reachable. -/
private lemma pow_G_mem (k : ℕ) (u : Fin m → ℝ) :
    S.A ^ k *ᵥ (S.G *ᵥ u) ∈ S.reachSub := by
  -- Degenerate case: `n = 0` makes every vector zero, so nothing to prove.
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · have hvec_zero : S.A ^ k *ᵥ (S.G *ᵥ u) = 0 := by
      funext i
      exact absurd i.2 (by omega)
    rw [hvec_zero]
    exact Submodule.zero_mem _
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.lt_or_ge k n with hk | hk
  · -- stage: a single slot of the reachability map
    refine ⟨(Pi.single ⟨k, hk⟩ u : Fin n → Fin m → ℝ), ?_⟩
    show (∑ j : Fin n, (S.A ^ (j : ℕ) * S.G)
      *ᵥ (Pi.single ⟨k, hk⟩ u : Fin n → Fin m → ℝ) j) = _
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Pi.single_eq_same, ← Matrix.mulVec_mulVec]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, Matrix.mulVec_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · -- stage: reduce the power through Cayley–Hamilton
    set q : Polynomial ℝ := Polynomial.X ^ n - S.A.charpoly with hq_def
    -- stage: Cayley–Hamilton reads `A^n = q(A)` for a low-degree `q`.
    have hAn : S.A ^ n = Polynomial.aeval S.A q := by
      rw [hq_def, map_sub, Matrix.aeval_self_charpoly, sub_zero, map_pow,
        Polynomial.aeval_X]
    have hdegq : q.natDegree < n := by
      have hcharpoly_monic := S.A.charpoly_monic
      have hcharpoly_deg : S.A.charpoly.natDegree = n := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rcases eq_or_ne q 0 with hq_zero | hq_nonzero
      · rw [hq_zero]
        simpa using hn0
      have hdeg_lt_Xn : q.degree < (Polynomial.X ^ n : Polynomial ℝ).degree := by
        rw [hq_def]
        refine Polynomial.degree_sub_lt ?_
          (pow_ne_zero n Polynomial.X_ne_zero) ?_
        · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree
            hcharpoly_monic.ne_zero, hcharpoly_deg]
        · rw [Polynomial.leadingCoeff_X_pow, hcharpoly_monic.leadingCoeff]
      have hdeg_lt_n : q.degree < (n : ℕ) := by
        rwa [Polynomial.degree_X_pow] at hdeg_lt_Xn
      exact Polynomial.natDegree_lt_iff_degree_lt hq_nonzero |>.mpr
        (by exact_mod_cast hdeg_lt_n)
    -- stage: expand `A^k = A^(k-n) · A^n` as a sum of strictly-lower powers.
    have hAk_split : S.A ^ k = S.A ^ (k - n) * S.A ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have haeval_sum := Polynomial.aeval_eq_sum_range (R := ℝ)
      (S := Matrix (Fin n) (Fin n) ℝ) (x := S.A) (p := q)
    have hAk_as_sum : S.A ^ k = ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • S.A ^ (k - n + i) := by
      rw [hAk_split, hAn, haeval_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, ← pow_add]
    have hsplit : S.A ^ k *ᵥ (S.G *ᵥ u)
        = ∑ i ∈ Finset.range (q.natDegree + 1),
          q.coeff i • (S.A ^ (k - n + i) *ᵥ (S.G *ᵥ u)) := by
      rw [hAk_as_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec]
    -- stage: each summand is a strictly-lower-power reachability vector; apply IH.
    rw [hsplit]
    refine Submodule.sum_mem _ fun i hi => ?_
    refine Submodule.smul_mem _ _ ?_
    exact ih (k - n + i) (by
      have := Finset.mem_range.mp hi
      omega)

/-- The stabilizable subspace is `A`-invariant. -/
private lemma stabilizableSub_invariant {x : Fin n → ℝ}
    (hx : x ∈ S.stabilizableSub) :
    S.A *ᵥ x ∈ S.stabilizableSub := by
  -- stage: stable subspace is A-invariant since `A` commutes with `stabProj A`.
  have stableSub_invariant : ∀ {x : Fin n → ℝ} (hx : x ∈ stableSub S.A),
      S.A *ᵥ x ∈ stableSub S.A := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    rw [Matrix.mulVecLin_apply] at hy
    refine ⟨S.A *ᵥ y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← stabProj_comm,
      ← Matrix.mulVec_mulVec, hy]
  -- stage: reachable subspace is A-invariant by shifting each power up by one.
  have reachSub_invariant : ∀ {x : Fin n → ℝ} (hx : x ∈ S.reachSub), S.A *ᵥ x ∈ S.reachSub := by
    intro x hx
    obtain ⟨us, rfl⟩ := hx
    have hshift : S.A *ᵥ S.realReachMap us
        = ∑ j : Fin n, S.A ^ ((j : ℕ) + 1) *ᵥ (S.G *ᵥ us j) := by
      show S.A *ᵥ (∑ j : Fin n, (S.A ^ (j : ℕ) * S.G) *ᵥ us j) = _
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← pow_succ']
    rw [hshift]
    exact Submodule.sum_mem _ fun j _ => S.pow_G_mem _ _
  -- stage: decompose `x = r + s` and apply invariance summand-wise.
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hx
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (reachSub_invariant hr))
    (Submodule.mem_sup_right (stableSub_invariant hs))

/-! ### The orthogonal staircase (B13)

The paper works in an *orthogonal* canonical form: the stabilizable
subspace `V₁` and its orthogonal complement, each carrying an
orthonormal basis, so that "only the second block participates" is a
norm-free statement. We realize the dot product as the inner product of
`EuclideanSpace ℝ (Fin n)` (the `ℓ²` structure on the same vectors),
take `compSub := V₁ᗮ` pulled back, and orthonormal bases of both blocks. -/

/-- `ℝⁿ` with its Euclidean (dot-product) inner product, as a linear
equivalence of the same vectors. -/
private noncomputable def toE : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

private lemma inner_toE (x y : Fin n → ℝ) : inner ℝ (toE x) (toE y) = x ⬝ᵥ y := by
  show WithLp.ofLp (toE y) ⬝ᵥ star (WithLp.ofLp (toE x)) = x ⬝ᵥ y
  simp [toE, dotProduct_comm]

private lemma dot_toE_symm (a b : EuclideanSpace ℝ (Fin n)) :
    toE.symm a ⬝ᵥ toE.symm b = inner ℝ a b := by
  rw [← inner_toE]
  simp

/-- The stabilizable subspace in the Euclidean structure. -/
private noncomputable def stabE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.map (toE (n := n)).toLinearMap S.stabilizableSub

/-- **The orthogonal complement of the stabilizable subspace**, in
`ℝⁿ` — the paper's second block, no longer an arbitrary complement. -/
private noncomputable def compSub : Submodule ℝ (Fin n → ℝ) :=
  Submodule.comap (toE (n := n)).toLinearMap (S.stabE)ᗮ

private lemma mem_stabE_iff (x : Fin n → ℝ) : toE x ∈ S.stabE ↔ x ∈ S.stabilizableSub := by
  unfold stabE
  rw [Submodule.mem_map_equiv]
  simp

/-- The stabilizable dimension `n₁`. -/
noncomputable def rk1 : ℕ := Module.finrank ℝ S.stabilizableSub

/-- The antistable dimension `n₂`. -/
noncomputable def rk2 : ℕ := Module.finrank ℝ S.compSub

/-- Orthonormal basis of the stabilizable block. -/
private noncomputable def onb₁ : OrthonormalBasis (Fin S.rk1) ℝ S.stabE :=
  have finrank_stabE : Module.finrank ℝ S.stabE = S.rk1 := by
    exact LinearEquiv.finrank_map_eq toE _
  (stdOrthonormalBasis ℝ S.stabE).reindex (finCongr finrank_stabE)
/-- Orthonormal basis of the antistable (orthogonal-complement) block. -/
private noncomputable def onb₂ : OrthonormalBasis (Fin S.rk2) ℝ (S.stabE)ᗮ :=
  have finrank_stabE_orth : Module.finrank ℝ (S.stabE)ᗮ = S.rk2 := by
    unfold rk2 compSub
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  (stdOrthonormalBasis ℝ (S.stabE)ᗮ).reindex (finCongr finrank_stabE_orth)
/-- The staircase vectors: the two orthonormal bases pulled back to `ℝⁿ`. -/
noncomputable def stairVec : Fin S.rk1 ⊕ Fin S.rk2 → (Fin n → ℝ) :=
  Sum.elim (fun i => toE.symm (S.onb₁ i : EuclideanSpace ℝ (Fin n)))
    (fun j => toE.symm (S.onb₂ j : EuclideanSpace ℝ (Fin n)))

private lemma stairVec_inl_mem (i : Fin S.rk1) : S.stairVec (Sum.inl i) ∈ S.stabilizableSub := by
  rw [← S.mem_stabE_iff]
  simp [stairVec]

/-- **Orthonormality** of the staircase vectors (dot product). -/
lemma stairVec_dot (i j : Fin S.rk1 ⊕ Fin S.rk2) :
    S.stairVec i ⬝ᵥ S.stairVec j = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [stairVec, Sum.elim_inl, dot_toE_symm,
      Sum.inl.injEq]
    exact orthonormal_iff_ite.mp S.onb₁.orthonormal i j
  · simp only [stairVec, Sum.elim_inl, Sum.elim_inr, dot_toE_symm, reduceCtorEq,
      if_false]
    exact Submodule.inner_right_of_mem_orthogonal (S.onb₁ i).2 (S.onb₂ j).2
  · simp only [stairVec, Sum.elim_inl, Sum.elim_inr, dot_toE_symm, reduceCtorEq,
      if_false]
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (S.onb₁ j).2 (S.onb₂ i).2
  · simp only [stairVec, Sum.elim_inr, dot_toE_symm,
      Sum.inr.injEq]
    exact orthonormal_iff_ite.mp S.onb₂.orthonormal i j

private lemma stairVec_linearIndependent : LinearIndependent ℝ S.stairVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg (fun v => S.stairVec j ⬝ᵥ v) hg
  simp only [dotProduct_sum, dotProduct_smul, stairVec_dot, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, dotProduct_zero] at h
  exact h

/-- **The orthonormal staircase basis** of `ℝⁿ`. -/
noncomputable def staircaseBasis :
    Basis (Fin S.rk1 ⊕ Fin S.rk2) ℝ (Fin n → ℝ) :=
  have isCompl_stab_comp : IsCompl S.stabilizableSub S.compSub := by
    -- Push the Euclidean orthogonal complementarity back through `toE`.
    have hCompl_E := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
      (K := S.stabE)
    have hCompl_pulled :=
      (Submodule.orderIsoMapComap (toE (n := n))).symm.isCompl hCompl_E
    simp only [Submodule.orderIsoMapComap_symm_apply] at hCompl_pulled
    have hcomap_stabE : Submodule.comap (toE (n := n)).toLinearMap S.stabE
        = S.stabilizableSub := by
      unfold stabE
      exact Submodule.comap_map_eq_of_injective (toE (n := n)).injective _
    rw [hcomap_stabE] at hCompl_pulled
    exact hCompl_pulled
  have rk1_add_rk2 : S.rk1 + S.rk2 = n := by
    have hsum := Submodule.finrank_add_eq_of_isCompl isCompl_stab_comp
    rw [Module.finrank_fin_fun ℝ] at hsum
    exact hsum
  Basis.mk S.stairVec_linearIndependent (by
    rw [S.stairVec_linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, rk1_add_rk2,
        Module.finrank_fin_fun])])
lemma staircaseBasis_apply (i : Fin S.rk1 ⊕ Fin S.rk2) :
    S.staircaseBasis i = S.stairVec i := by
  unfold staircaseBasis
  rw [Basis.coe_mk]

/-- **Coordinates are dot products** — the orthonormal expansion. -/
lemma staircaseBasis_repr_eq_dot (x : Fin n → ℝ) (i : Fin S.rk1 ⊕ Fin S.rk2) :
    S.staircaseBasis.repr x i = S.staircaseBasis i ⬝ᵥ x := by
  conv_rhs => rw [← S.staircaseBasis.sum_repr x]
  simp only [dotProduct_sum, dotProduct_smul, staircaseBasis_apply, stairVec_dot,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Coordinates in the second block vanish on the stabilizable
subspace. -/
private lemma staircaseBasis_repr_inr_eq_zero {x : Fin n → ℝ}
    (hx : x ∈ S.stabilizableSub) (i : Fin S.rk2) :
    S.staircaseBasis.repr x (Sum.inr i) = 0 := by
  have stairVec_inr_mem : ∀ (j : Fin S.rk2), S.stairVec (Sum.inr j) ∈ S.compSub := by
    intro j
    have honb₂ := (S.onb₂ j).2
    unfold compSub
    rw [Submodule.mem_comap]
    simp [stairVec]
  -- `compSub` is the pull-back of `V₁ᗮ`, i.e. dot-orthogonality to `stabilizableSub`.
  have mem_compSub_iff : ∀ (v : Fin n → ℝ),
      v ∈ S.compSub ↔ ∀ u ∈ S.stabilizableSub, u ⬝ᵥ v = 0 := by
    intro v
    unfold compSub
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    constructor
    · intro hOrth u hu
      have hInner := hOrth (toE u) ((S.mem_stabE_iff u).mpr hu)
      simp only [LinearEquiv.coe_coe] at hInner
      rwa [inner_toE] at hInner
    · intro hDot w hw
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hw
      simp only [LinearEquiv.coe_coe]
      rw [inner_toE]
      exact hDot u hu
  rw [staircaseBasis_repr_eq_dot, staircaseBasis_apply, dotProduct_comm]
  exact (mem_compSub_iff _).mp (stairVec_inr_mem i) x hx

/-- The first-block basis vectors lie in the stabilizable subspace. -/
lemma staircaseBasis_inl_mem (i : Fin S.rk1) :
    S.staircaseBasis (Sum.inl i) ∈ S.stabilizableSub := by
  rw [staircaseBasis_apply]
  exact S.stairVec_inl_mem i

/-- The staircase form of the dynamics. -/
noncomputable def stairA :
    Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  LinearMap.toMatrix S.staircaseBasis S.staircaseBasis S.A.mulVecLin

/-- The staircase form of the noise input. -/
noncomputable def stairG :
    Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin m) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) S.staircaseBasis
    S.G.mulVecLin

/-- The staircase form of the output map. -/
noncomputable def stairC :
    Matrix (Fin p) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  LinearMap.toMatrix S.staircaseBasis (Pi.basisFun ℝ (Fin p))
    S.C.mulVecLin

/-- Block-triangularity: the `(2,1)` block of the staircase dynamics
vanishes. -/
lemma stairA_toBlocks₂₁ : S.stairA.toBlocks₂₁ = 0 := by
  funext i j
  show S.stairA (Sum.inr i) (Sum.inl j) = 0
  unfold stairA
  rw [LinearMap.toMatrix_apply]
  rw [Matrix.mulVecLin_apply]
  exact S.staircaseBasis_repr_inr_eq_zero
    (S.stabilizableSub_invariant (S.staircaseBasis_inl_mem j)) i

/-- The noise enters only the stabilizable block. -/
lemma stairG_inr_eq_zero (i : Fin S.rk2) (j : Fin m) :
    S.stairG (Sum.inr i) j = 0 := by
  have G_mulVec_mem_reachSub : ∀ (u : Fin m → ℝ), S.G *ᵥ u ∈ S.reachSub := by
    intro u
    have hpow0 := S.pow_G_mem 0 u
    rwa [pow_zero, Matrix.one_mulVec] at hpow0
  unfold stairG
  rw [LinearMap.toMatrix_apply]
  rw [Matrix.mulVecLin_apply]
  refine S.staircaseBasis_repr_inr_eq_zero ?_ i
  exact Submodule.mem_sup_left (G_mulVec_mem_reachSub _)

/-! ### The matrix-level intertwiner -/

/-- The coordinate map as a matrix: `W x = repr x`. -/
noncomputable def stairW : Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin n) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) S.staircaseBasis
    LinearMap.id

/-- Its inverse: back to standard coordinates. -/
noncomputable def stairWinv : Matrix (Fin n) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  LinearMap.toMatrix S.staircaseBasis (Pi.basisFun ℝ (Fin n))
    LinearMap.id

lemma stairW_mul_stairWinv : S.stairW * S.stairWinv = 1 := by
  unfold stairW stairWinv
  rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ (Fin n)),
    LinearMap.id_comp, LinearMap.toMatrix_id]

lemma stairWinv_mul_stairW : S.stairWinv * S.stairW = 1 := by
  unfold stairW stairWinv
  rw [← LinearMap.toMatrix_comp (v₂ := S.staircaseBasis),
    LinearMap.id_comp, LinearMap.toMatrix_id]

private lemma toMatrix_basisFun_mulVecLin {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin l)) (Pi.basisFun ℝ (Fin k))
      M.mulVecLin = M := by
  rw [show LinearMap.toMatrix (Pi.basisFun ℝ (Fin l))
      (Pi.basisFun ℝ (Fin k)) = LinearMap.toMatrix' from rfl,
    ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

lemma stairA_conj : S.stairA * S.stairW = S.stairW * S.A := by
  -- Both sides equal `toMatrix (basisFun, staircaseBasis) A.mulVecLin`.
  have hlhs : S.stairA * S.stairW
      = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) S.staircaseBasis
        S.A.mulVecLin := by
    unfold stairA stairW
    rw [← LinearMap.toMatrix_comp (v₂ := S.staircaseBasis),
      LinearMap.comp_id]
  have hrhs : S.stairW * S.A
      = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) S.staircaseBasis
        S.A.mulVecLin := by
    unfold stairW
    conv_lhs => rw [show S.A = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin n)) S.A.mulVecLin from
      (toMatrix_basisFun_mulVecLin S.A).symm]
    rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ (Fin n)),
      LinearMap.id_comp]
  rw [hlhs, hrhs]

lemma stairG_eq : S.stairG = S.stairW * S.G := by
  -- Both sides equal `toMatrix (basisFun, staircaseBasis) G.mulVecLin`.
  have hrhs : S.stairW * S.G
      = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m)) S.staircaseBasis
        S.G.mulVecLin := by
    unfold stairW
    conv_lhs => rw [show S.G = LinearMap.toMatrix (Pi.basisFun ℝ (Fin m))
      (Pi.basisFun ℝ (Fin n)) S.G.mulVecLin from
      (toMatrix_basisFun_mulVecLin S.G).symm]
    rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ (Fin n)),
      LinearMap.id_comp]
  rw [hrhs]
  rfl

lemma stairC_eq : S.stairC = S.C * S.stairWinv := by
  -- Both sides equal `toMatrix (staircaseBasis, basisFun) C.mulVecLin`.
  have hrhs : S.C * S.stairWinv
      = LinearMap.toMatrix S.staircaseBasis (Pi.basisFun ℝ (Fin p))
        S.C.mulVecLin := by
    unfold stairWinv
    conv_lhs => rw [show S.C = LinearMap.toMatrix (Pi.basisFun ℝ (Fin n))
      (Pi.basisFun ℝ (Fin p)) S.C.mulVecLin from
      (toMatrix_basisFun_mulVecLin S.C).symm]
    rw [← LinearMap.toMatrix_comp (v₂ := Pi.basisFun ℝ (Fin n)),
      LinearMap.comp_id]
  rw [hrhs]
  rfl

/-! ### Polynomial calculus across the intertwiner -/

/-- Intertwining passes to polynomials. -/
private lemma aeval_intertwine {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M' : Matrix α α ℂ}
    {M : Matrix β β ℂ} {Q : Matrix α β ℂ}
    (h : M' * Q = Q * M) (q : Polynomial ℂ) :
    Polynomial.aeval M' q * Q = Q * Polynomial.aeval M q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hq, hr]
  | monomial d a =>
    have hpow : ∀ j : ℕ, M' ^ j * Q = Q * M ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        calc M' ^ (j + 1) * Q = M' * (M' ^ j * Q) := by
              rw [pow_succ']
              simp only [Matrix.mul_assoc]
        _ = M' * (Q * M ^ j) := by rw [ih]
        _ = (M' * Q) * M ^ j := by simp only [Matrix.mul_assoc]
        _ = (Q * M) * M ^ j := by rw [h]
        _ = Q * M ^ (j + 1) := by
            rw [pow_succ']
            simp only [Matrix.mul_assoc]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    rw [hpow]

/-- Polynomials of a block-triangular matrix are block-triangular with
polynomial diagonal blocks. -/
private lemma aeval_fromBlocks_triangular {k l : ℕ}
    (B₁₁ : Matrix (Fin k) (Fin k) ℂ) (B₁₂ : Matrix (Fin k) (Fin l) ℂ)
    (B₂₂ : Matrix (Fin l) (Fin l) ℂ) (q : Polynomial ℂ) :
    ∃ X : Matrix (Fin k) (Fin l) ℂ,
      Polynomial.aeval (Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂) q
        = Matrix.fromBlocks (Polynomial.aeval B₁₁ q) X 0
            (Polynomial.aeval B₂₂ q) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨X, hX⟩ := hq
    obtain ⟨Y, hY⟩ := hr
    refine ⟨X + Y, ?_⟩
    rw [map_add, map_add, map_add, hX, hY, Matrix.fromBlocks_add,
      add_zero]
  | monomial d a =>
    have hpow : ∀ j : ℕ, ∃ Z : Matrix (Fin k) (Fin l) ℂ,
        Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ ^ j
          = Matrix.fromBlocks (B₁₁ ^ j) Z 0 (B₂₂ ^ j) := by
      intro j
      induction j with
      | zero =>
        refine ⟨0, ?_⟩
        rw [pow_zero, pow_zero, pow_zero, ← Matrix.fromBlocks_one]
      | succ j ih =>
        obtain ⟨Z, hZ⟩ := ih
        refine ⟨B₁₁ * Z + B₁₂ * B₂₂ ^ j, ?_⟩
        rw [pow_succ', hZ, pow_succ', pow_succ',
          Matrix.fromBlocks_multiply]
        congr 1 <;> simp
    obtain ⟨Z, hZ⟩ := hpow d
    refine ⟨a • Z, ?_⟩
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
    rw [hZ]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks]

/-! ### Structural facts of the staircase blocks -/

/-- Action form of the intertwiner: `W` computes staircase
coordinates. -/
lemma stairW_mulVec (x : Fin n → ℝ) :
    S.stairW *ᵥ x = fun i => S.staircaseBasis.repr x i := by
  have hMulVec := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (Fin n))
    S.staircaseBasis LinearMap.id x
  rw [LinearMap.id_apply] at hMulVec
  have hbasisFun_repr : ⇑((Pi.basisFun ℝ (Fin n)).repr x) = x := by
    funext j
    simp
  rw [hbasisFun_repr] at hMulVec
  exact hMulVec

/-! ### Orthonormality payoff (B13): the intertwiner's rows are the basis -/

/-- The rows of `W` are the (orthonormal) staircase vectors: the dual basis
of an orthonormal basis is itself. -/
lemma stairW_row_eq_basis (i : Fin S.rk1 ⊕ Fin S.rk2) :
    (fun j => S.stairW i j) = S.staircaseBasis i := by
  funext j
  have hrepr_col := congrFun (S.stairW_mulVec (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hrepr_col
  rw [hrepr_col, staircaseBasis_repr_eq_dot]
  simp [dotProduct, Pi.single_apply]

/-- **Norm-free antistable coordinates**: `‖Wᵀ(0,w)‖₂² = ‖w‖₂²`. -/
lemma transposeW_elim_dot_self (w : Fin S.rk2 → ℝ) :
    (S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.rk1 → ℝ) w)
      ⬝ᵥ (S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.rk1 → ℝ) w) = w ⬝ᵥ w := by
  have transposeW_elim_eq_sum : ∀ (w : Fin S.rk2 → ℝ),
      S.stairWᵀ *ᵥ Sum.elim (0 : Fin S.rk1 → ℝ) w = ∑ j, w j • S.staircaseBasis (Sum.inr j) := by
    intro w
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← congrFun (S.stairW_row_eq_basis (Sum.inr j)) k]
    ring
  rw [transposeW_elim_eq_sum]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, staircaseBasis_apply, stairVec_dot, Sum.inr.injEq, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [dotProduct]

/-- The transformed stable projection. -/
private noncomputable def stairPs :
    Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  S.stairW * stabProj S.A * S.stairWinv

/-- The transformed antistable projection. -/
private noncomputable def stairPa :
    Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  S.stairW * antiProj S.A * S.stairWinv

/-- Entry form of block triangularity. -/
lemma stairA_inr_inl (i : Fin S.rk2) (j : Fin S.rk1) :
    S.stairA (Sum.inr i) (Sum.inl j) = 0 := by
  have h := congrFun (congrFun S.stairA_toBlocks₂₁ i) j
  simpa [Matrix.toBlocks₂₁] using h

/-- The complexified staircase matrix in block form. -/
lemma stairA_c_blocks :
    complexify S.stairA = Matrix.fromBlocks
      (complexify S.stairA.toBlocks₁₁) (complexify S.stairA.toBlocks₁₂)
      0 (complexify S.stairA.toBlocks₂₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.fromBlocks, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₂, stairA_inr_inl]

lemma stairA_c_comm :
    complexify S.stairA * complexify S.stairW
      = complexify S.stairW * complexify S.A := by
  rw [← complexify_mul, ← complexify_mul, stairA_conj]

/-- The `inr` rows of the staircase stable projection vanish: `stabProj` lands
in the stabilizable subspace, whose second-block coordinates are zero. -/
private lemma stairPs_inr_row (i : Fin S.rk2) (j : Fin S.rk1 ⊕ Fin S.rk2) :
    S.stairPs (Sum.inr i) j = 0 := by
  have hPs_col : S.stairPs *ᵥ Pi.single j 1
      = S.stairW *ᵥ (stabProj S.A *ᵥ (S.stairWinv *ᵥ Pi.single j 1)) := by
    unfold stairPs
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstab_mem : stabProj S.A *ᵥ (S.stairWinv *ᵥ Pi.single j 1)
      ∈ S.stabilizableSub :=
    Submodule.mem_sup_right ⟨S.stairWinv *ᵥ Pi.single j 1, rfl⟩
  have hentry_zero : (S.stairPs *ᵥ Pi.single j 1) (Sum.inr i) = 0 := by
    rw [hPs_col, stairW_mulVec]
    exact S.staircaseBasis_repr_inr_eq_zero hstab_mem i
  rw [Matrix.mulVec_single_one] at hentry_zero
  exact hentry_zero

/-- Complexified corollary: applied to any vector, the `inr` block of
`stairPs_c *ᵥ z` vanishes. -/
private lemma stairPs_c_mulVec_inr (z : (Fin S.rk1 ⊕ Fin S.rk2) → ℂ)
    (i : Fin S.rk2) : (complexify S.stairPs *ᵥ z) (Sum.inr i) = 0 := by
  simp [Matrix.mulVec, dotProduct, S.stairPs_inr_row]

/-- D1a(i): every eigenvalue of the second diagonal block is
antistable. -/
theorem stairA₂_antistable :
    ∀ μ ∈ spectrum ℂ (complexify S.stairA.toBlocks₂₂), 1 ≤ ‖μ‖ := by
  have stairPs_add_stairPa : S.stairPs + S.stairPa = 1 := by
    unfold stairPs stairPa
    rw [← Matrix.add_mul, ← Matrix.mul_add, stabProj_add_antiProj,
      Matrix.mul_one, stairW_mul_stairWinv]
  have stairPa_add_stairPs : S.stairPa + S.stairPs = 1 := by
    rw [add_comm]; exact stairPs_add_stairPa
  intro μ hμ
  by_contra hlt
  push Not at hlt  -- push negation: `hlt : ‖μ‖ < 1`
  -- stage: extract an eigenvector `v` for `μ` in the second diagonal block.
  have hspec : μ ∈ spectrum ℂ
      (Matrix.toLin' (complexify S.stairA.toBlocks₂₂)) := by
    rw [Matrix.spectrum_toLin']
    exact hμ
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    hspec).exists_hasEigenvector
  have hAv : complexify S.stairA.toBlocks₂₂ *ᵥ v = μ • v := by
    have hEig := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at hEig
  have hvne : v ≠ 0 := hv.2
  -- stage: lift `v` to the second block of the full space as `y = (0, v)`.
  set y : (Fin S.rk1 ⊕ Fin S.rk2) → ℂ := Sum.elim 0 v with hy
  -- stage: `stairPa` fixes the second block of `y`, since `stairPa = 1 - stairPs`
  --        and the `inr` rows of `stairPs` vanish.
  have hPay : ∀ i, (complexify S.stairPa *ᵥ y) (Sum.inr i) = v i := by
    intro i
    have hPa_eq_one_sub_Ps : complexify S.stairPa = 1 - complexify S.stairPs := by
      rw [eq_sub_iff_add_eq, ← complexify_one, ← complexify_add,
        stairPa_add_stairPs]
    rw [hPa_eq_one_sub_Ps, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec,
      S.stairPs_c_mulVec_inr, sub_zero]
    simp [hy]
  -- stage: transfer the identity `antiPoly(A) * antiProj(A) = 0`
  --        through the intertwiner to `antiPoly(stairA) * stairPa = 0`.
  have hann : Polynomial.aeval (complexify S.stairA)
      (antiPoly (complexify S.A)) * complexify S.stairPa = 0 := by
    have hstairPa_conj : complexify S.stairPa = complexify S.stairW
        * complexify (antiProj S.A) * complexify S.stairWinv := by
      unfold stairPa
      rw [← complexify_mul, ← complexify_mul]
    rw [hstairPa_conj]
    calc Polynomial.aeval (complexify S.stairA)
          (antiPoly (complexify S.A))
          * (complexify S.stairW * complexify (antiProj S.A)
            * complexify S.stairWinv)
        = (Polynomial.aeval (complexify S.stairA)
            (antiPoly (complexify S.A)) * complexify S.stairW)
          * (complexify (antiProj S.A) * complexify S.stairWinv) := by
          simp only [Matrix.mul_assoc]
      _ = (complexify S.stairW * Polynomial.aeval (complexify S.A)
            (antiPoly (complexify S.A)))
          * (complexify (antiProj S.A) * complexify S.stairWinv) := by
          rw [aeval_intertwine S.stairA_c_comm]
      _ = complexify S.stairW
          * ((Polynomial.aeval (complexify S.A)
              (antiPoly (complexify S.A)) * complexify (antiProj S.A))
            * complexify S.stairWinv) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [antiPoly_mul_antiProj, Matrix.zero_mul, Matrix.mul_zero]
  -- stage: apply the annihilator to `y` and restrict to the second block,
  --        using block-triangularity of polynomials in `stairA_c`.
  have hann_on_y : Polynomial.aeval (complexify S.stairA)
      (antiPoly (complexify S.A)) *ᵥ (complexify S.stairPa *ᵥ y) = 0 := by
    rw [Matrix.mulVec_mulVec, hann, Matrix.zero_mulVec]
  obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
    (complexify S.stairA.toBlocks₁₁) (complexify S.stairA.toBlocks₁₂)
    (complexify S.stairA.toBlocks₂₂) (antiPoly (complexify S.A))
  rw [S.stairA_c_blocks, hX] at hann_on_y
  have hantiPoly_v : Polynomial.aeval (complexify S.stairA.toBlocks₂₂)
      (antiPoly (complexify S.A)) *ᵥ v = 0 := by
    funext i
    have hann_inr := congrFun hann_on_y (Sum.inr i)
    rw [Matrix.fromBlocks_mulVec] at hann_inr
    simp only [Sum.elim_inr, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add] at hann_inr
    have hPay_restrict : ((complexify S.stairPa *ᵥ y) ∘ Sum.inr) = v := by
      funext k
      exact hPay k
    rw [hPay_restrict] at hann_inr
    exact hann_inr
  -- stage: eigenvalue calculus forces `antiPoly(μ) = 0`, contradicting `‖μ‖ < 1`.
  rw [aeval_mulVec_eigenvector hAv] at hantiPoly_v
  have hantiPoly_root : Polynomial.eval μ (antiPoly (complexify S.A)) = 0 := by
    by_contra hne
    exact hvne (by
      rcases smul_eq_zero.mp hantiPoly_v with hval | hv_zero
      · exact absurd hval hne
      · exact hv_zero)
  exact antiPoly_root_ge (Polynomial.IsRoot.def.mpr hantiPoly_root) hlt

/-! ### Stabilizability of the first block (D1a(ii)) -/

private lemma dot_mulVec_transpose {α β : Type*} [Fintype α] [Fintype β]
    (φ : α → ℂ) (M : Matrix α β ℂ) (w : β → ℂ) :
    φ ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ φ) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.transpose_transpose M, Matrix.vecMul_transpose,
    Matrix.transpose_transpose]

/-- The noise input restricted to the first block. -/
noncomputable def stairG₁ : Matrix (Fin S.rk1) (Fin m) ℝ :=
  S.stairG.submatrix Sum.inl id

/-- The complex first-block coordinates of a real vector. -/
private lemma coordsC_eq (x : Fin n → ℝ) :
    (fun i => (S.staircaseBasis.repr x (Sum.inl i) : ℂ))
      = fun i => (complexify S.stairW *ᵥ complexifyVec x) (Sum.inl i) := by
  funext i
  rw [complexify_mulVec, stairW_mulVec]
  rfl

/-- The first-block pairing functional, as an additive map. -/
private noncomputable def pairAddHom (φ : Fin S.rk1 → ℂ) :
    (Fin n → ℝ) →+ ℂ where
  toFun x := φ ⬝ᵥ fun i => (S.staircaseBasis.repr x (Sum.inl i) : ℂ)
  map_zero' := by
    simp [dotProduct]
  map_add' x y := by
    simp only [map_add, Finsupp.add_apply, Complex.ofReal_add,
      dotProduct, mul_add]
    rw [Finset.sum_add_distrib]

/-- Left eigenvectors orthogonal to the noise kill each reachability
term. -/
private lemma pair_reach_term {μ : ℂ} {φ : Fin S.rk1 → ℂ}
    (hAφ : (complexify S.stairA.toBlocks₁₁)ᵀ *ᵥ φ = μ • φ)
    (hGφ : (complexify S.stairG₁)ᵀ *ᵥ φ = 0)
    (k : ℕ) (u : Fin m → ℝ) :
    S.pairAddHom φ ((S.A ^ k * S.G) *ᵥ u) = 0 := by
  -- The intertwiner passes to arbitrary powers of `A`.
  have stairW_mul_pow : ∀ (j : ℕ), S.stairW * S.A ^ j = S.stairA ^ j * S.stairW := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc S.stairW * S.A ^ (j + 1)
          = (S.stairW * S.A ^ j) * S.A := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = S.stairA ^ j * (S.stairW * S.A) := by
            rw [ih, Matrix.mul_assoc]
        _ = S.stairA ^ j * (S.stairA * S.stairW) := by
            rw [← stairA_conj]
        _ = S.stairA ^ (j + 1) * S.stairW := by
            rw [pow_succ, Matrix.mul_assoc]
  -- Powers of `stairA_c` inherit block-triangularity from `stairA_c` itself.
  have stairA_c_pow_blocks : ∀ (k : ℕ),
      ∃ X : Matrix (Fin S.rk1) (Fin S.rk2) ℂ, complexify S.stairA ^ k
        = Matrix.fromBlocks (complexify S.stairA.toBlocks₁₁ ^ k) X 0
          (complexify S.stairA.toBlocks₂₂ ^ k) := by
    intro k
    obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
      (complexify S.stairA.toBlocks₁₁) (complexify S.stairA.toBlocks₁₂)
      (complexify S.stairA.toBlocks₂₂) (Polynomial.X ^ k)
    refine ⟨X, ?_⟩
    rw [map_pow, Polynomial.aeval_X] at hX
    rw [S.stairA_c_blocks, hX, map_pow, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_X]
  -- The noise enters only the first block: `stairG_c *ᵥ u` has `inr` block zero,
  -- while its `inl` block is definitionally `stairG₁_c *ᵥ u`.
  have stairG_c_mulVec_inr : ∀ (u : Fin m → ℂ) (i : Fin S.rk2),
      (complexify S.stairG *ᵥ u) (Sum.inr i) = 0 := by
    intro u i
    simp [Matrix.mulVec, dotProduct, stairG_inr_eq_zero]
  show φ ⬝ᵥ (fun i =>
    (S.staircaseBasis.repr ((S.A ^ k * S.G) *ᵥ u) (Sum.inl i) : ℂ)) = 0
  rw [coordsC_eq]
  -- stage: rewrite `W ·ᵥ (A^k G u)` as `stairA^k ·ᵥ (stairG ·ᵥ u)` after complexifying.
  have hstairW_mul_reach : S.stairW * (S.A ^ k * S.G) = S.stairA ^ k * S.stairG := by
    rw [← Matrix.mul_assoc, stairW_mul_pow, Matrix.mul_assoc,
      ← stairG_eq]
  have hreach_coord : complexify S.stairW *ᵥ complexifyVec ((S.A ^ k * S.G) *ᵥ u)
      = complexify S.stairA ^ k
          *ᵥ (complexify S.stairG *ᵥ complexifyVec u) := by
    calc complexify S.stairW *ᵥ complexifyVec ((S.A ^ k * S.G) *ᵥ u)
        = complexify S.stairW
            *ᵥ (complexify (S.A ^ k * S.G) *ᵥ complexifyVec u) := by
          conv_rhs => rw [complexify_mulVec]
      _ = complexify (S.stairW * (S.A ^ k * S.G))
            *ᵥ complexifyVec u := by
          rw [Matrix.mulVec_mulVec, ← complexify_mul]
      _ = complexify (S.stairA ^ k * S.stairG) *ᵥ complexifyVec u := by
          rw [hstairW_mul_reach]
      _ = complexify S.stairA ^ k
            *ᵥ (complexify S.stairG *ᵥ complexifyVec u) := by
          rw [complexify_mul, complexify_pow, Matrix.mulVec_mulVec]
  simp only [hreach_coord]
  -- stage: collapse to the first block using triangularity and vanishing of `inr` noise.
  obtain ⟨X, hX⟩ := stairA_c_pow_blocks k
  simp only [hX, Matrix.fromBlocks_mulVec, Sum.elim_inl]
  have hg_inr : ((complexify S.stairG *ᵥ complexifyVec u) ∘ Sum.inr)
      = (0 : Fin S.rk2 → ℂ) :=
    funext fun i => stairG_c_mulVec_inr _ i
  have hg_inl : ((complexify S.stairG *ᵥ complexifyVec u) ∘ Sum.inl)
      = complexify S.stairG₁ *ᵥ complexifyVec u := rfl
  simp only [hg_inr, hg_inl, Matrix.mulVec_zero, add_zero]
  show φ ⬝ᵥ (complexify S.stairA.toBlocks₁₁ ^ k
    *ᵥ (complexify S.stairG₁ *ᵥ complexifyVec u)) = 0
  -- stage: transpose‐pair with `φ` and use both left-eigenvector hypotheses.
  rw [dot_mulVec_transpose]
  have hAφ_pow := aeval_mulVec_eigenvector hAφ (Polynomial.X ^ k)
  rw [map_pow, Polynomial.aeval_X, Polynomial.eval_pow,
    Polynomial.eval_X] at hAφ_pow
  rw [Matrix.transpose_pow, hAφ_pow, smul_dotProduct,
    dot_mulVec_transpose, hGφ, zero_dotProduct, smul_zero]

/-- Left eigenvectors at antistable eigenvalues kill the stable
subspace coordinates. -/
private lemma pair_stable {μ : ℂ} {φ : Fin S.rk1 → ℂ} (hμ : 1 ≤ ‖μ‖)
    (hAφ : (complexify S.stairA.toBlocks₁₁)ᵀ *ᵥ φ = μ • φ)
    {s : Fin n → ℝ} (hs : s ∈ stableSub S.A) :
    S.pairAddHom φ s = 0 := by
  show φ ⬝ᵥ (fun i =>
    (S.staircaseBasis.repr s (Sum.inl i) : ℂ)) = 0
  rw [coordsC_eq]
  set ξ : (Fin S.rk1 ⊕ Fin S.rk2) → ℂ :=
    complexify S.stairW *ᵥ complexifyVec s with hξ_def
  -- stage: since `s = stabProj A ·ᵥ w`, the stable factor annihilates `s`.
  obtain ⟨w, hw⟩ := hs
  have hstab_annihilates_s : Polynomial.aeval (complexify S.A)
      (stabPoly (complexify S.A)) *ᵥ complexifyVec s = 0 := by
    have hs_as_proj : complexifyVec s
        = complexify (stabProj S.A) *ᵥ complexifyVec w := by
      rw [← hw, show (stabProj S.A).mulVecLin w = stabProj S.A *ᵥ w
        from rfl, ← complexify_mulVec]
    rw [hs_as_proj, Matrix.mulVec_mulVec, stabPoly_mul_stabProj,
      Matrix.zero_mulVec]
  -- stage: transfer the annihilation through the intertwiner to `ξ = W_c ·ᵥ s`.
  have hstab_annihilates_ξ : Polynomial.aeval (complexify S.stairA)
      (stabPoly (complexify S.A)) *ᵥ ξ = 0 := by
    rw [hξ_def, Matrix.mulVec_mulVec, aeval_intertwine S.stairA_c_comm,
      ← Matrix.mulVec_mulVec, hstab_annihilates_s, Matrix.mulVec_zero]
  -- stage: `s` is in `stableSub ⊂ stabilizableSub`, so its `inr` coordinates vanish.
  have hξ_inr_zero : (ξ ∘ Sum.inr) = 0 := by
    funext i
    show ξ (Sum.inr i) = 0
    have hW_s_inr_zero : (S.stairW *ᵥ s) (Sum.inr i) = 0 := by
      rw [stairW_mulVec]
      exact S.staircaseBasis_repr_inr_eq_zero
        (Submodule.mem_sup_right ⟨w, hw⟩) i
    rw [hξ_def, complexify_mulVec]
    show ((S.stairW *ᵥ s) (Sum.inr i) : ℂ) = 0
    rw [hW_s_inr_zero, Complex.ofReal_zero]
  -- stage: restrict the annihilation to the first block via block-triangularity.
  obtain ⟨X, hX⟩ := aeval_fromBlocks_triangular
    (complexify S.stairA.toBlocks₁₁) (complexify S.stairA.toBlocks₁₂)
    (complexify S.stairA.toBlocks₂₂) (stabPoly (complexify S.A))
  rw [S.stairA_c_blocks, hX] at hstab_annihilates_ξ
  have hstab_annihilates_ξ_inl : Polynomial.aeval (complexify S.stairA.toBlocks₁₁)
      (stabPoly (complexify S.A)) *ᵥ (ξ ∘ Sum.inl) = 0 := by
    funext i
    have hann_row := congrFun hstab_annihilates_ξ (Sum.inl i)
    rw [Matrix.fromBlocks_mulVec] at hann_row
    simp only [Sum.elim_inl, Pi.add_apply] at hann_row
    rw [hξ_inr_zero, Matrix.mulVec_zero] at hann_row
    simpa using hann_row
  -- stage: pair with the left eigenvector; `stabPoly(μ) ≠ 0` since `‖μ‖ ≥ 1`.
  have hpair : φ ⬝ᵥ (Polynomial.aeval (complexify S.stairA.toBlocks₁₁)
      (stabPoly (complexify S.A)) *ᵥ (ξ ∘ Sum.inl)) = 0 := by
    rw [hstab_annihilates_ξ_inl]
    simp [dotProduct]
  rw [dot_mulVec_transpose, aeval_transpose,
    aeval_mulVec_eigenvector hAφ, smul_dotProduct] at hpair
  have hstabPoly_nonzero : Polynomial.eval μ (stabPoly (complexify S.A)) ≠ 0 := by
    intro hroot
    have hnorm_lt := stabPoly_root_lt (Polynomial.IsRoot.def.mpr hroot)
    linarith
  rcases smul_eq_zero.mp hpair with hstabPoly_root | hdot_zero
  · exact absurd hstabPoly_root hstabPoly_nonzero
  · exact hdot_zero

/-- D1a(ii): the first staircase block is stabilizable. -/
theorem stair_stabilizable :
    IsStabilizable (complexify S.stairA.toBlocks₁₁)
      (complexify S.stairG₁) := by
  intro μ φ hμ hAφ hGφ
  -- stage: `φ` annihilates the whole stabilizable subspace (reach + stable summand-wise).
  have pairAddHom_vanishes_on_stab :
      ∀ x ∈ S.stabilizableSub, S.pairAddHom φ x = 0 := by
    intro x hx
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hx
    rw [← hrs, map_add]
    have hpair_reach : S.pairAddHom φ r = 0 := by
      obtain ⟨us, hus⟩ := hr
      rw [← hus, show S.realReachMap us
        = ∑ j : Fin n, (S.A ^ (j : ℕ) * S.G) *ᵥ us j from rfl, map_sum]
      exact Finset.sum_eq_zero fun j _ => S.pair_reach_term hAφ hGφ _ _
    rw [hpair_reach, S.pair_stable hμ hAφ hs, add_zero]
  -- stage: evaluate at the first-block basis vector; the coordinate is `φ j`.
  funext j
  have hstab_basis :=
    pairAddHom_vanishes_on_stab (S.staircaseBasis (Sum.inl j))
      (S.staircaseBasis_inl_mem j)
  have hpair_basis : S.pairAddHom φ (S.staircaseBasis (Sum.inl j)) = φ j := by
    show φ ⬝ᵥ (fun i => (S.staircaseBasis.repr
      (S.staircaseBasis (Sum.inl j)) (Sum.inl i) : ℂ)) = φ j
    simp [dotProduct, Basis.repr_self, Finsupp.single_apply,
      Sum.inl.injEq, apply_ite (Complex.ofReal)]
  rw [hpair_basis] at hstab_basis
  show φ j = 0
  exact hstab_basis

/-- The pulled-back test vector annihilates the stabilizable
subspace. -/
lemma transposeW_elim_mem_uucSub (v₂ : Fin S.rk2 → ℝ) :
    S.stairWᵀ *ᵥ Sum.elim 0 v₂ ∈ S.uucSub := by
  intro u hu
  rw [dotProduct_mulVec_eq, Matrix.transpose_transpose, stairW_mulVec]
  simp [dotProduct, Fintype.sum_sum_type,
    S.staircaseBasis_repr_inr_eq_zero hu]

/-! ### Second-block coordinates as membership in the stabilizable subspace -/

/-- Membership in the stabilizable subspace is vanishing of the
second-block coordinates. -/
lemma mem_stabilizableSub_iff_inr (x : Fin n → ℝ) :
    x ∈ S.stabilizableSub ↔ ∀ i, (S.stairW *ᵥ x) (Sum.inr i) = 0 := by
  -- Reconstruct `x` from its coordinates; when `inr` coords vanish, only the
  -- first-block basis vectors — all in `stabilizableSub` — contribute.
  have mem_of_repr_inr_eq_zero : ∀ {x : Fin n → ℝ} (hx : ∀ i,
      S.staircaseBasis.repr x (Sum.inr i) = 0), x ∈ S.stabilizableSub := by
    intro x hx
    rw [← S.staircaseBasis.sum_repr x, Fintype.sum_sum_type]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      rw [staircaseBasis_apply]
      exact S.stairVec_inl_mem i
    · refine Submodule.sum_mem _ fun i _ => ?_
      rw [hx i, zero_smul]
      exact Submodule.zero_mem _
  constructor
  · intro hx i
    rw [stairW_mulVec]
    exact S.staircaseBasis_repr_inr_eq_zero hx i
  · intro hx
    refine mem_of_repr_inr_eq_zero fun i => ?_
    have hrepr := hx i
    rw [stairW_mulVec] at hrepr
    exact hrepr

end GeneralSystem

end Estimation
