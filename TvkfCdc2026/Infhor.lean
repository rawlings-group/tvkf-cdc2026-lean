import RawLeans.Estimation.EstimateCoordinates
import RawLeans.Estimation.InfiniteHorizon
import RawLeans.Estimation.StaircaseLQ
import TvkfCdc2026.IOSS
import RawLeans.Matrix.Pseudoinverse
import TvkfCdc2026.StabilizingCost

/-!
# `lem:unibounded` and `prop:infhor` (Rawlings, Quah, Müller 2026)

The infinite-horizon limit of the full-information problem, with the
paper's hypothesis split: the value bound (`lem:unibounded`) and the
optimizer and value limits (`it:zlim`, `it:Vlim`) under C2 alone, and
the terminal-error transfer (`it:xTT`) under C1 ∧ C2. The last section
states `prop:infhor` in the paper's variables `(χ(0), ω)`.
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### The paper's candidate for `lem:unibounded` (steps (a)–(c))

`paper.tex:1006–1032`: partition the kernel basis `U₂` of `Σ₀`
conformably with the staircase blocks, `U₂ = [U₁₂' U₂₂']'`; C2 makes
`U₁₂` full column rank, so `U₁₂'` has independent rows and the
constraint `U₁₂'(χ₁(0) − x̄₁₀) = −U₂₂'(χ₂(0) − x̄₂₀)` is solvable for every
`χ₂(0)`; the candidate is `χ₂(0) = x₂(0)`,
`χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`. In error coordinates
(`e = x − χ`, `a = x(0) − x̄₀`) and staircase blocks:
`e₁(0) = a₁ + (U₁₂')†U₂₂' a₂`, `e₂(0) = 0`. -/

/-- The kernel basis in staircase coordinates: `U₂ᵀ v = kerT (W v)`. -/
private noncomputable def kerT :
    Matrix (S.hSig0.1.KerIdx) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
  (S.hSig0.1.kerEigenvectors)ᵀ * S.stairWinv

/-- `U₁₂ᵀ`: the stabilizable-block columns of `kerT`. -/
private noncomputable def kerT₁ : Matrix (S.hSig0.1.KerIdx) (Fin S.stabDim) ℝ :=
  S.kerT.submatrix id Sum.inl

/-- `U₂₂ᵀ`: the antistable-block columns of `kerT`. -/
private noncomputable def kerT₂ : Matrix (S.hSig0.1.KerIdx) (Fin S.uucDim) ℝ :=
  S.kerT.submatrix id Sum.inr

/-- **Steps (a)–(b): under C2, `U₁₂` has independent columns**, i.e.
`U₁₂ᵀ` is surjective — a vector `U₂w` with vanishing stabilizable block
lies in `ker Σ₀ ∩ uuc`, hence is `0`, hence `w = 0`. -/
theorem kerT₁_surjective (hC2 : S.PriorKerDisjointUUC) :
    Function.Surjective S.kerT₁.mulVecLin := by
  -- stage: `U₁₂ᵀ` injective on rows, i.e. `kerT₁ᵀ` has trivial kernel
  have hkerT₁t_inj : Function.Injective (S.kerT₁ᵀ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [Matrix.mulVecLin_apply] at hw
    -- staircase image of `U₂ w`; the stabilizable block vanishes by `hw`
    set y : Fin S.stabDim ⊕ Fin S.uucDim → ℝ :=
      S.stairWinvᵀ *ᵥ (S.hSig0.1.kerEigenvectors *ᵥ w) with hy_def
    have hblk₁_zero : Matrix.blk₁ y = 0 := by
      funext i
      have hrow_zero := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kerT₁,
        kerT, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Pi.zero_apply] at hrow_zero
      simp only [Matrix.blk₁, Function.comp, hy_def, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      refine Eq.trans ?_ hrow_zero
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    -- `y = (0, blk₂ y)`, so `U₂ w = stairWᵀ y` lies in the uuc subspace
    have hy_split : y = Sum.elim (0 : Fin S.stabDim → ℝ) (Matrix.blk₂ y) := by
      funext i
      cases i with
      | inl i => exact congrFun hblk₁_zero i
      | inr i => rfl
    have hstairW_y : S.stairWᵀ *ᵥ y = S.hSig0.1.kerEigenvectors *ᵥ w := by
      rw [hy_def, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        S.stairWinv_mul_stairW, Matrix.transpose_one, Matrix.one_mulVec]
    have hU₂w_uuc : S.hSig0.1.kerEigenvectors *ᵥ w ∈ S.unstableUncontrollableSubspace := by
      rw [← hstairW_y, hy_split]
      exact S.transposeW_elim_mem_unstableUncontrollableSubspace _
    -- stage: `U₂ w ∈ ker Σ₀ ∩ uuc`, so C2 forces `U₂ w = 0` and hence `w = 0`
    have hU₂w_ker : S.Sig0 *ᵥ (S.hSig0.1.kerEigenvectors *ᵥ w) = 0 :=
      (IsHermitian.mulVec_eq_zero_iff_exists_kerEigenvectors S.hSig0.1 _).mpr ⟨w, rfl⟩
    have hU₂w_zero := hC2 _ hU₂w_ker hU₂w_uuc
    have hw_from_U₂w : w = (S.hSig0.1.kerEigenvectors)ᵀ *ᵥ (S.hSig0.1.kerEigenvectors *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, IsHermitian.kerEigenvectors_transpose_mul_self, Matrix.one_mulVec]
    rw [hw_from_U₂w, hU₂w_zero, Matrix.mulVec_zero]
  -- stage: rank saturation gives surjectivity of `kerT₁`
  have hrank_transpose : S.kerT₁ᵀ.rank = Fintype.card (S.hSig0.1.KerIdx) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hkerT₁t_inj]
    simp
  have hrank_full : S.kerT₁.rank = Fintype.card (S.hSig0.1.KerIdx) := by
    rw [← Matrix.rank_transpose]; exact hrank_transpose
  have hrange_top : LinearMap.range S.kerT₁.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank] at *
    rw [hrank_full]
    simp
  exact LinearMap.range_eq_top.mp hrange_top

/-- The Moore–Penrose pseudoinverse `(U₁₂ᵀ)†`. -/
private noncomputable def kerT₁pinv : Matrix (Fin S.stabDim) (S.hSig0.1.KerIdx) ℝ :=
  Matrix.pinv S.kerT₁

/-- **The paper's candidate (step (c))**, error coordinates, staircase
blocks: `e₁(0) = a₁ + (U₁₂ᵀ)†U₂₂ᵀ a₂`, `e₂(0) = 0` — that is
`χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`, `χ₂(0) = x₂(0)`. -/
private noncomputable def paperCandidate (a : Fin n → ℝ) : Fin n → ℝ :=
  S.stairWinv *ᵥ Sum.elim
    (Matrix.blk₁ (S.stairW *ᵥ a)
      + (S.kerT₁pinv * S.kerT₂) *ᵥ Matrix.blk₂ (S.stairW *ᵥ a)) 0

private lemma stairW_paperCandidate (a : Fin n → ℝ) :
    S.stairW *ᵥ S.paperCandidate a = Sum.elim
      (Matrix.blk₁ (S.stairW *ᵥ a)
        + (S.kerT₁pinv * S.kerT₂) *ᵥ Matrix.blk₂ (S.stairW *ᵥ a)) 0 := by
  unfold paperCandidate
  rw [Matrix.mulVec_mulVec, S.stairW_mul_stairWinv, Matrix.one_mulVec]

/-- The candidate's prior deviation in staircase blocks: the paper's
`[(U₁₂')†U₂₂'(x₂(0) − x̄₂₀) ; x₂(0) − x̄₂₀]` (error coordinates flip the
sign of the second block). -/
private lemma stairW_paperCandidate_sub (a : Fin n → ℝ) :
    S.stairW *ᵥ (S.paperCandidate a - a) = Sum.elim
      ((S.kerT₁pinv * S.kerT₂) *ᵥ Matrix.blk₂ (S.stairW *ᵥ a))
      (-(Matrix.blk₂ (S.stairW *ᵥ a))) := by
  rw [Matrix.mulVec_sub, S.stairW_paperCandidate]
  funext i
  cases i with
  | inl i =>
    simp only [Pi.sub_apply, Sum.elim_inl, Pi.add_apply, Matrix.blk₁,
      Function.comp]
    ring
  | inr i =>
    simp only [Pi.sub_apply, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply,
      Matrix.blk₂, Function.comp]
    ring

/-- The candidate satisfies the ℙ_T constraint — the displayed
`U₁₂'(χ₁(0) − x̄₁₀) = −U₂₂'(χ₂(0) − x̄₂₀)`, closed by `U₁₂ᵀ(U₁₂ᵀ)† = I`. -/
theorem paperCandidate_feasible (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    S.Feasible a (S.paperCandidate a) := by
  have kerT_mulVec_blocks : ∀ (w : Fin S.stabDim ⊕ Fin S.uucDim → ℝ),
      S.kerT *ᵥ w = S.kerT₁ *ᵥ Matrix.blk₁ w + S.kerT₂ *ᵥ Matrix.blk₂ w := by
    intro w
    funext j
    simp only [kerT₁, kerT₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.submatrix_apply, id_eq, Matrix.blk₁, Matrix.blk₂,
      Function.comp, Pi.add_apply]
  have U₂t_mulVec_eq_kerT : ∀ (v : Fin n → ℝ),
      (S.hSig0.1.kerEigenvectors)ᵀ *ᵥ v = S.kerT *ᵥ (S.stairW *ᵥ v) := by
    intro v
    unfold kerT
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, S.stairWinv_mul_stairW,
      Matrix.mul_one]
  have kerT₁_mul_pinv : S.kerT₁ * S.kerT₁pinv = 1 :=
    (Matrix.isPinv_pinv S.kerT₁).mul_self_eq_one_of_surjective (S.kerT₁_surjective hC2)
  rw [S.feasible_iff_range,
    IsHermitian.mem_range_iff_kerEigenvectors_transpose_mulVec_eq_zero S.hSig0.1,
    U₂t_mulVec_eq_kerT]
  rw [S.stairW_paperCandidate_sub, kerT_mulVec_blocks, Matrix.blk₁_sumElim,
    Matrix.blk₂_sumElim,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    kerT₁_mul_pinv, Matrix.one_mul, add_neg_cancel]

/-- Step (d): the candidate error has zero antistable block, so it lies
in the stabilizable subspace (`e₂(j) = 0` for all `j`). -/
theorem paperCandidate_mem_stabilizableSub (a : Fin n → ℝ) :
    S.paperCandidate a ∈ S.stabilizableSubspace := by
  rw [S.mem_stabilizableSubspace_iff_inr]
  intro i
  rw [S.stairW_paperCandidate]
  rfl

/-- The C2-only uniform value bound, general coordinates
(`lem:unibounded`), by the paper's route on the paper's canonical form:
the antistable coordinates are fully feasible under C2 (the `U₂/E₂`
independence argument), the candidate kills them, and a stabilizing
feedback on the paper's `(A₁, G₁, C₁)` bounds the remaining rollout
(read off the orthonormal staircase, no decoupling congruence).
The bound is proved with the paper's constants exactly:
`c_d = c_c‖[I  (U₁₂')†U₂₂']‖₂²`, `c_e = ‖[(U₁₂')†U₂₂' ; I]‖₂²/(2λ̲(Σ̃₀))`,
`c_v = c_d + c_e`, exported as such with `c_v ≥ 0` — the paper's `c_v`
can vanish (`Σ₀ = 0` and a zero-cost stabilizable block), and since the
the lemma states `c_v ≥ 0`. -/
theorem exists_value_bound_C2 (hC2 : S.PriorKerDisjointUUC) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : Fin n → ℝ) (T : ℕ),
      S.value a T ≤ c * norm₂ a ^ 2 := by
  have norm₂_blk₁_paperCandidate_le : ∀ (a : Fin n → ℝ),
      norm₂ (Matrix.blk₁ (S.stairW *ᵥ S.paperCandidate a))
        ≤ opNorm₂ (Matrix.fromCols (1 : Matrix (Fin S.stabDim) (Fin S.stabDim) ℝ) (S.kerT₁pinv * S.kerT₂))
          * norm₂ a := by
    intro a
    rw [S.stairW_paperCandidate, Matrix.blk₁_sumElim]
    -- read `blk₁(paperCandidate)` as the stacked matrix `[I  (U₁₂ᵀ)†U₂₂ᵀ]` acting on `Wa`
    have hstackW_mulVec : Matrix.blk₁ (S.stairW *ᵥ a)
        + (S.kerT₁pinv * S.kerT₂) *ᵥ Matrix.blk₂ (S.stairW *ᵥ a)
        = Matrix.fromCols (1 : Matrix (Fin S.stabDim) (Fin S.stabDim) ℝ)
            (S.kerT₁pinv * S.kerT₂) *ᵥ (S.stairW *ᵥ a) := by
      conv_rhs => rw [← Matrix.sumElim_blk (S.stairW *ᵥ a)]
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    rw [hstackW_mulVec]
    refine (norm₂_mulVec_le _ _).trans (le_of_eq ?_)
    rw [norm₂_eq_of_dotProduct_eq (S.stairW_mulVec_dot_self a)]
  have stairA₁_stabilizable :
      IsStabilizable (complexify S.stairA.toBlocks₁₁) (complexify S.stairG₁) := by
    exact S.stair_stabilizable
  classical
  -- **step (e), `eq:cc` on the paper's block system `(A₁, G₁, C₁)`**: the
  -- stabilizing feedback and its Lyapunov cost `½x₀'Sx₀ ≤ c_c|x₀|₂²`
  have hstab : IsStabilizable (complexify S.stairLQ.A) (complexify S.stairLQ.B) := by
    rw [stairLQ_A, stairLQ_B, complexify_neg]
    exact stairA₁_stabilizable.neg
  obtain ⟨Kt, _hKt, Sl, hSl, _hlyap, _huniq, _hinf, hcc⟩ := S.stairLQ.eq_cc hstab
  -- the paper's `c_c = ½λ̄(S)`
  set cc : ℝ := (1 / 2) * eigMax hSl.1
  have hcc0 : 0 ≤ cc := mul_nonneg (by norm_num) (PosSemidef.eigMax_nonneg hSl)
  -- cost ≤ Lyapunov energy ≤ eigenvalue bound (two halves of `eq_cc`)
  have hbcost : ∀ (y : Fin S.stabDim → ℝ) (T : ℕ),
      (1 / 2) * S.stairLQ.cost y
          (fun j => Kt *ᵥ ((S.stairLQ.A + S.stairLQ.B * Kt) ^ j *ᵥ y)) T
        ≤ cc * (y ⬝ᵥ y) :=
    fun y T => (hcc y T).1.trans (hcc y T).2
  -- **the paper's constants**: `c_d = c_c‖[I  (U₁₂')†U₂₂']‖₂²`,
  -- `c_e = ‖[(U₁₂')†U₂₂' ; I]‖₂²/(2λ̲(Σ̃₀))`, `c_v = c_d + c_e`
  set K : Matrix (Fin S.stabDim) (Fin S.uucDim) ℝ := S.kerT₁pinv * S.kerT₂ with hK
  set Md : Matrix (Fin S.stabDim) (Fin S.stabDim ⊕ Fin S.uucDim) ℝ :=
    Matrix.fromCols (1 : Matrix (Fin S.stabDim) (Fin S.stabDim) ℝ) K with hMd
  set Me : Matrix (Fin S.stabDim ⊕ Fin S.uucDim) (Fin S.uucDim) ℝ :=
    Matrix.fromRows K (1 : Matrix (Fin S.uucDim) (Fin S.uucDim) ℝ) with hMe
  set cd : ℝ := cc * opNorm₂ Md ^ 2 with hcd
  set ce : ℝ := opNorm₂ Me ^ 2 / (2 * S.hSig0.1.minPosEigenvalue) with hce
  have hm : 0 ≤ S.hSig0.1.minPosEigenvalue :=
    Matrix.PosSemidef.minPosEigenvalue_nonneg S.hSig0
  have hcd0 : 0 ≤ cd := mul_nonneg hcc0 (sq_nonneg _)
  have hce0 : 0 ≤ ce := div_nonneg (sq_nonneg _) (by positivity)
  have hcv : ∀ (a : Fin n → ℝ) (T : ℕ), S.value a T ≤ (cd + ce) * norm₂ a ^ 2 := by
    intro a T
    -- **the paper's candidate** (steps (a)–(c)): `χ₂(0) = x₂(0)`,
    -- `χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`
    set e₀ : Fin n → ℝ := S.paperCandidate a with he₀
    have hfeas : S.Feasible a e₀ := S.paperCandidate_feasible hC2 a
    have hmem : e₀ ∈ S.stabilizableSubspace := S.paperCandidate_mem_stabilizableSub a
    -- `x₂ = x₂(0) − x̄₂₀`, with `|x₂|₂² ≤ |Wa|₂² = |a|₂²`
    set x₂ : Fin S.uucDim → ℝ := Matrix.blk₂ (S.stairW *ᵥ a) with hx₂
    have hx₂le : x₂ ⬝ᵥ x₂ ≤ a ⬝ᵥ a := by
      rw [← S.stairW_mulVec_dot_self a]
      exact Matrix.blk₂_dotProduct_self_le _
    -- **step (f)**: `ℓ_x(χ(0) − x̄₀) ≤ c_e|x₂|₂²` through `λ̲(Σ̃₀)` (eq:quadbound
    -- on `Σ₀†` over its range) and the paper's stacked matrix
    have hprior : S.priorPenalty a e₀ ≤ ce * (x₂ ⬝ᵥ x₂) := by
      unfold priorPenalty
      have hrange : ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
        (S.feasible_iff_range a e₀).mp hfeas
      have hquad_symmPinv := Matrix.PosSemidef.quadForm_symmPinv_le_of_range S.hSig0 hrange
      -- deviation lies in the paper's stacked form `[(U₁₂ᵀ)†U₂₂ᵀ ; I] x₂`
      have hdev_norm : (e₀ - a) ⬝ᵥ (e₀ - a) = (Me *ᵥ x₂) ⬝ᵥ (Me *ᵥ x₂) := by
        rw [← S.stairW_mulVec_dot_self (e₀ - a), he₀, S.stairW_paperCandidate_sub, hMe,
          Matrix.fromRows_mulVec, Matrix.one_mulVec]
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply, neg_mul_neg]
        rfl
      have hopNorm_Me := dotProduct_mulVec_self_le Me x₂
      have hminv : 0 ≤ (S.hSig0.1.minPosEigenvalue)⁻¹ := inv_nonneg.mpr hm
      calc (1 / 2) * quadForm (symmPinv S.hSig0.1) (e₀ - a)
          ≤ (1 / 2) * ((S.hSig0.1.minPosEigenvalue)⁻¹
              * ((e₀ - a) ⬝ᵥ (e₀ - a))) :=
            mul_le_mul_of_nonneg_left hquad_symmPinv (by norm_num)
        _ = (1 / 2) * ((S.hSig0.1.minPosEigenvalue)⁻¹
              * ((Me *ᵥ x₂) ⬝ᵥ (Me *ᵥ x₂))) := by rw [hdev_norm]
        _ ≤ (1 / 2) * ((S.hSig0.1.minPosEigenvalue)⁻¹
              * (opNorm₂ Me ^ 2 * (x₂ ⬝ᵥ x₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hopNorm_Me hminv) (by norm_num)
        _ = ce * (x₂ ⬝ᵥ x₂) := by
            rw [hce]
            ring
    -- **step (e), cost side**: the candidate's error stays in the stabilizable
    -- subspace, so its cost is the block LQ cost of the stabilizing rollout,
    -- bounded by `c_c|e₁(0)|₂² ≤ c_d|a|₂²`
    set y : Fin S.stabDim → ℝ := Matrix.blk₁ (S.stairW *ᵥ e₀)
    set ω : ℕ → Fin m → ℝ := fun j =>
      Kt *ᵥ ((S.stairLQ.A + S.stairLQ.B * Kt) ^ j *ᵥ y) with hω
    have hcost : (1 / 2) * S.errLQ.cost e₀ ω T ≤ cd * (a ⬝ᵥ a) := by
      rw [S.cost_of_mem hmem ω T]
      refine (hbcost y T).trans ?_
      have hy_bound : y ⬝ᵥ y ≤ opNorm₂ Md ^ 2 * (a ⬝ᵥ a) := by
        have hstack_bound := norm₂_blk₁_paperCandidate_le a
        rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
        exact pow_le_pow_left₀ (norm₂_nonneg _) hstack_bound 2
      calc cc * (y ⬝ᵥ y) ≤ cc * (opNorm₂ Md ^ 2 * (a ⬝ᵥ a)) :=
            mul_le_mul_of_nonneg_left hy_bound hcc0
        _ = cd * (a ⬝ᵥ a) := by rw [hcd]; ring
    -- assemble through joint optimality
    have hval := S.value_le_cost hfeas ω T
    unfold cost at hval
    rw [norm₂_sq]
    have hce_le : ce * (x₂ ⬝ᵥ x₂) ≤ ce * (a ⬝ᵥ a) :=
      mul_le_mul_of_nonneg_left hx₂le hce0
    linarith
  exact ⟨cd + ce, add_nonneg hcd0 hce0, hcv⟩

/-- Under C2 the values converge to `valueLim` from below. -/
theorem tendsto_value (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    Tendsto (fun T => S.value a T) atTop (nhds (S.valueLim a)) := by
  have value_mono : ∀ (a : Fin n → ℝ) {T τ : ℕ} (h : T ≤ τ), S.value a T ≤ S.value a τ := by
    intro a T τ h
    calc S.value a T
        ≤ S.cost a (S.optInit a τ) (S.optNoise a τ) T :=
          S.value_le_cost (S.optInit_feasible a τ) _ T
    _ ≤ S.cost a (S.optInit a τ) (S.optNoise a τ) τ := by
        unfold cost
        have := S.errLQ.cost_mono (S.optInit a τ)
          (S.optNoise a τ) h
        linarith
    _ = S.value a τ := S.cost_optInit_optNoise a τ
  obtain ⟨c, hc, hb⟩ := S.exists_value_bound_C2 hC2
  refine tendsto_atTop_ciSup (fun T τ h => value_mono a h)
    ⟨c * norm₂ a ^ 2, ?_⟩
  rintro x ⟨T, rfl⟩
  exact hb a T

/-- Each finite-horizon value is bounded by the limiting value under C2. -/
theorem value_le_valueLim (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) (T : ℕ) :
    S.value a T ≤ S.valueLim a := by
  obtain ⟨c, hc, hb⟩ := S.exists_value_bound_C2 hC2
  refine le_ciSup ⟨c * norm₂ a ^ 2, ?_⟩ T
  rintro x ⟨τ, rfl⟩
  exact hb a τ

/-- The gap dominates the Euclidean deviation energies — the paper's
`c_z` step after `eq:gapopt` (the paper leaves `c_z` existential), with
the paper's ingredients exactly: `λ̄(Σ₀)` for the prior part
(eq:rangebound), `1/λ̲(Q⁻¹)` and `1/λ̲(R⁻¹)` for the stage parts
(eq:quadbound), and the factor `2` that undoes the `½` of `ℓ_x`, `ℓ`
(the paper's `≤ 2ε`). -/
private theorem exists_gap_energy_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ {d : Fin n → ℝ}, S.Feasible 0 d →
      ∀ (δ : ℕ → Fin m → ℝ) (T : ℕ),
      d ⬝ᵥ d + (∑ k ∈ Finset.range T, δ k ⬝ᵥ δ k)
        + ∑ k ∈ Finset.range T,
            (S.C *ᵥ S.errLQ.traj d δ k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj d δ k)
      ≤ c * S.cost 0 d δ T := by
  -- **the paper's constants**: `λ̄(Σ₀)`, `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`
  set cr : ℝ := eigMax S.hSig0.1
  have hcr : 0 ≤ cr := PosSemidef.eigMax_nonneg S.hSig0
  have hbr : ∀ z, (S.Sig0 *ᵥ z) ⬝ᵥ (S.Sig0 *ᵥ z) ≤ cr * quadForm S.Sig0 z :=
    fun z => dotProduct_mulVec_le_eigMax_mul_quadForm S.hSig0 z
  set cq : ℝ := eigMinPos S.hQi
  have hcq : 0 < cq := eigMinPos_pos S.hQi
  have hbq : ∀ w, cq * (w ⬝ᵥ w) ≤ quadForm S.Qi w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hQi w
  set cR : ℝ := eigMinPos S.hRi
  have hcR : 0 < cR := eigMinPos_pos S.hRi
  have hbR : ∀ w, cR * (w ⬝ᵥ w) ≤ quadForm S.Ri w :=
    fun w => eigMinPos_mul_dotProduct_le_quadForm S.hRi w
  refine ⟨2 * (cr + cq⁻¹ + cR⁻¹), by positivity, fun {d} hd δ T => ?_⟩
  obtain ⟨z, hz⟩ := (S.feasible_iff_range 0 d).mp hd
  rw [sub_zero] at hz
  -- stage: prior part — `|d|²₂ ≤ λ̄(Σ₀)·2·ℓ_x(d)` via `eq:rangebound`
  have hprior_energy : d ⬝ᵥ d ≤ cr * (2 * S.priorPenalty 0 d) := by
    have hprior_eq : S.priorPenalty 0 d = (1 / 2) * quadForm S.Sig0 z := by
      unfold priorPenalty
      rw [sub_zero, hz, quadForm_symmPinv_image S.hSig0.1]
    rw [hprior_eq, hz]
    linarith [hbr z]
  -- stage: input stage part — `|δk|²₂ ≤ (1/λ̲(Q⁻¹))·½‖δk‖²_{Q⁻¹}` (eq:quadbound)
  have hinput_energy : ∀ k, δ k ⬝ᵥ δ k ≤ cq⁻¹ * quadForm S.errLQ.Ru (δ k) := fun k => by
    rw [← div_eq_inv_mul, le_div_iff₀ hcq, mul_comm]
    exact hbq (δ k)
  -- stage: output stage part — `|Cx(k)|²₂ ≤ (1/λ̲(R⁻¹))·½‖Cx(k)‖²_{R⁻¹}` (eq:quadbound)
  have houtput_energy : ∀ k, (S.C *ᵥ S.errLQ.traj d δ k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj d δ k)
      ≤ cR⁻¹ * quadForm S.errLQ.Qs (S.errLQ.traj d δ k) := fun k => by
    rw [S.quadForm_errLQ_Qs, ← div_eq_inv_mul, le_div_iff₀ hcR, mul_comm]
    exact hbR (S.C *ᵥ S.errLQ.traj d δ k)
  -- stage: sum stages to bound the input and output energies by the LQ cost
  have hsum_input : ∑ k ∈ Finset.range T, δ k ⬝ᵥ δ k
      ≤ cq⁻¹ * S.errLQ.cost d δ T := by
    unfold LQSystem.cost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQs_nn : (0:ℝ) ≤ quadForm S.errLQ.Qs (S.errLQ.traj d δ k) :=
      S.errLQ.hQs.quadForm_nonneg _
    have hcq_nn : (0:ℝ) ≤ cq⁻¹ := by positivity
    nlinarith [hinput_energy k]
  have hsum_output : ∑ k ∈ Finset.range T,
      (S.C *ᵥ S.errLQ.traj d δ k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj d δ k)
      ≤ cR⁻¹ * S.errLQ.cost d δ T := by
    unfold LQSystem.cost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hRu_nn : (0:ℝ) ≤ quadForm S.errLQ.Ru (δ k) :=
      S.errLQ.hRu.posSemidef.quadForm_nonneg _
    have hcR_nn : (0:ℝ) ≤ cR⁻¹ := by positivity
    nlinarith [houtput_energy k]
  -- stage: assemble prior + input + output ≤ `2(λ̄(Σ₀) + 1/λ̲(Q⁻¹) + 1/λ̲(R⁻¹)) · cost`
  have hcost_nn : (0:ℝ) ≤ S.errLQ.cost d δ T :=
    Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
  have hpen_nn : (0:ℝ) ≤ S.priorPenalty 0 d := S.priorPenalty_nonneg _ _
  unfold cost
  have hprior_expand : cr * (2 * S.priorPenalty 0 d)
      ≤ 2 * (cr + cq⁻¹ + cR⁻¹) * S.priorPenalty 0 d := by
    have : (0:ℝ) ≤ cq⁻¹ + cR⁻¹ := by positivity
    nlinarith
  have hcost_expand : (cq⁻¹ + cR⁻¹) * S.errLQ.cost d δ T
      ≤ (cr + cq⁻¹ + cR⁻¹) * S.errLQ.cost d δ T := by
    nlinarith
  nlinarith [hprior_energy, hsum_input, hsum_output]

private lemma continuous_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) :
    Continuous (fun v : β → ℝ => M *ᵥ v) :=
  M.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_quadForm {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) : Continuous (fun v : α → ℝ => quadForm M v) := by
  unfold quadForm
  exact continuous_id.dotProduct ((continuous_mulVec M).comp continuous_id)

/-- **`it:zlim` (initial error)**: the optimal initial errors converge,
under C2 alone — direct proof by the truncation gap and the energy
corollary. -/
theorem tendsto_optInit (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    Tendsto (fun T => S.optInit a T) atTop (nhds (S.optInitLim a)) := by
  obtain ⟨cE, hcE, hbE⟩ := S.exists_gap_energy_bound
  -- stage: `(optInit a T)` is Cauchy through the value gap
  have hcauchy : CauchySeq (fun T => S.optInit a T) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    -- the gap-scaled value residual tends to zero
    have htend := S.tendsto_value hC2 a
    have hgap_to_zero : Tendsto (fun T => cE * (S.valueLim a - S.value a T))
        atTop (nhds 0) := by
      simpa using (htend.const_sub (S.valueLim a)).const_mul cE
    obtain ⟨N, hN⟩ := (hgap_to_zero.eventually_lt_const
      (by positivity : (0:ℝ) < ε ^ 2)).exists
    refine ⟨N, fun τ hτ => ?_⟩
    -- stage: bound `‖Δ optInit‖²` by the gap via `truncation_gap` and energy
    have hdfeas : S.Feasible 0 (S.optInit a τ - S.optInit a N) :=
      S.feasible_sub (S.optInit_feasible a τ) (S.optInit_feasible a N)
    have henergy := hbE hdfeas
      (fun j => S.optNoise a τ j - S.optNoise a N j) N
    have hgap := S.truncation_gap a hτ
    have hval_ub := S.value_le_valueLim hC2 a τ
    have hnorm_sq_bound : ‖S.optInit a τ - S.optInit a N‖ ^ 2
        ≤ cE * (S.valueLim a - S.value a N) := by
      have hnoise_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range N,
          (S.optNoise a τ k - S.optNoise a N k)
            ⬝ᵥ (S.optNoise a τ k - S.optNoise a N k) :=
        Finset.sum_nonneg fun k _ => dotProduct_self_star_nonneg _
      have houtput_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range N,
          (S.C *ᵥ S.errLQ.traj (S.optInit a τ - S.optInit a N)
            (fun j => S.optNoise a τ j - S.optNoise a N j) k)
          ⬝ᵥ (S.C *ᵥ S.errLQ.traj (S.optInit a τ - S.optInit a N)
            (fun j => S.optNoise a τ j - S.optNoise a N j) k) :=
        Finset.sum_nonneg fun k _ => dotProduct_self_star_nonneg _
      have hnorm_le_dot := sq_norm_le_dotProduct_self (S.optInit a τ - S.optInit a N)
      nlinarith
    rw [dist_eq_norm]
    have hnorm_sq_lt : ‖S.optInit a τ - S.optInit a N‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hnorm_sq_bound hN
    nlinarith [norm_nonneg (S.optInit a τ - S.optInit a N), hε]
  exact hcauchy.tendsto_limUnder

/-- **`it:zlim` (noise)**: the optimal noises converge stagewise, under
C2 alone — direct proof (same Cauchy-from-gap template as
`tendsto_optInit`; the only difference is extracting the single stage
`k < N` from the noise-energy sum instead of the initial-error dot
product). -/
theorem tendsto_optCtrl (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) (k : ℕ) :
    Tendsto (fun T => S.optNoise a T k) atTop
      (nhds (S.optCtrlLim a k)) := by
  obtain ⟨cE, hcE, hbE⟩ := S.exists_gap_energy_bound
  -- stage: `(optNoise a T k)` is Cauchy through the value gap
  have hcauchy : CauchySeq
      (fun T => S.optNoise a T k) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have htend := S.tendsto_value hC2 a
    have hgap_to_zero : Tendsto (fun T => cE * (S.valueLim a - S.value a T))
        atTop (nhds 0) := by
      simpa using (htend.const_sub (S.valueLim a)).const_mul cE
    obtain ⟨N, hN, hNk⟩ := ((hgap_to_zero.eventually_lt_const
      (by positivity : (0:ℝ) < ε ^ 2)).and
      (eventually_gt_atTop k)).exists
    refine ⟨N, fun τ hτ => ?_⟩
    -- stage: bound `‖Δ noise k‖²` by the gap via `truncation_gap` and energy
    have hdfeas : S.Feasible 0 (S.optInit a τ - S.optInit a N) :=
      S.feasible_sub (S.optInit_feasible a τ) (S.optInit_feasible a N)
    have henergy := hbE hdfeas
      (fun j => S.optNoise a τ j - S.optNoise a N j) N
    have hgap := S.truncation_gap a hτ
    have hval_ub := S.value_le_valueLim hC2 a τ
    have hnorm_sq_bound : ‖S.optNoise a τ k
        - S.optNoise a N k‖ ^ 2
        ≤ cE * (S.valueLim a - S.value a N) := by
      -- single stage `k < N` dominated by the full sum of stage energies
      have hsingle_le_sum : (S.optNoise a τ k - S.optNoise a N k)
            ⬝ᵥ (S.optNoise a τ k - S.optNoise a N k)
          ≤ ∑ j ∈ Finset.range N,
            (S.optNoise a τ j - S.optNoise a N j)
              ⬝ᵥ (S.optNoise a τ j - S.optNoise a N j) :=
        Finset.single_le_sum (f := fun j =>
            (S.optNoise a τ j - S.optNoise a N j)
              ⬝ᵥ (S.optNoise a τ j - S.optNoise a N j))
          (fun j _ => dotProduct_self_star_nonneg _) (Finset.mem_range.mpr hNk)
      have houtput_sum_nn : (0:ℝ) ≤ ∑ j ∈ Finset.range N,
          (S.C *ᵥ S.errLQ.traj (S.optInit a τ - S.optInit a N)
            (fun i => S.optNoise a τ i - S.optNoise a N i) j)
          ⬝ᵥ (S.C *ᵥ S.errLQ.traj (S.optInit a τ - S.optInit a N)
            (fun i => S.optNoise a τ i - S.optNoise a N i) j) :=
        Finset.sum_nonneg fun j _ => dotProduct_self_star_nonneg _
      have hinit_dot_nn :
          (0:ℝ) ≤ (S.optInit a τ - S.optInit a N) ⬝ᵥ (S.optInit a τ - S.optInit a N) :=
        dotProduct_self_star_nonneg _
      have hnorm_le_dot := sq_norm_le_dotProduct_self (S.optNoise a τ k - S.optNoise a N k)
      nlinarith
    rw [dist_eq_norm]
    have hnorm_sq_lt : ‖S.optNoise a τ k
        - S.optNoise a N k‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hnorm_sq_bound hN
    nlinarith [norm_nonneg (S.optNoise a τ k
      - S.optNoise a N k), hε]
  exact hcauchy.tendsto_limUnder

/-- **`eq:ellT`** under C2: the final optimal stage cost
`ℓ(ŵ(T|T+1), v̂(T|T+1))` tends to zero. -/
theorem tendsto_lastStage (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    Tendsto (fun T => S.stageCost (S.optInit a (T + 1)) (S.optNoise a (T + 1)) T)
      atTop (nhds 0) := by
  -- stage: extract the last stage as `V_{T+1} - V_T`
  have lastStage_le_value_diff : ∀ (T : ℕ),
      S.stageCost (S.optInit a (T + 1)) (S.optNoise a (T + 1)) T
        ≤ S.value a (T + 1) - S.value a T := by
    intro T
    have hval_le_partial := S.value_le_cost (S.optInit_feasible a (T + 1))
      (S.optNoise a (T + 1)) T
    have hopt_cost := S.cost_optInit_optNoise a (T + 1)
    unfold cost at hval_le_partial hopt_cost
    have hcost_succ : S.errLQ.cost (S.optInit a (T + 1))
        (S.optNoise a (T + 1)) (T + 1)
        = S.errLQ.cost (S.optInit a (T + 1))
            (S.optNoise a (T + 1)) T
          + (quadForm S.errLQ.Qs (S.errLQ.traj (S.optInit a (T + 1))
              (S.optNoise a (T + 1)) T)
            + quadForm S.errLQ.Ru
              (S.optNoise a (T + 1) T)) := by
      unfold LQSystem.cost
      rw [Finset.sum_range_succ]
    unfold stageCost
    linarith
  -- stage: `V_{T+1} - V_T → 0` from `V_T → V_∞`
  have htend := S.tendsto_value hC2 a
  have hdiff_to_zero : Tendsto (fun T => S.value a (T + 1) - S.value a T) atTop
      (nhds 0) := by
    simpa using (htend.comp (tendsto_add_atTop_nat 1)).sub htend
  exact squeeze_zero (fun T => S.stageCost_nonneg _ _ _)
    (fun T => lastStage_le_value_diff T) hdiff_to_zero

/-- Trajectories converge stagewise along the optimizer limits. -/
theorem tendsto_traj (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) : ∀ k,
    Tendsto (fun T => S.errLQ.traj (S.optInit a T)
        (S.optNoise a T) k) atTop
      (nhds (S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) k))
  | 0 => by
    simpa only [LQSystem.traj_zero] using S.tendsto_optInit hC2 a
  | k + 1 => by
    simp only [LQSystem.traj_succ]
    exact (((continuous_mulVec S.errLQ.A).tendsto _).comp
        (tendsto_traj hC2 a k)).add
      (((continuous_mulVec S.errLQ.B).tendsto _).comp
        (S.tendsto_optCtrl hC2 a k))

/-- Stage costs converge along the optimizer limits. -/
theorem tendsto_gStage (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) (k : ℕ) :
    Tendsto (fun T => S.stageCost (S.optInit a T)
        (S.optNoise a T) k) atTop
      (nhds (S.stageCost (S.optInitLim a) (S.optCtrlLim a) k)) := by
  unfold stageCost
  exact ((((continuous_quadForm S.errLQ.Qs).tendsto _).comp
      (S.tendsto_traj hC2 a k)).add
    (((continuous_quadForm S.errLQ.Ru).tendsto _).comp
      (S.tendsto_optCtrl hC2 a k))).const_mul _

/-- The prior penalty converges along the optimizer limits. -/
theorem tendsto_priorPen (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    Tendsto (fun T => S.priorPenalty a (S.optInit a T)) atTop
      (nhds (S.priorPenalty a (S.optInitLim a))) := by
  unfold priorPenalty quadForm
  have hcont : Continuous (fun v : Fin n → ℝ =>
      (v - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ (v - a))) := by
    have hsub : Continuous (fun v : Fin n → ℝ => v - a) :=
      continuous_id.sub continuous_const
    exact hsub.dotProduct ((continuous_mulVec _).comp hsub)
  exact ((hcont.tendsto _).comp (S.tendsto_optInit hC2 a)).const_mul _

/-- Partial limit costs stay below the limiting value. -/
theorem partial_le_valueLim (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) (N : ℕ) :
    S.priorPenalty a (S.optInitLim a)
      + ∑ k ∈ Finset.range N, S.stageCost (S.optInitLim a) (S.optCtrlLim a) k
    ≤ S.valueLim a := by
  have hlim : Tendsto (fun T => S.priorPenalty a (S.optInit a T)
      + ∑ k ∈ Finset.range N, S.stageCost (S.optInit a T)
          (S.optNoise a T) k) atTop
      (nhds (S.priorPenalty a (S.optInitLim a)
        + ∑ k ∈ Finset.range N,
            S.stageCost (S.optInitLim a) (S.optCtrlLim a) k)) := by
    refine (S.tendsto_priorPen hC2 a).add ?_
    exact tendsto_finset_sum _ fun k _ => S.tendsto_gStage hC2 a k
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with T hT
  -- truncating stages to `Finset.range N ⊆ Finset.range T` only drops nonneg terms
  have hpartial_le_cost : ∑ k ∈ Finset.range N, S.stageCost (S.optInit a T)
      (S.optNoise a T) k
      ≤ (1 / 2) * S.errLQ.cost (S.optInit a T) (S.optNoise a T) T := by
    rw [cost_eq_sum_stageCost]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hT) fun k _ _ => S.stageCost_nonneg _ _ _
  have hcost_eq_value : S.priorPenalty a (S.optInit a T)
      + (1 / 2) * S.errLQ.cost (S.optInit a T) (S.optNoise a T) T
      = S.value a T := S.cost_optInit_optNoise a T
  have hval_ub := S.value_le_valueLim hC2 a T
  linarith

/-- The limit pair is feasible (closedness of the prior range). -/
theorem optInitLim_feasible (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    S.Feasible a (S.optInitLim a) := by
  -- **the paper's constraint-limit argument**: the ℙ_T
  -- constraint `u ⬝ᵥ (x̂(0|T) − x̄₀) = 0` holds for every `T` and
  -- passes to the limit, so it holds for `x̂(0|∞)`.
  intro u hu
  have hconstr : ∀ T, u ⬝ᵥ (S.optInit a T - a) = 0 :=
    fun T => S.optInit_feasible a T u hu
  have hlim : Tendsto (fun T => u ⬝ᵥ (S.optInit a T - a)) atTop
      (nhds (u ⬝ᵥ (S.optInitLim a - a))) := by
    have hcont : Continuous (fun v : Fin n → ℝ => u ⬝ᵥ v) :=
      continuous_const.dotProduct continuous_id
    exact (hcont.tendsto _).comp ((S.tendsto_optInit hC2 a).sub_const a)
  -- the sequence is identically zero, so its limit is zero
  have hzero_lim : Tendsto (fun _ : ℕ => (0:ℝ)) atTop
      (nhds (u ⬝ᵥ (S.optInitLim a - a))) := by
    simpa only [hconstr] using hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hzero_lim).symm

/-- The stage costs at the limit pair are summable, from the
partial-sum bound `S.partial_le_valueLim`. -/
lemma summable_gStage_optLim (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    Summable (fun k => S.stageCost (S.optInitLim a) (S.optCtrlLim a) k) := by
  refine summable_of_sum_range_le (fun k => S.stageCost_nonneg _ _ _)
    (c := S.valueLim a - S.priorPenalty a (S.optInitLim a)) fun N => ?_
  have hpartial := S.partial_le_valueLim hC2 a N
  linarith

/-- **`V_∞ ≥ V⁰_∞` on the feasible set**, the paper's truncation argument:
a feasible pair truncated to `[0 : T − 1]` is feasible for `ℙ_T`, so
`V_T⁰ ≤ V_T(e(0), ω) ≤ V_∞(e(0), ω)` for every `T`. -/
theorem valueLim_le_infCost {a e₀ : Fin n → ℝ} (hfeas : S.Feasible a e₀)
    (ω : ℕ → Fin m → ℝ) (hsum : Summable (S.stageCost e₀ ω)) :
    S.valueLim a ≤ S.infCost a e₀ ω := by
  refine ciSup_le fun T => (S.value_le_cost hfeas ω T).trans ?_
  have hprefix_le : (1 / 2) * S.errLQ.cost e₀ ω T ≤ ∑' k, S.stageCost e₀ ω k := by
    rw [cost_eq_sum_stageCost]
    exact hsum.sum_le_tsum _ fun k _ => S.stageCost_nonneg _ _ _
  unfold cost infCost
  linarith

/-- At the limit pair, the infinite-horizon cost equals `V_∞^0`: the
error-side form of the identity in `it:Vlim` (`prop_infhor_Vlim`). -/
theorem gInfCost_optLim (hC2 : S.PriorKerDisjointUUC) (a : Fin n → ℝ) :
    S.infCost a (S.optInitLim a) (S.optCtrlLim a) = S.valueLim a := by
  have hsummable := S.summable_gStage_optLim hC2 a
  refine le_antisymm ?_ ?_
  · -- `≤`: dominate every prefix, then pass to the series.
    unfold infCost
    have htsum_bound := Real.tsum_le_of_sum_range_le
      (f := fun k => S.stageCost (S.optInitLim a) (S.optCtrlLim a) k)
      (c := S.valueLim a - S.priorPenalty a (S.optInitLim a))
      (fun k => S.stageCost_nonneg _ _ _) (fun N => by
        have hpartial := S.partial_le_valueLim hC2 a N
        linarith)
    linarith
  · -- `≥`: the truncation bound, at the limit pair
    exact S.valueLim_le_infCost (S.optInitLim_feasible hC2 a) _ hsummable

/-! #### Strict convexity of `V_∞`

`V_∞` is a quadratic in the decision `(e(0), ω)`, so at the midpoint of two
decisions it falls short of their average by a quarter of the cost of their
difference. -/

/-- The midpoint identity of a symmetric quadratic form. -/
private lemma quadForm_midpoint {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (x y : ι → ℝ) :
    quadForm M ((1 / 2 : ℝ) • (x + y))
      = (1 / 2) * quadForm M x + (1 / 2) * quadForm M y - (1 / 4) * quadForm M (x - y) := by
  have hdiff := hM.quadForm_add x (-y)
  rw [quadForm_neg, Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg] at hdiff
  rw [quadForm_smul_right, hM.quadForm_add x y, hdiff]
  ring

/-- Error trajectories are affine in the decision: the midpoint decision's
trajectory is the midpoint of the trajectories. -/
private lemma traj_midpoint (e e' : Fin n → ℝ) (ω ω' : ℕ → Fin m → ℝ) (k : ℕ) :
    S.errLQ.traj ((1 / 2 : ℝ) • (e + e')) (fun j => (1 / 2 : ℝ) • (ω j + ω' j)) k
      = (1 / 2 : ℝ) • (S.errLQ.traj e ω k + S.errLQ.traj e' ω' k) := by
  rw [← S.errLQ.traj_add e e' ω ω' k]
  exact S.errLQ.traj_smul _ _ _ k

/-- The difference decision's trajectory is the difference of the trajectories. -/
private lemma traj_difference (e e' : Fin n → ℝ) (ω ω' : ℕ → Fin m → ℝ) (k : ℕ) :
    S.errLQ.traj (e - e') (fun j => ω j - ω' j) k
      = S.errLQ.traj e ω k - S.errLQ.traj e' ω' k := by
  have hsum := S.errLQ.traj_add e ((-1 : ℝ) • e') ω (fun j => (-1 : ℝ) • ω' j) k
  rw [S.errLQ.traj_smul] at hsum
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hsum

/-- The midpoint identity for each stage of `V_∞`. -/
private lemma stageCost_midpoint (e e' : Fin n → ℝ) (ω ω' : ℕ → Fin m → ℝ) (k : ℕ) :
    S.stageCost ((1 / 2 : ℝ) • (e + e')) (fun j => (1 / 2 : ℝ) • (ω j + ω' j)) k
      = (1 / 2) * S.stageCost e ω k + (1 / 2) * S.stageCost e' ω' k
        - (1 / 4) * S.stageCost (e - e') (fun j => ω j - ω' j) k := by
  simp only [stageCost]
  rw [S.traj_midpoint, S.traj_difference, quadForm_midpoint S.errLQ.hQs.1,
    quadForm_midpoint S.errLQ.hRu.1]
  ring

/-- The midpoint identity for the prior term of `V_∞`. -/
private lemma priorPenalty_midpoint (a e e' : Fin n → ℝ) :
    S.priorPenalty a ((1 / 2 : ℝ) • (e + e'))
      = (1 / 2) * S.priorPenalty a e + (1 / 2) * S.priorPenalty a e'
        - (1 / 4) * S.priorPenalty 0 (e - e') := by
  unfold priorPenalty
  rw [show (1 / 2 : ℝ) • (e + e') - a = (1 / 2 : ℝ) • ((e - a) + (e' - a)) by module,
    quadForm_midpoint S.hSig0.symmPinv.1, sub_sub_sub_cancel_right, sub_zero]
  ring

/-- The midpoint of two feasible initial errors is feasible. -/
private lemma feasible_midpoint {a e e' : Fin n → ℝ} (h : S.Feasible a e)
    (h' : S.Feasible a e') : S.Feasible a ((1 / 2 : ℝ) • (e + e')) := by
  intro u hu
  rw [show (1 / 2 : ℝ) • (e + e') - a = (1 / 2 : ℝ) • ((e - a) + (e' - a)) by module,
    dotProduct_smul, dotProduct_add, h u hu, h' u hu]
  simp

/-- **Uniqueness of the minimizer of `V_∞`**, by the paper's strict
convexity: `V_∞` is strictly convex in `(e(0), ω)` on the feasible set,
since `Σ̃₀ > 0` and `Q > 0`.  If a feasible pair of finite cost attains
`V⁰_∞`, so does the limit pair (`gInfCost_optLim`), and the midpoint
identity makes their midpoint cost `V⁰_∞` minus a quarter of the cost `D` of
their difference.  The midpoint is feasible, so `D ≤ 0`; every truncation
of `D` then vanishes, and the energy bound of `it:zlim` (the constants
`λ̄(Σ₀)` and `1/λ̲(Q⁻¹)`) forces the difference to be zero. -/
theorem eq_optLim_of_infCost_eq (hC2 : S.PriorKerDisjointUUC) {a e₀ : Fin n → ℝ}
    {ω : ℕ → Fin m → ℝ} (hfeas : S.Feasible a e₀) (hsum : Summable (S.stageCost e₀ ω))
    (hmin : S.infCost a e₀ ω = S.valueLim a) :
    e₀ = S.optInitLim a ∧ ω = S.optCtrlLim a := by
  -- the other minimizer: the limit pair
  have hfeas' := S.optInitLim_feasible hC2 a
  have hsum' := S.summable_gStage_optLim hC2 a
  have hmin' := S.gInfCost_optLim hC2 a
  set e' := S.optInitLim a
  set ω' := S.optCtrlLim a
  -- the difference decision and its stage costs `D(k)`, summable
  have hstage := S.stageCost_midpoint e₀ e' ω ω'
  have hD_le : ∀ k, S.stageCost (e₀ - e') (fun j => ω j - ω' j) k
      ≤ 2 * (S.stageCost e₀ ω k + S.stageCost e' ω' k) := fun k => by
    have := S.stageCost_nonneg ((1 / 2 : ℝ) • (e₀ + e')) (fun j => (1 / 2 : ℝ) • (ω j + ω' j)) k
    linarith [hstage k]
  have hsumD : Summable (S.stageCost (e₀ - e') (fun j => ω j - ω' j)) :=
    Summable.of_nonneg_of_le (fun k => S.stageCost_nonneg _ _ k) hD_le
      ((hsum.add hsum').mul_left 2)
  -- the midpoint is feasible, of finite cost `V⁰_∞ − D/4`
  have hmid_sum : HasSum
      (fun k => S.stageCost ((1 / 2 : ℝ) • (e₀ + e')) (fun j => (1 / 2 : ℝ) • (ω j + ω' j)) k)
      ((1 / 2) * ∑' k, S.stageCost e₀ ω k + (1 / 2) * ∑' k, S.stageCost e' ω' k
        - (1 / 4) * ∑' k, S.stageCost (e₀ - e') (fun j => ω j - ω' j) k) := by
    simp only [hstage]
    exact ((hsum.hasSum.mul_left (1 / 2)).add (hsum'.hasSum.mul_left (1 / 2))).sub
      (hsumD.hasSum.mul_left (1 / 4))
  have hmid_le := S.valueLim_le_infCost (S.feasible_midpoint hfeas hfeas')
    (fun j => (1 / 2 : ℝ) • (ω j + ω' j)) hmid_sum.summable
  unfold infCost at hmid_le hmin hmin'
  rw [hmid_sum.tsum_eq, S.priorPenalty_midpoint] at hmid_le
  -- so the difference costs nothing: `D ≤ 0`
  have hD_tot : S.priorPenalty 0 (e₀ - e')
      + ∑' k, S.stageCost (e₀ - e') (fun j => ω j - ω' j) k ≤ 0 := by linarith
  -- every truncation of the difference's cost vanishes
  have hcost_le : ∀ T, S.cost 0 (e₀ - e') (fun j => ω j - ω' j) T ≤ 0 := fun T => by
    unfold cost
    rw [cost_eq_sum_stageCost]
    have := hsumD.sum_le_tsum (Finset.range T) fun k _ => S.stageCost_nonneg _ _ k
    linarith
  -- and the energy bound (`Σ̃₀ > 0`, `Q > 0`) makes the difference zero
  obtain ⟨cE, hcE, hbE⟩ := S.exists_gap_energy_bound
  have hdfeas := S.feasible_sub hfeas hfeas'
  have henergy : ∀ T, (e₀ - e') ⬝ᵥ (e₀ - e')
      + (∑ k ∈ Finset.range T, (ω k - ω' k) ⬝ᵥ (ω k - ω' k)) ≤ 0 := fun T => by
    have h := hbE hdfeas (fun j => ω j - ω' j) T
    have hout : (0 : ℝ) ≤ ∑ k ∈ Finset.range T,
        (S.C *ᵥ S.errLQ.traj (e₀ - e') (fun j => ω j - ω' j) k)
          ⬝ᵥ (S.C *ᵥ S.errLQ.traj (e₀ - e') (fun j => ω j - ω' j) k) :=
      Finset.sum_nonneg fun k _ => dotProduct_self_star_nonneg _
    nlinarith [hcost_le T]
  have hinit_nn : (0 : ℝ) ≤ (e₀ - e') ⬝ᵥ (e₀ - e') := dotProduct_self_star_nonneg _
  refine ⟨sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_), funext fun k => ?_⟩
  · have := henergy 0
    simp only [Finset.range_zero, Finset.sum_empty, add_zero] at this
    exact le_antisymm this hinit_nn
  · have h := henergy (k + 1)
    have hsingle : (ω k - ω' k) ⬝ᵥ (ω k - ω' k)
        ≤ ∑ j ∈ Finset.range (k + 1), (ω j - ω' j) ⬝ᵥ (ω j - ω' j) :=
      Finset.single_le_sum (f := fun j => (ω j - ω' j) ⬝ᵥ (ω j - ω' j))
        (fun j _ => dotProduct_self_star_nonneg _) (Finset.self_mem_range_succ k)
    have hk_nn : (0 : ℝ) ≤ (ω k - ω' k) ⬝ᵥ (ω k - ω' k) := dotProduct_self_star_nonneg _
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith))

/-! ### `it:xTT`: terminal errors track the limit rollout, under C1 ∧ C2 -/

/-- **`it:xTT`**: under C1 ∧ C2 the horizon-`T` terminal error tracks
the endpoint of the limit rollout. -/
theorem tendsto_optTerm_sub_limTraj (hC1 : S.IsDetectable) (hC2 : S.PriorKerDisjointUUC)
    (a : Fin n → ℝ) :
    Tendsto (fun T => S.optTerm a T
        - S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T) atTop
      (nhds 0) := by
  classical
  -- the deviation pair at horizon `T`
  set d : ℕ → Fin n → ℝ :=
    fun T => S.optInitLim a - S.optInit a T with hd
  set δ : ℕ → ℕ → Fin m → ℝ :=
    fun T j => S.optCtrlLim a j - S.optNoise a T j
    with hδ
  -- **the paper's `eq:gapopt` at horizons `(T, p)`, passed to
  -- `p → ∞`**: the truncation gap bounds the `(T,p)`-deviation cost by
  -- `V_p − V_T`; every summand converges by `it:zlim` (linearity of the
  -- trajectory in the pair), so the limit-pair deviation cost is at most
  -- `V_∞ − V_T`.
  have hgap : ∀ T, S.cost 0 (d T) (δ T) T
      ≤ S.valueLim a - S.value a T := by
    intro T
    set e : ℕ → Fin n → ℝ := fun p => S.optInit a p - S.optInit a T with he
    set ω : ℕ → ℕ → Fin m → ℝ :=
      fun p j => S.optNoise a p j - S.optNoise a T j with hω
    have hfin : ∀ p, T ≤ p →
        S.cost 0 (e p) (ω p) T ≤ S.value a p - S.value a T :=
      fun p hp => S.truncation_gap a hp
    have he_lim : Tendsto e atTop (nhds (d T)) := by
      simpa only [he, hd] using
        (S.tendsto_optInit hC2 a).sub_const (S.optInit a T)
    have hω_lim : ∀ j, Tendsto (fun p => ω p j) atTop (nhds (δ T j)) := fun j => by
      simpa only [hω, hδ] using
        (S.tendsto_optCtrl hC2 a j).sub_const (S.optNoise a T j)
    have htraj_lim : ∀ k, Tendsto (fun p => S.errLQ.traj (e p) (ω p) k)
        atTop (nhds (S.errLQ.traj (d T) (δ T) k)) := by
      intro k
      induction k with
      | zero => simpa only [LQSystem.traj_zero] using he_lim
      | succ k ih =>
        simp only [LQSystem.traj_succ]
        exact (((continuous_mulVec S.errLQ.A).tendsto _).comp ih).add
          (((continuous_mulVec S.errLQ.B).tendsto _).comp (hω_lim k))
    have hcost_lim : Tendsto (fun p => S.cost 0 (e p) (ω p) T) atTop
        (nhds (S.cost 0 (d T) (δ T) T)) := by
      unfold cost priorPenalty LQSystem.cost
      simp only [sub_zero]
      refine Tendsto.add (Tendsto.const_mul _ ?_) (Tendsto.const_mul _ ?_)
      · exact ((continuous_quadForm (symmPinv S.hSig0.1)).tendsto _).comp
          he_lim
      · refine tendsto_finset_sum _ fun k _ => Tendsto.add ?_ ?_
        · exact ((continuous_quadForm S.errLQ.Qs).tendsto _).comp (htraj_lim k)
        · exact ((continuous_quadForm S.errLQ.Ru).tendsto _).comp (hω_lim k)
    have hval_lim : Tendsto (fun p => S.value a p - S.value a T) atTop
        (nhds (S.valueLim a - S.value a T)) :=
      (S.tendsto_value hC2 a).sub_const _
    refine le_of_tendsto_of_tendsto hcost_lim hval_lim ?_
    filter_upwards [eventually_ge_atTop T] with p hp
    exact hfin p hp
  -- deviation feasibility
  have hdfeas : ∀ T, S.Feasible 0 (d T) :=
    fun T => S.feasible_sub (S.optInitLim_feasible hC2 a)
      (S.optInit_feasible a T)
  -- energy bound
  obtain ⟨cE, hcE, hbE⟩ := S.exists_gap_energy_bound
  -- the IOSS-Lyapunov function of the deviation dynamics (the paper's
  -- active `it:xTT` route)
  obtain ⟨P, a₁, a₂, a₃, c₁, c₂, _, ha₁, ha₂, ha₃, _, _,
    hbounds, hdiss⟩ := exists_ioss_lyapunov_euclid S.A S.C (-S.G) hC1
  set K : ℝ := max a₂ (max c₁ c₂)
  have hK0 : 0 < K := lt_of_lt_of_le ha₂ (le_max_left _ _)
  set cT : ℝ := a₁⁻¹ * K * cE with hcT
  have hcT0 : 0 < cT := by
    rw [hcT]
    positivity
  -- the deviation trajectory is a trajectory of the error dynamics
  have hrec : ∀ T k, S.errLQ.traj (d T) (δ T) (k + 1)
      = S.A *ᵥ S.errLQ.traj (d T) (δ T) k + (-S.G) *ᵥ δ T k := by
    intro T k
    rw [LQSystem.traj_succ]
    rfl
  -- terminal deviation controlled by the gap through `eq:iosssum`
  have hterm : ∀ T, ‖S.errLQ.traj (d T) (δ T) T‖ ^ 2
      ≤ cT * (S.valueLim a - S.value a T) := by
    intro T
    -- stage: `eq:iosssum` gives `a₁‖x(T)‖² ≤ a₂‖x(0)‖² + c₁Σ‖δ‖² + c₂Σ‖Cx‖²`
    have hioss_terminal := terminal_dot_bound_of_ioss ha₃.le hbounds hdiss
      (fun k => S.errLQ.traj (d T) (δ T) k) (δ T) (hrec T) T
    have henergy := hbE (hdfeas T) (δ T) T
    have hgap_T := hgap T
    have hgap_nn : 0 ≤ S.cost 0 (d T) (δ T) T := by
      unfold cost
      have hpen_nn := S.priorPenalty_nonneg 0 (d T)
      have hcost_nn : (0:ℝ) ≤ S.errLQ.cost (d T) (δ T) T :=
        Finset.sum_nonneg fun k _ => S.errLQ.stage_nonneg _ _
      linarith
    -- non-negativity of the three IOSS energy summands
    have hd_nn : (0:ℝ) ≤ d T ⬝ᵥ d T := dotProduct_self_star_nonneg _
    have hδ_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k :=
      Finset.sum_nonneg fun k _ => dotProduct_self_star_nonneg _
    have hCtraj_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range T,
        (S.C *ᵥ S.errLQ.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj (d T) (δ T) k) :=
      Finset.sum_nonneg fun k _ => dotProduct_self_star_nonneg _
    -- `a₂, c₁, c₂ ≤ K = max a₂ (max c₁ c₂)` merges the IOSS constants
    have hKa : a₂ ≤ K := le_max_left _ _
    have hKc₁ : c₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hKc₂ : c₂ ≤ K :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    -- stage: merge the IOSS RHS under the single constant `K`
    have hlyap_bound : a₁ * (S.errLQ.traj (d T) (δ T) T ⬝ᵥ S.errLQ.traj (d T) (δ T) T)
        ≤ K * (d T ⬝ᵥ d T + (∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k)
          + ∑ k ∈ Finset.range T,
            (S.C *ᵥ S.errLQ.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj (d T) (δ T) k)) := by
      rw [LQSystem.traj_zero] at hioss_terminal
      nlinarith
    -- stage: chain energy bound and gap bound to control the RHS by the value gap
    have hK_gap : K * (d T ⬝ᵥ d T + (∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k)
        + ∑ k ∈ Finset.range T,
          (S.C *ᵥ S.errLQ.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.errLQ.traj (d T) (δ T) k))
        ≤ K * (cE * (S.valueLim a - S.value a T)) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      have hcE_gap : cE * S.cost 0 (d T) (δ T) T
          ≤ cE * (S.valueLim a - S.value a T) :=
        mul_le_mul_of_nonneg_left hgap_T hcE.le
      linarith
    -- stage: divide by `a₁` and unpack `‖·‖² ≤ ⟨·,·⟩` to reach `cT · (V∞ − V_T)`
    have hnorm_sq_scaled : ‖S.errLQ.traj (d T) (δ T) T‖ ^ 2
        ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) := by
      have hchain : a₁ * (S.errLQ.traj (d T) (δ T) T ⬝ᵥ S.errLQ.traj (d T) (δ T) T)
          ≤ K * (cE * (S.valueLim a - S.value a T)) :=
        le_trans hlyap_bound hK_gap
      have ha₁inv_pos : (0:ℝ) < a₁⁻¹ := by positivity
      calc ‖S.errLQ.traj (d T) (δ T) T‖ ^ 2
          ≤ S.errLQ.traj (d T) (δ T) T ⬝ᵥ S.errLQ.traj (d T) (δ T) T :=
            sq_norm_le_dotProduct_self _
        _ = a₁⁻¹ * (a₁ * (S.errLQ.traj (d T) (δ T) T ⬝ᵥ S.errLQ.traj (d T) (δ T) T)) := by
            field_simp
        _ ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) :=
            mul_le_mul_of_nonneg_left hchain ha₁inv_pos.le
    rw [hcT]
    calc ‖S.errLQ.traj (d T) (δ T) T‖ ^ 2
        ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) := hnorm_sq_scaled
      _ = a₁⁻¹ * K * cE * (S.valueLim a - S.value a T) := by ring
  -- the deviation trajectory is the difference of trajectories
  have hdiff : ∀ T, S.errLQ.traj (d T) (δ T) T
      = S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T
        - S.errLQ.traj (S.optInit a T)
            (S.optNoise a T) T := by
    intro T
    have htraj_add := S.errLQ.traj_add (S.optInit a T) (d T)
      (S.optNoise a T) (δ T) T
    have hinit_add : S.optInit a T + d T = S.optInitLim a := by
      rw [hd]
      module
    have hnoise_add : (fun j => S.optNoise a T j + δ T j)
        = S.optCtrlLim a := by
      funext j
      rw [hδ]
      module
    rw [hinit_add, hnoise_add] at htraj_add
    rw [htraj_add]
    module
  -- stage: squeeze `‖optTerm - lim traj‖² ≤ cT (V∞ − V_T) → 0`
  have hnorm : ∀ T, ‖S.optTerm a T
      - S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2
      ≤ cT * (S.valueLim a - S.value a T) := by
    intro T
    have hterm_T := hterm T
    rw [hdiff T] at hterm_T
    have hsub_eq_neg : S.optTerm a T
        - S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T
        = -(S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T
          - S.errLQ.traj (S.optInit a T)
              (S.optNoise a T) T) := by
      rw [S.optTerm_eq_traj]
      module
    rw [hsub_eq_neg, norm_neg]
    exact hterm_T
  have hε : Tendsto (fun T => cT * (S.valueLim a - S.value a T))
      atTop (nhds 0) := by
    simpa using ((S.tendsto_value hC2 a).const_sub (S.valueLim a)).const_mul cT
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_sq_to_zero : Tendsto (fun T => ‖S.optTerm a T
      - S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2) atTop
      (nhds 0) :=
    squeeze_zero (fun T => sq_nonneg _) hnorm hε
  -- stage: recover `‖·‖ → 0` from `‖·‖² → 0` via `√·` continuity
  have hnorm_to_zero : Tendsto (fun T => Real.sqrt (‖S.optTerm a T
      - S.errLQ.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2)) atTop
      (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_to_zero
    rwa [Real.sqrt_zero] at this
  refine hnorm_to_zero.congr fun T => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

/-! ### `prop:infhor` in the paper's variables -/

/-- The limiting initial estimate `x̂(0|∞)`. -/
noncomputable def chiOptLim (x₀ xbar : Fin n → ℝ) : Fin n → ℝ :=
  x₀ - S.optInitLim (x₀ - xbar)

/-- The χ-limit initial error unfolds to the error-side limit. -/
private lemma chiOptLim_sub (x₀ xbar : Fin n → ℝ) :
    x₀ - S.chiOptLim x₀ xbar = S.optInitLim (x₀ - xbar) := by
  unfold chiOptLim; module

/-- The limiting noise sequence `ŵ(·|∞)`. -/
noncomputable def chiOptCtrlLim (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    Fin m → ℝ :=
  S.optCtrlLim (x₀ - xbar) k

/-- The limit estimate trajectory `x̂(k|∞)`: the rollout of
`(x̂(0|∞), ŵ_∞)`. -/
noncomputable def chiOptTrajLim (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    Fin n → ℝ :=
  S.A ^ k *ᵥ x₀
    - S.errLQ.traj (S.optInitLim (x₀ - xbar)) (S.optCtrlLim (x₀ - xbar)) k

/-- `x̂(·|∞)` is indeed the `χ`-rollout of the limit pair. -/
lemma chiOptTrajLim_eq_chiTraj (x₀ xbar : Fin n → ℝ) (k : ℕ) :
    S.chiOptTrajLim x₀ xbar k
      = S.chiTraj (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar) k := by
  unfold chiOptTrajLim chiOptCtrlLim
  -- The χ-trajectory error equals the error-system trajectory of the mismatch.
  have herror_traj := S.sub_chiTraj_eq_traj x₀ (S.chiOptLim x₀ xbar)
    (S.optCtrlLim (x₀ - xbar)) k
  rw [S.chiOptLim_sub] at herror_traj
  rw [← herror_traj]
  module

/-- The `k`th stage of `V_∞` in the paper's variables,
`ℓ(ω(k), ν(k)) = ½(‖ω(k)‖²_{Q⁻¹} + ‖ν(k)‖²_{R⁻¹})`. -/
noncomputable def chiStage (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) : ℝ :=
  (1 / 2) * (quadForm S.Qi (ω k) + quadForm S.Ri (S.chiResid x₀ χ₀ ω k))

/-- A stage in the paper's variables is the error-coordinate stage. -/
lemma chiStage_eq_stageCost (x₀ χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    S.chiStage x₀ χ₀ ω k = S.stageCost (x₀ - χ₀) ω k := by
  unfold chiStage stageCost
  rw [S.chiResid_eq_mulVec_traj, S.quadForm_errLQ_Qs]
  -- the R-weight on error-system inputs is `S.Qi` by construction
  rw [show S.errLQ.Ru = S.Qi from rfl]
  ring

/-- The prior constraint in the paper's variables is the error-coordinate one. -/
private lemma chiFeasible_iff_feasible (x₀ xbar χ₀ : Fin n → ℝ) :
    S.ChiFeasible xbar χ₀ ↔ S.Feasible (x₀ - xbar) (x₀ - χ₀) := by
  rw [S.feasible_iff_range]
  unfold ChiFeasible
  constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨-z, ?_⟩ <;> rw [Matrix.mulVec_neg, ← hz] <;> module

/-- The `ℙ_T` infinite-horizon cost `V_∞` (`paper.tex:1122`):
`½‖χ(0) − x̄₀‖²_{Σ₀†} + ½Σ(‖ω(j)‖²_{Q⁻¹} + ‖ν(j)‖²_{R⁻¹})`. -/
noncomputable def chiInfCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) : ℝ :=
  (1 / 2) * quadForm (symmPinv S.hSig0.1) (χ₀ - xbar) + ∑' k, S.chiStage x₀ χ₀ ω k

/-- The infinite-horizon `ℙ_∞` cost is the error-coordinate `infCost`.
Mirrors `chiCost_eq_cost` (finite horizon) with `tsum_congr` in place of
`Finset.sum_congr` and `stageCost` in place of `LQSystem.cost`; the two proofs
are structurally parallel because both costs differ only in their summation
type. -/
theorem chiInfCost_eq_gInfCost (x₀ xbar χ₀ : Fin n → ℝ)
    (ω : ℕ → Fin m → ℝ) :
    S.chiInfCost x₀ xbar χ₀ ω = S.infCost (x₀ - xbar) (x₀ - χ₀) ω := by
  unfold chiInfCost infCost priorPenalty
  -- Rewrite the prior penalty in error coordinates.
  have hprior_error : χ₀ - xbar = -((x₀ - χ₀) - (x₀ - xbar)) := by module
  rw [hprior_error, quadForm_neg]
  congr 1
  exact tsum_congr fun k => S.chiStage_eq_stageCost x₀ χ₀ ω k

/-- **`prop:infhor`, `it:zlim`** in the paper's variables (C2 alone): the
optimal initial estimates and noises converge — the transport of the
registered `tendsto_optInit` / `tendsto_optCtrl` through `χ = x − e`. -/
theorem prop_infhor_zlim (hC2 : S.PriorKerDisjointUUC) (x₀ xbar : Fin n → ℝ) :
    Tendsto (fun T => S.chiOpt x₀ xbar T) atTop
        (nhds (S.chiOptLim x₀ xbar))
      ∧ ∀ k, Tendsto (fun T => S.chiOptCtrl x₀ xbar T k) atTop
        (nhds (S.chiOptCtrlLim x₀ xbar k)) := by
  refine ⟨?_, fun k => S.tendsto_optCtrl hC2 (x₀ - xbar) k⟩
  -- χ̂(0|T) = x(0) − ê(0|T); subtract the initial-error limit from the constant x(0).
  exact (tendsto_const_nhds (x := x₀) (f := atTop (α := ℕ))).sub
    (S.tendsto_optInit hC2 (x₀ - xbar))

/-- **`prop:infhor`, `it:xTT`** in the paper's variables (C1 ∧ C2): the
terminal estimate tracks the limit trajectory — the transport of the
registered `tendsto_optTerm_sub_limTraj` through `χ = x − e`. -/
theorem prop_infhor_xTT (hC1 : S.IsDetectable) (hC2 : S.PriorKerDisjointUUC)
    (x₀ xbar : Fin n → ℝ) :
    Tendsto (fun T => S.chiOptTraj x₀ xbar T T
        - S.chiOptTrajLim x₀ xbar T) atTop (nhds 0) := by
  -- The paper's diagonal transfer for the error system: ê(T|T) − ê_∞(T) → 0.
  have herror_diag := S.tendsto_optTerm_sub_limTraj hC1 hC2 (x₀ - xbar)
  -- Rewrite the χ-diagonal difference as the negated error-diagonal difference.
  have hdiag_error : (fun T => S.chiOptTraj x₀ xbar T T
      - S.chiOptTrajLim x₀ xbar T)
      = fun T => -(S.optTerm (x₀ - xbar) T
        - S.errLQ.traj (S.optInitLim (x₀ - xbar))
            (S.optCtrlLim (x₀ - xbar)) T) := by
    funext T
    unfold chiOptTraj chiOptTrajLim chiOptCtrl
    rw [S.optTerm_eq_traj]
    module
  rw [hdiag_error]
  simpa using herror_diag.neg

/-- **`prop:infhor`, `it:Vlim`** (C2 alone): `V_∞` has the unique minimizer
`(x̂(0|∞), ŵ_∞)` subject to its constraints, and
`min V_∞ = V_∞(x̂(0|∞), ŵ_∞) = V⁰_∞`.

The constraints are the dynamics, built into `chiResid`, and the prior
constraint `U₂'(χ(0) − x̄₀) = 0` (`ChiFeasible`).  `V_∞` is a series of
nonnegative stages; where it diverges the paper's `V_∞` is `+∞`, so the
candidates are the pairs whose stages are summable.  The proof is the
paper's: the limit pair attains `V⁰_∞` (`gInfCost_optLim`); the truncation
argument gives `V_∞ ≥ V⁰_∞` on the feasible set (`valueLim_le_infCost`); and
strict convexity in `(α₁, ω_∞)` gives uniqueness (`eq_optLim_of_infCost_eq`). -/
theorem prop_infhor_Vlim (hC2 : S.PriorKerDisjointUUC) (x₀ xbar : Fin n → ℝ) :
    (S.ChiFeasible xbar (S.chiOptLim x₀ xbar)
        ∧ Summable (S.chiStage x₀ (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar)))
      ∧ (∀ (χ₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ),
          S.ChiFeasible xbar χ₀ → Summable (S.chiStage x₀ χ₀ ω) →
          S.chiInfCost x₀ xbar (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar)
              ≤ S.chiInfCost x₀ xbar χ₀ ω
            ∧ (S.chiInfCost x₀ xbar χ₀ ω
                  = S.chiInfCost x₀ xbar (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar)
                → χ₀ = S.chiOptLim x₀ xbar ∧ ω = S.chiOptCtrlLim x₀ xbar))
      ∧ S.chiInfCost x₀ xbar (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar)
          = S.valueLim (x₀ - xbar) := by
  have hstage : ∀ χ₀ ω, S.chiStage x₀ χ₀ ω = S.stageCost (x₀ - χ₀) ω :=
    fun χ₀ ω => funext (S.chiStage_eq_stageCost x₀ χ₀ ω)
  have hctrl : S.chiOptCtrlLim x₀ xbar = S.optCtrlLim (x₀ - xbar) := rfl
  -- the limit pair attains `V⁰_∞`
  have hval : S.chiInfCost x₀ xbar (S.chiOptLim x₀ xbar) (S.chiOptCtrlLim x₀ xbar)
      = S.valueLim (x₀ - xbar) := by
    rw [S.chiInfCost_eq_gInfCost, S.chiOptLim_sub]
    exact S.gInfCost_optLim hC2 (x₀ - xbar)
  refine ⟨⟨?_, ?_⟩, fun χ₀ ω hfeas hsum => ?_, hval⟩
  · rw [S.chiFeasible_iff_feasible x₀, S.chiOptLim_sub]
    exact S.optInitLim_feasible hC2 _
  · rw [hstage, S.chiOptLim_sub, hctrl]
    exact S.summable_gStage_optLim hC2 _
  -- every other feasible pair of finite cost: the truncation bound and uniqueness
  have hfeas' := (S.chiFeasible_iff_feasible x₀ xbar χ₀).mp hfeas
  rw [hstage] at hsum
  have hge := S.valueLim_le_infCost hfeas' ω hsum
  rw [hval, S.chiInfCost_eq_gInfCost]
  refine ⟨hge, fun hmin => ?_⟩
  obtain ⟨hinit, hnoise⟩ := S.eq_optLim_of_infCost_eq hC2 hfeas' hsum hmin
  refine ⟨?_, hnoise⟩
  unfold chiOptLim
  rw [← hinit]
  abel

end GeneralSystem

end Estimation
