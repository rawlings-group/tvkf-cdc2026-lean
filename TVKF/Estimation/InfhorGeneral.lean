import TVKF.Estimation.StaircaseLQ
import TVKF.Estimation.GeneralNecessity
import TVKF.LinearSystems.IOSS
import TVKF.LinearSystems.Pinv
import TVKF.LinearSystems.LyapunovEquation
import Architect

/-!
# `prop:infhor` at the general level (paper.tex, 2026a)

The infinite-horizon limit of the general full-information problem, with
the paper's hypothesis split: the optimizer and value limits (`it:zlim`,
`it:Vlim`) under C2 alone, and the terminal-error transfer (`it:xTT`)
under C1 ∧ C2. C2-only statements ride the reduction of
`Estimation.Reduction`; the value bound behind them is the C2-only
`exists_value_bound_C2` (`lem:unibounded` with the corrected hypothesis
bookkeeping).
-/

namespace Estimation

open Matrix LinearSystems Filter

open scoped Matrix.Norms.Operator

namespace GeneralSystem

variable {n m p : ℕ} (S : GeneralSystem n m p)

/-! ### Value monotonicity and convergence (`lem:unibounded`) -/

/-- The limiting value `V∞⁰(a)` (finite under C2; junk otherwise). -/
noncomputable def valueLim (a : Fin n → ℝ) : ℝ :=
  ⨆ T, S.value a T

/-! ### The paper's candidate for `lem:unibounded` (steps (a)–(c))

`paper.tex:1006–1032`: partition the kernel basis `U₂` of `Σ₀`
conformably with the staircase blocks, `U₂ = [U₁₂' U₂₂']'`; C2 makes
`U₁₂` full column rank, so `U₁₂'` has independent rows and the
constraint `U₁₂'(χ₁(0) − x̄₁₀) = −U₂₂'(χ₂(0) − x̄₂₀)` is solvable for every
`χ₂(0)`; the candidate is `χ₂(0) = x₂(0)`,
`χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`. In error coordinates
(`e = x − χ`, `a = x(0) − x̄₀`) and staircase blocks:
`e₁(0) = a₁ + (U₁₂')†U₂₂' a₂`, `e₂(0) = 0`. -/

open SpectralPartition in
/-- The kernel basis in staircase coordinates: `U₂ᵀ v = kerT (W v)`. -/
private noncomputable def kerT :
    Matrix (KerIdx S.hSig0.1) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
  (U₂ S.hSig0.1)ᵀ * S.stairWinv

open SpectralPartition in
/-- `U₁₂ᵀ`: the stabilizable-block columns of `kerT`. -/
private noncomputable def kerT₁ : Matrix (KerIdx S.hSig0.1) (Fin S.rk1) ℝ :=
  S.kerT.submatrix id Sum.inl

open SpectralPartition in
/-- `U₂₂ᵀ`: the antistable-block columns of `kerT`. -/
private noncomputable def kerT₂ : Matrix (KerIdx S.hSig0.1) (Fin S.rk2) ℝ :=
  S.kerT.submatrix id Sum.inr

open SpectralPartition in
/-- **Steps (a)–(b): under C2, `U₁₂` has independent columns**, i.e.
`U₁₂ᵀ` is surjective — a vector `U₂w` with vanishing stabilizable block
lies in `ker Σ₀ ∩ uuc`, hence is `0`, hence `w = 0`. -/
private theorem kerT₁_surjective (hC2 : S.C2) :
    Function.Surjective S.kerT₁.mulVecLin := by
  -- stage: `U₁₂ᵀ` injective on rows, i.e. `kerT₁ᵀ` has trivial kernel
  have hkerT₁t_inj : Function.Injective (S.kerT₁ᵀ).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [Matrix.mulVecLin_apply] at hw
    -- staircase image of `U₂ w`; the stabilizable block vanishes by `hw`
    set y : Fin S.rk1 ⊕ Fin S.rk2 → ℝ :=
      S.stairWinvᵀ *ᵥ (U₂ S.hSig0.1 *ᵥ w) with hy_def
    have hblk₁_zero : FIESystem.blk₁ y = 0 := by
      funext i
      have hrow_zero := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, kerT₁,
        kerT, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Pi.zero_apply] at hrow_zero
      simp only [FIESystem.blk₁, Function.comp, hy_def, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      refine Eq.trans ?_ hrow_zero
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    -- `y = (0, blk₂ y)`, so `U₂ w = stairWᵀ y` lies in the uuc subspace
    have hy_split : y = Sum.elim (0 : Fin S.rk1 → ℝ) (FIESystem.blk₂ y) := by
      funext i
      cases i with
      | inl i => exact congrFun hblk₁_zero i
      | inr i => rfl
    have hstairW_y : S.stairWᵀ *ᵥ y = U₂ S.hSig0.1 *ᵥ w := by
      rw [hy_def, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        S.stairWinv_mul_stairW, Matrix.transpose_one, Matrix.one_mulVec]
    have hU₂w_uuc : U₂ S.hSig0.1 *ᵥ w ∈ S.uucSub := by
      rw [← hstairW_y, hy_split]
      exact S.transposeW_elim_mem_uucSub _
    -- stage: `U₂ w ∈ ker Σ₀ ∩ uuc`, so C2 forces `U₂ w = 0` and hence `w = 0`
    have hU₂w_ker : S.Sig0 *ᵥ (U₂ S.hSig0.1 *ᵥ w) = 0 :=
      (mulVec_eq_zero_iff_exists_U₂ S.hSig0.1 _).mpr ⟨w, rfl⟩
    have hU₂w_zero := hC2 _ hU₂w_ker hU₂w_uuc
    have hw_from_U₂w : w = (U₂ S.hSig0.1)ᵀ *ᵥ (U₂ S.hSig0.1 *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, U₂t_mul_U₂, Matrix.one_mulVec]
    rw [hw_from_U₂w, hU₂w_zero, Matrix.mulVec_zero]
  -- stage: rank saturation gives surjectivity of `kerT₁`
  have hrank_transpose : S.kerT₁ᵀ.rank = Fintype.card (KerIdx S.hSig0.1) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hkerT₁t_inj]
    simp
  have hrank_full : S.kerT₁.rank = Fintype.card (KerIdx S.hSig0.1) := by
    rw [← Matrix.rank_transpose]; exact hrank_transpose
  have hrange_top : LinearMap.range S.kerT₁.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank] at *
    rw [hrank_full]
    simp
  exact LinearMap.range_eq_top.mp hrange_top

open SpectralPartition in
/-- The Moore–Penrose pseudoinverse `(U₁₂ᵀ)†`. -/
private noncomputable def kerT₁pinv : Matrix (Fin S.rk1) (KerIdx S.hSig0.1) ℝ :=
  Classical.choose (exists_pinv S.kerT₁)

/-- **The paper's candidate (step (c))**, error coordinates, staircase
blocks: `e₁(0) = a₁ + (U₁₂ᵀ)†U₂₂ᵀ a₂`, `e₂(0) = 0` — that is
`χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`, `χ₂(0) = x₂(0)`. -/
private noncomputable def paperCandidate (a : Fin n → ℝ) : Fin n → ℝ :=
  S.stairWinv *ᵥ Sum.elim
    (FIESystem.blk₁ (S.stairW *ᵥ a)
      + (S.kerT₁pinv * S.kerT₂) *ᵥ FIESystem.blk₂ (S.stairW *ᵥ a)) 0

private lemma stairW_paperCandidate (a : Fin n → ℝ) :
    S.stairW *ᵥ S.paperCandidate a = Sum.elim
      (FIESystem.blk₁ (S.stairW *ᵥ a)
        + (S.kerT₁pinv * S.kerT₂) *ᵥ FIESystem.blk₂ (S.stairW *ᵥ a)) 0 := by
  unfold paperCandidate
  rw [Matrix.mulVec_mulVec, S.stairW_mul_stairWinv, Matrix.one_mulVec]

/-- The candidate's prior deviation in staircase blocks: the paper's
`[(U₁₂')†U₂₂'(x₂(0) − x̄₂₀) ; x₂(0) − x̄₂₀]` (error coordinates flip the
sign of the second block). -/
private lemma stairW_paperCandidate_sub (a : Fin n → ℝ) :
    S.stairW *ᵥ (S.paperCandidate a - a) = Sum.elim
      ((S.kerT₁pinv * S.kerT₂) *ᵥ FIESystem.blk₂ (S.stairW *ᵥ a))
      (-(FIESystem.blk₂ (S.stairW *ᵥ a))) := by
  rw [Matrix.mulVec_sub, S.stairW_paperCandidate]
  funext i
  cases i with
  | inl i =>
    simp only [Pi.sub_apply, Sum.elim_inl, Pi.add_apply, FIESystem.blk₁,
      Function.comp]
    ring
  | inr i =>
    simp only [Pi.sub_apply, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply,
      FIESystem.blk₂, Function.comp]
    ring

open SpectralPartition in
/-- The candidate satisfies the ℙ_T constraint — the displayed
`U₁₂'(χ₁(0) − x̄₁₀) = −U₂₂'(χ₂(0) − x̄₂₀)`, closed by `U₁₂ᵀ(U₁₂ᵀ)† = I`. -/
private theorem paperCandidate_feasible (hC2 : S.C2) (a : Fin n → ℝ) :
    S.Feasible a (S.paperCandidate a) := by
  have kerT_mulVec_blocks : ∀ (w : Fin S.rk1 ⊕ Fin S.rk2 → ℝ),
      S.kerT *ᵥ w = S.kerT₁ *ᵥ FIESystem.blk₁ w + S.kerT₂ *ᵥ FIESystem.blk₂ w := by
    intro w
    funext j
    simp only [kerT₁, kerT₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.submatrix_apply, id_eq, FIESystem.blk₁, FIESystem.blk₂,
      Function.comp, Pi.add_apply]
  have U₂t_mulVec_eq_kerT : ∀ (v : Fin n → ℝ),
      (U₂ S.hSig0.1)ᵀ *ᵥ v = S.kerT *ᵥ (S.stairW *ᵥ v) := by
    intro v
    unfold kerT
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, S.stairWinv_mul_stairW,
      Matrix.mul_one]
  have kerT₁pinv_isPinv : IsPinv S.kerT₁ S.kerT₁pinv := by
    exact Classical.choose_spec (exists_pinv S.kerT₁)
  have kerT₁_mul_pinv : S.kerT₁ * S.kerT₁pinv = 1 :=
    kerT₁pinv_isPinv.mul_self_eq_one_of_surjective (S.kerT₁_surjective hC2)
  rw [S.feasible_iff_range, mem_range_iff_U₂t_eq_zero S.hSig0,
    U₂t_mulVec_eq_kerT]
  rw [S.stairW_paperCandidate_sub, kerT_mulVec_blocks, FIESystem.blk₁_sumElim,
    FIESystem.blk₂_sumElim,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    kerT₁_mul_pinv, Matrix.one_mul, add_neg_cancel]

/-- Step (d): the candidate error has zero antistable block, so it lies
in the stabilizable subspace (`e₂(j) = 0` for all `j`). -/
private theorem paperCandidate_mem_stabilizableSub (a : Fin n → ℝ) :
    S.paperCandidate a ∈ S.stabilizableSub := by
  rw [S.mem_stabilizableSub_iff_inr]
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
@[blueprint "lem:unibounded"
  (title := "Uniformly bounded value function")
  (latexEnv := "lemma")
  (statement := /-- Given C2 and nominal measurements, there exists $c_v \geq 0$ such that $V_T^0
    \leq c_v \norm{x(0) - \ox_0}^2$ for all $x(0), \ox_0 \in \bbR^n$ and $T \geq 0$. -/)]
theorem exists_value_bound_C2 (hC2 : S.C2) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : Fin n → ℝ) (T : ℕ),
      S.value a T ≤ c * norm₂ a ^ 2 := by
  have norm₂_blk₁_paperCandidate_le : ∀ (a : Fin n → ℝ),
      norm₂ (FIESystem.blk₁ (S.stairW *ᵥ S.paperCandidate a))
        ≤ opNorm₂ (Matrix.fromCols (1 : Matrix (Fin S.rk1) (Fin S.rk1) ℝ) (S.kerT₁pinv * S.kerT₂))
          * norm₂ a := by
    intro a
    rw [S.stairW_paperCandidate, FIESystem.blk₁_sumElim]
    -- read `blk₁(paperCandidate)` as the stacked matrix `[I  (U₁₂ᵀ)†U₂₂ᵀ]` acting on `Wa`
    have hstackW_mulVec : FIESystem.blk₁ (S.stairW *ᵥ a)
        + (S.kerT₁pinv * S.kerT₂) *ᵥ FIESystem.blk₂ (S.stairW *ᵥ a)
        = Matrix.fromCols (1 : Matrix (Fin S.rk1) (Fin S.rk1) ℝ)
            (S.kerT₁pinv * S.kerT₂) *ᵥ (S.stairW *ᵥ a) := by
      conv_rhs => rw [← FIESystem.sumElim_blk (S.stairW *ᵥ a)]
      rw [Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    rw [hstackW_mulVec]
    refine (norm₂_mulVec_le _ _).trans (le_of_eq ?_)
    rw [norm₂_eq_of_dot_eq (S.stairW_mulVec_dot_self a)]
  have stairA₁_stabilizable :
      IsStabilizable (complexify S.stairA.toBlocks₁₁) (complexify S.stairG₁) := by
    exact S.stair_stabilizable
  classical
  -- **step (e), `eq:cc` on the paper's block system `(A₁, G₁, C₁)`**: the
  -- stabilizing feedback and its Lyapunov cost `½x₀'Sx₀ ≤ c_c|x₀|₂²`
  have hstab : IsStabilizable (complexify S.stairLQ.A) (complexify S.stairLQ.B) := by
    rw [stairLQ_A, stairLQ_B, complexify_neg]
    exact stairA₁_stabilizable.neg
  obtain ⟨Kt, _hKt, Sl, hSl, _hlyap, _huniq, hcc⟩ := S.stairLQ.eq_cc hstab
  -- the paper's `c_c = ½λ̄(S)`
  set cc : ℝ := (1 / 2) * eigMax hSl.1
  have hcc0 : 0 ≤ cc := mul_nonneg (by norm_num) (eigMax_nonneg' hSl)
  -- cost ≤ Lyapunov energy ≤ eigenvalue bound (two halves of `eq_cc`)
  have hbcost : ∀ (y : Fin S.rk1 → ℝ) (T : ℕ),
      (1 / 2) * S.stairLQ.cost y
          (fun j => Kt *ᵥ ((S.stairLQ.A + S.stairLQ.B * Kt) ^ j *ᵥ y)) T
        ≤ cc * (y ⬝ᵥ y) :=
    fun y T => (hcc y T).1.trans (hcc y T).2
  -- **the paper's constants**: `c_d = c_c‖[I  (U₁₂')†U₂₂']‖₂²`,
  -- `c_e = ‖[(U₁₂')†U₂₂' ; I]‖₂²/(2λ̲(Σ̃₀))`, `c_v = c_d + c_e`
  set K : Matrix (Fin S.rk1) (Fin S.rk2) ℝ := S.kerT₁pinv * S.kerT₂ with hK
  set Md : Matrix (Fin S.rk1) (Fin S.rk1 ⊕ Fin S.rk2) ℝ :=
    Matrix.fromCols (1 : Matrix (Fin S.rk1) (Fin S.rk1) ℝ) K with hMd
  set Me : Matrix (Fin S.rk1 ⊕ Fin S.rk2) (Fin S.rk2) ℝ :=
    Matrix.fromRows K (1 : Matrix (Fin S.rk2) (Fin S.rk2) ℝ) with hMe
  set cd : ℝ := cc * opNorm₂ Md ^ 2 with hcd
  set ce : ℝ := opNorm₂ Me ^ 2 / (2 * SpectralPartition.minPosEig S.hSig0.1) with hce
  have hm : 0 ≤ SpectralPartition.minPosEig S.hSig0.1 :=
    SpectralPartition.minPosEig_nonneg S.hSig0
  have hcd0 : 0 ≤ cd := mul_nonneg hcc0 (sq_nonneg _)
  have hce0 : 0 ≤ ce := div_nonneg (sq_nonneg _) (by positivity)
  have hcv : ∀ (a : Fin n → ℝ) (T : ℕ), S.value a T ≤ (cd + ce) * norm₂ a ^ 2 := by
    intro a T
    -- **the paper's candidate** (steps (a)–(c)): `χ₂(0) = x₂(0)`,
    -- `χ₁(0) = x̄₁₀ − (U₁₂')†U₂₂'(x₂(0) − x̄₂₀)`
    set e₀ : Fin n → ℝ := S.paperCandidate a with he₀
    have hfeas : S.Feasible a e₀ := S.paperCandidate_feasible hC2 a
    have hmem : e₀ ∈ S.stabilizableSub := S.paperCandidate_mem_stabilizableSub a
    -- `x₂ = x₂(0) − x̄₂₀`, with `|x₂|₂² ≤ |Wa|₂² = |a|₂²`
    set x₂ : Fin S.rk2 → ℝ := FIESystem.blk₂ (S.stairW *ᵥ a) with hx₂
    have hx₂le : x₂ ⬝ᵥ x₂ ≤ a ⬝ᵥ a := by
      rw [← S.stairW_mulVec_dot_self a]
      exact S.blk₂_dot_le _
    -- **step (f)**: `ℓ_x(χ(0) − x̄₀) ≤ c_e|x₂|₂²` through `λ̲(Σ̃₀)` (eq:quadbound
    -- on `Σ₀†` over its range) and the paper's stacked matrix
    have hprior : S.priorPen a e₀ ≤ ce * (x₂ ⬝ᵥ x₂) := by
      unfold priorPen
      have hrange : ∃ z, e₀ - a = S.Sig0 *ᵥ z :=
        (S.feasible_iff_range a e₀).mp hfeas
      have hquad_symmPinv := SpectralPartition.quadForm_symmPinv_le_of_range S.hSig0 hrange
      -- deviation lies in the paper's stacked form `[(U₁₂ᵀ)†U₂₂ᵀ ; I] x₂`
      have hdev_norm : (e₀ - a) ⬝ᵥ (e₀ - a) = (Me *ᵥ x₂) ⬝ᵥ (Me *ᵥ x₂) := by
        rw [← S.stairW_mulVec_dot_self (e₀ - a), he₀, S.stairW_paperCandidate_sub, hMe,
          Matrix.fromRows_mulVec, Matrix.one_mulVec]
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.neg_apply, neg_mul_neg]
        rfl
      have hopNorm_Me := dotProduct_mulVec_self_le Me x₂
      have hminv : 0 ≤ (SpectralPartition.minPosEig S.hSig0.1)⁻¹ := inv_nonneg.mpr hm
      calc (1 / 2) * quadForm (symmPinv S.hSig0.1) (e₀ - a)
          ≤ (1 / 2) * ((SpectralPartition.minPosEig S.hSig0.1)⁻¹
              * ((e₀ - a) ⬝ᵥ (e₀ - a))) :=
            mul_le_mul_of_nonneg_left hquad_symmPinv (by norm_num)
        _ = (1 / 2) * ((SpectralPartition.minPosEig S.hSig0.1)⁻¹
              * ((Me *ᵥ x₂) ⬝ᵥ (Me *ᵥ x₂))) := by rw [hdev_norm]
        _ ≤ (1 / 2) * ((SpectralPartition.minPosEig S.hSig0.1)⁻¹
              * (opNorm₂ Me ^ 2 * (x₂ ⬝ᵥ x₂))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hopNorm_Me hminv) (by norm_num)
        _ = ce * (x₂ ⬝ᵥ x₂) := by
            rw [hce]
            ring
    -- **step (e), cost side**: the candidate's error stays in the stabilizable
    -- subspace, so its cost is the block LQ cost of the stabilizing rollout,
    -- bounded by `c_c|e₁(0)|₂² ≤ c_d|a|₂²`
    set y : Fin S.rk1 → ℝ := FIESystem.blk₁ (S.stairW *ᵥ e₀)
    set ω : ℕ → Fin m → ℝ := fun j =>
      Kt *ᵥ ((S.stairLQ.A + S.stairLQ.B * Kt) ^ j *ᵥ y) with hω
    have hcost : (1 / 2) * S.glq.cost e₀ ω T ≤ cd * (a ⬝ᵥ a) := by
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
    have hval := S.value_le_gCost hfeas ω T
    unfold gCost at hval
    rw [norm₂_sq]
    have hce_le : ce * (x₂ ⬝ᵥ x₂) ≤ ce * (a ⬝ᵥ a) :=
      mul_le_mul_of_nonneg_left hx₂le hce0
    linarith
  exact ⟨cd + ce, add_nonneg hcd0 hce0, hcv⟩

/-- Under C2 the values converge to `valueLim` from below. -/
@[blueprint "lem:unibounded:conv"
  (title := "Convergence of the value function")
  (latexEnv := "lemma")
  (statement := /-- Given C2, the sequence $(V_T^0)_{T \geq 0}$ converges and $V_\infty^0$
    exists. -/)]
theorem tendsto_value (hC2 : S.C2) (a : Fin n → ℝ) :
    Tendsto (fun T => S.value a T) atTop (nhds (S.valueLim a)) := by
  have value_mono : ∀ (a : Fin n → ℝ) {T τ : ℕ} (h : T ≤ τ), S.value a T ≤ S.value a τ := by
    intro a T τ h
    calc S.value a T
        ≤ S.gCost a (S.optInit a τ) (S.optNoise a τ) T :=
          S.value_le_gCost (S.optInit_feasible a τ) _ T
    _ ≤ S.gCost a (S.optInit a τ) (S.optNoise a τ) τ := by
        unfold gCost
        have := S.glq.cost_mono (S.optInit a τ)
          (S.optNoise a τ) h
        linarith
    _ = S.value a τ := S.gCost_optNoise a τ
  obtain ⟨c, hc, hb⟩ := S.exists_value_bound_C2 hC2
  refine tendsto_atTop_ciSup (fun T τ h => value_mono a h)
    ⟨c * norm₂ a ^ 2, ?_⟩
  rintro x ⟨T, rfl⟩
  exact hb a T

/-- Each finite-horizon value is bounded by the limiting value under C2. -/
theorem value_le_valueLim (hC2 : S.C2) (a : Fin n → ℝ) (T : ℕ) :
    S.value a T ≤ S.valueLim a := by
  obtain ⟨c, hc, hb⟩ := S.exists_value_bound_C2 hC2
  refine le_ciSup ⟨c * norm₂ a ^ 2, ?_⟩ T
  rintro x ⟨τ, rfl⟩
  exact hb a τ

/-- **The variational front door** (F6): the value is the least cost
over feasible decision pairs — the Riccati recursion behind
`optInit`/`optCtrl` is a construction witness, not part of any
statement. -/
@[blueprint "lem:exist"
  (title := /-- Existence of the solution to $\bbP_T$ -/)
  (latexEnv := "lemma")
  (statement := /-- The optimal value $V_T^0$ of $\bbP_T$ (\cref{def:PT:value}) exists for all $A,
    G, C$ and $Q > 0$, $R > 0$, $\Sigma_0 \geq 0$: it is attained, and is the least cost over
    feasible decisions (\cref{def:PT:feasible}). -/)]
theorem value_isLeast (a : Fin n → ℝ) (T : ℕ) :
    IsLeast {c : ℝ | ∃ e₀ ω, S.Feasible a e₀ ∧ c = S.gCost a e₀ ω T}
      (S.value a T) := by
  constructor
  · exact ⟨S.optInit a T, S.optNoise a T,
      S.optInit_feasible a T, (S.gCost_optNoise a T).symm⟩
  · rintro c ⟨e₀, ω, hfeas, rfl⟩
    exact S.value_le_gCost hfeas ω T

/-! ### The exact gap (`eq:gap`) and its energy corollary (C2-free) -/

/-- **`eq:gap`** (`paper.tex:1140–1148`), by the paper's route: `eq:quadmin`
at the stacked quadratic `V_T(z) = ½z'H_Tz + d_T'z + f_T` gives
`V_T(z) − V_T⁰ = ½‖z − ẑ_T‖²_{H_T}`, and `½‖δz‖²_{H_T}` expanded along the two
contributions to `H_T` is `‖δα₁‖²_{Σ̃₀⁻¹} + Σ(‖δω‖²_{Q⁻¹} + ‖δν‖²_{R⁻¹})` —
the zero-prior cost of the deviation pair. -/
theorem gCost_gap {a e₀ : Fin n → ℝ}
    (hfeas : S.Feasible a e₀) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    S.gCost a e₀ ω T
      = S.value a T
        + S.gCost 0 (e₀ - S.optInit a T)
            (fun j => ω j - S.optNoise a T j) T := by
  have stackW_sub : ∀ (z z' : S.StackIdx T → ℝ) (k : ℕ),
      S.stackW T (z - z') k = S.stackW T z k - S.stackW T z' k := by
    intro z z' k
    unfold stackW padCtrl
    split_ifs
    · rfl
    · simp
  have stackE_sub : ∀ (z z' : S.StackIdx T → ℝ),
      S.stackE T (z - z') = S.stackE T z - S.stackE T z' := by
    intro z z'
    unfold stackE
    rw [← Matrix.mulVec_sub]
    rfl
  -- the pair as a stacked decision `z = (α₁, ω̄_T)`
  obtain ⟨z, hz, hzω⟩ := S.exists_stack_of_feasible T hfeas ω
  have hgCost_stack : S.gCost a e₀ ω T = S.gCost a (a + S.stackE T z) (S.stackW T z) T := by
    rw [hz]
    unfold gCost
    congr 2
    exact S.glq.cost_congr _ fun j hj => (hzω j hj).symm
  -- `eq:quadmin` at `H_T`, then read `ẑ_T` as the optimizer
  rw [hgCost_stack, S.stackCost_expand T a z, ← S.value_eq_stack_zhat]
  congr 1
  unfold stackQ
  have he : S.stackE T (z - S.zhat T a) = e₀ - S.optInit a T := by
    rw [stackE_sub, S.optInit_eq_zhat T a, hz]
    abel
  rw [he]
  unfold gCost
  congr 2
  refine S.glq.cost_congr _ fun j hj => ?_
  rw [stackW_sub, hzω j hj, S.optNoise_eq_zhat T a j hj]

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
            (S.C *ᵥ S.glq.traj d δ k) ⬝ᵥ (S.C *ᵥ S.glq.traj d δ k)
      ≤ c * S.gCost 0 d δ T := by
  -- **the paper's constants**: `λ̄(Σ₀)`, `λ̲(Q⁻¹)`, `λ̲(R⁻¹)`
  set cr : ℝ := eigMax S.hSig0.1
  have hcr : 0 ≤ cr := eigMax_nonneg' S.hSig0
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
  have hprior_energy : d ⬝ᵥ d ≤ cr * (2 * S.priorPen 0 d) := by
    have hprior_eq : S.priorPen 0 d = (1 / 2) * quadForm S.Sig0 z := by
      unfold priorPen
      rw [sub_zero, hz, quadForm_symmPinv_image S.hSig0]
    rw [hprior_eq, hz]
    linarith [hbr z]
  -- stage: input stage part — `|δk|²₂ ≤ (1/λ̲(Q⁻¹))·½‖δk‖²_{Q⁻¹}` (eq:quadbound)
  have hinput_energy : ∀ k, δ k ⬝ᵥ δ k ≤ cq⁻¹ * quadForm S.glq.Ru (δ k) := fun k => by
    rw [← div_eq_inv_mul, le_div_iff₀ hcq, mul_comm]
    exact hbq (δ k)
  -- stage: output stage part — `|Cx(k)|²₂ ≤ (1/λ̲(R⁻¹))·½‖Cx(k)‖²_{R⁻¹}` (eq:quadbound)
  have houtput_energy : ∀ k, (S.C *ᵥ S.glq.traj d δ k) ⬝ᵥ (S.C *ᵥ S.glq.traj d δ k)
      ≤ cR⁻¹ * quadForm S.glq.Qs (S.glq.traj d δ k) := fun k => by
    rw [S.quadForm_glq_Qs, ← div_eq_inv_mul, le_div_iff₀ hcR, mul_comm]
    exact hbR (S.C *ᵥ S.glq.traj d δ k)
  -- stage: sum stages to bound the input and output energies by the LQ cost
  have hsum_input : ∑ k ∈ Finset.range T, δ k ⬝ᵥ δ k
      ≤ cq⁻¹ * S.glq.cost d δ T := by
    unfold LQSystem.cost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hQs_nn : (0:ℝ) ≤ quadForm S.glq.Qs (S.glq.traj d δ k) :=
      S.glq.hQs.quadForm_nonneg _
    have hcq_nn : (0:ℝ) ≤ cq⁻¹ := by positivity
    nlinarith [hinput_energy k]
  have hsum_output : ∑ k ∈ Finset.range T,
      (S.C *ᵥ S.glq.traj d δ k) ⬝ᵥ (S.C *ᵥ S.glq.traj d δ k)
      ≤ cR⁻¹ * S.glq.cost d δ T := by
    unfold LQSystem.cost
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hRu_nn : (0:ℝ) ≤ quadForm S.glq.Ru (δ k) :=
      S.glq.hRu.posSemidef.quadForm_nonneg _
    have hcR_nn : (0:ℝ) ≤ cR⁻¹ := by positivity
    nlinarith [houtput_energy k]
  -- stage: assemble prior + input + output ≤ `2(λ̄(Σ₀) + 1/λ̲(Q⁻¹) + 1/λ̲(R⁻¹)) · gCost`
  have hcost_nn : (0:ℝ) ≤ S.glq.cost d δ T :=
    Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
  have hpen_nn : (0:ℝ) ≤ S.priorPen 0 d := S.priorPen_nonneg _ _
  unfold gCost
  have hprior_expand : cr * (2 * S.priorPen 0 d)
      ≤ 2 * (cr + cq⁻¹ + cR⁻¹) * S.priorPen 0 d := by
    have : (0:ℝ) ≤ cq⁻¹ + cR⁻¹ := by positivity
    nlinarith
  have hcost_expand : (cq⁻¹ + cR⁻¹) * S.glq.cost d δ T
      ≤ (cr + cq⁻¹ + cR⁻¹) * S.glq.cost d δ T := by
    nlinarith
  nlinarith [hprior_energy, hsum_input, hsum_output]

/-! ### `it:zlim`: the optimizer limits, under C2 alone -/

/-- The limiting optimal initial error. -/
noncomputable def optInitLim (a : Fin n → ℝ) : Fin n → ℝ :=
  limUnder atTop (fun T => S.optInit a T)

/-- The limiting optimal noise sequence. -/
noncomputable def optCtrlLim (a : Fin n → ℝ) (k : ℕ) : Fin m → ℝ :=
  limUnder atTop (fun T => S.optNoise a T k)

private lemma continuous_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) :
    Continuous (fun v : β → ℝ => M *ᵥ v) :=
  M.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_quadForm {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) : Continuous (fun v : α → ℝ => quadForm M v) := by
  unfold quadForm
  exact continuous_id.dotProduct ((continuous_mulVec M).comp continuous_id)

/-- **Truncation gap** (the direct `eq:gapopt` mechanism): for
`T ≤ τ`, the `τ`-optimal pair at horizon `T` deviates from the
`T`-optimum by at most the value increment, in the gap metric. -/
theorem truncation_gap (a : Fin n → ℝ) {T τ : ℕ} (h : T ≤ τ) :
    S.gCost 0 (S.optInit a τ - S.optInit a T)
      (fun j => S.optNoise a τ j
        - S.optNoise a T j) T
      ≤ S.value a τ - S.value a T := by
  have hgap := S.gCost_gap (S.optInit_feasible a τ)
    (S.optNoise a τ) T
  -- the τ-optimal pair at horizon `T` costs at most `V_τ` by cost monotonicity
  have hcost_le_val : S.gCost a (S.optInit a τ)
      (S.optNoise a τ) T ≤ S.value a τ := by
    unfold gCost
    have hcost_mono := S.glq.cost_mono (S.optInit a τ)
      (S.optNoise a τ) h
    have hgcost_at_τ := S.gCost_optNoise a τ
    unfold gCost at hgcost_at_τ
    linarith
  linarith

/-- **`it:zlim` (initial error)**: the optimal initial errors converge,
under C2 alone — direct proof by the truncation gap and the energy
corollary. -/
theorem tendsto_optInit (hC2 : S.C2) (a : Fin n → ℝ) :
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
        Finset.sum_nonneg fun k _ => dot_self_nonneg _
      have houtput_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range N,
          (S.C *ᵥ S.glq.traj (S.optInit a τ - S.optInit a N)
            (fun j => S.optNoise a τ j - S.optNoise a N j) k)
          ⬝ᵥ (S.C *ᵥ S.glq.traj (S.optInit a τ - S.optInit a N)
            (fun j => S.optNoise a τ j - S.optNoise a N j) k) :=
        Finset.sum_nonneg fun k _ => dot_self_nonneg _
      have hnorm_le_dot := sq_norm_le_dotProduct (S.optInit a τ - S.optInit a N)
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
theorem tendsto_optCtrl (hC2 : S.C2) (a : Fin n → ℝ) (k : ℕ) :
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
          (fun j _ => dot_self_nonneg _) (Finset.mem_range.mpr hNk)
      have houtput_sum_nn : (0:ℝ) ≤ ∑ j ∈ Finset.range N,
          (S.C *ᵥ S.glq.traj (S.optInit a τ - S.optInit a N)
            (fun i => S.optNoise a τ i - S.optNoise a N i) j)
          ⬝ᵥ (S.C *ᵥ S.glq.traj (S.optInit a τ - S.optInit a N)
            (fun i => S.optNoise a τ i - S.optNoise a N i) j) :=
        Finset.sum_nonneg fun j _ => dot_self_nonneg _
      have hinit_dot_nn : (0:ℝ) ≤ (S.optInit a τ - S.optInit a N) ⬝ᵥ (S.optInit a τ - S.optInit a N) :=
        dot_self_nonneg _
      have hnorm_le_dot := sq_norm_le_dotProduct (S.optNoise a τ k - S.optNoise a N k)
      nlinarith
    rw [dist_eq_norm]
    have hnorm_sq_lt : ‖S.optNoise a τ k
        - S.optNoise a N k‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hnorm_sq_bound hN
    nlinarith [norm_nonneg (S.optNoise a τ k
      - S.optNoise a N k), hε]
  exact hcauchy.tendsto_limUnder

/-! ### `eq:ellT`: the last optimal stage cost vanishes -/

/-- One stage cost of the general LQ layer — the paper's
`ℓ(ω(k), ν(k)) = ½(‖ω(k)‖²_{Q⁻¹} + ‖ν(k)‖²_{R⁻¹})`. -/
noncomputable def gStage (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ)
    (k : ℕ) : ℝ :=
  (1 / 2) * (quadForm S.glq.Qs (S.glq.traj e₀ ω k) + quadForm S.glq.Ru (ω k))

lemma gStage_nonneg (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (k : ℕ) :
    0 ≤ S.gStage e₀ ω k :=
  mul_nonneg (by norm_num) (S.glq.stage_nonneg _ _)

lemma cost_eq_sum_gStage (e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) (T : ℕ) :
    (1 / 2) * S.glq.cost e₀ ω T = ∑ k ∈ Finset.range T, S.gStage e₀ ω k := by
  unfold LQSystem.cost gStage
  rw [Finset.mul_sum]

/-- **`eq:ellT`** under C2: the final optimal stage cost
`ℓ(ŵ(T|T+1), v̂(T|T+1))` tends to zero. -/
@[blueprint "eq:ellT"
  (title := "The last stage cost vanishes")
  (latexEnv := "lemma")
  (statement := /-- Given C2, $\ell(\what(T \mid T+1), \vhat(T \mid T+1)) \tends 0$ as $T \tends
    \infty$. -/)]
theorem tendsto_lastStage (hC2 : S.C2) (a : Fin n → ℝ) :
    Tendsto (fun T => S.gStage (S.optInit a (T + 1)) (S.optNoise a (T + 1)) T)
      atTop (nhds 0) := by
  -- stage: extract the last stage as `V_{T+1} - V_T`
  have lastStage_le_value_diff : ∀ (T : ℕ),
      S.gStage (S.optInit a (T + 1)) (S.optNoise a (T + 1)) T
        ≤ S.value a (T + 1) - S.value a T := by
    intro T
    have hval_le_partial := S.value_le_gCost (S.optInit_feasible a (T + 1))
      (S.optNoise a (T + 1)) T
    have hopt_cost := S.gCost_optNoise a (T + 1)
    unfold gCost at hval_le_partial hopt_cost
    have hcost_succ : S.glq.cost (S.optInit a (T + 1))
        (S.optNoise a (T + 1)) (T + 1)
        = S.glq.cost (S.optInit a (T + 1))
            (S.optNoise a (T + 1)) T
          + (quadForm S.glq.Qs (S.glq.traj (S.optInit a (T + 1))
              (S.optNoise a (T + 1)) T)
            + quadForm S.glq.Ru
              (S.optNoise a (T + 1) T)) := by
      unfold LQSystem.cost
      rw [Finset.sum_range_succ]
    unfold gStage
    linarith
  -- stage: `V_{T+1} - V_T → 0` from `V_T → V_∞`
  have htend := S.tendsto_value hC2 a
  have hdiff_to_zero : Tendsto (fun T => S.value a (T + 1) - S.value a T) atTop
      (nhds 0) := by
    simpa using (htend.comp (tendsto_add_atTop_nat 1)).sub htend
  exact squeeze_zero (fun T => S.gStage_nonneg _ _ _)
    (fun T => lastStage_le_value_diff T) hdiff_to_zero

/-! ### `it:Vlim`: the infinite-horizon cost of the limit pair -/

/-- The infinite-horizon cost `V_∞` of a decision pair: prior penalty
plus the series of stage costs. -/
noncomputable def gInfCost (a e₀ : Fin n → ℝ) (ω : ℕ → Fin m → ℝ) : ℝ :=
  S.priorPen a e₀ + ∑' k, S.gStage e₀ ω k

/-- Trajectories converge stagewise along the optimizer limits. -/
theorem tendsto_traj (hC2 : S.C2) (a : Fin n → ℝ) : ∀ k,
    Tendsto (fun T => S.glq.traj (S.optInit a T)
        (S.optNoise a T) k) atTop
      (nhds (S.glq.traj (S.optInitLim a) (S.optCtrlLim a) k))
  | 0 => by
    simpa only [LQSystem.traj_zero] using S.tendsto_optInit hC2 a
  | k + 1 => by
    simp only [LQSystem.traj_succ]
    exact (((continuous_mulVec S.glq.A).tendsto _).comp
        (tendsto_traj hC2 a k)).add
      (((continuous_mulVec S.glq.B).tendsto _).comp
        (S.tendsto_optCtrl hC2 a k))

/-- Stage costs converge along the optimizer limits. -/
theorem tendsto_gStage (hC2 : S.C2) (a : Fin n → ℝ) (k : ℕ) :
    Tendsto (fun T => S.gStage (S.optInit a T)
        (S.optNoise a T) k) atTop
      (nhds (S.gStage (S.optInitLim a) (S.optCtrlLim a) k)) := by
  unfold gStage
  exact ((((continuous_quadForm S.glq.Qs).tendsto _).comp
      (S.tendsto_traj hC2 a k)).add
    (((continuous_quadForm S.glq.Ru).tendsto _).comp
      (S.tendsto_optCtrl hC2 a k))).const_mul _

/-- The prior penalty converges along the optimizer limits. -/
theorem tendsto_priorPen (hC2 : S.C2) (a : Fin n → ℝ) :
    Tendsto (fun T => S.priorPen a (S.optInit a T)) atTop
      (nhds (S.priorPen a (S.optInitLim a))) := by
  unfold priorPen quadForm
  have hcont : Continuous (fun v : Fin n → ℝ =>
      (v - a) ⬝ᵥ (symmPinv S.hSig0.1 *ᵥ (v - a))) := by
    have hsub : Continuous (fun v : Fin n → ℝ => v - a) :=
      continuous_id.sub continuous_const
    exact hsub.dotProduct ((continuous_mulVec _).comp hsub)
  exact ((hcont.tendsto _).comp (S.tendsto_optInit hC2 a)).const_mul _

/-- Partial limit costs stay below the limiting value. -/
theorem partial_le_valueLim (hC2 : S.C2) (a : Fin n → ℝ) (N : ℕ) :
    S.priorPen a (S.optInitLim a)
      + ∑ k ∈ Finset.range N, S.gStage (S.optInitLim a) (S.optCtrlLim a) k
    ≤ S.valueLim a := by
  have hlim : Tendsto (fun T => S.priorPen a (S.optInit a T)
      + ∑ k ∈ Finset.range N, S.gStage (S.optInit a T)
          (S.optNoise a T) k) atTop
      (nhds (S.priorPen a (S.optInitLim a)
        + ∑ k ∈ Finset.range N,
            S.gStage (S.optInitLim a) (S.optCtrlLim a) k)) := by
    refine (S.tendsto_priorPen hC2 a).add ?_
    exact tendsto_finset_sum _ fun k _ => S.tendsto_gStage hC2 a k
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with T hT
  -- truncating stages to `Finset.range N ⊆ Finset.range T` only drops nonneg terms
  have hpartial_le_cost : ∑ k ∈ Finset.range N, S.gStage (S.optInit a T)
      (S.optNoise a T) k
      ≤ (1 / 2) * S.glq.cost (S.optInit a T) (S.optNoise a T) T := by
    rw [cost_eq_sum_gStage]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hT) fun k _ _ => S.gStage_nonneg _ _ _
  have hcost_eq_value : S.priorPen a (S.optInit a T)
      + (1 / 2) * S.glq.cost (S.optInit a T) (S.optNoise a T) T
      = S.value a T := S.gCost_optNoise a T
  have hval_ub := S.value_le_valueLim hC2 a T
  linarith

/-- The limit pair is feasible (closedness of the prior range). -/
theorem optInitLim_feasible (hC2 : S.C2) (a : Fin n → ℝ) :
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
private lemma summable_gStage_optLim (hC2 : S.C2) (a : Fin n → ℝ) :
    Summable (fun k => S.gStage (S.optInitLim a) (S.optCtrlLim a) k) := by
  refine summable_of_sum_range_le (fun k => S.gStage_nonneg _ _ _)
    (c := S.valueLim a - S.priorPen a (S.optInitLim a)) fun N => ?_
  have hpartial := S.partial_le_valueLim hC2 a N
  linarith

/-- At the limit pair, the infinite-horizon cost equals `V_∞^0` — the
error-side version of the `it:Vlim` identity `prop_infhor_Vlim`
translates through `chiInfCost_eq_gInfCost`. -/
theorem gInfCost_optLim (hC2 : S.C2) (a : Fin n → ℝ) :
    S.gInfCost a (S.optInitLim a) (S.optCtrlLim a) = S.valueLim a := by
  have hsummable := S.summable_gStage_optLim hC2 a
  refine le_antisymm ?_ ?_
  · -- `≤`: dominate every prefix, then pass to the series.
    unfold gInfCost
    have htsum_bound := Real.tsum_le_of_sum_range_le
      (f := fun k => S.gStage (S.optInitLim a) (S.optCtrlLim a) k)
      (c := S.valueLim a - S.priorPen a (S.optInitLim a))
      (fun k => S.gStage_nonneg _ _ _) (fun N => by
        have hpartial := S.partial_le_valueLim hC2 a N
        linarith)
    linarith
  · -- `≥`: every horizon-T value is dominated by the limit-pair series.
    have hvalue_le : ∀ T, S.value a T
        ≤ S.gInfCost a (S.optInitLim a) (S.optCtrlLim a) := by
      intro T
      have hvalT := S.value_le_gCost (S.optInitLim_feasible hC2 a)
        (S.optCtrlLim a) T
      refine hvalT.trans ?_
      unfold gCost gInfCost
      have hprefix_le :
          (1 / 2) * S.glq.cost (S.optInitLim a) (S.optCtrlLim a) T
            ≤ ∑' k, S.gStage (S.optInitLim a) (S.optCtrlLim a) k := by
        rw [cost_eq_sum_gStage]
        exact hsummable.sum_le_tsum _ fun k _ => S.gStage_nonneg _ _ _
      linarith
    exact ciSup_le hvalue_le

/-! ### `it:xTT`: terminal errors track the limit rollout, under C1 ∧ C2 -/

/-- The optimal terminal error is the trajectory endpoint of the
optimal pair. -/
lemma optTerm_eq_traj (a : Fin n → ℝ) (T : ℕ) :
    S.optTerm a T = S.glq.traj (S.optInit a T)
      (S.optNoise a T) T := rfl

/-- **`it:xTT`**: under C1 ∧ C2 the horizon-`T` terminal error tracks
the endpoint of the limit rollout. -/
theorem tendsto_optTerm_sub_limTraj (hC1 : S.C1) (hC2 : S.C2)
    (a : Fin n → ℝ) :
    Tendsto (fun T => S.optTerm a T
        - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T) atTop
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
  have hgap : ∀ T, S.gCost 0 (d T) (δ T) T
      ≤ S.valueLim a - S.value a T := by
    intro T
    set e : ℕ → Fin n → ℝ := fun p => S.optInit a p - S.optInit a T with he
    set ω : ℕ → ℕ → Fin m → ℝ :=
      fun p j => S.optNoise a p j - S.optNoise a T j with hω
    have hfin : ∀ p, T ≤ p →
        S.gCost 0 (e p) (ω p) T ≤ S.value a p - S.value a T :=
      fun p hp => S.truncation_gap a hp
    have he_lim : Tendsto e atTop (nhds (d T)) := by
      simpa only [he, hd] using
        (S.tendsto_optInit hC2 a).sub_const (S.optInit a T)
    have hω_lim : ∀ j, Tendsto (fun p => ω p j) atTop (nhds (δ T j)) := fun j => by
      simpa only [hω, hδ] using
        (S.tendsto_optCtrl hC2 a j).sub_const (S.optNoise a T j)
    have htraj_lim : ∀ k, Tendsto (fun p => S.glq.traj (e p) (ω p) k)
        atTop (nhds (S.glq.traj (d T) (δ T) k)) := by
      intro k
      induction k with
      | zero => simpa only [LQSystem.traj_zero] using he_lim
      | succ k ih =>
        simp only [LQSystem.traj_succ]
        exact (((continuous_mulVec S.glq.A).tendsto _).comp ih).add
          (((continuous_mulVec S.glq.B).tendsto _).comp (hω_lim k))
    have hcost_lim : Tendsto (fun p => S.gCost 0 (e p) (ω p) T) atTop
        (nhds (S.gCost 0 (d T) (δ T) T)) := by
      unfold gCost priorPen LQSystem.cost
      simp only [sub_zero]
      refine Tendsto.add (Tendsto.const_mul _ ?_) (Tendsto.const_mul _ ?_)
      · exact ((continuous_quadForm (symmPinv S.hSig0.1)).tendsto _).comp
          he_lim
      · refine tendsto_finset_sum _ fun k _ => Tendsto.add ?_ ?_
        · exact ((continuous_quadForm S.glq.Qs).tendsto _).comp (htraj_lim k)
        · exact ((continuous_quadForm S.glq.Ru).tendsto _).comp (hω_lim k)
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
  have hrec : ∀ T k, S.glq.traj (d T) (δ T) (k + 1)
      = S.A *ᵥ S.glq.traj (d T) (δ T) k + (-S.G) *ᵥ δ T k := by
    intro T k
    rw [LQSystem.traj_succ]
    rfl
  -- terminal deviation controlled by the gap through `eq:iosssum`
  have hterm : ∀ T, ‖S.glq.traj (d T) (δ T) T‖ ^ 2
      ≤ cT * (S.valueLim a - S.value a T) := by
    intro T
    -- stage: `eq:iosssum` gives `a₁‖x(T)‖² ≤ a₂‖x(0)‖² + c₁Σ‖δ‖² + c₂Σ‖Cx‖²`
    have hioss_terminal := terminal_dot_bound_of_ioss ha₃.le hbounds hdiss
      (fun k => S.glq.traj (d T) (δ T) k) (δ T) (hrec T) T
    have henergy := hbE (hdfeas T) (δ T) T
    have hgap_T := hgap T
    have hgap_nn : 0 ≤ S.gCost 0 (d T) (δ T) T := by
      unfold gCost
      have hpen_nn := S.priorPen_nonneg 0 (d T)
      have hcost_nn : (0:ℝ) ≤ S.glq.cost (d T) (δ T) T :=
        Finset.sum_nonneg fun k _ => S.glq.stage_nonneg _ _
      linarith
    -- non-negativity of the three IOSS energy summands
    have hd_nn : (0:ℝ) ≤ d T ⬝ᵥ d T := dot_self_nonneg _
    have hδ_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k :=
      Finset.sum_nonneg fun k _ => dot_self_nonneg _
    have hCtraj_sum_nn : (0:ℝ) ≤ ∑ k ∈ Finset.range T,
        (S.C *ᵥ S.glq.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.glq.traj (d T) (δ T) k) :=
      Finset.sum_nonneg fun k _ => dot_self_nonneg _
    -- `a₂, c₁, c₂ ≤ K = max a₂ (max c₁ c₂)` merges the IOSS constants
    have hKa : a₂ ≤ K := le_max_left _ _
    have hKc₁ : c₁ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hKc₂ : c₂ ≤ K :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    -- stage: merge the IOSS RHS under the single constant `K`
    have hlyap_bound : a₁ * (S.glq.traj (d T) (δ T) T ⬝ᵥ S.glq.traj (d T) (δ T) T)
        ≤ K * (d T ⬝ᵥ d T + (∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k)
          + ∑ k ∈ Finset.range T,
            (S.C *ᵥ S.glq.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.glq.traj (d T) (δ T) k)) := by
      rw [LQSystem.traj_zero] at hioss_terminal
      nlinarith
    -- stage: chain energy bound and gap bound to control the RHS by the value gap
    have hK_gap : K * (d T ⬝ᵥ d T + (∑ k ∈ Finset.range T, δ T k ⬝ᵥ δ T k)
        + ∑ k ∈ Finset.range T,
          (S.C *ᵥ S.glq.traj (d T) (δ T) k) ⬝ᵥ (S.C *ᵥ S.glq.traj (d T) (δ T) k))
        ≤ K * (cE * (S.valueLim a - S.value a T)) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      have hcE_gap : cE * S.gCost 0 (d T) (δ T) T
          ≤ cE * (S.valueLim a - S.value a T) :=
        mul_le_mul_of_nonneg_left hgap_T hcE.le
      linarith
    -- stage: divide by `a₁` and unpack `‖·‖² ≤ ⟨·,·⟩` to reach `cT · (V∞ − V_T)`
    have hnorm_sq_scaled : ‖S.glq.traj (d T) (δ T) T‖ ^ 2
        ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) := by
      have hchain : a₁ * (S.glq.traj (d T) (δ T) T ⬝ᵥ S.glq.traj (d T) (δ T) T)
          ≤ K * (cE * (S.valueLim a - S.value a T)) :=
        le_trans hlyap_bound hK_gap
      have ha₁inv_pos : (0:ℝ) < a₁⁻¹ := by positivity
      calc ‖S.glq.traj (d T) (δ T) T‖ ^ 2
          ≤ S.glq.traj (d T) (δ T) T ⬝ᵥ S.glq.traj (d T) (δ T) T :=
            sq_norm_le_dotProduct _
        _ = a₁⁻¹ * (a₁ * (S.glq.traj (d T) (δ T) T ⬝ᵥ S.glq.traj (d T) (δ T) T)) := by
            field_simp
        _ ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) :=
            mul_le_mul_of_nonneg_left hchain ha₁inv_pos.le
    rw [hcT]
    calc ‖S.glq.traj (d T) (δ T) T‖ ^ 2
        ≤ a₁⁻¹ * (K * (cE * (S.valueLim a - S.value a T))) := hnorm_sq_scaled
      _ = a₁⁻¹ * K * cE * (S.valueLim a - S.value a T) := by ring
  -- the deviation trajectory is the difference of trajectories
  have hdiff : ∀ T, S.glq.traj (d T) (δ T) T
      = S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T
        - S.glq.traj (S.optInit a T)
            (S.optNoise a T) T := by
    intro T
    have htraj_add := S.glq.traj_add (S.optInit a T) (d T)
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
      - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2
      ≤ cT * (S.valueLim a - S.value a T) := by
    intro T
    have hterm_T := hterm T
    rw [hdiff T] at hterm_T
    have hsub_eq_neg : S.optTerm a T
        - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T
        = -(S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T
          - S.glq.traj (S.optInit a T)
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
      - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2) atTop
      (nhds 0) :=
    squeeze_zero (fun T => sq_nonneg _) hnorm hε
  -- stage: recover `‖·‖ → 0` from `‖·‖² → 0` via `√·` continuity
  have hnorm_to_zero : Tendsto (fun T => Real.sqrt (‖S.optTerm a T
      - S.glq.traj (S.optInitLim a) (S.optCtrlLim a) T‖ ^ 2)) atTop
      (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_to_zero
    rwa [Real.sqrt_zero] at this
  refine hnorm_to_zero.congr fun T => ?_
  rw [Real.sqrt_sq (norm_nonneg _)]

end GeneralSystem

end Estimation
